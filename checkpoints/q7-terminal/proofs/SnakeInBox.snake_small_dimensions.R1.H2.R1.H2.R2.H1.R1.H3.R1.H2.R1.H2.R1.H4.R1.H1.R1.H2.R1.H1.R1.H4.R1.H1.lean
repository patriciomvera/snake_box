import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,9395867651,17985802244,2555188035206958122131335024645,39464374278,43759341575,52349276168,43759800329,52349734922,52350259211,234555518615963271040208908,28589718409229,46181904453646,81366276542479,151735020720144,81369497767953,151738241945618,310099059052564,362875617185813,433244361363478,362876690927639,433245435105304,433251877556249,2674044787859293621125191503898,46981419035,249064399554955874580762652,50583172648989,59379802542110,182525104853023,182526178594848,340889143185441,393665701318690,354085430464547,354085430333476,420056665133093,490425409310758,349686310080551,420056128131112,490424872308777,420056128000042,490424872177707,490433462374444,85771840229421,94567933251630,94568470122543,217713772433456,367281180872753,376077273894962,393669459939379,499222576205876,376077810765877,107764757401654,107764757270583,138551619981368,244104736247865,103365637017658,138551082848315,244104199114812,389274098044989,389274097913918,420060960624703,525614076891200,384874977660993,420060423622722,525613539889219,420060423491652,525613539758149,525617834987590,156149175390279,182537454456904,217721826545737,217723437158474,437658516033611,446454609055820,464046795100237,446455145926734,464047331971151,464048405712976,499232777801809,26040635474,30335602771,30336389204,3327718239459403756234183544917,60404699222,64699666519,60404568152,64699535449,64700321882,290175256984305836835213403,213330760208476,213330760077405,283700041322590,213330758242399,283700041257056,213330221371489,213329147629666,283700039290979,494840100851812,494840100720741,565209381965926,494840098885735,494839563849832,565209381900393,494839562014826,565209381769323,494838488273004,565209379934317,248519427788910,248519427657839,248519425822832,283704336748657,248518888951922,283704336617587,248517815210100,283704334782581,530028768432246,530028768301175,565213677457528,530028766466169,530028231430266,565213677391995,530028229595260,565213677260925,530027155853438,565213675425919,33021464704,31947067521,31946543234,31945494659,33020809348,33020285061,26577834118,26576785543,22281818248,3664450022650534889795930886281,66311590026,67385331851,65774129292,65773605005,65772556430,67385397391,66311000208,66310475921,66309427346,67384742035,67384217748,67383169173,60941766806,60940718231,56645750936,302267762492004626020765849,556419732115610,547622564827291,547622564303004,547622563254429,556418657849502,556418657325215,556418656276640,538822176313505,538822175264930,538817880297635,279308438048932,266113761120421,266113759547558,279307900653735,279307899080872,261711418069161,560817778692266,547623101763755,547623101239468,547623100190893,560817241297070,560817240772783,560817239724208,543220759761073,543220758712498,543216463745203,279308974526644,279308974002357,279308972953782,270508586012855,270508584964280,270504289996985,560818852565178,556420268658875,556420268134588,556420267086013,560818315169982,560818314645695,552017926656192,30506011840789780536690628202598593,35421874411419402932421,295012731618624758158037192,19798008903380193011783305884504267,24989077518643758166367118157287628,19798008894916531484673210390745293,2416735827854622320786284351694,20690098151841286565428974116344015,2525695103050705262469591109846,2436495720376259463441191571671,37635789718500081963242,33797930334414243959022,212695059805520153130821520931770077428,20528215268028465947680331072147708,295009779833293012843761918,93912854939854745637544079740544769186118079549699,20528215258356764188438848204869895,560802207338765,2436553755900015486631912182030,20852842766455126495980016861745431,27747218134252147839257,268413411801764570440962331,3723878398533872701722058199325,1377622546830631512793217500753061902684462,1377629194268783700511600540070574193873209,115170185559,110876004696,135204780247999487831008955497707008274907452805467,1339507599233503450331789311464524487627109,227305210955804590183977318,295005647204103766481146216,15741011936721846200185857597641068,3098711854958350722,3525793483072124966550763606403,2476175090564401213044498731398,769333372366438740496316608796710602471689894589534684,3525793483219698919154666082782,25477212356275247885551916492427748,1938416529607403885466804317441263396819438,3819169040028045807,305890850151293329282339312,37339525026180752970234,3525793483072124966552911385083,37931064005943440937471]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 135800211753075437027915119243710822507147226217414355105301723309093686493886899707882303010543073691468103848261742266689920801338395852942761608279556482273253159107091966543879618289971525973158765552419396671133429348893176762715446325437011835246474341061765853212184396749159409022394071908442855539931363026389143139727736596759487492483801906280899140678786889087492508869496097402583881675001281480854968061843460862576550169072455930513504136713564962873686037527032486624166392997181319046367141005730031568881081415132936693411944572575482710311671789082527025355714433006281390646433616946217664345906050591878101350454070299524862867159283656341387878681699345935538483212247631453919061301628782828858057115334820010644534251319453853754926958630073717623918637750752901739267380018655359962553955550337812487483086541168379154302640119462922323191522302905271509994604759062561239799021598733407024170888575695983165074090066627981721936975280017820815772486683938171297098665578082423881750212841162852683826078649461554694037635581742805001371765193411258140598156503283128640316750211030424612775674277030398252450218823696924786606230862969403136753874081999710921547022764323047462446457658466354453611268966509971436081940708663807456174746840259886351802148206322972297178570369890972046341593471804123137152519152375042022659505469431183455647096158854239543528467966878839331753691557830746862608456071782444127070872008215191916231513036981061319123485812858598224886317649149356249334413543732116458256566991838891497597994348928494730382759569623549001228634906298931473507820959594972850208099348194615360717070719532324159321394785500156603234376220035795092447233794007408736883066578616125029362540456663202100746103612374574424340836214249618965883304208148035590869396681089626771465914276470806403924041063013040310480109107249603812214267232420056350909660333099147619111796396366537842147842039106338479926849130343894160956470275266901870531114292218184007082153255550439321587347911131497923842076402510561997031676139169396703224638759604096652793802591661863662069937803713685867343929132608533194189414023937875473526258575780955387151655766988834623296103676506103089518781285749347200121120258040607724103866995288176511060002309588880081388514137554974775422541219814788337327863913023055380527095930173698663997130016822459859101113352896228974661568813648612732284136188407032443956858981773812357504580752001423380446025946479391145720483505976664969372030257166018567919335422098232753734058779999773714981058924662160754543322034890310522989587499147964221939775286338717698779945512264738471663468268102161630115032655564180465621579941822561554806459492945812666093791643057527901968858465039561371243025664439076944999857832946413994327096169954547726896018819011386282042405790924216181274755433486083421761424790062409366589204255158105169551707399968846475312364070399668847421771671427729552428311103517076282946997176142210412015384837232064745228677018076473870627065371835672345522104163733739067991054241605346033704712333933236937054426533247464602344346183067706230619051267766747326131762437523997428402609537949201244529904000474390031809108157927774131148055319444032042776088139506290365496166548600416301912913969858084570525139618639675775141157565856797453154848668710149845893638561600658861514684912130974205476471010855705193796655788926807992896840462809794479443342595519453879482462189713936650583773316043051990333387796898925998564806690901145628125294712721910017007758659908387037134793082301361291550036714446256228458619443703724299179754207000220286326088615384707354560219907283541602798170311069118605644185848695115218946)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309521760167618547120083458,37783417866033460777490,309522350535486500937536021,302259497341767517918794263,170161468336282792088992256736158781993,309521760167585557207355947,3060335283479269315645158265389,38075268793209763009071,3495149591802810929,38960820573146229903923,38960820608330601992757,38960820608334628688439,3603213990211228217,3603249174583317051,3603249178610012733,39551188485080512336447,3098819629112496705,3675280381415920195,3675315565788009029,593748628017737,46712951373,336089347386791491111817806,336094069753274360757031503,336094070185619924984599120,336094070185633119124132433,26861305980577678692946,31583672463447323906643,31584104822205691007572,27451601799733551108693,32174472690159777059414,32174472685761461817943,348184804301455891679154777,33059466045735098389082,33060024498686499099227,33060024498685962097244,355432160788891122726408797,355439244338615427194229342,26861594246142497985119,33945288098829181194848,360275537912893099765469793,27451890065298370400866,34535655966782998516323,367522894778619702247952996,367529978328344006715773541,367529978598566581964771942,367529978598566581964640871,35420937552734740288104,35421207775309989286505,120960507810410,129756600832619,129757137703532,120959970415213,129756063437422,129756062913135,402469848453744,411265941475953,398071264547442,398071264023155,402469311058548,402469310534261,411265403556470,48110657940855061549688,48110946202017807438458,4143751515256984188,160547758838397,160547756872318,230917039886976,160547220001409,230921334985346,195732665832067,230917037920900,442057099481733,477242008507014,512426380595847,442057097515656,477242008441481,512426380530314,442056560644747,512430675628684,477242006475405,512426378564238,48701025817604971893392,48701314078767449182866,3927587530309964436,4215817906461676182,169344925602455,169344923767448,204529834562201,169343313154714,239718501880475,239714204816028,450854266245789,486039175402142,521223547490975,486039175205536,521223547294369,450852653798050,486039173370531,49586865893890972717733,4323948278252311207,200133935993512,186939259065001,186939257492138,200133398598315,200133397025452,472847183614637,481643276636846,468448599708335,468448598135472,481643813507761,472846646219442,472846644646579,481642739241652,481642737668789,423138205676134613663027894,423142632912737697581175479,33060583070399651058360,37487819673484642947769,37487819673483569205946,226526510551739,235322603573948,222127926121149,222127925072574,235323140444863,226525972632256,226525971583681,235322065654466,235322064605891,508035851195076,516831944217285,503637266764486,503637265715911,516832481088200,508035313275593,508035312227018,516831406297803,442483380261475680100225740,37488107939049464074957,35422054577399292957390,37488107939049462239951,37488107939048388498128,110337102545,225995046435211293575646023163855868631,37783417923231691838169,295009779797257621170950875,424462765626077,37783417958417406104287,424462765495009,20771653708129330985201923576828644,170161387157183600294718227028892685033,20771653708129330931158728048382699,20771693327047029373729149726495470,2505892907717904720897030984433,20528274632323753114851868757234437,39994558975562005877512,110875611913,295005647204108173386060554,3296984612469412619,227304030166014491901694734,4558164018255500048,204721639496670498505683745761158370069,3733767407458171298338078069528,696978715322273213097510593123601095463705,4268572015819476077876124324642,19798008903380192885403207074452330,137392037979602913309452565247773716846504810681200,124238523243624787045550071064579196538841528406907,24989701502079217574279316853363583,1377627865365445133047878256378329244537734,33059466041336783442823,376077810602910,305890849557049109738230688,297428516934245598341305249,305890847827435921559163810,302266581756268718383764387,92451041059419967733132350920356373173820124730280,2476177510334501907366596383657,422945496777912217527615001931541450675252216422770468273727116279,5983581035063799152457352923656178459713943961166578357247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 396234468809601336684366306923218073500753974539008406696286020218915682894997627118733020483607776571543723968304672633284754162388786447203023400323432499448163931070209258942938884637273296618228111023733373092450030384466694895293250161230366812947237829188334275468546760653362270214523271729953195934140185163150960389450760405796343770050724683433955032544945338377094020527617526478790232771514501023936670830590703040448895658102200765293324807822062484009231544393667828431439202996227584715756775799250950532212720300770243154258796877601053647846047919581865101593620332428068119783008055082739075543244844050093475762862358192691396962340473152718449795979774985089917391213976730227307696044789931351894607009641758808666682465071791526812728709508493350887642416827158454129934158821561649329226923218523552941378256909189527851836179241306233319784481503762159610122297963277979368291374573610997977466716450102262571982814088419137008803208172758067024125079363602295177299003232036787839148902922814026300853356471180168502525559770071518073393780031561161647935656793304602826196936955332027407393773912479900452052948389771323065193093813864129242034811451885766670735669016338533468049878044283937045556912262329895245018956945534153249596951357620179434394038982001795650720635211653909735528355603229901142733023373567045941975223947820312840927564912602089019191413476352531286920877292867929596729822948534755093922690157299442857026361826142995925395095276132148900515172759199708907210420514306854233094391977687319983478906845593560737994110466037084935438137196543282371659953197454985535866110146475687124008125947971956234941619907417284539035835311440441600574036850212805379736693387720931714209332656191652937527708683600456016854096733649721055105985785493450140139336545044149719032272072284425671299424231814448679563353105607304158735698754125461576484868213244728479096995942166460599207373849946086672304504977598857568816906691885937760126719082502775665998901429500759346127798980049334233593647035647078500707292584329699654767937736121150914466584451064068762155906698307708498171181389904475962691944386400734584088225487902997979973134650908069115085601099653060025370988617140235572370358280048881940134222004083931036674585146953811471534460245664652127809439740127620677370455754171593366496641734889982307256155752173431616313858900568663235700123019802785232872339706948497378670318149473964058245029865499684866728068350462119850091420712371962231301752989011535551021997660379313934273893362821153607843096297466717121933028282103797801163396875404586150011345324579496489669977629975866591061400276430261603875125629094419094677793647867190510738195363927022309610528237289145091446790969198478097176623608989994161082359443769398784039822279294859428077279090799530857899305792981899398282981892780716286356932869039587646707102164800006411162575150520705022419150061487096874123435949254084806301785442721357238139873802061424743530140942032430412895094179888450630508642017775413201098468758695822823933838626716073411159611590329446371088390324106453516621895422997085755641065385819209672494847971012829604461932942278470451570305253138732373399988711294095284473642746736208600073653495912167065300859587644915839791471954637276910812167810367020086657046087984587288503987642066051690646155469389126626441045796374054757221397755056551271951753773721130716346619015590013719999098248412692657147916387486321066667574711556942)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111413072908,101211870221,696978715322273232442685178464663237694479,696978715322273232442242402471338898134033,95841588243,658863766345693713197981289656494737462295,29370137468563741377268976310457368,305895130336658291125097497,389271950136346,3188915816285049883,2535598624693243963167122986016,297430878387738208871060564,91546621014,164844231745512195350458477219698382055,225989287270827243716491022666669102317,6204290327424889378408448930043584289942378952461583816063,33060546916242468640128,112483800469,82955900310,77102688583550947931347103852014474651,416357049398646793542727091777372620653968028515450762538215151009,305894982618590513372829096,37044485240394988852650,3367337155682124784374502790578,11285489327549098226156735236725871917558306273,4120010748181735229525384238564,4110107227867452187326191244773,92451130262401422980671974345583404878873897113070,51428221709608269952004692521553319069881173513244429240636927]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 293292051094128691176647277603053179014328584104763049550621096779608568423825646479385393911788676720317862425834663214268958321018619766720525142134349260750640624482517733745989891481249170538225148583039571252380035615611964223177494771957681373921419150123100310497427619331213635109000068254248587344290363949788664171989373915282027407353793407261722157781851429762132698406171851635459219048243075862952212029050859992314943784076362437188899117225217187571842501355963559198101302128746238744599008409861457987975940403429417136619526808434936499691441390552427393245088672534932886447406632728932883400597062356602139306174216253736158450187252299335732293529266451162934568438487564907876313957544967112280729561600102611736176542823848069898980226718873121206067084689296873961125239131668842021878988180341011887044184188712517154856253788013448172871624949545582800827073944526232861064150512579995322497845084102804765768661830298921759248234133002973523678252350388965891830125274746358318041811849331188910453994764283400730792695918512331501733781535246301907942484073848232791526559751486207127290389577603705950026571733663379719287971374871430123393866558547959923003128338187145088642449992280973565974380375883716439630322719319465920641628056340777795434153579035394452287248024130794067427459159865225356417645098809515254943973900729884055911963728863636442786184831026772426721638372851142093449359149141149682110903206238339507675479857254706721117867725280044270815211449811253992403350692076774590083161324618846025342897887166644331944743032529056588195809988429956543904501501469528524536937525869502922308266771921515870276106813586668921669245832077179840263911006644770445775455258563292387490717041959757398597333103011942797030854916775982908642296933206130394687465234438739180249904586736435553422890578710667848584741193713468091081766851769522835131733728330319421202584101898131821727217322193914097309386033527121751657940932214026839680264628180231577930668981356904599548815484931947297328430930340907758443988997839511425043790764838698768802522970312267964708219062758066809911527563116190322515103966307840798192223580949179461084773892026391681587587721041995556971335360219841530432674839344844261260449642654955061152159342227663812457853042208893059669117689287943251984477553862356084472807638298719925175835732080051284381984969513638838756981762809429004338950507650996020455796541653979865052949027899650855702879620071033066544407899782828060701604085768170331067654674256487384675341120441141333294236080552093563798430884344880633392428981432327668751840925956176006114978010639187914765859978323418475536156042278830706804184562616944273533510887305183499512551491218311542367048041323884714843288040003868324040487599085381524342626723720463784)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1377623208929333279555868123175057796011569,275159607235239617199951386381386389045,19959802650673595657284596691277373,275159607076763946997125635692680582740,2535604669322342036312996517513,37340479534194119317255,2773248033166826051060082415368,295012141214655439283820297,1393964737909513035297347527174144352229294,3297006606999295920,9220600771409246614411905397070417508953457531567163447218,28042366043830084114356,116242683829,50825399173839966803260759974852762932584168672940932247197690,1881891329073665214360448604159]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7009110972963214426017398981497089433228346982591925098878297104335516701237086524365326671990746420229657894241855258672026401537626650204287006505092935798146572013772031421210314421096579107370604115658313349027458223742547454230048282671080282784912968812203349446297579450603241844355636837115518533509804987917550238341857533630105884771589404639000923100649738115430543126632284060818241245032237459563422118137827817829268100397731972869969524150252946065390508436386608862571446456696495498493892859826297511790133517943891470751018389661294508843773715770728000775639337381112350756623583629805688168304945640618531864199216223882877871236913165420959999977289677422493391479832121464458816803405476984840066009936909596441279566892052680797362800680871119161252732568601154680261023203742426010991340889081312042889594646251397040376269591423753700019455699629539563370796399144621444013288560157686212769094882623112933523118462665126325753918515507096261754251631078263924415390548571416779396737221186609387605134644126852149522655799201330323063109265314140072272791377671838478017988661184743952961451972463445269908430540228809883030893782336979919600432897717402212286298639787422124533050135968582726237604926108256649558353949923907039147010024937277137819544436518023737209316360535762886852475779148769864380571396409150368479318362739845769988775153189048536401681731500392758448335291407032835780667876390136613690315899937703849769861136845972044529265543567471370179574853644549178491836021363850145030684288046681015532482540381068098323248693546692467983485714769382439173188873476781809387295431775793469851835868899133856381886364811707224419760632507569869140436057576440410854461512611214645324633620139172915099195379051533899160980199354277681560730512374673304264481590889219442323896420796479645591571145957140864899375791902205400596316256212028635420139926163033503460040908786212923648531579495859206244010955927827711225819313413994322337515686419772630140154137285002446767765382795959835891247297074732572778664101075837286864208203530995329299435616723035737324093107057329673535059998974736830619327177916203609387732588855333040334023464615947181687768038851673673783702938971939100882899695583678723177477069973827203981881599077099156826948342796505318254113490701089287528462391014936906019093105727606933144277239400836257192104642126841213756294165315883438792188027137820371853164420266048346064349026845117173555104346858245863103484408122679131678994261052940186341991732049924436158320401680702717326352543911451261156654479970453610460264917750059425825851512732733542476529373262581302285257528120961507379913543952134910578524718891470939963693534310000081761474268629589255351714784236479519132185551609843345398124)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [95841327140,11285505692343544169766191274552645283064911913,240600571909508486167482597028780218412,4558164019866114094,110875744317,1125515575128868954213404265464267478835554974853535900,2297893583935381533662893152424,295010370147111172987033827,3535711512562530955135843834189,3733767409819642805337719970126,4060590835221856577763650640207,1377591307051736714975352133510861631166813,556418653624670,20528254882109575451477268050909537,11285227987367908437379086591288000187705760162,36159041524856930900388,3545613823508074340164679440806,3585227905355520340315736447427,168166570904559894440344685590323960266,4161768112786184667,114096839132,51629088944169919753867649506719146940627284351898762492156415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 50110120223307850735059439289082249160407969527518515913327802636732346070878697726628025532496194920723067494446433288890885643879886786092759958969187864596182730432334100550341383567964466510485827015173429588973740496402648374277498166097860760141523968418935199344518216381524147735868296728324073745697184227038834232696983048623886799797064706303305253705046920089387230745479540682836237720733589707124398941940916027789847322969150217211576972135727603106782001506737687459534972381613702930687111011728969083611332454341879665802847223605262145048188438368439830786718917318696855689767496250683261650287614508531347107025673703186360245483102146529785401264809838630682154383337207140278888933121441424196690377952282770955218163736475149385873791136585251077415054325824186677202476478720504788280487033525459079033200197996305525847660272380178754062506752354049919553418134533176939535776072674157584037722323342324042680152344071494415129106877927365482610650157245976158034605134152399694072390512137338190389420089687216852212096189689325195772259084341134266569071212928277285178802686669855433144885213124991837033043197865373414542110828046675280321898134893266980281142856280795227942489270021745036167209175433023099092404366993746162901591959689711200491304145594314752924262622923941699828777301485529900619143715280714277941730378094685011387286392822022603858541194106600091431134238787437938733901836124260199469676178058313459520151700621462600316878513283786001545343330901196960827796266704273314768004940293629252805346156471741342803010453516573680813572400039241253145385144571726781956652167956800592863327649323355412284230969600372007992232172550068158314761973619834100182554238030944824863481021976404094675827139378638467895852935288150674275838449192236125792525454391002682760832556002383755072870285057447140555510504216738131427613040476958009955023068901324986390164943554908449795968486230494392116730568781043585125541160885668449494076519085695494128276476034475477322401062732550466016854242736399946346785695750487688692144847067461421493137750605477556969714222900451633387547158928741272450538201051135397399633427060988283287601777063261290363621081111161310588635314359492991602702427071652348563013880548140625844186792996863134747057992325991723640235127068323735989426094215061987626680792100155390035344927433835205780389675206886429009225941262679978733409152527705102603748542891476048889823971697145065422087014055674825913549098047813142003139032917476514389939953949741784908310852362902197054518319028437869536776114707599514753627583052027137729035395698638656242469797894100483595696427845165634933303534116662383915383314361013938260959244353444151753092725230984719674383011684357796742181454185360998917511515473483833401575763392958573564714643676453631075421072)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [34535655966782998682175,1328621886399743802755765945558942977006146,285334240503047360043424323,2337458098200963729383291525701,3525891407391679324835229604422,4107548970162887240,168163001349088951365135133621758106270,3525793483219680904740856797856,105504938657,128152926073697919178840740,3723878398533872699523302988454,2436545287220325404174139562663,34093060229596624231082,3909592909584472747,2416744296976998177241022372527,295011403236843491831716528,245917078204851666774735741612851567281,37340479921271341324979,111947717300,101210299061,28485087901599113353910,305890702469599640033041079,309521759861241826231229112,3109834747177866667601219721925,664309614093431890942956027648264696371910,309522350427382521453517512,37044539283590517299915,4090301396164705704361229622047,110874172192,84567300897,309521907308831910357998375,37783526084392492178217,302264220284781517201021738,302264220284744117965888299,110337497900,97452399406,111410912047,84567366448,3080142315842685162934636976945,420059349457719,35422054577399292468024,631635194086427659470177095390065867758395,560817235499836,3837530919917460286,93547390213187074178493496052519574447490205653825,1328619227943752234133832572466012485131086,2505894115906268958720464132950,20528145930087048698744510937176928,4125668937894861665,6277859087371746969100141270685980891954772444162632227749,6277859087371836035960676166786982934563733909344451435449,1377629854744080485779866969126009618176971,1361292982525214582860863865667549520272333,295012141268731628753132494,2505867516882050368063757491154,34388856743289251208148,110876400597,102821305302,295011402660312362194181079,2505867516881996362251624389598,111411239903,6277859087371523825535873810077072607358654891370428013562,86178110459,696979375635865440794415236072799187311613,691534862308419887157918266444672762977279]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3272800215594618602507690683620345855046152819395092990700285620095461048515609323253923695794053182741114911714644037389591781211494742127654266036288673987842996710688848754510425664590259956900645005675365030719325628364290497767996933714368651940076207152892415266873174747741412020715616696781872405851490532614139247386298298514667064976013746364099876683367378331648343586143727616219661320767234164883465198833922926414427207809361379171572082341386043309990928020061946167362513418496318317511531672011893406351967324399808529589830442497716694293586591092008093563865156781055057230943273660306898879681179771615529026491915700453765751285222732707074739847634415401261604037470696174576956999590190824006657012052860036365326047820078007005936013185338515139396295603415829800864614656770946878199195485277979070683476662000305333266915713534955197007236180401818846446379754310298824800936578294473179956637964331976763927762541566753624585475821036470682829573271101640109844275265073223217454351964590078133808131112779691119795569540808054283483212036803227057061708498014112741819597581072817163827575859556987752530870667688494751625113696471970927309672212520414623311276019988984065136598083311626568782472289927107185383267972175014854165295158551426795356259952879266988997764028155134487454644277680447615145574691704142981815256064408267225341185570237702381569637025361294967322351095079486467282351978450223816955161681476195558425217308201517160541074584592140349119025374041592346377320769849456575461157497305215999444521571735574234726303458720255479997863853633561063196918947287441502011042187733669889932158784223704105833493423387872809736891827121231848944152813071788265344426668263914742944978521983142485319727453711576120958399690253141054455893424596721178285633870894196611551122736271435218400632581225719196599406973737135119398747238480960705528016375060849831321889765866641507417932075031144120806912129542575121696130501929469072016206285185800797204582886189125937139619098118487745701571243746550507237403322989791396154180086835560953817994628538060771718723048550389209053043418106806671160298261588247995381839082749793295012396409200676598272449617527921588646619805867034104571590438021793854389493067182749008307633346431500119968946921265988226922653080705899356315949150900202220370378538589749865420692847943370347453430433991762400928302074235189238696378441591556347393609724992852082047998850338822266961185555365337052853294721461291743287169223658019581212155931776060564602608544392482593463022725168744107766226632543810820778373499894190039979003125610029326358531909087238482805204299069819310232985979376970718756246536656413548127332227875081873307561638330647523043288493187715430031808851611107717927460440898690316064427606287883217179326412012577592077198936303512746679502049879081217107145273606071727353229749386414186006371962036923183594751911401683540740372002205560254554178607124477)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4215499005671873537,280496766211043776005381123,93547390213184412152589829409744288483197301070930,111413271635,93547390213189068020487173426328930158080626170967,25151445798270825302425736919587928,25151683493646522053589219925367897,278086737036176476679150799,11419359156882862811595438160369175840234052819,35340365620217763253263473456444608397046527452345858221220976696616819943,406215605348744638285913321,17039674997348030052505816549367170410730167531,4143788898652331244,2436544083017430778146326256878,1233243223024890259723871662411971953713659210304724223,139589017578275062190097948283617509668464859487488,4215817906461842689,3040818393813400858965659829010735125394463897844290067929,5554301964029703025233834076369738185873482979084605918174019078987235,7699946103068278775760683321274857845721786319931691671024,14274132101703157327924381157029590517823741428,1713513347334207395030744604150,106040892919,79197347320,65288783381670811963170298,76168230296461541777317372,106578550269,28485069856414278295038,372741128272103671352161491600901530591389164418895851896787485679133391461887]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 576068598516822264818052134270110731756184581828522656019693113403833151061200634894852492744136036519306334915006486523739823700729600485485258080933335563766604844333937785845288281027551603924286246590337921059501177976499404495039233382886608513525822551732083281877296527558773983434214640663982301226346815523412906749167348075203655258246719671186719024707890079626836652407709083806688449794203378295566912481478770355680875718755478663150745814129340062990343234901251301246371931599427499865295199583335824970009387968910471730434008635132235765128525106643441110859543227596910517751818883435286577509897053815349165689034444838024570816691380253597835280451140629377231920278943650913313506555194017419136003175000350951019585230855073524110657326966650350316721468646492108394434206264632720214258125225235154102663900278459406125890530959793455950069196132778869224810270681727289864501546619016329582899711168430201217467981771156077214931651139162166797987357388303126808080994247963442567627384690116837136697482936792234363860463779328485520644623929990349065244893526563418030156745385426390181469060148701846209752370594838922563705537633014785038924011971894447556891329806051791382426458790173495435178194630838590947230197467604463494223094117958597644543930996515071686011905551195675638858185577051998057931555216023601267124522801629805137746156730010881884066213740733353067283137295132615173996372273402626818974020657138490296438959073290108773696350646958621437898371352168211065802133239848465859052068593435895060248864385558354493105664639192709343108009930558937906835022540256704817709732420052965949854049007790581509412850806554945822654412629040149371360784957014586725646501475718333135963026727738591412719809757272557016244694835290378688743046440626979538958395271499035326847613087009268480246754558018575379805863818637892252935840743509907525723226423379238121941452010549599020372660852742012077822308580654735993294381165110216449487528991245686827035578273723756391922212731974129713839518115331656233237847127600664267132936290998623936576077754892187050596862892585335115192037756840627869314633432420438974862421248699948257518500473374612665340538185965670851178585211558546022390700667099529695183539187717911711279192569701145400226343524587831295517962510276299543901230436467308166811644743068854173202795680356183539028960629463715741886009243478051540438286117437343474245117591667852121336842086280580441055731831594773353981943238772563794379201397651829008113608923401924816170860644943860669333168995297042797644553953963781678518420250336746245057689263030520166758161143211624025672310155658105392318391125613138777766904845562210874349847408799885825904040667609812292078676438999873848210269792602896216471693273473514389361980125786799752143257691753453694386968198)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522350535468912777797281,86177914530,64484519663635033306086249161323467015462141816470422021349039,111947914933,664309609712055054976368295504261634268854,10304078169458791172989369095233209,86177652411,4486062474623852220,3909597298772549309,3333061792832954076,243559584867820613618905982745096425122418878266736773359003148155,1361277029841975522937827631293876716838788,37634654943363300269960,1911609143719222158496471326603,49587172167257499639696,1005811286198826235658091190386978431651306111859302290,168163001299568931942080693367443726227,27009294301716199448475,37044539281387735949212,32322497081878637584306,3060342538362460707106332811191,101210693561,3179184781248341435960600043450,81881702332,243559584867820613618905982745095694955673146806601511257956851650,11110890272172751092088938423099266949962503431104404654970220811598395179094990266367]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5326699822576674344123720018287061494069339592535973031888910134299794887462432468842753881739796022339638867555436513095755876898770137818616988422634981227402306122616406835017566706852799887529588784507115814446639415180520528196377611175027801088723659097877319009186609568475490750465462377048089343941605389465386718573385811998133957126723616615855809679677695379594072293353359963408435857864963570986814059003618094773038415728170084179591357986547402151067736478327228143883854382770477908638268388697299380348213126925156786305856330661269756942120480856976115169944135723276415757727541055895005379309759275929522723906500399081544988981306662651212669598911810148751779773779374784072929200446781194242765379595655428193219564614065272981119510011600310418382685206337502533111985375906834048249066922872283838448669580398604347925457215331299567441857897995318930999278644348219251680492704303709026497841432177644946052725193950518252817109227700503255807255694903503630713885703693516140977212050902268546110301221454412863247060976447918393320311897167641274697081552446134881234135573623020803714074576432486189023728444946700734682205108161029068945262086553567679000273143585145344689387184422607746314198851529408056168649351594767072710939424213321785793830575359891805661709699778045404883431683651235752925469438241040121533769302875305947100310223444917819458753385384855508291284448181939561165035934434929273662060379806531083493844055658642685199517087875607620047010747590394161479979491863314520232262281641212108503581932651028331703785364098476279745360231348100387458583429672655635220504594166687871042244476964431626369147716242364384724900848762573052079244928439311520488989942490663475844733340967016151603796160413509403677740319575928444115896270552538070528581163049687072088321487057215601700235244659803714918276603832606488006177253122047710068536858576660982919622009252021628113629002478693399584540566719224959982021947630925886594647907631850282611447486939312141419138278575187597400525228577386615704708369073884624464397556542895115147538793945592662738314193122805185718280746075008339663186716832906727378983015366365681745411795449929565443921320968115610597406688098743260413838639534957397295751451825881905616104131070106182306913546658472950947387441677017666442044069147182263068825675353695156007068723685330090409524279823880159170764278347909207347654238450050334070423348771775066622509936816331137913934602068785563179238665384730352116582907999417636094942145831617334673084913384765189770235795266985368343053753893962789376136812733771861546327808121080522683303832582912811379437538192461027372355961672717377426393797598053001732245165734421441173575923682674853425631377911784325746982055831676846163157829675449595121239942535435764592930729411622497674006789476587356)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [115168157787,2525699943919648548762325557363,309522350535433726526890100,3927268625224671349,30507289554499599320766981722611832,290175257182488413186957433,163514516813421121634368493584330203258,443032304006593428528089161624718013112093097649676425,3873533337514745994,2476177510334664072136748507275,3873559716936425613,3367453216250228667708292604046,3477168184817033359,560802744475800,4486097646648500377,20771623995149945858724748496478363,3525936137647077123700678598812,37339470982985224528031,1911609144309572031850233602209,543216461684902,3525793483219680904748104556711,3367337156862716405091914096808,168167626342667077481096016652961882281,3525928884092087371734522667178,109615477638247638268411412159574120686229597331635,4594162059823227060,2535609513438380739713577197751,2535609513438380739717872165048,4017560546137809083,302266581756288516842922172,302266581756145547311456446,642496313524927797297463729718893442900169,71514947220919547714713261525025194621431695543159138506907860,4630256836665090263,3297006606997463256,110336843993,4558164054496125155,168167706877939507701879634460953682150,81092481654303595578169957947029299433,103895572714,538817878302955,2476175090564401294441648300268,1125518863953649527792207782608148443378821927966351600,115169992945,309521907741522755330187516,3110011273959380845404286165250,3260977809441562944,37635663859645491683649,20771713134087214947693629200605506,237952582958634023889197805864154767693,301050571450086498612486478,443032304006593428528495097020089381696315627799748943,3525959125095269033894309142866,525612465725779,4179591465837949819041046733140,525617834434907,4558128831200371040,27941639606682473965623404996515862223958424638662596505449228922714988921,114096775551,25477212356275985773338061624385922,116242882961,3377247925271176428908278784403,613539837321621,103975590309026259859480982,50823044970324989477381057266738053769437609957919463124935167]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1522121599237507794944728301565281913776690566150351543075729240580322530222502314630770432741556579568539861889909539891503862690151709820526156129151269625203351292381296598520717135763398842871561140098021178184161953082981589716559055037409457831190192222290543579638200899284672198586668153811255744866905521419300969455237903307243662374714267992664205163456889811689318862602206754972927882775149332554415071703688883466498145854411633611994993296461665310107016517340785557897732609079170341583854751806045727640185806593799267541953646552423939639456951740275480516750583772941490205811851225728514290067663576333012740611613985977917623469291795180104017775803276710820117405372196584732405484573998529502040994579200795999350059193419484001203004941279476948086286123735594579259374913233510494073553141569132248590003740133311800567561691369888392787242152165735682119220981898547694213241552591455430512990232823803518570958761518348654283557968980967654236025979695131775994053629920249127408958960739597027692458458719899028882180910598595977889507807475696617679858843240185827627670502601265964149790851968753935724662492302117240331909634048017727441307426924455658474318969366708158621887524032508676903305866717508055034321899921979654141133392976680485389274769180010023909968425605813497698529109414303510231108522335640034538095919452166138606508779782970750112627930966932000019732579746071324370690959649486853802829710967789515530482676438898031922724050580814980409324423730698253142813280499017461309561270502415711910942559972631172346991947883574968638483449930563818082319411707041960307320236424682771753677475166231102196120344571746349003210970833139940977586205312540823355754145810327442336931187123988772341217744518837593765575632839721127091244656430567474552022683352024886521147322075429792524001058729700384079740622330697802436886130480606489188607622790195524940368101932957719406958096043503625754337249953271226598250602868805134262915028971501444439034537485360329426287493058921453373906521641386710146918801165823890684430086611499565254887776932069699039688901798249967312516626616499287194047529339587673565226500892360187344649162198214802127451871532925005271341256196939176656025341755063340416859240377885729052075520093601823001603864928687019431570243867886697310696960416488887715230412755190978874189552571285414960582984880719088916196335879705442570499351947329133490038599914684644910955120753553175569601227076569047894695830658649587911025285176126051257682896252501913722812812212029876938815254119764666998928102771511833218791171993806734652589396867899939068616770540096121858069498549318277002219716160726873542305457521850376418129317547992634603221269149630419396254699907538069929382218250654560585607823198874462169332315404227640595012968420279579927385984834447400368573916499827614372558915836435531108821788723432178191102222931117260273883486209313257846738868607878036029213061455564581500752722804080145669079710504014755561225)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3367453216250156596920115143170,3367456857047645353179303518724,54081091797679861880870258987392299551773478265349,3477161585599619590,309513495017344054816711178,11463960623346112293141514450300862003013100045,170156843362579415745483772752447840797,1938447766709179018723724070068776436376122,416351424968267541926216120407490544458845849406174779669622432385,4486062457980920450,3525793482629385094389398905475,1005811286198826235658091190386980350112689777652671110,348189674241891351000785543,57052578430288832698692788057764747744597241743609105343718032,302264220284761710151934609,467374722500929132911346124950277319582321063045038329202861286049,305893654146834010986521250,4558128864218129069,853141725513456280939832083884927005531180875869987511,4060585991253355815747913458362,2535604677587492187643350557373,1875130782044251148814840401023331435394377730006848523384618260626513478017229580,112484328205,231612119345785152638169567728052401856288623192631886801270549347723609776944,11285467536179898998669562445343160006473818934,766318296362252512344050342407452860357203584298132286,34978215694965711053631,6964426072067613056340014460534342541575824405146032808771,848835325666116,1399369375288560208784939822705194788234074,71515707395602983423796488809437233328858625235700498401993567,25475914801686240834611530360071015,479409889452904,27586582918801562721491446714213227,1897366481128019916708096884275654248740713297476415756640549768984850564248806345,84765979181736356003033513683376824461575228282410804621260100182640341583936271412715726511859344352,1065672929666580662838754117168295642615285191801086951,103974409429161972156933096,1911574070405485507191564215276,279293744178296237845062638,261159709220032413099566063,2505823989353159041005811114998,3477185772706833402,168167139475680728791574378077083018239]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 550654187410258989043948715916754194690998431956749437043995713496210164689466902335027873753297059676602019258333909361796796564595755830363328136368271250781785420710051360379179447338883896271239264865948094070479814450865465738977210639823214661246291821916089897403075541939410662294050644995769396271563468767599549572595872362521946965104489928713193424332627791259585114212843443198029000066293720087073036580483984519804237224252103583093824500410840549327997613581010613423398359562152134662526521906411671733374577360475635857922410641148757008412696924878203785218430806596478078848304886831132240654041195791064108816432166849413498695189132209642158667867273278496541201155916245128524310441418308973090567413062610838962033222729908181124068994953163023125012086008328858562889446876216887475025125009791940624737027002481653472314174449667082249880411120319888345378168358683247080575303123069295332946935456566472668313026636667337439297375683226311362405703618401698876462792239717838212751729131533778485255570217827239903098655147785029041460464905695344490855498263916754001076933094141800774866149213122714356201794092305199325504285103073355329053972603993954738650991230898731941135968230832564638116164534437755877737985079945139016793400901200519040507041919298177417678143807157503119175459114606411721626885637348267720613490573210042066610200190850440875628980678355520349286430065235915546452605099513329944967112698639189824297612213562155939830795108130611365142919409719669267532164474217256668269916903964913185499179312622750651875689484722596525390646993684182464997417977951205415262142716504293700212387837182326506143901843607721947787560007796317632010009850192332875841678015398188515279797900259836917410918390909330352002157316542213233749179809993900864731359801877597491186033154250610343751551810186992016875959866019009916990891584717178837395098105112531292744283390813237642555718796177073614940336073113681357648862520601821795621470407834128379817988328992023320867581342797781603844964138678397912992848303592106611204413958191790617747151691876875628785268496754396877033477959070317713200183995687841063159770654517603291784783835578508250905513755670465708233448525460719692530768453211500258367397808207205080734297169512867698460403180163392249296871049336779601841331621003579602297026335874836337171824163783110738718768520141415913007612077248970453414078357127184734504096235171859392460632001951104843736717061576383896861009479101766850128970048790043559124649829652486035741274831663511552502854969995661896298852951391840351359273059821214146933943371869029013152636297199602742599727261803536786805370790808670856893636485625248578529888674642014226378687508289960003906784352613830032381030182272884317571202711476383721618130085363075415737134814078241912069973756140657584177418390986551340881828429083702721561395748)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [168166814798662282264961517011549692928,210648891168732612514118506117938812234474810490006402942250558479,11419359117000749036143348727537603315099411479,8519146871992133297895605837014044,443032304006593428528495097051521600652306170056451486,3410742637982726963940420032774267195766386392443776266231446589580782,33131833745892003569682271998903091842292246732624209953232391312729581053,57052578430288832921700240043070979159954572152131701136827903]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5136015983560591196586175209524843827793207400529794927986283769708791268225848592963448079545155662493026143091408820079233126264712353904687685841152851636178984747395780874322686966631084085740327479864871716599266965535225248656169184299704745964795358309427059254799768558211265707597727500542102416125114530976694452634605229519034690790053521111960555323783387151413410235873769931642842613630558654349864703761108085593002943157831840046594397390428722677234873819360615143207324414219655355846244908574389139752054285771371344550694772424387109403147112483030364802478449478290583521733233365496935056793436427095121722502825033936112928649443645418331022774847979118960287022359412102350814611442757516886733901541405149140363857756623964051124771669465815169414856256849410172392726735069850101905689397573847644117055916417932267331199451991527211925803899506141587655673277741866422432298365630776405619009558467051730554528900012623768411254576968907463131596532312017096346035162983593354117110158569806968872799580423356350791160230267516086014588150708690500114452200397489871800653045285178441719324571562467498761644542761985950076767333632106512202094057687446717168352371563169622444261475593387158006925879266531689558927504051182125520572793649510610064190597107875670599739946427898085243009878987612040192221538547526285503942648777331583094747382772792091637591545410801344687344139314474006783887104588062309427616037059496600577065070299322153537776271465551658246144967344493269958929158290432972977316097377516242425304316275261971760938090364718392272970346464917190147352384376173563577177602015887360220730475449989352884021219982219830297384123184906136561528365650682379592818090612645454779236595208458846090173860027387492644950180014710646163601889883902827269046417818242992227717404801631660890582101427790824616270294776528352382476452391851881243630451868722360098322766661055904791541461749585859343289399274651804799952436541210108768136060497581060649188096499222256042496714082325292212536713080553816652697560401200237777125320814796312588001854852854539451846393609205864996154817871123098126372214151250724584588557780524780544739614596959022916947429981613433107821446398976511695541716825039733379227005554195610466979467658621653149753424556578091429461088647184315994365072099836391205679621177666225203063597476205104642820700391129835789747338678320166107968609946939345859032208292735760909213871239975345050505066250588506516638766589205406772648309189900679114511932340606232547250183025461485842787266199626441753770252425523240351454903972549339865792037380537784132016692143460931999841064798900704854377732527154729584299492651874435315592494555029029195561630200290652239693566198400)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [54081091797679861880919811647960129597199224055362,24989077518644200942274681663792707,422945495159324523291893553052455505278585672710518617165762537047,2535609513438380640743034168932,309522350535433719812597349,23041728512204031320828364357772902,398071260980839,1897366483778829819781276776276869631817195440106174424906513729597660087227655872,37767556149990884747945866324879109688139286597307159728531256,3138904102411471234312702465059518695580834654133458085717,14273173895137364649031331936515431547562927996,114094942129,3981525156077119410,149809181270554149837824261188196627930543634851765,51627494861439291291382224305531374754681039017987567683545083,2416735828444918131146063751164,2981114366697530317484437547005,16771031613852458794095020976425969903772379135]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1230160250992380412092240113799738048111553190661363100192556400978261812690373529400904081239750688647393082518028019069254588037725546123652963884191927934050780778968177454735626995387419522597929756620002968324143952246030846917574048032066936457195254589128550323616025895514435336675795986247336265174420555194153459863663793849324564243632188577138881245733798350292822007811934431298432546985920756791235532314689985864162658166192042012894292426660734022617490739165029445355812927806440716666174863922212169375399726250336770039985864759654651416236991984971539473009892737468073639699323524532678019180383266107009624324462467229311836801123538094917234872080854248042989989270101256220680389410721641066894565876867838185701836841346678911996514045659580461953216880158351089564203917808517310137621102970336770862378335283841862045924853735610783529882657966331416349692975683613986139733087338099104457975614861328241070035082354932675765403163286290525086134821346059231076156881449473520026733811295965596122163958298221839321825353556239701196520217944387351357410896119778649632211672344153890076435948984706702315066993021053874523211041765220865723109078614711421667942343037677859057308389539815130696392691648065899883979080588760261819016708184040010686271290286670130328361254646735382477708316778168754594888084052978144689393578951130810827720693317998484240251738930190626941577798981957834381615331222302609420452372281389066065738720742134867770599655421118741778467705683023370796870554975229558981787353446804908515518024202085686291944644217804233700866648906075863395557737716797583276571854393390438484266436299516639798142174617455935476976298340555200170074572849525706750680226462562166636377151869013872906021071996198377491283972134099955468552990004223518020497785510110217145019024011118721080350327542481903291980331318461705514836576757543648231837177497943404184899160919428782014318753099012242785568006968763849274882444549311739863485857595302638477236610784794394941501840371645388815945509055997084988416029247975829599820261893425644745747681460900807163446525667294592463049592649829290968891771589385036611457605655348323222739165814254643976487617611169421967893259110530276071673285473321590129116627752670221420243576858052897459636750410516821548866189889449230390806230484672666646566080241731443057466950838555817399449705172037704995861370181582156376002789878290854854944658524165029114881316288480885349286319422796566524783413933714856900737142348452434030263003453223739364309863199674188750670524634538854143146832964457701988011277535438617593368859079090376016356607353903373215002163942408861688736295347910807853410180860992809385697806075471213229578354633910966126747043555363187184429127343841312173619652668748847457562810423285)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9220451037643498783299617717658833706482263745265267943436,15879981803174877145328848730622668100157974543,290176290326257328072140816,163514516882748181833598999623725950993,3109815400085126236027799644178,4610189619228689596692089071526148655267842715347849488588,1682524188627459750055635907200081140787431,27585225975720745908779084602288454,25151356648453666738968737533438422,309521760131561170316044760,4414030189997855822822220652050909079764644107708348410333,19473411068359431344913098601671136,110874044897,86177982946,2466195395672322029806334290408,341079228237842991583500404022263463127009614213926333190518457846831413340671]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2932241173104936184651025907385336852687720026401152445856414849575508659835277776749803205027758946133403485968331445482959505030252708737267562744177886808128152584452465219169483757808488210622475496222591581387005311034968990477821743221113274589533111968677390769976365753226131635662137062651420444976277397350106112112875862088946089455443713193628356371775548834430917797116243357263038487247128315407700089412980938419209604173333295184465291512842442361451130300979916775501308762193631253712684197844034399713409218301853531968460649530945428397449777148563194290399161145437928467128089756401768003370073986294833998576625567592935121532168009536866332919111083447906303540940410919455145299483560786512059493701566276453973640008903411169915428534355681541957751320960131458336910829251599656623125103630125206983229388868543786538823640027530189553561518872720723351121977749222423220662739312411910801371867525185407219869250741454826732347333189959490663410402964520993797165462148610221541821996013256625047407819257658793134119769676423300197286698800582975067571477269689560670326704508586380306576115293164317791765109024735532089624944614657580031907158496730333926180669453493084783655745421115055313708753827149020496376118856169033286434979186305835434062022344525038718789421489513893143281836317324293782985607773748766649908344405470025791602901615258940915660401360262036664168393623178825703267775213924104003599675639970330106855219023894651132031214849702870920330198558125631046762804788184313424657026295268887362652739414165143282769389248128741166012081981746565728925686287888035418204259157954802461156339910337587159010910629358397012604000851138607253023311763999136211131824131340080624902519266378433233508346107518060144783796151514375473242920210981113732208398694364514047239552151209216451847280412628060823424057922275834088035519861482737646800218502886283136000240787655942393006328431225856934542348644458069233706070012033479603247125827592212039636219945936215874128809990080648833357609546433692939348611823846419181428540592999223090200200393605532746532092859831169004874541223882441742899055032755514962416740402753666257702663443994875890030012633143262627724756716111346457521650999612091757419068178782691497817347182970029486817241190477735467666013648443139630004307072042057724164087924199769271892458707434202455964291153198582856477682770227789405751259801034726955461173595164914819125451744901809323970764271540520666328954963095178622762049577058239243103218801854267427652457661590697197332591948739456876559694411852711670035020173427768475565987911176466667914227356442115205106662892686033334097676146022055943727795841936000130487727598801673817831468161775627792228121513546297881243242495186987516588644681037706697304)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [295012731672674566862416454,112484985415,3733781910583041524623105075784,696978715322273208258412699375977610357321,295012731618629172310714954,20528215248681076870153557364746832,84567042641,276875449492844469414931026,4060590826956706340654743366238,1938413870664911847796518232384978174487294,279289906678977981116525322,20203072687401737917053736594385697,4486097662754630434,308312391139695820265958182,54081091797679861880870290419611255542315734969292,302266581756268709793835982,1377625206584855772932120388746023237397455,28884617533862893219297084610587603,90985078619624790625694135506875164880746374671322,36305462417371856415719,126335037671515497462678568907461488652142602092098645423251666908429888991916102072314879]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 286524308397770605110559942947711972633333332846702599619513822346049117145805076146170982029569085878926071444743807944017641608267867589192411328534609585186750614723720450614261162344430199769772897500328899079090636403327690348837665638585487125294165660697911527194799350848159750869038415970575508706647328595168036324295466650832130846289431873256487812740615754060854137571540119985019647154601177221477971643566726926434316720299702142089066928382787607991764112850816793882593645329273145540828047897768250969440784721845663992032944456542986259573748329503298615560192702466577713460179860939869475220785294178087778853292666632470164359767937957034718864664086618778546750599088887857886036586325817043442037451008447670694033147500278409624548984629005174305517334187379170214516153517785099152993120693052567798457305038188464389288426560132459061857525104465510974149127110939068705970572097402633450609246975706360123472785515869027703176404765303470438900748070453722763775904925001607524565132978274108021228230626132039562237014728961346056602660393353745863689932445820520230143319400060767172717572914772382449152972964207467486420355858202984812676743378420109183961064223448274062864880860727340956665672797174400527332908274394631715831637230936779006068675350837630069344888646807278504542770609508464830445502284873624041115198762814081077153528978111087680371723298802164546958120485142004233719896903942884087020894156291039481205239156398825114392129100448573725421148750037912157642719310854591438629861411538288115097613162810160164007201526791565278514673071127977003646770983187930653120843224180188770945501900542509731326239812182432490340904974061479198609052871237413919858876784941844145613632578722937050248079287688463467106545317002654165119394619237558653085862846317049458947251994320447658389192737412067878128872276652372417448368430148948105089223833909787569423469219995797562223997974703432357321400879517412821592008629259818535695824873640215893820724071743574595792645645928525444097277018001299075102009689844032196303670494267960291684254101302247811593588627701371201715322834625343278493439847724906263805291490662982010287501292335143482954804482805825941306230084515658177099796518891339509862374853152586066073260522640727576001241648798027374516717836099139014644409617114776002279324778191781612835811024088797277377374445120833731626795047667346555007842303238921038432809319519466305177449047759846921595605520362701251752969940914580138132413256845478741554853188914204635465795202167933120872606701354965817302758135674237730637845260186835824559462648662719748169702304696203128925013020923004617642508074809562682377171980786899421772834263946688858859519618890999218791383851888513155720100687056701361575769952188885443337195563714486551712582354760897121)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6601695776083967514754670286546907164573871157,3525954288801622707424866741303,135413860265539705246788664,25151356648453666738968737533635641,547623098330170,57260711428554146196539,420058275720252,85080409565397533468420078299123428417,416351424894698776499039736283929764232455608276441807704491174997,37340479868448875392089,15165884357547654417279522900866844684972600413,112546911302440302532429238318387311899063725206625,2505823989353105002217188568171,1393964741073975029794921401603917187263600,1851306237761580915619839334568447720434805,1938418523693341200962715290763913313004677,309517922289964944664276103,37548951416073322155876458832458521141635099320352521987736062651815046283,20771099040865178006999031496322190,170156843303135321317427545036392410258,3367337155239348846026281331859,3367453216250156566133521132692,199404727513667443779312955407941643415,162184964378319173952458463128876821658,20528175640647991043404181798169766,2297850062753719676750562340008,127827432821270980159817356338476570543042895908922298334977840211523826624713616594709729,206040643979482958352996105179948690660,170826325673629719019530603120256789736,23041728543638316726492927288290538,231612119345781861629054910342151862305904981613273063590031137655068427955462,7602063950224085729969717507731544006716293672991536065802,170161711675737259902396982686874742031,309522350427382513128516881,1938418523693341162266463522336540906892565,93547390294864148134019076853808666781500188601641,1393964740830447425366245739919893323853110,223330831507091576362619126708074458428,93547077975530376168445330182071354089264743394632,416361669885037301063352024879834440307063650369772593827698322782,2436534410873004098166425595231,297428516916231213524135264,51428099094991915246905633595958079647207231613443545087290730,19797761285142696344666353101843823,6277862089297359057319807151159633806867601303221836655989,1393964742047550501437607606881671159098744,6277862089297359057319807151159632597646579698435533516153,2535609513881102505116381752705,309522350427380325113802115,691532202716999668798188919050690333289863,1904777175723238396310570479337605034184239872856054987533011140712819801335311802,50824148546716159240605436558096895047907178744682835975220674,3377243089567825904003596889540,4110103592824771026743878430149,921985393516014994394794368348094252839152629855169991,3451289535065166871153507162451856249002049229126920126506730562661845,112547045106935424120458296917491974223529373216214,3327738795773904433511942860247,3060334074553449714211733908952,658865096222726593341449450883575311904219,295012731618629172311764444,168831915732862107413519435681663069664,1383075706306169596243650524668088471039466,276875744892993014443093483,106579602924,103978247090618604853341680,130810061572923127296508200649235032119432618913266,130810061572918474917373493479268696228747631603189,1377591306483482572082498124383539038170615,608908201156088108692154200016055377060252910082969515041035005439]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 315291330208637834175625619756283660414271271514952859277905407716992941167660539380975862818992473948666523587267585682737530439426532826096771572770476955227089513794053342552326781790790695466131868772196941923546708701018941791076499674839230612568117239923230459820680278005979794877273120605188169737843298519081326517881806076270998769625424058082222939011442139716033399029499650502048394731597534053137386590984458909306590123053933900243906381618303488392308059109175864367076858326601602074522744671438483289418779171431187062554624151107751885718056878842808820306604794937351929460800521999984535286586376985246232407161336457296820391504267028753468419232059119977470226877674176305088094614927881506757795459342677606294413221515829622730976697696412198064926184536599723642269961611382260126761544431673449229727094368213314929990899803150025623187605173214117294189694990253893853991070185609410353954414816312730233498312872778407565808461379006078646175976034775705853932769639141040152539033993812956494246157296138567577764207563970196861898918854369810446457742195957993540345268714085628621009224270112990710245393410962411338934349423921085651191840986939548421212903985838883749707417230579838875605315113738827161800290101195487992046366583830183084394594680530177408267441292787475183862731719466463902049657222135023195217847013004992616900392063936265594482592276272620213215869987639514213533153290183454896452354304290667199096286442238520256228091164518748340204095302861307194898993449440591288690170369605377219973862950760502557701484749423015803654023424377644546499563985570926048705326560548273538316706885787938163698732457696221905023150284466268667230137730487600435087718367560025817387665090308965867655803470207014920515754288309195872805255486173528552863469973455413508700552637617572208743744453426510317133625636076240891094378213619841033453071400815580948706742332407039464337792426892265939125720714354903366004600716939948349722966369772427177317827133750492892932933225250885939670547989259612727000169384646516840589763267286815264548309797517799661837280955818197965379243326763769318099378514437575952118766759851758200972269955332118445941916849304145561565587011172454802797842448218322903788370981570428577967205402655625112474775128634578460031453572276343248334268882068100040510841497193568808608367362352563201602726751996975233945402000127298190764098750915781911457025215572319515838499394034236918288959067953353688456303626042028690006449223973779701971403178359070101064526962108230692087694973892273129136415974783601593977707735457580758903672398450928628870253584333498839905440175913896224742682609284502454892551126208886370379498904633030757789502328719581906789065619006297606560877137194219891817479459157834558381390278432706553064497153444774751434180478932314113570880697273736248617163341926839356016242922855905847577481905984185810736792966228621660278699922152239170540174880)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [22464747553783083074962651694831483634942804551776245116745851369236639999639490276874,1897366481680645010461401347646839038729752234579210361665132532752440960024194660,33798308702757936344677,28272963823530398368307466632778598643879161239704519492691560267371556481,1897366481680645010461401347646839039131247317251429931843453783766569292665892514,106577571492,62274930684199125305788957941862473596021744482889623429852865,3464769509201671750801783758151196186901004441874847370591813442350803,93912765736872621962517377654150092937662607011545,25151445798269939858710198861639386,57997752392816078761691,475122753861261047038619356,35421784280022890720990,3664450022650534826020229951200,2014643092482396600075461411792976412290785,206040643979432183468572290757027409635,309522645737371100116922090,154185746513284356860296616937001344179710195027484438231528073273418478426074120242474760,93547434945363846906447504788401336618920149462805,7601755623432095908502438599489557188140212823099854434085,3109933884407791416812907081511,9073301574363488154118703375004207599822723405083345825585,30020472107501782376681581764489013,116242755382,2555188038011349669471792017207,2535609513438380730917484179257,309522645737406291200913211,149815337185565119918158129332548869750010268659524,334745744064786740644754538272071128458851753802476484443082302615368367222614,8337542082531507854649829565981000224036837564273692127064,124239058532293600282590202762618105289974733221729,309522350427345136446746467,11419364617354472035496219675674420680334815082,16147149738279756835104208658858953865759240054,4880227568588776957511090839374247264021565921641328838239166704791417,24502240317810002353551150207414138,309522350193149154359717756,240610795382999844989780835923973222271,6277859082255509896766212338132256962815339124605600444313,79795893108940175497637789,653698837713994273445478805407,472846642589600,28883300214535773545715035251453857,170161711675726379569894354636272185250,50825497169731250152902657949428194481975772167574614893178805,70000467803195161696824825854424847329572593510850545600735197648861331869640383038834247822819504103,2638514562193012688923158186858994275610859788399117936719092592164163640286130159,6532578461241180449295994760364429689586998062240018374219625360403398391411222203762720129066409098175983610,543081994537490847121410290180925738026835979217731549150903939071]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 14186497554756517343062763848766572283643905404534621088556194282552383504669555035068879420392850075421920155665577606430127481726918346963092093893537858317995200290840323981720886872297939152639799915189502969745452316403412297272219349712111756794891742048826110306664640878012829212535726088852128553563482895294027965575854917597921751644187084539126582117229530811702850162501323841798302078159441251027804833521891215112751932366276254861306494493740367332006226215761485165437276893889871724621164319665723663851975302623566883578021157118070319391932013030895672694533592650598464066801344415725027264821080030783738543972794236838477056341768250586090159706945649540345444686563999469769331748097729767219930258309162869757170287660072321934176333809181620352947916988525570700759755736184268894140654768022036683712135655542704714795798394557893058623888955401895826447504075128439802667421204925963540987652598750760395127198525295368543753603162573897993946343924860380597710439976398438635391188700083060087194616997065378619307229956290623894847494152509591941055751456191812034678266014260092540024486585477437577017803201109114273750799384296998418249456009375426968204306727722129652291084271808765473640281401197698599504943051456118178632301382878989010327344128226399581309842806434412735290001472897076812708753677104974225322015661289615956727467134457096293077439518874849282641876900304361330315001513217627623766396667066626732317625410463121421250095453980584729309008991161613264384180269442618127453040082564344285828600169709454039281721985789141702685262331464900860560306936202743599456484632144217081923381383285268747109961900899486489163042410502517574056973910433019686834697392805642196898627243088750082217184188412974574407772295050849593103436962963436019135722643121493523290997030276287050426792130528210684859977834853114511978348777003798607065239135070563124318144686338468912852045829860169419059489930181426041214055390732351576310802564515656825455799060239236954838551940975405922177462422820404190764964151773924154933296883990884433667236649761460002874175177080564397759568855560249846580164977304425229421125577847820703991593376992025863873280862080452511681323552651277462715509180395987245630149011108976029324263614921144621631768684851089275017601807632754261820020576898154971024039470152615290551935206491598837645216418578147184946893703002526992489520517882236661000599476484083617311321129385937523177289721185242448894464948317261530686483170295469436473546316362012934422484106788781013614296893902630490167465041202775541250642465404204887750027708592813014387510501403568725486489713970444698056629868708446121907557790229995630896211426997859008164712338780799732611507394071195789860361846510902040935628742582227222070084475497217728755101284381932292778047663131996190265681558460853194866976)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [27941612548003927271440357167930510159384578895312615424191846888629383344,228897690114574520053295131813426369327652498253444980832657774043375616700785,1875129879848130507049213271391328651613506767151905476680724931177147437596946868,231612120033311518510146702031422523186477254837640324206197294975765220471234,70000468010992726337659813410413163150446461631723398755598424442364280928557636227960926166068408820,766340221295488980584030704630800575740657825222013439]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4346613491663615536514285579959294498266382177183857812267477087023017479929490907288209772129591867751825432487202022005987603129084452725071195008895737438054859861650059072675307615490322565198088254885864253473479629146964020689476758034786285817036731450324780605629211150141684518058628433786378522361221888722789549691730437029373184250696094761699241184522426246870010357863652435029754077623034440768308615855483397010995271842144901340189919774650836214508824717385521380271212874756368152291576645191876690026841045121922003680840757348607649041314262845859827749635686168671215105252583141782222615157546252432289940305949787019517965433023651619099119892888333311206371534336069911849015854664910999571917590365655561721598540193008035548170001371802317559738938054543030224304531630324616103962886452741962961560141116934678530975426639659881411112110742428728227124701745105007419194570712247723610166568179199878846491970387577637503373150520858316269261188581437892434183725212970623032135306999612720950096673367855341404365652301101824572970869786771555201770098711620764130104185930148271574951613423682859696934567629748520841895160867211468818307403109275903709737361675542105698666046391762939527169326405066463453310492835733689841548862681037618722598060911905279741098661594843537849463585463283028032800022733092946044196054504354900287858776840354447894309424965383895985558885849467161730783183185060754170999245912153326280244991214668997844384969407738773610727550893456023331943162508851311234506681123128824481416347641767465800603523259277806734882200227600434477432476901353920844186327844863100800890387726239363295953522537172476344981476121487203513262354109628674641478579729330991083667423095654450619785660263130700464978384535745278325879318943495949852273222097300748402567393258273855572087877514485177462584018026506485728537015480304996804476497130425077258207845644632653093678645207643764295041742322516228059741880332930116534194931126916469228229063942878589000065998736063877760610634496112956989364901144081872283938020320745153237989968330686506490454572279244375943140320777455858628816315130522855629301419086880554874881962021818259817119318311361821534958080542977864531802725973059014055196879444979081141040016283237428289220238600402374663019477168303419188025970046740641790131203450657235481545612177665308305117531290745827111124226910607860758804427600764313735770705701211757996784792573758019096675843120173560256720935969243226812247426789972426641020536162902159405249512896151181061882806676717932971444638745195349780940498848244954201525780401103905061256118636357388092219946736714376844624920562271323767044859379021932497224391140590304)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [416362472593759043367712161453532916925317498707628153017733526524,309522349454363077972276223]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3997714046721009073173248918020872878100848410369428286924660678221470418866230661084306830919968012895822442272939347079247077769530663448199840758597913266107945911313343039724665136241318040781768509626161025333301916510315191420861174402788649564448893905429812255121612062213330243090815113957391992065711762049696617873622160548888034487322025384196650202301713211169927262317021643049745042795007931980869667467452596728037295016092709219904918684515291531339031239336434315214372675540624091015391192685033785341902391790532511366294931018205249713267047131369908389538278355403420785847894203501818498755184601135878538856185159124082210062298381732467097378896435358752554958515972980210310950825042458434637158225458062605027784123830444530779571259053211285964618148093274042038584952899103840161173369422463740429320075366520956425438448330113907646382473325863687389075697987244116954832732875163900584926675270656240912767431222988659898410925206890234985812666506600070268439910829753923391306014626857930315592356017159994730660626563808499071151299862660149741525767765988666778166810073753144226032722932546048903100417864935099927601886122378715578780770146643504579183812648056217114105240904536551004472552882043361280110357797556027905884830145319027659246474842478595399839794304795523974167186907184521971394301040042337869461324908754438907330294559771797897485230504030377363599086749666458487276263874219996926869764212583451100518751489565080848635590516942772660439943765225554914463449093079190579143088818579625358935895181335625482492704004044428602084170697243778026962812081797155566995758511728529759850065225275015140673294548995301186643138734714504968698271191685959632113038952791842795782672921803313903970784180641020824550481184877004370870986892935477116035970462742446168363173834743109295127089897941538708047023338081191891169343297312364245722656263259823724434824127078832021937469832802506219656287508440709388539169521747114742480334975565565585312827515596565426534785064986695940722429095712699744557889181510765939844652770562694649216679666426945063852219581249827989119155509988986597612762423926411484628406429499112036629875795206007544827056869670251888751238009211827775345822656885619699434914077080748604643717726785208064745966219630945730056904119957355906769032948326172990874089201491615767232094524705178291655686074591490971687792569325013586685299502620182411208333822326431101845473417497510482037239590673282071755701565206449198443367644424536600607921107389246057203288183266118693205269983212474235109093291462844531660747604237180488014558996431585037545128325172717831281808740099652987863345876503042466465314413208982214223972690491185088465)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6204119696009437816628541355485993322732115553257733272617,573443834079514926312780710689415105401872069238594932068000976432917341230088517365413577779202918331786,575683578821794593263751990067361252256691308888309602468200251657204271459172936382648147972718860580351]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 11099838814370509230665527726848438636970156630170876761748997130887215144334250699616486942543275182641844810393432058469228465344335403071605348098543405729597090755436252306204238755567477643912203145890695769703908466328702660196516228100505457283702955903683870598790383452043947939126342960409968089261848268728718725605445218181338677473895164363697011394724489465720036215357155882529465112155710435321243567133775883687918644172670470091775822571677125749170801405111307401892772537524378650041819276525823384919066636521454108135206743208716126410590185188336937245544289310727171389629257235345878818935438546202913241608813701561184242282146858906692783271037015596982409071410154199413810081399799050278301230749456244983119278716238240411382196092818194509657124530930388178321113216854372420232697333979461352586816321804534789389337590034294306571008947948173833559018304198734258292401602984675960577289680977990598837778773074329000058930210384921631857185618652816406765560152528276783425932425109016259427478936845907137090591147731425507282019625291751623171077324071148980649401963744695469055750122734813306552379340999462663951433419471989837970852096503680995931657031942725157426314218403564850142823782150880447729088279961546123350177780774463237724153766200396849451596091655451580523697052456766093535792327250263799471327697149991984704863176862732390869531455225188771761744640502612577600331145861819858679539795711459185915435985484930855657502114108678539775516638263847064070409640878428689837179807228411204501582246227720783731242620002566247519193730572024719707367752976589598864700457895103610895118758998408430557388738950980543534243794906488551853850555837932214416265601080843210105217026227503824241292209001673152313835532406214974821635823329626268054161383286695532207011254574740765837637207370129560723711921536634619877927654415570681109069650428559566372237678311064499743667308052399744894984630897331558054508888416469706094469904335056857134692336752598283908567657941466692360116128939083776817214051045757325122837635568232663836224494914384480507148645372823836487318636698815994120216876556994755969320540123835003459270724543717187274388087704957676654054284395406990085711888250840708091979891867807199987117675390569399694790410120162318499139385432714525167195629622307974442678322961951264730356445270292562177884795495688959030968536801652120084037726147921097579275721232345886595569032637092755461435267599767140342919945564336376002967237714276509411750460787670144906619545028923535364308923776581057836481350242118344503501695321446362427187305643584247989922095732705527621258796316120610990493425262182866165431340289446727358454025568667778397782676)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6081397319850633348400608018925923740435114042128649729562,309522645683363095672469019,538822172096028,295012731618618168333973021,58588048203174784415263,3525793483072124966556937631264,19960307768900417011973302929471011,37783526016220892444198,37783526051405264533032,11419370059875660704585999731650038484687959611,862029465204284,3545613823950796195718042433086,3723869935315031414004725888576,295005647204103766481155649,3733767402735228284338795329090,6204119695278597686091938521727854275070487641746517407304,6204227459834584470884813224576497674549960396392127837772,2535534551329656482635336070734,229802867830076373297924625569317474574884484470902602153206300377295115007767,29371434983276348355459085185136410,25151445798276433112624144624105243,92816639454424613038332756377514075104291562108704,245924866689755969453565925866291672867,345606332655089596603317927880769283679344419673537370039476883990219021629234,170826325673616417588599586671452370749,84415795478391527476176748752240162623,6228804246380754632734195028026152314288310198404922357581,15421772355981413254023453220425693414832704295860795543241907497269373987513897859045,270124081470278750635416429841688778629919888126693231762559488897477942778020814803197699042979631161836522738029315797016983551]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 6863773149240020378907608870822921718941480701726281468790309834367888435266732339044510594431209987883839444600050919874910689990829478906278560470994381247914577562889970405947207416788130917373490876245600149191539490492734916613619949765407069482220554166039292131183321022569645065180605193480978201058894128227014299046524271419004045815086890942081687993581944747620640232466562531337384182611493703174427800318206653399510595412288428791443863139168423288071303434147493813848813711050735072409722323968493110175946646303405228471939579000321608669117249052184334087722852535451346641556077769748101180635453517122992553278846430912500093131651865774678579229689594951047313398065800351056149416717768708152552971012515764310013733285180201538702279889541912894435948299112930199233344857749933034544963845278621384123527717952222108887653362885608413083498101608868016865371429993543565731999952845957707855444830343490180679258798922067657864885869361338229965757039555286092843107844720866131769142055638131284890245250566897498276757921562172075936952120000235566385917816683671650540361760192913919795470005111787985376870619999904697873085656015853175387523878690537072652475596409533116696286104482002870516956098194875720437645849362320840586607482496130465215285718165262982628651135609231212377594677428830041857093248375970897461936964672402047212397519368372914931637941824175545057983967645714650524648493399183453360556213419234866966817859754971788624810572798929767112456848300051910408443415424167790983903584880565270950697492424476177607536728181377371376119972947009800697648884921367583244870889045379206231972399016618539351771607918264960660283702985391252578628553035690118347450428421049862459336671607818137960154289154326004427960302213421858593990588688779213195670149891275198969561206962619713004607092129393333330935050326174177362082417260350715542087538277849071072533893515298544631170653376392047150366943457729490657272351294696751260872312815670040164995932239796707154452352947242953430568069115332268693456425233916852124882609109000492474704331729847910625974643648842196830828920010828398061520044589703961906986895936764120967640707173050580662583677523723486995123555267103018973397524378379183657848138738805980657530515777044762061613835592539670128240080193933702019858787382129360265561147205240809258064068815337095777820371084081761390843517379294285540185384105371968281429917916252083516548780137715388512943743267978212817723721690654856050816533151584394559976261677666452469554003170669106087756840501178330384422478289842070002871401040264674792121117529668642890034131416175826251665631969875479463644755210567966998091854473879588592131606560785310882776406568902533066971791179480589394442322553074572253875805362540)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2505892902848324621792047937587,14006229260377033055490433442288382719963347002,2535570819399428864287337068603,37931063907024174626877,101210372158,3733769820882015423174544668735,696978715322273226391857163640258417702977,20771406056040140319321290150000772,30506011840789780536686218076010629,13827104520067287532718729499757040777316939929,3545613823950796195721800628378,543216461101211,51026364302542792060255228728686044180269550438056052568865184,83493173711,20771703199131434919508350338873808,20771406056040140319319091126745556,28272977366038529969039258582757840960130031569715480725747464183483382238,421300193161418300616324477696187056485567187392395808940762249706,670714441972203,1274131505177486113787182727815787839797744,51428246235525426899163070154634223716832820222189073111235066,93547390327539894934813000349351865326415154788863]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 82582817259487661748857977231147654137696437456829555398508915766038570534943053516632215845366989597997868579051324207589223857399089290618371552747307377854934678911581080076905231433353833312609581116860080523747066527167484008668051405784545059042370599270281197341270037577662981726851789735945896227197414593547459328161096991808280478011860663003631952077481883061626500855048307186599565509777201945825710140156009489798793879722467700143626762499957310106141976301219492474785489238735354938173980187158233010934898253467750949597870445588379493721530008966508680998843676910476418985800939617760782227935844277971212837152390837235968048319871835397823389543098738237040444065466019213783170322764110587390461907952300372549317316898615585680762034183216584254627367930957654181553260112033442889876456510068942154938629613158728831834462066964943958973411221918427638780263188822457246252257112004648051855791599641237034057882119313510543470371231914097078005479149904997501736593678538711293900602237329189124723035502895358921587664155597113227765696573430413592374438948141457686330262202704470566792233543904950186610682579161137668225112237419365437308613990626691888243172710978584457016003338709180179444430777247431651209649029294303057556052601681020258820187546703538947394253925228013507332918870702067663785287925286128404404047232504311074970300590743199440172626326971508679732812960386565534869892871373814187812293129558250762518627006351633023612819193282574862745408113864449930939366398579883357481629896390385496365180239958774185041583597439686056967295730821542863814503246920034488519578441913865078745521596494130044825808588495863343131479143873584852134615090996995857525218791305962517819975034870952021094500858375829687365672705830560478999131954639345992661617200305630811637467198274872360388190309239226720866109789289165710784741091970685069859873046648872949767027447876325928162408714658070962308724090175229878077123595113674297601643803309201560405666277150980331467077473218320460887407252980888000156157506820598045637302186295115380490503971118371794959300905199466384832786074449806756238130887292705696862743079381530636903148855211886227002133847971508523638012562531415758155092411596369210243548034086769953725192195276528001422155406288204968955953923086601667157535201132846130386289722159877300993751952137767210584393098488998827656683245591217877482233745748563311193886956324644299381919987481301403340589090130947217734548585826135444313733540809486296981066982066367544251108756339563085661078961709319572332398278646450435495842563602403712512147680427326198897462441896656273490142811185953630080470132315459109917928579085177463041633926741041108788267471574272695974243912539146342354626520002384082666260337682661272181051253583820954630495115111129258491779053)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1393964742534258987936692394651049270196738,3119739471842978618173023205891,658865096222746400382963514737704817703436,1393964740424858685848497631381590712793687,37045061771524626397789,44581063546094586318978779299292859477747399703175,3424329589200651453180117288598767513707991353841153450482285832551293,664308280484059270060495355668404334902143,305895277316179710721014656,4090355797825615492788354890635,81092319840687598359182690191932013455,168167706877939507701879634460953852816,84415389671689935792714816596187167644,82956434333,6277862089295886930437710344571712572156869601379102931878,14006245594595502716707714136915929330061589420,28052107994738567686867248985748525669515696115991299440621917400363416565,295012731618618159744039926,295012731618618142562106359,135559674285309502239644456451465409884176838704127]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 118803116738078349274955733884856644097688390594177542542846245534937732481893673509179733015336976549244281595045813255410697782990203141767087076318770941271283836451705552910774434575575467220164133108701279699050622526378897898713301751662056361159602653695041872131220736432304487191431955257759193215413491224548318630028749944222795229874955904712664050642472578595925305307700267286397368621624599674533151898881589374925335171679712933356204866243494360612151948207642997376673473342783715579209248486484744372877454613795054313613844797655905044846473714415556393510181742067325396236964717188850422239587758964670041701881638641277136068599716301841454405309427838174466098618644152572847921870981382115435474699988585138629936460045644635665410232184175434204133337720174930407401153058346077025233119358262488378320218141223742297269304412185147978570648141506016532509399280229400434291971771098379476151824198137997581020030642193793427881017028832383993015107447249140362564018715424730051649261024277568553308889687501720913452238372154647862608850843487700946868989917252578197051018171129092480893558434057345572477194959697606557137828783179597976017103841297568158525241991515064293030276918553855195936447808848752197912765250977832977646941507520567589683880983404346415770437361909754671494434353619628751192959739934505329259193906359275905553774742517859226412088572509820544485443525985938597610089291385763833687302973606088586538997862543798238670090340435605015367710807577817732564423514934658608950180990424919954389243658427329074772146244554978300132900742972986374695817011200044518184684789671277143593968125558728077065560776170906189693101552170659484488748670868798038668047711855167375520192581060782589737236967103955259007814484966277383626881279260849370707637103885272238156912868556735715665666355604786757150889339124868248743930176521993839614309183792375938723938854803422822468005898557176356685310671575563777175678891898685850545077526199332779829259012732150168290269261730773791387705155295817354016085464535704953954255373371404760308044098454230974808784749053764890424477675538442874559381166620480266004482160658681227425322406931685650673722414252914234275176170240309267564900124626016815806540500581281267085496984101781808699428481368049855210723924283903226448867579562882194334883245200121991667056617001156820432008690747456013119456249530886440513083846914610398289692515371664366483093300795788529497243586063772289140587036336829532973021898352526007899680002162096321453653219650775867352940271723175765254549702526116193806708161005069800264864827430999537781456107784658683213002833353077414868249013028114011749586595238981365944429455227788539644796890457583529135452465194785234387370315087544684851936819109564139703270574574342784996608301)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6277859095408667461440442073865683862190973742412940852266,8544983083797454552514607154267891513806326934001912641174389871798522262725151954072341329132748,111409937613,4161697735454440665,50824933295195543573031474185306448995556403633784796964896001,9087470332275108326302838331424004,9087519874057114649233279112330503,25477212286176588612775389502618891,28052107994738567073869032639392982326176885255867625993126268526922546643,117305172340142615045010637675040255213896515572034845103758508338786344172930762476780613899993628159]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 39395456338367798108525147217769299228035179793630823962148285930641778534317895753460890528465731286750987513000120782851750001504879414233936778045176988297759543590786807790436253335250624656052357500491371681289981137147008736180123216863905582627563433026305390903671365665394703270087246581918640363762276980200209700411913567734272118016463319464521452262846974436106900243233353037030393638857496476121137782676094709426592219955403322051351711244243394127760647201288107664946414686691394110288162698954615170704644951918020412749115918100909559813366428822512843647791588062505122596598203245623194608646655848626835477964176377134929192794317067376663441918160426267698732813348565382043458340979557359074837959369942885898653505734069013636993213183834997202393622503501917535828157876499270561832948170349266422997191154830984427376675248796479876118231789494318047245872578142585603324971101710987593170725912269254030215041768228205918754153092336629938519063362228361441628916419788902346645403787068814186981314438395542603703280786664678570028677352341612544587555350212946696343160208375017499575111706552664039791552523404721440988278968155204411314060244644194846405951491331107335162704569378711043080027007226166539331844308993833462764764801470253187527820902948436094766833112989232500449765415573442762923514064358086649104616702488143911269704470520626408292822953078064822861052156821035022302214956793205916765859237306528145509508785357872271561118333168138274231951752749359964079705648679007348494812375794951696567998035934318180074426320535379537342157599728885559273068932875689257607689628309839178570350525174049535165615021861834505540290289625318781727450137140533438780627577652654896650952597962250988893472808941564249071176545088258535676303821914628182072046839810923634329784369331465034006656021707825526668618628349323932822578823152897648104908698639011478950006851844939193962731144885201343832923466625331256105420379025806701655162592972477510837309678949370458748447810268160557974744801661769645410243907961081532763837257704055778711622333715802824890961997489307330190634558315103930257568423253411190145361391018065712980251494406268676008279317448406758525531775620105275485426228091935705384265573716849386932403243394206274867250067213858730356664125463772072984051983161376555776946852366903556581786634378459500048639613557084618791510381677258791095183503233206245718215746126885384539724054071785436680213470610928022335219458532170469400516405625661881905362184177623528574415101669850053152451903735193346915191847730284184460423639984346343078224757797414406048999323170335276503380142919393553389473643957614623786317209264944569899924403017213322640039479166911013)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3424329589201485130754348332137714454490761122037042044564753712135701,24339961197672090435516342991765014,14987734203219329971465694967003912112947772951,309522350535418326652206617,3733774664850516185190281854491,742358071270829266162183596060293425346083257095798363,4197788104585789020,2416744297419774144177620958813,33798272643169490910814,4017683700298628703,308312391085650408263990880,4288364540335078647493603507809,1306836503757139109440037721794332248948322,75531973569517812292227938687337557046475387899985164933840490,295010370093067964573859435,297430878405752606573149804,658865096222726593342039800743729032380015,112486366832,31436801094388406173297,28485069869609223143026,3733767402735228284338795855475,658863765939916729421681056273052638428789,276871759855834542973271670,525611391991415,2535607087173638932617983835782,309522645737445866371563145,295005647204097173703245450,1109316390876112628080234282639,297422908439368080110632593,2535607095734369457853596122835,11285532880368669251582866277696557966682930975,92450728544056964534203549433311221044056911953758,297428516934245611226218355,309522350427276938000351093,1897366487754936767945774004274984565639054293556488313768255738487039756143083476,268413559123447402403151832,163514516882745764719829533313758609371,32765291012639431540701,27451980106500565483487,35126762484450406383585,231612230582613966583353244189100225547496080072462538746341168479583788253179,163514516793612871341950880017071947774,297428516934245598341316607]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 49575261981439382514126902036202928489963210537485517249480042301934495013641945746451248940374735093302519296853419328622773530117740745791263888040293071784733364595655821788529184146582681734007599021060037685344299595914590516086435048860706377222830881562096299203131617462758403778203946015189857364927268812908767173290581540085421779868106148756089372280953289862547601287090308780650373567811342630463363570490118129944121803980366747149408293754225680579393706442841500409477112202630413938139025132338270273353812250897007815769878806793693354604331975479659362640422138918537017597266868786271866094341005545280171395736119190443886105711995828423377278757987140634067512903184242280128712074401533199015090655213670803583513597619239317280476113943703282475249133689733189743691991131190997085000133161477393802002706593714896002401937010823745875104013821993759295597741626498620637058665907862828589525061451859750090621754560579483987459062293269325362002498281575403145667748326075493430984931671045862100285909235171129111933137413863569866213911467217605492425533835157039061041591280549068879036704337824798691105530781789646927737136070261633888455107158493181776855151089195666753317230060667190008636232673747374431825562841757905557388458997511689793081475874079220086306767521401398232676543818362099803093595574540537730627711436414337023325167008078950581009376780893935609815394141858140352618183728187039632169421855188872591048882922485702085674487992118213683041037668624340831215570943153682986039427257483374314935461990685105337460111379233882824548334761255620881105983676375289817699527018853052690554071666047898145513675483366395941313989372437808512767732209069119046346394610751283066978956747270434648077586965274757701111612760630949436692847029605936451091184083928287764451632316840737842789377899894308369232839022307901202796572431131599116380392829830404039969905825034597690042230932347329526400336659756336169132701428034430919243597095223132765138479394218852850060665427929364855606875398550199695312998025892028467939572288360661400518664134056891546499420659453620106914753586683839670995252627445022887641686933594266017641216590923192357885305105428374889347070765011248821581930809994447353279426245395119108978538863971649155640856927500694242968548292806403972488764591588423270234625469130726414214621185747131774189558132917430925989660248988507016228137283917157146792879132664412189106297733491995933119970737674663837057908811812865397429577049879059312171026071753950970187724527934023926813433405744956741896705014587126785720240895358943552996740815692828317151923946078044823417549438799001827750623770151058462997146500891800152794527360790083273029034067866277550556828261210792632717216696464947076385040862341180750577380381325447056174976170875330262796494338348047332062845542888395119621018614638039917326865919670616669)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [113023500338,261155133526670056931213451,757337003157786814218355170610614087516681926842695846,20527660603183197319815554921054380,3437809562134061797879203685139289050154041741774443969056622397505739,208709323365309940006852125174650552525,305890849899091750149603625,2436546502197433750092363546923,297428516934113639766016300,664292329748109851069134687919590429311280,309522350427276937195012576,130085065081617213740672935076590438530258501353962,295005647204097169408279019,6253339143735984220025916811243563774972097922270111908333,70000501422468746297676634159401231170672754957996917890436507698829349859109599645101103366733218303]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3897502870759728291681442787680013785062220580373533396602614196485301239038038741745714205999701996912752492069033968455180719769678347453617734136029050825189956694984508700257150767919563086137587473786439305109888708591919361328489710802550056885101644586228292198957370998940176528779091179424717225025287218608484392600367709587036796673019099758666808239605618810959632823862324090958570905906429401296282508040603361305779403545814511916469389965370822767418329295619979810733613065411539174533216929761361369742277987626694292570689588330144882869936254913581013325659404224821526126316118096104357793095892916480950628189847707854468573550054218589438118826864600607989906632746979474497501575334684667901673734873143596473223113919947748576530542998838025704962354988301609517409303440521919125949471977500014741602322723004140916107386450542551376233848402836107627425638438806236964274796350670564955182145334984493927500448850977420900218697163895376807210690351149367815536029671868277000640482545163059695088793296051874328955229573875363169908397327469508251789061726540463342565673313451953481254871331050732830337730540804847545242093723681390686936609938930641923381847795678343902156404418462274834095863457836958537008134839475524298100557540634891947619841903019891955613439693632722097816094811487416022814756924199236436104727037495546081107821026837103772020018716629583067537155493860902212122596348108121729355345541061329614617935263852179280600887697023857067049538371015452523182146777413847970854501891718252280084392111153173045648568631625213631359040472781738877629238723544800639451031345754567433839776419762130889443136628378976605680330076790327638620725958408843298729714311708942332106653219709116634943770087087062294991253630517372931210068095304933766503685307955396636461951269382054090426798960680514438931178737693822412085868889117069211584945345493116137871856728714850492389083924575162047869808992770738886372576633279461421143336942934115965260163140020213052346353827357156964696748410296831611903627401662975367610653759148160319053114299396319319763180284599205745513647766667503012496332914998183733791289999942116779478930541307567821643436879851976316403420239012290658204511067308175774984534027943196642938837127280444009223957210424684836318752498090835962130774261390642634784941634233771797145075730113499170445716301905120413186858293290386522344759944294947716466307529263923007391561517988824186626305236917615557914763055881173892602166420450064347085508816422191426458886911304956691730575412878668319833078967336479332589171535941676598147454853270253302352422230255488764672493976779833424729929030415300507570154452363679952531531614870863246714736336720708539944146717580680502467568254426159027252302378691062758022552409213081059124730983591158807068512)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [208709323365309940006834097582001537555,32765309057829366874645,2198841458487731985228906578456,112484794914,222465965343991384744149539,327633950487478956175999869,123317222723173012349076350,757337003157677923860940470302305807642303761015030761,14019085446917313207555333855433102953870247668283583975313244229505279979248733149896430964360191]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 85427944047288672133459932407197573784044840669362731715474156673297571752604113999840946034277089011883767462647171536482045249460817187956278674344656458917208406583683474594605119493797794712489226102807851429846917718693698073613963586498112374016727367787022496720004617955122603201434674319184180131450218601345361242530066132009142579576698800348610806411514513511567176649074758031770421240749735191927203043286767142333967416644303106474627115864721824843725045209610285637465314446933006864445376638741792703093257002920728773906421982812607389179729240455227816146379831686935282119590018992236423470752230810892969238004991394066113071808146889085931832484378420506542258214989022378429182243990068013492788409620584885314111756520827421021546556962508428090716644868227925358518465219075251553626709295872505465917208974760292886014912944165462976867478478683111551481280368687584960171621261401877495891367957301343608285068300027354509225929408950767182411546615891069702486229855797180663213226877626618233344501624905970361116667401394535125393226416387494497751081333493207873437678639515846288666896115610985032076447638407044622635581477074762451718711581945047838078355703882775197345992596981376498675307106360034208010120631097508149131571682753239622172971874165831892945116137151687475578227814282238650695007562784958901876488294362641409190202275087791097307438473059834370398159011102176359573886711575858816518102158942966318565647727516256967827573047320554493688786318155462021727361310892535435048294321367172368744498417380150437767603927489710276530042709796155241529832051197055516727165778205285220906203361478181410835245829791623195685232102137485071781141024236006819919404666844130041687524228635127641144203256940999724103188024280558359453755184825204049149393511653855742559860079356724570418468533307194611709967110208919921927375206945892739266388165524137583254035957940987143823834518955338867195711378126414446002935625240508918421152362694500089914366431044958432492176276362427740046257273825373493720265711601171016985797875428705221756231946214846165585125249829414513326033836812537997711243244331801733349330004132662333321471367574696744766763866459629644108626730315440789350607431207551258636743120833353841520638583823310045435596874129699166289849971377100715075994735970972219563681966594319169906410648060329847055247532045350846470943384578056652423120324316290918090183946552170201342717551909584748548418213943005742079032951983881363166255922423457087110105534387053485810587352288915851174098846096160927980904306938471532475221820287480720672299960449769518745155443749739643132478332031537928750054067461925867270074049646143738540543500974636761357264180393246940360485994196082905784123629168828398537000110605877904)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [261158971188027715060712606,30019174585553181871258062949008544,3367459260879326734260854473889,2416724951358646072914939266247,757338830213266662024601585426017799020237930263135549,4558172851124192576,297430878405752597983216961,2436553755013400604274502845763,114096981316,92448364643263918644566735562794328929257703523673,642530211922093228260602117121942337013086,25475914801686683592498096408282464,3332778084201678179,83493569893,642530209001119204771914347996292895098215,4485992062123263337,3525793483219680904741930714474,24989077511390203248679343109227885,1677079670756724723758561245295206174999951,757359659243108338889282458697760418200650318173095343,20771693319788160748506170788791728,4485992089235244465,37340479547389869671859,771869511730614,116070899829985414233408951,37340479547388795667897,20771693319791703262242343965017532,27585225980556892053241344731956669,112487024062,102820988351,74524645501334756824009912963108721550492235416661911556376011,110377367115262861890662716376309070140305198833554853792212211449781551941108,945258141137309129073295521738683718229945484715874193319249652082836498798358582381594191481440865928703]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 136430273210304819220729771855587695337562713379335319110495324456215055899023526756562165682492851663007054831271426039273608666363145125806689575488516718200757400246195650194442802443138580172057879384312769984348527380532178110042132085721830297367748816795096590592474764774347788311868381661561728258458330263144860825639489523268388486023762903991415818782572213031092315932130895158389389783837656708440424199408185574041028293366163651773008841315567141045124181508925114689579935458196538373923150472636100190911061463558310606265371873589657925985523449114929661869569084229749719124297126585870151384688081737563808637815689784368641275528471951433126224952876988486609166308852072899550592300522685740307978699507726331681353493685883623138000175197403006937988521472077105510704252325912447302040888907891039159493738014076377561565234801909275184260930294261896302047672375865873336563800662842598432640943045770890777781056276615982797631660920385462556080479269099379744027483111583737366979507880681088285958243030023328911502510994233852865323272515060603750276741346340520766372611795370466868130874097946577728357923782951124100778387090462211176187030406470261740422184713425124899824403871792972795834555858903788405723438112594695823580830276259967544364909448582539877048382403350425116690077486435891387286906143304664691406340061759471848874927207686365794447164862607841287633750912134773706639784823134314206926070469256042561483186578615906595434019903808281151460414290401117514687014487219862502458422695536531615426460723787544897834398320084482985635690405623853986061485272713082061171401986483155336411396786982841971392993282387711996370838670033934962864606587939613032968991561147416315607828465897302553655021720051110744953242416281214603241899173081025452789121399972666453854416207004949684182595895335001184229803957340501478401342992059154270411188666263231214414233489668917364158391707811679645516291623249147576023172518652883728953016861155448632642490326604999125558282224303240316613380224677961096326392499001574057565520544928754137226616144840819046414493433039392516136417664046570101611342580641320422437258705756993433534096041499812901473651478429499947829487618760252537957491846397758657384335220926368587106004000643324462748600082623618056792674638081489331049151756845019277962098740173194214448821259113627481446536348379197107226204770625246391276999710597727792888736690335240286341656249707851655774261968677413895610646410925679218141811750565039075526486743438707587858116583365080296407003745422518483754555958136977211706960705521602636621600255161486878319872977168914335102510075940543112616089025708802666565865675473951088901999499039706418182316780753081209947428781927115707842178880206549483608059915294008014132498201853319157400502083141867034525828732781879099433851802241993308)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [8985784896831936368634840744711916446476353261277278113658410181281014901364373636626,30992779768966032055338205408347667,20528274632318586909554750015194644,20528274632318587540122470326781461,696978715322273208257969869420820796491287,1227238276031199762688424376962465994324889892257809962,93547389886470136104086312775987595984137427273259,45498307163100754920852508481441606684898634240984213520475384849160029769,3783299521305050705862248580683,25962752021863695313050303571740237,34536448719079703430735,30019174585553181817208268203411024,208709323008734861253301937428802127447,696976717179873870962226688604103273825881,309521907741557939702285914,3109834742898240070094595475035,2476133982805592539511124608607,279289906697023172663101024,29370187000672274981851935727339109,29371246683392745974729240397399668,551983294269054,302263924956694953518253697,308312390509119294735074984,499230627415721,27451854034301254452906,3945617310974363307,25962752021863695313052498299504305,170161711725262117242627418276472047283,1393964742534506615845005250788481444791989,5174273840196140836223299506832253498824476355,631625224633317973171789490580109069698756,37635916100797646784486,113560766439,102822692841,18418359261338250560414974807033841,11106756684917857530284350029552331601052878836,34076250728379606081940766678403066,7699949086357113489173587300596165475812139286484774897663]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2391348572627845881364507480153342763520335249491649336998100411723517109326203399499206394561304355407142789740983173003330218348725866859413629034714672152817305873368559581380036630008035999873323748574549527925865495907067637220852556676350561384832330168483935002073719048757547053596354284750057650556965566605867806804775799119081894667861245248856147853280342555915666168858495184412520039303830645414282336146093562466116998783873139011659418603044146072960722255167039425495577216819111702740344831034724032672237048969069582306712884044534262297729070165728527591124773468651010568661530631133421113857090466536604560208005350129882956597985389584911951168200312113133297353568469230763701949571767437733958578002040060092709891910884808326081361680994859819834269496489757300133896905058914390526720499423740985564747717787270130103759537651285078584303327072907314870151501727091135152556085282627136504871837925977876242826682443229700675455804083746638928904171038049642121750544357307720973554396724044633493903619898940543698561258576842084450855568668680356875508662218906191841509988163255024505556617463352950444549237043931440246769128666416225890851815598132699150813738398338557487359816447518571210453969345728267333011967154242071018530589645742419103135127597157608040342931202802860061374886144007634338201562966055714603356084286180142669577061916010410134006079260910552907647969557855875642886257979676819948171877156228260343338586926711433931212792669277512633168979139713731570986834351133557100462271050247458364729799339485034977368702391634201773285932939071138982814086039789152298077637440333948760486735180676093717993024488863599738046145182954797322536891321123312672608126170758151322765938223250220705406377887836005064018910680090737751576411362026077281588042483519522339202750285553519441007768108193050951756524056225315104223274855721605742507436201437528930877559713840277509818976323048203252213330687334609395631662827291804877584668945172101937394075096688418131532116987889478318592459533869316446600461355609313328836857573546588259707459576376254854935918841671390676211325284878776467996525554746587475051975378411136195069414958601704320370342018390918676583147342122844971517112403479226875318358923445292594989130858768546146416922246458320164644680073577213284827412159237167178097417794145323463214990001093450983092469715055377852490243476272364784515717415608629624721753151683129443018323364078738390762469688679929993335440956679338989805949135092713761420984563992994666328641979947556127213601438444260504819744750912872206642403372430814488953281651979570593193668178498366968920611654948058416096174869381956464780768119470368125769525237485366684979900150003940043792253410875819033807839218003675351979286149372810414669002889950963080697613651937751397772601284035318463225952696498225088836583703993578754030518942629065387643771420)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [5149766173288121675471435696012553623371614371295738981693752776542236,2476175091154787176792901372093,268413411801764535808575679,3525799529029460675010841692491,4090308651047897095822404176205,401546302958522433121944799069246985758207375504027215381719337294,25962752021863695295038099790022991,302263925118842116449880401,18287972338495643736959500963883978350512392532,82358713699314794297771885757471741000228784093116465876519338,16345047504942773481430806925774759273674451686718830159337932300613339605,102821120470,41522901268995497411952648756487592419134491926560407330504645063855753701,25962989782514007499680087303703014,25014159568436785433813589054935960898960301893811825971082108792217581200623471970798,22829072082533327848378644841373587237523033208927304294852966591583908396566173927935]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1680902305740609207112090544152681419798757992042862150263435003654909923948828703380219266379157527043898569178763394528906017701022892268770743829858819672120589381167961604226949316873871240636221516350254343247744464640575739973886097402890231568852529739215230626997079636991633244644839542212723886559221057722610203276451109186431431452896552306013089878421110761693316281063970064572244661992638065759799258408170326108384140951935503745265725820052407327778290044441983320385483007045736193180207603130972646930172112923359012015977974254645826063009534469935887685620949226170800366099993185471961864613777868687209831608285334807959081812277551598827707821669929672991071910565081934081281797417997975012419851546247393723293249428044520023781643832746883647583919687891989850193021705626358323279384834861048646102493543764305295443499707618827866889321178326748143615809666881354504746487844732396413199485345320752674710492931593880805202592121516404339352727870872800276098391311079862918555097923587304359420131580361424427358609471905174527219179671380074097022659877477546622518193665317852785446480841428434651263793572927845158534210866241978438088854490027671899382547178253835847516866277636978550186786745255794793603586306295327156284960518955376541422679087393819183963742619487436327889506549416673105157261904318853124092560909271863785149936737065027685665448024320134018697476081782050890038585014018235613387607385420408287111776520331997693238411884558347712152058507248504463116858115006909152840711817196687243007535472252528800974972674850273320265132387299387807010784038258789618181163819735916337762563943350974763027981854492467772357032600157629435554369633091556190897342665501489012074886690162919471114728290679288621032851809321532217250882704935451845747231375764220366141634338752084743453906134448666014772906999308593514241399486520956818637605909972009189162992121346068856881849255512140094661681817739713319880529462761359449848093679063751796633481125368491691097759848673788940507398916414697726420645445362974979647597810783682345938209014748100108408479187002158505562771634399241409923371951311300964987496329342870256082964576598236578289100017177828693311675849581673343062336173877809944437249412976961222749921059358710637345461952378140292953617052693006067768431653287183065687355065394067243858350797359324996077555786936502110488885683113217203155811208123150917388091994500550273406833560247929231519625128267182683733594320009189465809023833122177966667773087303655964341630969998302685284432383077418537245680692142564347233260500251856539767122722654065658122551224215897677116345819704524897842695735408452628897702161042952364422000225327227137478624044497400714950680832860049553523427598593802208635603880074329187043195332517625447572020586375848)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [518363667048929738334064588470834725760552429701717347685272308290,3723878398533872666537954626115,27941558702164927380176431438083502704249217877708925137928239351142992504,19148783571141401576415857472326267,50825570813347851513996099614791127597091624230079870588897956,113643260151309757785408480922837869669361325787823,37783490022612003605168,309522645683371896060463793,2535534551182082391479542336181,3585207351550533532157883108023,766340220224993276821380160444297905842500351191599803,11419359156882862603588869824885440387069430461,295010370147111160102144702,37635915977627376765640,36750238127716932405962,3119749143249679667988830243578,6277859094678139982360511263088711486449502617813356825444,3793177644583769981838912047973,84415389830200669419930597340799454056,4486062439456852842,51428221706616939334681082069864954037412483758163157421312960,36749823435862002289601,4486062474087058370,165508925753797758191424616622833421259,3117171552241349094711414095884750404617455742127826135326041413375274270317863999364651152085702625831053244006935448565,416362674834385023776652939559889205395897183577321574481359686655]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 112205654094195492308251034926980556761444368655292275250260949268697066777016041049776123860462548996259950453138941293346615366202976817146962070295118959100429509747392837427488002756870527371763046846196818905572191203605901223026984264812789120634196984922721424041705659923644799859756803410541855898367884857508592054052500844491888482102739401798692693610449009872347083099240323528430186116944966518377834159816730079041875233776590214246660580624306767956390778493706840315821162303505858132598430632530566770356078864707420434996627972462631137781311859750092385785811180183122319785329782664258232380376695883808393097133713861958442062943534571337241641167683119910112795002832803291145549498194587058208949946807989464978957406248625893675538270609779574696445614742929191958259408465454891209082443098847634854539267270816850670760702716858508868063075431783146200572566248959113225551592484084318033205984930316141916752691104870391604960742783725875218535875913187825378162148217487190687786864487606590809068101644402355147744842267625482907700926350606459872289704700349745646281531369649694972675237433268223614819370808120891062444092312030414977154618712243515892437617245160644743433455727377620864716022223926563854515322976699042361667161752780615471861109450572376568117706709569463171982431178865396324750783681012048411837479449150891091301825415424900581070987403770388411043297739055531123869589214183700451131708710484478385109229813515776340411091359457956873462672752493720266711902131362827155822118249507022665138236313778662483489387384155226047854378403915292908376075781823553953914594734882803706292953616125950718041466581430785715192260773213608503532482891500621036648417829939809248943903823829546364862114756543058025963152665314058079544951089412333380040471969538903006393389839831087874703556724572147620176682435430793088616347892697693049327882587313392824197165718659925158731477161130164765385940154838303161964067736053122245825849084312732708916612257040156844569667900433365747976945363496920693432416419793355564908180324988664000673793487634594056587879015665031690815873270924297080231106019902551649147592796207981181424393294822079546100066885547817909888801692395072542449927772605071507181734482656011003217430819486342964478396958747357086328986460827545112781127901359811605063349559497054378762949096974484601214390987839978691418273688147270616519877390036929559025888668350950471675643616846287065307747242066656000041248193169953783663631499310632532568460121840214246302269816432686032655764500556062789552298083015936771043795046855070861184434932101468716394679560338079799492654884762013952386579471741506326184242792561210433612779729957118600457248276812580604223759936840722555881403501475944327570806123007744137998997334337795492496940116)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [309521760131561170315005046,3070244846208014226864253226106,29371434983276348355417291932224638,20528274632318586909554749746760831,547623095979136,20528284603544798739956264507985028,93547390322061475583372191317283865088881775791351,2436534410577820164177168911608,3451289536271081542143645762250163007517758765020213601592392262012249,3343283533150884898710514140063291464104921822283343861717447184665950,3038606984468225730022408265017796330924728056279780321694123623584255228062092664,2436534410725430145565474999673,2436527157022848391426761084282,618759132439781916710779273487705216157492600479742341803054714244,1099394728261829177954844364165,24892320291620899337810506777567829353710640831208026662706573864077038963443985468815,3451289536271081482278711641707412067407910630435203725621316641803740,36979803407286370872796126730233022387307015945059457722602492495430389565220634637609401767113080124558959103487]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 225182668990740007812792201834480901190278792411895863447900930908905400462217354383867163050228597050975667376807536441434206989933278635488191679696778126161112167304961888673352104414054961892428731343781482059098661508189394134058873303872611612970610385517155649116292799747107229351260722369720212512980204501834326463049408372029732263132189905782392977904140360945447982718029595029923652190486610431111106161241419965395025575517224618154186972673227306667093663679722533052524417139866171455870684506890481905123088440159272209802504669491564222668253021410428088949023700783498211194777825844392778221651039882088766842211189985419812267033204557738530329701138706890827715015337279712116441585554280371861629072033809038822163285566759350132383161204062748351253041993009453083178132494948484920970614901073910241130205277217774128898601275011599719793390501161784197943833230702809832172703833467175072518817214163662133974506949128147080370994501327570384178207112120525081602939706172842050285500003877711095775547833831513654293378012514834485227718024641726751283897023257475253623721466271363192209339852047383615224044013596202552633214204857495642739697007721622334118662775653967141073246451436353478205658322485711978759064413090629247309802250918200922862280306621358922360841308483451202725283166337188044865376644680186593974807575827120106352583375740615410771705709545024131922004379289360094060765298582483038597101205942681773983369623455610802106848423503892010703296350022288052403920632745416092519574840598547690703230714263727953382990757116947127618980658366857513504343319785762069542370522250604241417339586482128065621707844015287472934828569208951481822842776433413260341086462735009198225063864680684656152673430710179671520364168972929333562213846956410433613919445899805854610446448078987047888031442915822955493135303587405629713379308748229354468257025844868316750928024801553824192074296515576143399199545532114416669044924408398600155437165664665029995973333642982942185240968048033585506636724381224558815610111096842637924835294636429213771511942714782248229033656729567851731205966963246431321445539077027762637225119234553890180218729683384044717787867200223625437005105500684363850943609534286817744542289105104478163713157129694004150884040471763762633684978333645431828990460075213452108004275589037742135546646766824078077183002575382063083911140593899027911326260396891280731717536089486760005451695813026633120985620533856005414727280337462319133236646233995536257427165684795210733032262728023913777667789252770878655631399484572522846657811576793709016036509632664254979964278056781352979959165133116498419851002052165427708968575423875020910111145505422871377785926867253743559869828009659151712668628176473753540239702815164844)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1245199400670977430501608615239410215794053850436750952,51428221706615112457852239035482909263093951135094788179545779,82358713699314794297771885757471740997810784807877023812767412,3289501871239798383026589637408970929909546064353103516345934317309649,6204284322478609502322532885620961952318601172007934414576,6204251371459527359718645205795685834140157070729477246720,51428221706615112457830450330176002922105311929762672771256271,279293596153924303213875152,149815203054405576282885233481528855202348579704798,61873392563055205854045380184414129963434312545330014773497826,516750706052193430579751030686229974342462400130400022480682962919,25151445798269939858710198861123560,170159277281444832740711441588470665197,1682524188627568752859688506480414911025142,11285505690348322189759723620444402501865361407]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1855298769868893714980169265924756758516581738066260981277412642740276213842669926016491542610038798555942287809957061482618159502659488507042545961928343501348308285888825796133642298138745298106884632858829321876392343171407308651948433085310155066876253618192753357661924908485599334268514415333125491771071813887289602564801076918774148338526994755380410040444277984714441905965437883143617386847605825137324007928837441204272171750367790752214430375265543535528805979724722102409782373737786350543417660948930325804465573627981204393321525965915396487371118665275730014369004242127300789903148481266763178036237315602837089706200801817991128304502222161396135566754300049160167357296471040753323123676777824445259774872714093187019007549559350174257192676381192503926436496171420311445179064584750028932484408919054321063806708809997619807058780132447806316866455436006623619360456478524560497276056994484913491356190960578561364362618888219609446056210775991806414566464586376159653970533912859688991641035418180170550669289361476400917774300195854373947475146141780078887301264695516433638924622518350097896049163657220070298428418934639098850051619580952148806512328563745099419628672059517717492992145810268552320378186807072502124635689249042532689096976001160823076554642525554222519982944537471653071609943260492268561222869720008471332310627665472342233855247902965751463390615072686752983490113731223232286790651787931504402882924560764955072852495121288852258186712953336543991089010708144497523380319764527210097385670514533267713336332069983423262965875609722197237583259049579988924615416723772116116791939214396199298436125163158192813762261944328161943985749266561031506869713759411821843111076734957563021297613143254132570789094062862578853689039630732201842076082076333838129275100227106794898493759234413545686064465773721161877947431872847035403403971260083574198502986164656649601390166955326143216743486761895957815389231112784348781642198362849424228147056991039116726172347487314951561867040136770674487673105266632229071552277816798491055774992634283268953299523416595917157035387313605265254579148107771365961983391561231825408558667669366308996495718262722811407756405214402285110148949830146089373315090268843044065554915015306006504948324940061368985734214154735622385435202439325217025188227475568385387681759556880651938824336871431732346218039872386447513579127796966886444066675630773915628515640167353456546316472479262861408538375992694162385698347904966286102884864045170400294811498218789995331549858540920722597254564850917676134161831138960831352653290898047055041251578708867883871586322744504003006286605869720051817275346302022203157925796991901597181318187804215234726651519242205734793940756874673)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2416744297272200191594118566282,4305958076245037451,10053928107006314725467270479171167522120998783266107347360,6277859095045790094950004520989850402520109546230772584923,123351098571742839016774908184209773795593826308245975026694922466216279579104916590744063]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1915705498948631281085967673425745616753602924609232220106217930197555638736317711788634189866897452074472106546842361271031590061803366590145485912653820543212642575855407398525845537303285713631021444190045636405588170025458581972786115143381965092602268233108298087233203254141682641885796210986777989478263434824602075081007678315003297204925195213002568125253709168230973864139767293278735803108129721540422578563025030279083032279597328605943077358897979160082473104935295763755210060665890867121322963279771361991037401974195588628260684590715844117267620342646190460509899477537675961416979872166196794956470293055345149022034796014053340073847002306373083260743556760621228083460638092121308113432188081783128030914663483980423087577639160763611428881980621718455713505666949914667611310736908211713965449819743285324355439018682769581024469837731553947493476903746868899788539997476428044835962322455248861523045032232260620348651893329660333201788686528105370676216830210083772423957491354228815226516645484354012637084195448561291500898450293209348823907811678319516064581071575704880544921890304257923206353684478409318784965969461709417936984166289960796078456103971757785893397809159199337674571929712184365064500536115715301540022624649648034223113877084034307713590663418661765371277554712110351846742957731405487715661387578839215711030169622698382680805081161071199186165931641203760023749781168697007836056165282693016956194766329321448266853794110487705291710055530084454123046621714400527693146626061557269000466295265150152398357043975818519169696896926187622965035677558701072147001975089485362731587987429666308016799482607143365208065257024517709633359556279922417033953544339823380342758850322002439635419046879789176871538278529721283131861190753009827354663186808327706751939473274831544791793197468702736847101729454941505679887050540785618686582070813042882386689722726085139820532701908840418559171098417603261355362411856820781034035800398515857649328070683684497712436200941908387777499965222960599561618456511665926817163493806062857189810868265480777725499743740799904992211441971990041425724377507535834589515220866331649456985886270020008612136880422324239990287372397682044884936593648750341261466091184107960144844962709271599943723915519965701270295181981609384239845463869573288809632642265736131305062354015136660351184981884414376669816116266029933872350778840523822613981934034301677327849916267233156162613352782695814890005787702006444566331867936288477431735051472060930092725693870344935090228203421410508994023283343801732795520730456935500141145631794722898379742781344764284545274774421354144981846326176255301927456871659710585761752311361263860482344547558401085442949535546970620453)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [45278866876334041711788836613007424015956481763811152937497694175627235936,26947316241528900509967828373641969629237350488126391217820787753576485483,3343382264228283603750429415207975333671420423898607998988706972095084,93547390017162493296230295932672149698246196777637,37783490024808610943833,135202906985402811258734398390765335108341166068571,28272963877831445961873466347645807015546493457998617062990757406754919423]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 27683635320504307646114562834945872224996845402301152169231966421330287022541904144622352453816305291679488063056394821356340407524122564951282157057341408979150637622091086027237164471215852700246871016487506045862991090511383383425297416511281481161792450522156431529755490436699146025135669175938587862936006627083845588009018528772095892074900590021858977904385940467642838910868145446833049054698489650800490208562613530695678573717920309303902118980449036954569658947106734068108494632112055292558542466254857741630021348287805164327017219848811358134749961732545454831662973430736129796808684317151340022141466433627301006992214740697321361615941012448895639464861881399980918203695011336329249624873225329010161472576570128685415645551794336651381530670819349359569567967301717429474101357086572225512610338643038831499277713133485587918985246963997427516606662570458945480508543512769911463713148552227627539437554369846343081495202251754810611353363705514214774062186098059807790679738339657429605191465860337103294438999114345264582190435159644773630224241965929771568618711957440408159895237126837792772759857128527279994069264568478147572050880199393661193108869449913507541866582641918891497348643307581799899000242848370770179483258517186105934970120038624607391026461266010766075418948063076525861983105848595293531640312547876645783427592848662822554599442402580193770001652560946830865371705196093033392368879826047958451134993612359929857902224160140676732560893402920457298880515170437550953234022796448304551466502234028511772122773727571911852818587727639929640335923981787261929810252416310149932685508951683472085883527100766251477996602952619544657515835763212302346102879430329759124794808617736854671542670077093709352274330147319426536487057821756041004773390795679115197521668644329757477346605163698599299382717660047990138836616405579148086829541371520382379449402954996311464672480434064440195062650522208410021490332077552856127811112033925786395245374939324073036345980283369023386622736324574172531492482434019966222721801290619237995580508469374223014164165170385113379225467316595966461497974596276721294477397293670242914244518360707747986045942941258861044945685588479933103092617828233919101523614164245625703121398665464315302788798044131077213759726207834731235135680032366070856884913488591808767997598387520352593900965260537273466539830704429705576775577830125032503369530599130314448879395779757965873578017216555510977286856592575535077037866363525078580409583716850044073952628099979484934201897543009181617652866564855101136074059993100232060650506601662835794546622864820750266937986535399193480763273909200168166126059546897116675635965939781053659304408655779723980756778585650920413809697388821421771176)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [11419359132951485015272899407362596704294458375,757338830213092437452332337487100528318840985965483031,228897248888135086504942092493254119473296388453022267211901266832647827411992,559522375035527411465444131842292605698708170251206584026415420537,7601920240766079583062435666261344740582706888577207162033,5608085265423669648595499121803257428138779189127618681005418876949738,280504883805369090887079154,5527305806022426333961105723402145418830055058292156611476942576604465,4233221783980966338992922163538762546732130880605949427164514748224885,7699922156362970072155535536665500661808382684687263946113,20528066658397891581307948357014928,50825546317357132843850873189966807537023494113510523705152985,123350977258710316079454079130044161678681838435965153214519932742484335349938266829673962,340167203585478704927085931816547293031779738265125597779399748245689734190590,1107582214024419829831552191617149625207530831454262783]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 5354613628576864428214181591594345348487905844207407180395155006028586634557888998928488473888874637378098270332406480198519975614338709994048808310660057076685716306717822757834610810791281484665385159717247645007618651876570739763173932558366335383665549328778443565484073211908346242430732598488339228538960400309000811636670725695417597646941363731980713371350102517956531937183319329527137775903061992058234264852318009396191610749391854214969379578376789234973420852720081677018137225865911086061777887254663928580489659758990120633725147323800641860614706840604760926071392000951065389923280967513197029843533257053451191083373468691106959512549225217163766115240580709530187979685499128833889424610161517522598795350770700147360260014585821075752014699663390699420918588502566038350629284231441585496606381491916467503262499281630486648443931876999068832445131430317555272472674349344854553622165465065266336907258080851487449504381471936109175382982786340680621999950802694891717769563735600275018571360441256972937758144887080415824916736152001393919474609004578105814533411687062718582499978184168792487445616800491378448327873236116159181953054310277040303029612103140680929023242849593978326856063728953211940016843384030193653016053148357685806916211895128499350692118917495615467588816164857614035644888919987681793768076015736749913435049515270374587654651597418589485116127493309642180140100911758762931383377507283310928871289136344705933810712736630931672206685724897688413373589272886924646400165739488933852701751985253362205550482927735562883656472968660485379692869073581220761177213163679096869105057236690437665913888005203204044324291732176238797558803986423881526426852756565620658843213626802379449585971611311335597453492092481300257072380647611644106584544306330057048556096770194601168815455642869058735302698880811375675165527718324591818174012490236150874422175885456736605981463298688246281256061534071774734115111277461207412817053490191761502174122688416850334736113660704736233882818739473129188226508676629149741275462279415518192617916132111435984929613483155353110123781593162603668784025577824888000648987309335360421553382831940826707333370934887812607207471189801798599024414392858831358407974997488985388575457383145087712840472559087535976434340748245775899382016424896774948302470216185244764866109897850902478612709665696704021426933076361173226886899271582222404592529306442907815505646999542802068366695301795775434029143907909143252234624483159460421141225450907660783238050423004647796558409658576706282719289545078287042455274393185255228579627450964083386968814711975405246943209075136027766545482804969489511618224624892807143025888354017378011620024950277386425213293924761564241642261997252170620200)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [24989077562165530448401335712142928,50825546209601711554596959476140717847036210359872761919100576,757338830302491428867116455893195092460769362232399859,36963989131971568118748114487677381324558519572794396010829823]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 581180145655581431095081184315236921146939793295298457255093636091200920670987696023033825597084025034680281627239183913367863060858920327250722019883008749137991801294616272629650621623519557291548199673602532112912120000920611970174025221594931795564445884767494714190544216406815674088180781744431636070882489996531063938873210146901029290154848953665325333820827703377214880038933621169510276629538543201738002343051694376491408829643932587049017636783003619402145819668233811346311238968155548905462664377119631047438927188325986494474852786316189903620372881962247401675226484505587198231963231664281792449410552838383782071026624336401850245491784481520971258596379172604122620673195242438764803409788044055293312163439830491545128982116085911277421007448704269594455462448489803153761601656713305277867268153240427917492913623902143125806919296979274370094711387832598163086950307605467687518309322430141093938816996338812752353730823583222988990768032249310498729603715749037686620855563473674959584350703523495327998348161376482983377778232292166702141477738410748867128198589436707867832670524718720828282841955780473386964187317012084218088636683094158811319109704377272860928085919400866620745073632115923341027403721231170931079350661138329851718188263727935120173279348326334664826408113571327943199791075634932969607655324701066154648127567298976664977258757272625554773689236707589026970843799604700796535110851647544550241647835832839547372649062130434117556799587355146198521959105679762861257222358293977731843199600341129425578217410254050851536449530176821390784181962612979807915646718432300325874889123896846825489795389231660628221050927817703526284772607678909293851544807597926482888285458517999008829450071672455191326555769756366289368232694253364896251603346928566171837238543042701493352958378464871816125781210919500746798652986019925289663187184738722497672013035171495639581082852989361489876322426775205027960637049205976202500930503576514590402695535634106871803949382066279400820223536392978946894818514749641199953974350270466347706809852036426018233573363109785334449130866189837108335213030953524447944771457050955136453126651640470836084721952206142346072624045155109315513087484973708793431327932856299001998119480731514572772505171619312526529853841127950944523071041977900198443155281328560964564761010087960020814400206480923632729473662256311105643269061212035368705497165556495200162706610367043712142610845022001752543251700872144485830736787921130422263399165498231612199274146388181008815431804898389875491819051234334026642196878512379254310117610444340792877645928173645088626559886316946036547001004098754920259465902680500516438996145899522626381817200764)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [232516745042856235302509160225264534749402451893969277141985466343283915446342,383170293290869442001489299914326733793183805844772958,305893359197098208205822048,82361778995725778474606295015167173847487780590338784075995406,757338830213185002233449998034159353489516658672196085,575683578821810901986829367758616230871887878250879497173610534454322724237592450112460850105887407135231]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 17081579963889373908908375158747153726547247153730865690905538140605156502460247666261611750907965898191251125191218592848594293443253812604437647602254241219139720570487553840901784319981694512073928806566929069248861845299379794364282653839446827907093495315923059556462449177920625949065897493305527377715775314469261636103264104887705597908023435208437135491975703076946834483620643128557835219271962797362825836217781211815514482041255302504763777515681748564754219857726570646370079367968520984736059140701609489167467382387260174557594828829113081277103685681291187991417366759231233789233363839918479675385021757549067798732061860580838387674387781394132311115273661177946258498505076056841288335485425343444816250383224245537409728391722995269821989662664901333434935275612633404301335412933293985635532445142711898830829567416394493109656169996686466590369738102102047847886974591414421398061017125877013590113189895781683264166126455693960015523061366426049395306827808214054205905731134576341606915389491328813997977653778230075283967632581153432984007564008157261912435447152077789353059921238766948644536604865469104938536703978594715821526126249560961956368760438567239655798581337873572956215636454641150853974176642335408556497929807730199668123831243440132298872007494328344256714667834141809559405557162597098634791958240076139538589028612785612766946285309895458254461981481091564863279441258345083110122209119873573238899966609597253458513181256693758825631446749858876143263236821870703445559445710184091609509417082993314818086459650328800464082092952387647705293245762316562264982095640175856998467377375705886235248896242426283190595611507316912889474031143713213764178222909005562841946002388313568801877780402087843214312276606270067867071064222664219475797445094209871516973302433751359583452142010753957071465857434688069972774068039637902475050178849535522463089792967035372140565794800772516667526326791882655035432514579959257185885187713630417465719015749671145792247244015718663159115533273941954690755257799369936791092660315534009242741272400098844541956427442974245312313109264115525495532516423360002502412875214371903335391294906314404569391608048875497649976212420578536915097887596646357327584046760216033319132774818677627949092092131164762320288433941369267668530355263696077714564847737352859887834450487534706354034422409577294322226536000150264431052255815031995684905364992025123439805809990948429749416358875179998273148477137905048073330258158435718636279229298260663268380425879369873812359835632081236709568892468803299691789954036787688694075921049777936834410739625001944841711316914566789488447320304886435937988866074174036075984397573162289144042524340279084658608458)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2198824531017067825437763918353,92448587672501952343176051954397405350858708671107,20528175640647991043404181793954496,92450193353397445093658308425403657926272521001797,50824148558689876779826410044953462222235873518265097050315613,2505892903290992425369626041182,228897911684948867007571547542323558113844668253090092300813219762609060764519,422945495380108642345231496997883077552298039541845213276971916231,21238975286993374250989245717239703281030454489667029912144064619851602611081965378867431700946670592084724615686565619588095]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 678662055571704022866702850879633875016586635072510376115039151443072728586155087709254362594636680616500893797995757468110179719971102466239961634887914681473445453856257080677785970534317323381031529730445477475873009606004309844760587069839994504721536353160424526450784099500302866757499579621100548465791480959574769689535685048458711510348509956717507176438250270767825898674070632545678252615868615466176267847808422993699936423371870793540286195544439430814113454448046120869492695432133155238648664105222897050826037606683105380120025525659571683096993366795961275727880928452275919558335072136328570236817735542992766125580066344716856522979627113720442136283987144047142535860669439937404992726776072053924479297069586329225302360025591072127824444848985900462395566727347935049256144858294769213653616105828204140392432658182865586269146592376621074814516715608591404202916194994213857794316557539360346028771501820643928075262982681811929504250159855757167467291777859643392672427990913655292954501571816652594209498143525167503388315333936279535482473004697231793389983134423829707005477860888989055267418976246178820147094204190093822107697005302144949139013071083185412467775661417656449184235753896340264753720443474613377301171689330281089611591111545447709101305489528500952012455252218460398448215348627772558760468435217797280099722663702721976554756300932576101096327077213513451913201093956615142024222299964413312809926921457975460499329575205842059999390204587456000082313476381432516048673377653875869297080821141174115989237603732952739447710961031865985514937402057164943314966321424928257565793087749113759370662691147672875038778444391166621852811114280478186461930109381098825715007504217849347044670087179498852560980769683518032387704058076852729400918894353141282528543963461545314384301922656323884508155415525816954322946989782014604107002833714006235767746655423298985551496954506983650008982532883356794508520740533989246577015337002128033449807241871941744681753297891221648507730836013531194332366991156734975670825312885387939514380067274292518756358904499507439330635674007965099565467898342357402280503505886956347080343398805960509790632370925185536348904685970004092842550065363548891834948355067442379455494405211274001436435823750588641124824612186000170791186981309842695526885264732673584577567279001113300213960166358842121018055517298374129566094738487466558056299200592000423486529388553991547125346816675860519467659900443875946283847749594915699106280366497958408222375385460349557033192002915500360252093133314187353510404114935639188876566944782398600242525892584658257918672995689035260216387382025268222181157115515900835750197890339470705110523007227648809644925592783642170796)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [11285227987364987186036470575844054387074718906,757339561187011115017917346044727339194185390717066547,255111390304730586752539989,757338829365669564426039393124158352786002579167305154,112912286711773028911314415978605142266996983782855,92448587454697308813475071228712199953536798088658,49017495803323319637386449329133594236177811632102711250836957,11285227974072707228187311846805983784271273459,51629088944179785112731041232684216996655031860503152209747455]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 2379742805132835072612060151607874441860263687900147732453068395042155313827902203289761501261149285025323303536885675476944652398237182034398061703235835039030233054753514609446948379966890156151930409721508414173724932173099236308079299081247626849330612757442266917342021242075903797107706561939874450460200249607536589731862205133666587218606368030307452726427261520914478568109946802333756754039493974363551832648236173245912140503458987649192592558783470112748164329706932429033967710276404098182124257172138142154067467246100285848181289775781964569151393328739433921106923610363658241361119564624176094114344419275009116077151755078622741881838825295549994213019276480099366808989935128184085504491554046417371224131727875155253374670399679009864317509117041511662865924411265505102223716576992644304247380849436455561041864916433536682568207391403941367811461418768217126716756469013371672532684788430629759796911898005816876782568484701373696478000144840141214473600408333552297949501968605099724647413870031526653537816683156628662995748475459199790541597890456659357026020767511587256600714126799314535148552253534254427450378348825526043047164503935968298095716855108792235895468333622840486793397373842261429976581523863846307236354151384894547299831067000226680819390958842839269703645788366506798320171367985571463998072177409308034482282004156170060868445505346491639794575323449552909177049322218484402363038624700608288874489699816287268307248607859937613536681796822233357905065466954155593184896698862995772622510461776193336108987494124618926422329856045582752144919138287691858251069287220513326288015976659682787057657116781407962866032968999495946567025868572735649710412850162721838854741053563963648748514013092727256919944501339014205292403141223892788464188125724722063910838366492294874842425338710042750700449540536320181984110182271977868236881094409838561342207633280339753410949664919684245229844319129568550584468412347443187418866093607702653401552782883718271253962541576828188086623470644791774486463753728550086548380857046325064452753347068709749761564640844495359647608783639965499981663253000442330619789533689205615351092899843648019304555286685381152945381461334907275651477506595693088231812347190097493742006657042324169869738229243667247323470357588552276420382424494349816463522917005796136999649025583452911986768040168492362672939942247887348456033533698583526821599975755504508547874710608862543411876165161934845252154791087704710806765922497284553077422747133012542154755402479542331830294940346055627233037871444471883766811060168530572940821243573767575766109185593542921814805091362653612527473031266134234296394347999459506517283902395158063280656870592769778473354026761534479689190320744581562984)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1377591303805966806611651766635613232488016,295012288680559031232388690,2476146073245245059220046995027,285334240503034159461457492,24989077512599129068293972283940438,3070215826380587320551079730776,4485992062660533850,92450996152975416741037498439206476311548574752347,18287275372408392755012758042987357603516866146,2911781267920472354023900536420,3981659311526534757,3981454773641174632,4053725682061696618,3981632903651679852,4522100060757843565,538793986907759,223669134248026608568688244,223669134248022210522177145,223669134248026611790438014,228496573277049315358858883,4630186451814735492,4630221636186824325,4630252422512402054,309521907705524744099880583,309521907705456574378958472,309521907705489559727791753,309521317409670403855244938,309521317409705596817268363,309521317409637418506411660,37783111678449780809357,309521317409705588227333774,309521316328595364502593169,24647768764693959990932,223660869926533203548233369,230928150518874904297463453,261151591571659518334754462,297428516826132819005365919,297427631382417280946888352,32765309020433084538529,297428516934219210062257826,464033369710243,464033369906852,538793986383526,538787543932583,11418787412714501404589982286855207689126862506,309521022117447701052939949,309521907705524752689815214,37783183744840985632431,302267467199971058545221296,2416681425306701300229326790323,499230627225268,499206736469686,499205662727864,499222037290681,499222037356218,499206736535228,4197854075283463869,4197854083873398462,295005647095979992025816767,19798008888871312018718887296786113,265995560072432523821080258,295010370038993982719680195,295009779743183624014028484,295009779743203415223328453,297431763849446150641573574,268413411711419864377482951,302264220284761723036851912,302264220104600132871085769,2864621438606466763,2864621430015549133,2864621438605483727,4053730089504825040,2864621454982078161,35422054412444897763028,230928298092827493973876441,35422054412439528922843,25238064575053739515614,2436495720376169349639012376288,309521907597407567254347489,4629977527157022435,543192570945252,4630230415368412902,543192569831144,4053730080645275370,551988664098540,4630195230996324078,2436418337020992345457514798847,551988663508737,551988662984451,4053730080645144325,37783435950801519599367,309521907741557948292226824,543192570355466,543192568782603,420047266471693,302267762383909433500458766,199496669594856058086809361,3675247393647812370,246650385541165439238987539,246650385541165439238463252,3675383749735210773,3675383749734686486,3621327360335437591,3621327343691915032,3621327360334913305,295012731618479604097113883,4630230414831410973,4341982445419257631,4341982445417291553,4341991242584186658,4341991242586021668,4341991242586218278,4341982445419323176,4341982440587419434,295012731510465797989490475,295012731618552189046382380,3008628865952407343,3008752011254718258,3008752024140078901,3008752024139620151,3008763019256356665,4197792503169244986,3008767426697649979,261155133526665655663484732,290176585041610207894232895,3603317359604129600,4341995649760190274,4305940475467226947,4305788717898096453,4341995635800760135,4341995641169469257,4341995641169600331,4305962466773655372,4305718349153918799,4305953669606760272,4305788723266936659,4305788723266805590,212689866983696452170703740038838640472,297423793991231611942428505,297422908439403290253025114,295005056800169633320165211,15741011936716975845384022949912413,2436488465935591700976024444768,37044485240386127355745,297423793991231607647461218,28042366006442390675299,551988126113637,267190906926366589356531558,3981632903651876712,464018068889450,4053725682061893484,4053730070981468014,3693398124621815664,4017560536474148721,4017487968706715508,295010370147080373776572277,3603181003517255542,538792911593336,538793985335162,3332927621542076283,227305210361250248761040765,538783247916927,538787542884225,3332927621004287876,3332782485469421447,2972595670350061449,3332927621004812170,3404994011135893389,28632319499235529219983,23319477062011076927377,4269685154086543250,4269863279802081172,4269685152475930519,2972595670350192538,4269645570057330589,4269863273359630239,2972734221700194209,2972595668202577827,2972490115086311334,285332469507516692287610791,551988126637993,4269685154088378284,4269863274972077998,4269863279804112816,302266286428166768788070321,4522135245129932722,4630252435397304243,4630195230459322293,4630177654647840694,2720363305428082617,3332927621541683132,543190958170045,543181831364543,3332782482248196034,393639659986883,3332782485469945798,393664624549831,2720497454437588937,543186126331851,297423793883118828311502796,2720497454436605902,538793987563472,538792913166290,538792912642003,34977260665727725264852,4053716875229290454,4053716884894998488,4053716875766161370,4053716875768127452,2416744296533735757756079857630,393668919517151,3405128185646047200,464016995147745,464033369776098,464046254677987,464046254612452,464018068955110,464046254809063,4630243625345507304,543186127380457,543190959742955,543190959218668,2972734221700456430,33060582938434899664880,42414366705,3909388382434516980,3909566503318216694,3909566512447053816,3909388382436483065,3909313615106957308,295009779490876475122016253,3621331733416992766,3909597320515837951]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 86058632204879112786772585796486128009032973274628689642149377619958448761093545711185425841527511185935740657484164433590129547021791281568950084249536608135948601989774277213443585328769613379247451349589900627091033907982087390705401903868875976421534187026622973818460926645215545781798448068213310639155979696089587272196012421671437967849210385211917994897355425703747287555377883955362848009110488095995381945768518547884908265193002384439277196885087246253088444975711346494974925666689034248993584690284868868026857970507617781564535900312518669022781183636483314851969838280621563651960508053318501814995235363809658085247386718496439525772354914259154640453708577295504234416669241048886672648003725365785326650347952231374111570148771589773592391649985803659755926153855643280043039347253148340022031371727178789348590547625109667203503864340112431474200277253139104002090518878171994926740350986720412589410169607270927439120071321050729084774846808348249611404558203922675425397426974489094784440533175038309600605314362150362358301930285893016682032879126834687446131773536947018736637342042329260215001058993978176488566075921020658512815936932925114697900413833132816465542179598666096533790294902083460415638986012377425989336683492321497685157902925241596102295175075455718728833236830565404930018222731785208864426164877755954726667693101482840501412079071188117207736161846745741866297486024853478559103832859369766853540541645294833852395340449061291228871879485852390647423445196478009170872777515820327800173035787075488300024055309990747318413430405005559994483961027285922963397375283355746471358990200929956896229898535364864526418852017828734406075558636611217815273729955481028820610540179356479525926876311904001876609592042189809298356961951731862938127836431382331990336302694211968729168497719125760886426639324068639670802391323588293666041477185856595637241167309014133990355098905589990287839296847186866359739305833308118047234066634046631548811019844146059551742560915647807522886079214798013326424687963891360462789711228317151686372063693261069274844916036571548003610148080187443380781151853204006746042479110922882201789627525921626415449971410305450759510939600242694691778294482762963439931878614107666080000775681636229624625990545003008816955638427318895731420731378173197211252649097991276120260666861872689492815054690741024603241470721058115182206222348113757901411341350113831430031403941023255626670495636327038203622059797549281846023585548858903576106137320134298458579577737012070534765864882645910481980895971879368776861177218862153517343920562734478971593891273347545501567298364498094989856168002075500584713084482610057039636539042723982633094463960482207693700417859659075140101009544456497706833940455546633035645214222849734796769815739646733548122901891165108938129195234900153798654351943212238982819343143876078149588042372226282523005632493538794126268062525213934061286691501672349269519078967261835096812071071603966039680157141669030662869605559717318362120555578754590211874592635647228015540665061141807219950681462215544641007074177491906264628435343981365187719795528608943003817738269410818322178550814011916084850109746569224505451021673403070656515066687099135590825168270716150510278750386236119485778253287799052258314348541251352587772395433233969432778520789254648627268193767403813643998195792800919925637247330709182069387713247870152404420332715271418765441078175001314048088273329699424933608092410147635957617105553300354781815676022721055179944837282356343725676437757324903285940168146679571951317061800545512671326978659275859922219696128954752051850796634441911863350023497555401987077035726264340221)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3909566503320182784,2972668251002396674,2972668238117625860,2972668251002789894,3693384954373365767,3693384954372841480,3585294140305006601,4197796888597258251,4197618762344849422,4197796883228549136,290176585041570624938762259,4197618762881720341,4630212847609864214,4197832090420273175,4197796888599224345,4197796888599289883,4197796883767386141,3333057393710489630,3405128181887950879,2297817413343613631101566410785,297429992853889096216698914,287752387290181798286286883,297430878405691025332068388,3621195377330118694,3909388381897646119,3332927617783062569,3909566512445022251,3909566512446988333,2476175089825666591841894129710,4197618762883686448,3332927621541158963,4630212839019929652,166833448200844065786312945534809825333,229723062036479717364359224,25477192395701778116195758050730041,3110008837365849637257032327226,295011402660274974500741179,22138362821424872448062,3525939765605271630919480008768,309521907561374354469707842,1938418522962619742026151081375017871761475,31141076592101200388166,2416744297419719823870529921100,19473411058685072660197194968883279,2476177507677305785915333566547,3909388382434517077,29074987313809031061590,309521906732505308943048793,309513051142424025704915037,37782354875775055519840,37782354875779350487139,1306833180362531979692373342414268229410917,75531973569515985236720811792326989608534372482089246387920999,227304324917462142935261290,37782318842584285470829,199403428320199063127691767111513956463,34978719988140865675376,303472260102078099979133042,164169962132078447316736019487584837749,17858592209894101442691,3801394362704552068,18287972338494912748182897054158782634474954885,20365411186344999235549302654427271,98372932912170402925621259142572204169,27747218013295130468492,8386082084309068183669893489427936019970187405,229723062540843293210861712,208704130097789157430266672238529437842,261155133526670056931221651,2476175087464483359207459610774,2436527156284636284518354673816,309521906732505310017314971,309521021180690185688604830,229710959819300719997771939,10705648181624706326745689983259210767008194741,208707051695702983958129855255788052662,20771604179639160962177895318806712,34977260678922401603769,34977260678923475607738,2198824531017067818823512252603,3801394362704421052,280504145485138401050714302,32025709556336937328831,267202861029015902468366528,297422908439403283810574530,7939963734498506067740130638901684333194436805,33501935589760580116680,29371276393953983971758818305958090,19148783571140663598300402392424653,163514516952075234504828303810550358225,295012288680532628724146386,9244578862946076788083454920591666208584470301618834563299,35421658194631855857893,63078473293045307168440040481953250620025414352829809454571759,11017591795807164654432769901575318310841409776,2416744287382799546939723800820,490433462788341,490433462657270,525617834221815,525617834352888,3070244848421623517908958929145,3603242577510588666,268414002007379775994028283,265995560072326953523896572,3603317360409436413,2436561006207351190410150895871,147561832791904500308347641017731375367,295012140674153098612203785,1339506269275241865133924959069085042958607,10385851606818608204597589185880338,297422908439403292668944660,268413409549692043239645461,215212115278336835681149209,2436495720376169189110314721562,2436495719489068078540102852891,3525939765605271714498201575710,696978715322273204631635240529883814486305,24498825486919315251493,5397411963268800699578458371215605033438175526,365345402976167284494955836359981950939282906053915325101150724400,31878676196247619723569,14274186590751499795348280106619195706655301940,302264220284638547669639477,272037384977107919432212823,3109852876785534289533557629280,25963356212765635972201867777991011,272039451066487353787441510,2270080311458849128,2047243738793874511476020296772103154852211,2139353837858769795998779466101,7847305094166175437166934367721691134232312930348850307450,2436534410725339961403142529403,4100204916478988746560422633852,29731492749835055249295965269316690988214027818365316504379789,78433863403456934176259075675624464784,115168043409,287757699772188087848493459,302263924560206647998701973,2436457025451485512928756687264,927968051762046518825544611312100973184228161343807907,2198847505330727555587858129323,32470161110855148265901,3675383750540517806,85080409585238430660853315244997796275,2436561007091750057628170215866,302266286427966640489882044,921981742036880834194885165482206610022229408094970304,1399390642936839426927274202424210883535297,309521907741522747545575876,2535603468217977900343582745029,37782823236945384202694,59861433933177877938503104520613256460077342090579264932897228,5442024358654124405543910168389030275242582478,3675370541366043087,2476148492572659843178085310930,37783453952021460967892,19797969284462345914264404980556245,1366672358487401039671838026690725199929815,3535696996449567440354935988696,1257207466085730911934302291828529349088171631387271665,25962128096456232308585561372680698,1808412830166222792237482166679333544020379799633212356564080703602341551966675455]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 5438113382407352117740461883408272473336435300340496874819400234045288944539319189303591406303674849988556117073312523013651039171628592596812986688637149401939141123134641191914260187835727897491461234857737981126672344148763839133890263492088017903480943047306789330073330244512329207721657226501327281215138356820208007515881302929711968378349684702301139593946075627042434532326064424138950667583111781669881635257802089654211109308015692499191187352036675146658155733251031649198302021088884096305661944226863445843944232524865974347062808162928816322165829602028208977034904169791029210907811022858148642050440856800222669682281389668309081694467174301222989208422103128483288762851609130818377807951787585050442947142975095324046129964825235879613964191730737096280068614765524746989631467743832653701063784377129864936581386229681868029938981817979691174407882352196095749804008382102430076265155394322027955620481464202291426013612131218777585694656712705722756047417893338242939173898650121190654005481072657601215410449954092768563181311928618759153438424757820003952173143626122761052321907715817327617637171661282721687578783329572004539504413229117819595298195262948388624484893247078936269105492109170419290091443945513139775243291443140796401619407047197898544922127073891076083473512148755772929738837162334428032141653270501653170659733526448441397286733867408393435320455352900426092162175815019773326134350364265812221981195380381736342231375562159577796012662017437099613713476399207180663168736796674094300659810090807699295722221260261765503886008475775556004483513596044282053203137143617274256380802380997614066255329215014719368587076836728872848613270372632521406539857633405692774750987854237500735658196770759292575893122075488996336665455858244795470040779697336387082371003803289838968356507676746240658619363115906127889440669206957481749533115105239018551648733101922914439193638002572392983774955605838456111715699743328461791517283597598652784884784618346446437701566877930467453083616502309460258583751603763337670485585547486992534393947167426827781783941393301801859760910334586842622045566432889052876069193700050220273697589548833363685023365372887316158486309624541430709852952879616446928648700133069634920294361033433947245611251645450124823968867849304042458416059768949439049095029846540200763449047161703806827646483695078448933955396717483734405351463125299503837149554551000351609961972845588350307681581411285196084791997267314120174457845876645153426961085710020148386366646085517451670599611557163060657768106373734922084651599091259583036246692029141769043800933654568822650056352595628660544470727179161795324283938259468189803326259888063165725720905364322153338867693965782516293798526922808614264210157339190919188758945811446627165711111803029270461610004408370974555861492687749604030535772630843646671170856434309266121918018980217880842377078687336802499743932126579539176376858093770835432064846137403264383861980322142102667949883295004636089986699737705430900323314832302876667138687680605070131525926429832401796881191027466708648231386544766746969353566705555015586075709132527927130690842291415937966192778370781690146172629519446088354350068759023213614451985337817198264161110452085693951766413040437193060570383919424438929579242465115465206627485514018779750419703511585355899272516218740113954496567511264331504831483974387207100961789)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [114739074511899720470735972023343451743726922031644,730398604978498167111748428952416525712039670799327808,28188912916191250211393,24015403058947364315243420790776387,24989077512599129068293972283941550,1225114893848330278341102113979591870571209,2436553755899925141927996187440,3629329616812236204341232053870940492030429902747804001142,411425558487059106530801847558099030148201353627284768752275481475,170161468217475598015698777677369762695,272041074794264021135156113,3545662186444177354273383474068,1225114893848290638871074117928321446503317,1328595298188538749766103072198950656959386,84415795567501450082801018170373890972,123323125933506767451087776,75531605507153426015530234849197822397077597469288500487283630,5517426980517689637780790392515577515610665050541149578163,2228558065387196072780221932468,673514035707725785861912889711374060874614914933515204,226183371904417674147710436651363757822982061230089188708727868716094185071574,231611788749503320778067849729031499503817906459449560659723292940324039484385,230928149780260374272828386,411421339146578633308791246769832167394861399868605890439590896639]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 107488350084285354959522786540938009566660569940561716288662137100356342618532801204381459791807657056082350254289842462809616480656356951248532504342988032570187919513321202018082273401774220624149282682186450805281264690728855396414594335087855906977995761428957661078536774811641105956465519585459214434218423034716769786641038763997202175981267308640218921108718729188522369082566449659218738569658728838148269569962016895747454170243577370157146557355858397000410120612408484478102805474211645700649415675589096058063112807333235701151520746309121813169703088444309238645527741041370667703209227562502805989148998101224630451692118758160928921919667541069565873477133269359655184146925694233005890246570336620733252652584188581962617193210523087514901838503553246433654762412781105184083636346635406354190694422134157419829288686192447665504463195822584883660929955703049564252241880496130949227568371121867191417998643621502004895333914964403258862195408931407916275826344470136334408847156892547954555616547090896120917405434575857759584401885505539037037619036624243746158525860671821107731344351579937620215894958150224023629599172462758129292949798415747195507463088045991024259213017642834979337065163402558001619265431245939988688474200696741166593555888199178210390700574160203367889693070804881891879857245621611907590184717922009877446710317207338826520712887298903659611322303437531741989413639138732414914619459045488392214064055889802774314713856487825592554307591411694899027632207350451794983303991153189848815437376771181307300334002564523316537942619655448889456786679743640790967508971354031680853189997551324643067447064419075240196458056416194914404008150812784150723562017214164232785805335417922869185702015248895187521500225686227145559469386162235858419917765217508542208242702641932395457873940206235991118249858834760334477187696675614898395154921395466302084976290904784373134518456595088741854879418593267495863497028870370899867523523824789530876720004320974150026067851229172570362612991123373559686493915403169743597290099386404341906099266459723752900216672823505910114167676973359370525136734376219084877645391421751977533213669099813959239475032270874366301323241180982212758521828323969513365778143361175291378327815410148457943402781150442054429024158207365869000500068019253052556807313778030067813453797965452183106399075687786535415799717049103225027297477194121265280343443298230576935980714066293060776012646236973494749831484624616733026678096251050456681006749223818929753945335919914757865918737468107996679456206751146955029931085160420879094087793750685867630690945806418298429985732936703484000303580740838628185305163431768391560794520407725673775466880791825979989958838507708804116850341877083702894434715637017986954724095624413027527777204663853324273721210188826490301990602529811534762687799015671650465496226103261929023382726909518342181952649052836)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [658863765047461022897761031642529911333910,243560187665827467956178932161427170353642604344006238119857579214,25475914821029496706332161861313923,149550157940465165877816664779998029200,24989077562165678022353925388428689,2416744297419719823872677406098,17039108837282380971061574783131665621480367509,17525982824084603248628556429550998,2436554958774456262798872372631,297422908439156969851053464,309521316905056104458380698,37782246776193080780187,3070244840600149985260215166364,37782354875779351012765,24647570445781389567390,2535530923518062862379751597476,28041375126547333866917,1921510246181271465479504160166,295010368921859365391852968,114094826921,437658513040810,35568889702121206867374,3050483746679072898637831497135,2476177510334213595597859087792,20284826350367532187106053782136243,696978715322273232443127900230069263689141,2337511298315580491887725405622,49017495779374420782250004404618658621487623452499477682644415,309521021180690181393114561,166173459780838647189238670690522654149,1043086765506936522153369691399482568113152362732062351998396846359146427039132703573266064851,20284747107692889311801239791920598,7181700286123369696180539620439633456045942233,10571642226050595284347462143260327374853432796,87698885539333462574288324287816628653106702247389,10705468509875137044235606692108947340806514142,2786637971638057039739475340771131957409674732379763015395525606798498321927038431,81485764122553634274506864979176402991206473065952,5885345657367101922658849650427832395624028493674777077220,676524730731013264312192037902836694151952353522017768,8207643455613193100638959640091810479054185962,6601695779408741315787994814948079011774785003,6601695779408741315787994814948109798100362732,6601695779408741315787994814948105400053851629,6601695779408741315787994814948054822250407406,6601723005986428272854937616213947467917354479,6601723003992342840741091637939094626992317936,6601723003992342840721748824825260560197019121,6601706670438730635673083402552908112083215858,446454606194163,93912185362078868101482940904665445918136219919864,28041753415712228664825,27156814204506832856570,23319386932842583451131,37783183533708445115900,553787821443757414057871044673069070002599001355773437,553787821443757414057871044673069070218795972993934846,553787821443757414057871044673068774854693822002947583]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 6090272023318264180332275066154530197327423616770873284792962671745823418554287887779604185013844813110914512917954073114374150640482199436117039473536970899680577030384547093372741149649514494185149211649954294889457791530281192370538794343510989398972918075505812762580377248546388555223145173925232805619704895247680070639852383705380256254235981932034394074941897138131565595393454254361192430926065883712380716479912917894731043642187747097388668260788648087491232084176396377116989567787194297572538588253831844380183963159731686692705033645902243632870894438543655732805623093950600029421671315893094777792166832726322255200725788246034311553045206840526765046033295844253227764577334438342280281617283250309903549325281310581615841385008147634784727425722132790772661570950405693748676434962021051306766722663148577046911941304262111862803486203488103834814937123031640351064786141834181101701440015757968061797828955669671272832967070966279575449932364904909703603894387541412418094087015105984782484174322246252142837462722310693689194721773838390379517568408300490759203979976280662322614406135362583121547811058998701271284830092321660530883382967518560712516553937123807243758918524604045065819798629893057138934183940539730988870978841216315002033804108800425533608581248484724829120593061048061506539956172387055869912479004057784587785588704118365762989535856356804743971290147555000451963976370638553003072706724843572304067366504568429134712966768908406278863044560722821332550796183128723305135138086263940836215172836430274012689641573574502355787340131532061420315669391243406798091304224387105943828075714740607354699987482968496075776005839537514004990912342853757444054137451127095207138538450544045770126038737977749196295866186925546551676992475615239176943597065268596699413252850853329988184782154859823820676303186449136249833768079443328539369482235960006194998170965486555825139214782025018531804201403407191522680679950056599405065870380817535164432600292983661770461030344288107810144478351319726957507723374048544964977450820168284733117867349589001847521415642305240402917312492744323646682060064197541338349506607492103106414882793702625711795055387541741330666425306780318547811102017072071816334222708159778673012476475855960645806627059178786220528481488693856046148090497701287646789175663733973538680490424354831240233285329068803470029377072683604217270117736042214233375180290253584970447515692418731732890655311000592099289500208974107347775601178717038462811325618887901521439167647913867570531441609445978032470214531934608234051186134978805485006697883301785545109348042790845493553992436800810128491539454615160384421783728381798478461712824333513418677892686468820067591528615472284602699330790876158944544687107654360757957652676983815492574909463539495067544838303172231994928843024254742202822628224285554209138846064461205963332001032038425765316694131590835945956319978602094768794560558761758077786138525989753216864973087841684261)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [37782246776188785288704,37782823236932497729025,3723878398533872699535383094786,5885441450033184562438085297763311133767313798721858102788,718428905676564912782928109239564547207688643939329545,1125480494093634345232401103767931724407501338291660298,1125480494093634345232401024531306729405892126850344459,461828554846783757162079756,295012730393408147817817613,152339707363964456038327822,297419070489683290152429071,5885489346362077747710155926214651044807617343030228346385,33502674305455872435730,295012730969827117337175574,374785747035486605189801495,309512165698624911875794456,969222553923784553815315757213444853392921,1257819624170995367112986551834,48213536340690261470112694398492513915730839839059832140916252,3070244846207960183667919676957,3585227903141820966272092268062,10385792183277984630660507670734367,1267804149599607110458292790817,443033400489774927287748053475221352071205522781300258,3585360887933835934052590151203,3109834743340997956659300886052,9898984574523357614873580756526629,9412097807730112050459514831005222,29371276390326911310962161881048617,24341238808618049698204561414710826,20040209251089814919342223579571755,75529962671933617871909725927305381313287945450266182152021548,48213830627730441074412739871280725085150215044503147000030768,20284846084862131555655709886146097,243560388533080006078483893220665974917858514747781413487749555762,84414659633743162039783881108589176371,170161143728649434052584973925286045240,24989077512598686292373216516957753,9244578862946076788086779694392699529275444263388126701114,154873074428072942082504217645362669115,805871066416499940766246633088760069154365,805871066416499940766246633071167883109950,6601695776083967514757092418263155471916394047,152339707363964452816578112,268413410630692301842310726,29731492740854492929502437012700074078380111998897606731163217,870825558238802,60212190480347674469971,111410472532,855432395449941,106578044502,890616767538776,59768639823892195731034,899412860560988,37781165914486098060901,31878135707108065437287,280504144097781209816557163,3050424507100284478564616037996,443033400489774927287748053451042392848968779200882285,274453317326148218807150191,25476578381077777736302817000908400,7724220559364569621053356764891005701201517396852638410354,3629329616812236204341232053870940492030465931544823162484,243559584990489110424303854949482325777833465643453801153990420085,29731492740854492840228668845058782284852624069934510699898487,243560388533080006078483964012027177704439437464891493769267832440,1995245057358434082594913906652494080417389042317778860064277158192762,133898629200931121566031423404770203525129428097414653224649382791393531717244,3595107238298109137855052179069,29731468220924011216886901414951246793839055200959517556369032,3367435082362934448275235432073,19960268175372817058301346541954700,295012140457883555179685528,112542227770255608669198486793130120596376049739419,7552581057691106887418462239215868920671849572618455672477,7552581057691106887418462239215868919933907727886511138463,2337504043875939576551383459494,5983581033967316428331328270990976336159311321950912964264,290176584987527429410317993,166173297293813483037523524167744808623,1143464271741007439859285828610995689452111400773871283,642530211922093231887379575965829861140148,116933958145472042867731659288510442183884883158710,309519249212351205114013379,4089547767405504261,553787821577578218803072725924927071253135748108314535,4512109905709666573934261801721310422270566726826242009009,62071611289120311629012627048731226944101033534151326746732479,443033400489774927288153790800185697052787716175882218,550794666090498280363924900476648157964077997600204791,31879288672606024263672,20320736491654885456950085592576204706395251375609254251436591651662784511]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 24121733942795088178038701066623577504594254818973934210086710739880603036838028648451235692335210765552384407470245272976939014896412984368737826293921697667497260751760177247969742026333674134541407726959013908532328343774159347293945618242592020353949859582897767755890126022926527536829939396263628899112780949901051382255995774795459796409146445025497222575739991452324696020148907155033206657880120876691819968232177301064339360206028360468305951066298949913378800875235861304672200743437680666426734747229404106676749374459474732323240785913152200405075631040655647428569996204811504189179177368872131164760574650905928020600527752166669680976389002354447763480744988587810482939858687180291378056268130799656264171475282901121802642752026869492009989181949765066129406176900858973126068988330062894355725820330116672124701522972765353042294679501802821599922864224469283956592123483865906159167268908275324043594456691401113307700369723889238198772338591225079357291651828955427848661933780090483109671399042650281405094673309490081702586052200253022971087181016684906816828534550681857828835701270328246710421773398534424119877734694365772069745944666988360983050780325648760175360473980259914879670602848557071716455421784712200307110979894742209052943156531621069020805020309457595839992344251951566084198097312907514810590738238980713426110536729970301479086439693514994890241404314416027905359560823669226847395905711400776729000323385099518674388051807986187277724427312426952068221460464769252459151337173112145680952268542182431986668086439264913265188346848424281834791181591498266693113305796971239617434652505673189513312822677629485850726666680546024654200089315335351616270764599346481583049134571576683587603017966341796116779540035039008950540850614346616462687584336977915740800200023233051027991750213198904225367763202166373770048785115085744834448209238147792690433712990617265859828198935036413135372505237866872752484860488461238312417134939926360152329072584376147866758420007440894699249457190721687907946962955054738000913102155686827589638289215595981795373123021340743441193423373451682065361436623170520917323577634744197070106142305801353739072678115935726494194450811692891991731100622179222722371495025896205875739646555490200722030370573878833723424077438043206853623973143933574255593197718122484992052080146988227859816164467013125165000420602121296257225922192725486619657359715253576115855528101532075994648081454559076221831111821895969649176499092771281528446747619882780850675336908244514366885363804244372121067042399116890634036685949073804220476167731198758508828728555649540773586871532857286595711774469180895254303706016078137293125936712276543646773100272532804094365520658685044900983494662035179379226969024156105747414069820582220730190202659202436631561046405727293634701325891902161639306658163192877165337982829326670166099010997424606343451927438008915498199892710449244986001195168956799156095976046165960292739963640382201192216112613092378365872466764709305423765040096136415352233149052008364342054292760111555712684671648225702249820678699478760207632515733165425149872605344127489798)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [54081225645721154060616505381760765896026225567920,404841732329850875444096488034729033341732728918988940000675948730,158196144160014687307482380196549191869,10571642226050595284341416185510259176787339455,236611995357473429665434152799663450306,1236316769308436282066324239708411671928020486096414921,25962752021863695295035905062267082,5811666124363940298590245725361844724349580987793262176553,3629329616812236204345885082230906146129538960546019076433,295012731132145826366581078,3629332611063849490504429935769056387924011370806852381119,3629329616812013120665996557289882151503815254550837651949,29731394637189518672515644256428463024017627595576901955938801,2535598632219443346883050498546,421297581469958243487504255242119270076728288504098030848924641791]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 49143117875533523722210106484528725181703205901891249343351998080270088283192032935242432981053082191514665806227209286225560793106305701628614296460632678763414298123607860329129041169732169754006984808763745064231111487441197256266763825194369943939507503043456288852943232810219817506605323308181692740695810105566568625177458260277074365042359042298757255351452158539740244168813775496355421628176139728322255744534777898732656947607043297050384139171978578148536217194651860503722607314869349138145683121909260224428979433176702438265240036446615967126969594423725090789592135359541647929927743793089272275946804917832288825067607621689266841553762495534165393564227058716234769097566332715662503865932876028789594445178808286339079870079719167210829320594130295690372501158849761079386826952497691439835361695188146665248580795144532379144354471990682839289280536949372967579100955587956183274515519414506837428784653249599470706473453789736984291880980693486057092734960423828867344431221382511868833131247680887060086324123228968221944670517844735052344851392115994271614256876523288673938240583433700808066180971786612809717168105724049431138006931457497929301424320652185507565036554013157308501456802169638930666243248661451742510333056828295108606591200928610686292916077865018047180038851431122939168712796015086241695080626141091269161091481039518244219554405743879540110668400967207394519833494322473192974706631089602097456296989798733397661623104518493146202258397912509794366947348385780455250534653341808382122930852067754005354451547727329114950372062057121192374615122395353800012811299209996536101193533269211985527939593618105699090634189070954267079515978350809432541772735600017313844418808020936673150865698303420749690362734691138180165566793302610778094151601485806266564306863565599641464975695297049170428857109734508700828832754924108702446801239970217665810252572924742557280107505359528537177490889082359285504056466347552650471973159705073795582789523048994494129905546225595863446417512088889920504217700098440254167622676117811158149603678529429791439818257322845912731582580009009179718913553130772288473545237060937463815750467554863114935706499273271131179949359112701428998865473558365027692036223143511535492626818628614258292796110683540253221954916289406053743813593621391131210424760515866654798966164362883149718658827196024490649212121889122470998035151357843241551475498237380578802222097534409367053081223534456044189835857700352059825987716581198371313653032625457814461100477390224953448759269993352385779759800734425540203995364665916243485528342122645703548345177116582365063421308707641557619896570558452723889629839330220710459804369104201742677569002873363472166893217710543487580875804970709289473858249611826207636946942543725594550044553855840441442216)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [3451278016533682485428952732840488198718675819825741421387035148479102,33507749037381269130146993613138559,16345060989852620728714322385747210331161840010332101639617130967409289857,6601712114956195514511614866248917530050489067,302263924812412622494985050,3316468408965234772323080678559523676541659885293082113048583265512285,170161468306607294717747093108501080930,170161468306626639892332398986271222628,20771663611648464424212892707154790,939904862013488762341809732563708329412035305362352999,54081091797679861880870289213932333140225140124616,1611739474701883421101460301639597820177356,2535598632220308216141518105549,2436561009454086264556117322709,2653296134156757023333034720659640318862060812173972352814947542777022036738599895,443032304229715229348496005721750902733599212758297577,25135176156944026898141371929359985194322535690281956550212868706154272914094966107128,1242253013057793528665804399230819826433290843571809279]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 848292335605737277163028988877261199207596275559828335582292213451916204763373589084644892199892343099139786386864391819765851698169207313719618168024565141009077105474735380438952689649089624265816803266180967846103317549929160697129620254626843309387418686105757939819673204741893180928480933250644461558770642001021269157210445069304065458107743072225678253913163845161220949946087694441257232960078946082109526606556167600690448313416860710588391158047943988263997040882148050228702601363500024028160663966480572466427353336582985178992720962435818047285895783608169263099834826850051116035722250847497885734820360871905825302637221700781927923941442668099085949237684888469275231280062099600753826451067318030739956831130249413452622544722440300234985866311756121245205486715388200615751127620351491802677087375630068487572693972026041921952837237813841376293837431027170001584785481206875908007235869921424829634755727070626341007443505643028521826141198604606618873016184423015348055695154338666242709152767970746198485906720995240980700606072192931581065965372077277949676366185224830368160331524896114791899925915895797025516665526305274375450451750474447490682438199991385086488195061894100187593212068537677762462914484115872643583867779167310032149224786412982926957977309184743288865825553535384990044991266243170875639472819651691701236320246215587214129438876276756524344594394232807414096680810889085694855586480008883959305837175439574913897124318506981155517303020897817084298704192883708912425072713026193363923554834369937315389198770850965411831423560815207562976437313709405485511227133679510130861366056743614807335839248304079197328507736800449211115131279735350694289932171020427623624790159067947877094100495270894435833064301447943373954633818017157126229927203752359048458849761122256993118718985470169063283272104988759882876579026410428886747070612259007557658365595882625895073948127960621217941781939097169527886639905292822102716503064137702340302005376700229007502110084739801837643341981879982898960376089483126107820994379357276563765443670675067714652955083737713896499263378594126403413807293824760065744149961666190906967611291204203223939882468742431637731038368339537539604545934835869155362611167221691323645366224755035468262575244845072537261474788510556175168930983622919100785256927774995174260936377939366310733035708792833299267096253856219991674998573479903974029208352347720009209083060277387244432983006791479829697798805300752448021242704149417450287350807713121416776344380969481050087884647926028549485904904340779121458734528303438748361147775704328693192528015554024552831417543817079701844359786206438113373081209638131256424570208282087565661216082749924084757585498201266504929997775048068573599287282603495801939410709110675474598066362866)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [170161142599512709235038012847466802258,1995246702862991409794940320910749673989719759150342567128529783155807,54081181044233416753544964847360383423470338239594,6601695776083967514754673976310092660258827398,7552799587628729968282795008635092059131513663243399654545,5419469992944639748097308653104478396908004007349104602375,33507709420880832193175630598728995,3070215826380533277355551288641,114734480226251963046553564285806215730343156051324,6601695776084373252111071425745399939972656542,443032304229715230013353481693777075257418444602011053,86604320363499182529205939677669690853951177420240,6277808174131140459397848806370572335197600426683517562361,3451261559075642308477701154476696348268323732677027642422814525287935]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1481860961996486572215888800149835149994880494967045557933793116620660484456344336922166004695523775275587085157845976922349345061101073891287943242533745481221127979658838041791344348615543209126837826977130603506203944612535850377949939898333498690000233588142188241546193036461737257266559325265768184828558168164726977277731333734522522546817400321600565982482012995687524722494984963444553994679275660874191670071353475710089003781461450112847610383235434288318269105966122384942519723022718508319323711184963771606414401370104627525157118959128173563206161145413273983036227171727196666240606408487098121703821744745430730630020817185642300493298025996172402241380302584577081431802582154635932040262082000469755857547834991258983496857311550050866185968233058383620989533695477458846986063120341405733170463795172349279993937340988911738994359029172280423218022890096151900355230011201618369821625159369090591058812875914704169624330598066265009307224552387318113861689140252233502705504735209371438283707868097812246911530860706917435999637325220819116731859745835756689758943293357006974978969108364772002248314664441058127556909385616214764913774980295069081265320413471434567593091204470545816648898181470845282937714194313130936983033900504806368495353625667031546268899025827786586525577902414011334438376381723926510559252880241854736390989233903568602229117425730676661925275536470664616479641720352829110753224944129942776801466356517676820989477098923578646048558179068264970003149621103356808773101540508353943049338749976514101255789864374680744735076690564504460111957437240075707127868395220066245132052332139356049745859575974643377217243644404299092366617255515423951984465859511796189345917267356456031204689209144001341435906126152241802484279298204679225755694161894179370189359309800140743710208719232771985816915279389182503372983002464049646173235609028518597643827737474726925524962671756639286822090145374700971047933916428526101934475579632710603522187518514568418947093215153401851455739317277619965551583574544588808639840628761887712845025389077404352662766082932670742171536068296554824190829687754710026298123935038085562203114172171415694920565391126589630777470259187100290817026106387364927879928940324323251698315280172849240714315696392654034763963743847154172626225949367090648832958402148222401748516378145785750712240335836661002379665780094232801008986931121583737664955007034954475796922876036353053969627754163936753403573877139857246029042991667099123216254056653598615811302809286504875988708412015050455694872994592130340904112806849528282138919004774934981835787926803044238506917388524599983974685559708105013926133016419834142072156179219555859305054835033029747571216554914835114776921442549399215652759723726466616854280335688472200)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [805871066416499940765951413099598399336067,5811666124729449555959611174226303273745730932933877755527,4040771699136195632191769472710,5689066479998409157455533066525025837944874484842474958689,5689066481094669217153472886529745263424944799958581571447,7356688028056079442138077443344746909179328050833331777408,5811666123267457171551953086569085416657041129731695505321,769312911343543335762701020615254157438461306370715562,5689156283428150423816007641495212723614158313647667867628,209892930339416224233786384862293275564468944719512779259678562740022505566207]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1999958145734485052049132655717404564637232837771573793928121491674928860352803574004512566198446871420422210426164026769297225843573649838802830035974418966423726826591620463490067949504413332744642576383667080353195216328623845162604248996819738992423379088928696792463028046692207317891303212904109113890576323678655047905115332797835607932593770940395334563149628439551501336568190903303477462024894270823920874657115611903984567727390360346855688637419557486698047888358438553546906154800367802978935471802317527700569150567560751055862430164351459229092830720686994255583681191966831362868635655254627156341881976551766056612463083565795515334580497460749824046313985799399738251893950044199161695171422331184838692023416284291338774155475004892567464542236598654443555527175362549093241484949921966982804350595858567365766866070642375311073747464279805771624187231140811447368738005984206084349708249132643050571816931981179931399131686391842570477477782396013734994950866893663390466542534633254398666245619638509809445239890489622044452475545551153189413733858959881284004295558013586904414995155244486044524411289496973037640040649951936288548469363725773462411574935338819172440983297262031234187861190690328284675871820416830923750317135991836179737606033965733051049495198991934678618448853373590882522966765133392188518936809711465338507388219120639598652744441736821609900159627111250520094145564054426890735042350546303668142719517366699483951482562990095409736749310265767327452034167916877934627715885143787029996616150297067231999275780060375421454163362428923654725488976427721152248732353487477367434834635879542709971392138830053538075615549564590102140812443418798227039804460838601982597096225605263612610322327235088327924685537255244362689532957174190490220784944349807615402274593322809169546626825742648890148665107970560092206442036517144343978774577648400487265327484069727123584267921810828182986708036092994319285718451467773148604816545954557094794502852108236449435273814831130925395655182418715112870971086118096516936985849900450440562890539746138834889682032528876956859740544347201943272579981666275431267031611185106675836158456490127710322449953591232520111406157810349766710128244505835051639583136476453823983942670240691211620737286058761613112684491709225728076255746789548961304431313439132906361665890563363662295962716414210895502289736671076240271531466236031214565154741940514192967805541391091816966852638749968692089708629476193489692984920931152590977607605100836363290019870442700198396944317953707005793557800465752782587525331742488843246692749500856662627051874178606097914623302483825338027422235403837753598334600059630890982775124557964389489470474614998295026331338726250830360572985564358110043115839994367110666837809185715828065020029970027266786027770184182700)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [694466123046680805353458626284793193108480993929392134,411425558462560120826823730349451966410858519387849737705146478714,6601695778744127367424022766820664659430797641,443033765999005064758273548260456978323272453340164455,19960307789447874679248118713348458,163513866785838443879087453466461401453,309521022117658816412479854,1236264515272755527728561633610073194931435230557827482,15603912427629988467226434169769590924033958907623960636090383734371925960853358965161,11463949704403227735428499729439951564198310315,295012139304887271432155591,10571642226050595284354715698178015149901672912,89159985926602279448510546041079537196382987153893,694466123180501612757440678967331062307881736584753660,116931951045737064642023579018172611377888953856511]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1020414864971523913028167723219994910743984375503368594716791491690622200070145112122322717550941399220571373482973942104363697904702592764696006478296494358986944246645512625121020854840820655625358590995788144577301523047755718834027773990229928724589628448604286411013417153733743568203729502959247729428713465917962165328190451251136788145089402596897637064742346449360764527468634506578092317857584511650693321136255786784800051943947877134587420577214632126412130298277189024989143952462378419699905460500887133147441819826754384259636776762703332985528494467810956631114870959667764738267693859203558559658371317853937147100645055636930027429110630107032684040340978982112941911972869664189017093952760281788172518202747944288082816078530761447303180361849978498469899619567992478788647783734927650502720800491319532824839103455056881437290199571996433247395367792772414429471244826222920751294546197241647544897059535895453855147087820036955756694439662855038007680335602148993027546359280049982205815149958097250617984531142705149259487353831477735525693603968551173776163140626915164165061779594892436254111934611752292078498383806125069103486602876239875128779897074562749720345772388442466240355673366311211753664817273077266845440579568952646107893430721664986981272674846427171838929463986230952406266374789996255228748829504021740029838497427119466428424280130991506006837896579155495442250940783632676867243106349837632335962601961096364243170520750657389269172430276283575152016738866782525993658104755406462478692353780485002746883337569178329290468121804944821789967480556975311349191191756816832429811252003495865224212114148508656193784076767469745222816246988166064956722857503852663571929111245181314986294915072822784055315217421027179916626369521073728663607067313610561593803976603474058884790254875415729381592654884404686637277312436627711733483289529997038430656159819780592622124341067080957456612125300031785116202524837938325297707166063000317196707491406574204379840385805285466326218965543635244371848844821007769304114928575514055895172377955151728539336597475318398607134202258963589830881009755372424612261548642072281814605461647643072107040810578242486881929335671163796866945437411226452035538111508623382959572204210067365074534478917414079735453219570535063004975929453988981214672471496099763567420148773471734496347279176384504825436468798035422459133350259961210683112889558034198709262507890743426407416152974655532147785719852287920023775209716512988945413165329115211330262635591858946278613127101936996981132117606416667030074239230566399680406094099663501194770266404452573127464204566554209341542847447070495420539536717173558584806353663210709705865210097933647449810305172712952662482112983101682705632792989139365117186056652520)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2416724942207871853121468297792,1029098958465340392673394262027950882386562,2416686261895963800684104807048,805871066741226479235295029075916322960269,307608077806689924187185685685280022262721080332948852730040890911529601135518,5321267551652231295035676485135226693904729393118835274688,5787397628432776830773875815198534812243661660614793556953,44396984740205893217732405751680201227966877213024327945581544,51427804670244664637996480359637368020181253498453192818488312,34678539201596255775003488008060368336157253507810833919484171149751809023]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 2413657237193873088069955111291586035183872213275166514947026288581251647672018216654392679794893469516683762614329631372371328913959017342269131760013051461820125970845150025216463799687171482516254767173157673292533353597730463860673205124547719651752947534758736227662249450242810856013302568039171295028697650786568262551723816360457373481529053570095679744529252520069101962382792583145935337177747127374360176096761590008070829066191341630808837172388362386342866572711548327735351166546042529370657280281975332385165265143305118042555046036774319034144276244768355440757996184773273333134078984884241310100816323135536737245799723205128460148582322592270235567152565780156198872710717520179248627147541707145132398235266679022878254013609624696566217906118069058040471256954022044947188202088479636624672858212358811202666226499050086449012230896589548545506233479014198498803631134725950280453813792079708618715278358442515430999257501441981716066208285544508410499284388279994407622108118856789766912726749851147798047331551265622734074438016641524440945127354614994030547510973878569301718670937344068971798387540807662831313784246544138432509875169590340513720940476192925192437515547171899868860568213925903048425301541740204509409795354130490701208756667007527447748829751443152364446164132404675064247967333076390447133339851215800860473691749792703272260530719550804849146602722595746427360167096937668471641308007023391108288447188496056837576000271947359690832871671757297415471318534095058954274791629963260253859590973490709478623488117855678628806580212340506807946979158819059449568665446467513246176920572437145618514418668991648652117542693294398792566737475365186801061183174711020226119493739570235779628025735302433026274793457969964541927792570574947418080205612955543959588174412235942849476667830700430677070188996565650999938141203049977473589346110199608617570723414035898896509713398263634883536470050515516501128160018136230255767554151702587732747279603387893688824857336786690373971906590070475914581071338614962643348606893025792647620568134748079704669033482646332570774041743443411727102317497044175518454848583168922848858129620700090860138306466118988851169756236667603469973180250831188966563610735733506417399615650500185628556235728709256670822315073807206034193658160540920855223873403107000430254615967682206500144363119877025138334602070683478295233788820481108757972246391919235737264965915890706077812976391111410349185670904748268820144477851954267215904284591359623529171652912087858999700423124204407200961446243101829233660690018600172539526441028384879503100615475460551626986453654725270309777407627023923238094200457932299603903671474114994657516377866319295677269998273670027116810987869931266695476470994582176331581538086132461376699181440792)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [8729804063729896131847809811119494657283876150892378911853,54081225645723813814682289851050475494084772295925,6277808174131274280205252788472783362792155150535134705039,388385681365797685645501121142623900312393585082341235660845381092,2307781378915409260107904349676,4587534835249939285227223584381095808413711217494533518974115247051942495569184740157838243350912919323735551]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 841801327197815741929169190761592934703894375746175703621949657885785758003537213777525769674224381918167486422489864938515516801743917273464902711425455233973139259623228241764996501670397815648760002371812015588868586918391638558803575937903323877741970771055509844855838834673270202531906668352190215826079011495934417029995616684642524855545341943375556169193993709566714549982011999267655187159084825428882720853818968569200900321721534022907971228055667683423177171653886369919652203982781554887451152047231436708494602249717395600931983861494124883618432512833781598828636033752608236962372839148620997086737725396396917049473065260186072833335043036525738389762580824256561961194002544657871995784953669009258701367586708958325655919753490348745063844114703947686209803594350403315050428073664956317497666370172520984470351802868108603234079924906043314002803798197024380556752599910229126114554562002845298516984842660822572053262407523549675542023040983098731163402842252890693940113822718328034610339600370532863499459567800154940538926814978152711649055231163405813008381355087131811210941560679860507311236697575010164483271473807458682538263739965689721397177056767697388072245656254064991684108182445829091075571991222656691880759351874232982506382149372886719806699994326434468016332993126567453943632054818060407945536731374536757281649572465497696496269341235763060902220788182744972748282540993792520010193413321448748359578124375747832650035666455253704117006461033072938157119206119664136871267853568031359841575425892324029289857549841643113076193379460325494583184053815726337328029953275050315006221059642889071016018116225422440393086158210096205634476015766586597926334108973414062530671494895059516421903392000047324146746677782690823693014494557697807287062159464468649871779187448535998559270673687586969617028076575315226967611887850365000772702052744323425494318624635723267685991921075850103656148413075232452252148258890231135223072726237902606139699266189969019778451311593988523145415311753754167510314191329028681911611704452456420330006880308884787931045686522545392224300936201425841612266073327301074837150243693609260640466879934733611908479821773269346759324599480308963505227906592504404963485084083068526650316907418236448732011455900165824319138867924180861627770045600601511780543541401494096967921120793521152694993011927350841698223088307273665499597699662168532197620718461412021635153986793843047448981607961156065071278559701590185492079022536295372886411423994677541477539559597156384686313679012286631207861100183681885649763701735096361612336003477849145869731222894531318375175469084074368925146781612634753841741009877105495638520943473428756075837372646418162225217536364539008)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [6032453254477141732357099567041989412196002377390982198798,77103905656923706592079835640368363026,6601712114956520241050084210333309990662502134,10348351645179116916022310837616489259265357669,86604364964989579915178767264407602203986272122726,850136874891206034590843884994342411661311935727171481,10526757606767361901154596583797676151313201137,54081225645723813814682289847361126679342861973499,421297380627150802577415837060325589670298540655942911537037244415]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 2140041865530506429929852129597079533993961731719073678272779568017661018535401384870697803457645859299367680882112300983669249508522642771738308793214830067046100550445001144580881979877802382746490762893117072533453632080487858004396062842168227661853070014895288652181052972677473689051286735886387967618690174315589117123276401347805354087915269507545804426355885348972139905700346450792161213389794642718864382634435385476100088454543844806485641360009012204641429573531030472394929051868339436792348072677092658511403107782702610180939485819415916608358681054454486065536213492462768784301236258353370300388064106627164671404403248308962332958911727243837667879847165006228786119249714561509988705992336376577538030215381204289876717080780590456030656124277937604394189333055770903572939886720669677412161808156696638621703967829448145037058831518277057672086808645595528057519212655552801553778283290052067896171380517830676479195678812180035425671344653698672356800065246482637078680827182108815181090513174717503361236084093785643368716641299700974127632058951338521625044704857795272800949324576100081855630976927914993102226541837069718321600796768068667869037104576819722420837629253982863028612373489725905411791857795663791817542319040850896623828303883809706599889147443433518523302471983985426885552351617028439342396411823672193913684808680437022581163142048816502773579449288576047755923545226860659198871841384312960781095497881050618455707478658942316553596009826164933815500852035416834522984345198696631758153505496236411902613742406011038034908188361022325394149509791631275024983593361759918001169074193508551672423519215886807102989627758544205738007119351494454151069597385095398502513534719997894865299767179929066966283417009622815219739555839786465339110082018346143779092343603741628831148022095147166075561769255279479516570650643265437635246722666798140136610604351839223127827240236738101018010888017481545297021538545485017013785537370260881413260435423029964655068162223093228756465814600772982472176069320494680347771169410228335057106546711255549722520231611367214201789104721556994047608452790598684052011247825220123826825114874731937309090601750279376363330011260810058149255943119897082458421456495474663463845151335723855819163502614170774776751872063784841642158986686073995857400321019700340195096131340796461742808771643628915076485081238594671528791388016127168726817929213521016737589602283083167266032389687084399740697753593984998121809309182901438682543041074836980688473305932637528223231194788861019192232788962908403489058566750247558582459404939365766438029387178276248791153050539265928303655468853232576665084597888426270639519300619173121326912097204994830831258121347021636995974292803171506670888488151265892762918734763014897263450060572016856023768)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [98372932951809872953527225226309335067,876672398208419152365788527872495519201312,6601695776083967514754673090740276332633978913,805871066416499940765951016758641666357282,921945929893933946218074003810530874105417398712170531,6601695776083967514754673090776313925745965092,805873060907738710267531183669038243837989,805871066416499940766541780980745282451494,805871066416499940766541780998337468495911,805871066416499940766246633088760069158953,98372932912170402925567215947043764266,7846820202999216111818203278578700313332433160165118638123,7846820202999216111818203278558892063335181488180452849708,7846820201537357548223265111857264863444240166958920562734,1995246702862917844014994498940140554189230631283649223935384967936048,957863794311427748024683017404626355464285071631775793,289514457750417272618230982925791162619559673353834006499606754044320452016178,54081225645724478428680182305149896493314465232947,939904862013456089253059291892478183322524659298957364,443033400489774927287748053444997763786924430346516534,2436561006207351234392226953271,49418641716358811997379285064811050754775999068155669407103032,805871066416499940769788407950912303069436,6130712573760725272859818431648499541034747350819546265863,11418787414043972789284097941037868123589376270,45833163327134826029811724669281182473645787188460439153831500950834805147,805871066416499940769788407955310349580747,91350454056186754201955721534105640066519330126286,18595867383332258740689,226183592126692655613622332631482303990717540072629233422264697740014606285311]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 3344801530790468440014084253356620126919555069877396108290315230991935007890755791583709826835240306501508887418325368185198903977912765868084213001055445344046713479836548377152120560283265082030692429371502938007407998888156635639281185014320421216164946310972673862418427457285971987201788853214262102276407365845651436628383259829307985964814646307138335132786764283769051572006928870534439922693825225025913441010206256063906337513241916476841107244350944601752276729270117543214631212658939003612107442534120442459737827857871620606849263646039304771259606162937771086139599804349815289825324978850434490631264075467026891366041571877869452269066733049156891529041275593930906571004002850459752241529218343043428179612892622673852504410473687577005067082131138901667494966535121775368709041775983831002949050172029651952842498395229089346763589748452687003845642303352444110809616699947626451342088483464311875658192822089145080292464680115536774700516170185542834678830237111849365079773006576948116303460994299165352680580379118916592023462736802764831436773923162386272662379486181089985235896729382883476622639179943681677308010319860187436046972880759214518027899697701226442070761686633653926858541907169386645753080940390924653721030255735114536179266874690511774585273381911448939398261588442545237744656625870322462296785780735067718495398504883685696399610598841494479265994407352891939620783016210124730183195103152008348148335550540393216924779225581128951468756993485994234783173370575498351332182773684356956138651774051572050982750429730864365870181020129389013771097297443661980002464265154769933013544030246929870564019162303822578478520186567494034671272532641715176567959872475909238909038076872751046952055762311072021842247906251643347820084994318884559186467897534695256800422046575196327752306477853417006082145295262491492055924934056669616303485162388133166133039607163356701242790772912341764317768870364972791853379652184721690782245662757366190490123686513177323460483982846787113246687823699137730026046370037488691682560439649960645635627416212125787402532783294157793823680739316716403828499704978417633023593593898041118625806667168920441967773556737574933697185141625784335050979577594856191781683177469587932397267354220552383379606586637264776667650799749033129950185204910989956239125813245091070267129328085656970057962786351074742554996223305437220087779266216869833492925835161603785752283583515950753431507679120920963827586210926382114739317045124722853253493287616390433301557054972227336612253783954697276623980127429080705141661708983429737206794826822492255329355146910224273701668047618973253069121283372384978283298023116249983299845652317878341095054288751317065520743665955002423850245394258063886689092979413060303631082788676388707729497472683301816647492592044362939284979333760332352616746421553354898695235354648647304)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [98372932912170402925999561511271332377,411425558658557907976568706353907304228286722647494689546228922910,49017422231561080008048005981357859816616743725737436450323114,98372932912170402925531173955885267738,68697178661222875480402211823005917640425403775773,265994673511588965505465120,8385886065713930801158196021910844936614083363,1197892304494615561794004149283202186115877,18595867383332259265322,449027384169097607228765613476354575485539760034577202,80389191759870098826031690484736181799871887375284,1029112250664168614296668835659268163042274,54081270258105905073390173581223820967241499606002,9813133759749767923093525634624945195255266299,75529055344774379538636803695169984364606366401185183846300671]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 2113152921391732106928073377783397159899652597288321457576077329688108773044100231158874438878207571185201691987293949896770004691964968878002114112122475745932977584402389086856675372898079987361552398433378797541512147593423911056572566161597964053655598775085829542041954812554708612963539555473706957696568309613192942685323064112229669387817262070126903206703667889222951736076376778812540365726051966613480432217186445263419865223518199513868824641058756551671789473029897940439273372885271933082219388646526471635433647681156055799254236120835474066560649555561247102813868597697587279431953647080745333073773964776717488047127350448007550397062389590702130791141711776533060483591643300501736283183886985750569317877486991069361709412866605817289037105050438327988657232720699698217807050347124635075647279425469919853114741470890780812193116447517262922851246499918276146046757975808188462469404959065667580621915050267788574330254917049758534290260125210332740178041122731428546919130004868139954947937504459555651977927499687754931256921209816894427181699722159657945012749658672826497271768540016259958920177269444000871964045681205638628222120732153955980215887937602784527628818703420179843818704770561433465982102537202907400869215243115710398812458903909353939489819465482592817283535867740182111887350836132112436542436774948442582456431101233789613970020375490296634994000588484813480344160402414843419059543335956448343879914982913058988694519140629170769263411203414843730203143364228433998543548216716961331645192324959877464494030349182923596078745916962727469788215592352475193586921127195943932828173280287744170686503371209263016254822085384746175902601855355984728203266985008899395741221563371737684402292440591595224741469142937365669905748639487723212001928461637715036488939999040394977410786628402093010445537703905820532997708924417560590431734644895374657494781802625481434476480373393985614989368159848401360080125593855983178809555233269652424915941607119347134242148747337220055251207594710077190559928421901027346880601118563930603041915867726980437162673265333161310672248279979760312326433665589047010523787446915643108496672304957438872571176760072939092676478019805585944441576028707032933662896050072708234770353940970871214602980452521705278724369085665546040391969200123118005044480794315760957327042574695721344869698989357074532863318114763084250929110323009638719268356920055578684816349238144389876967999710614689965905113987041443981233242981401173778487747766275928305457998520837370570116402017554820067428387766827548147169058356127872678544115872051020870167467409236360335512190024284040309052578254077108724676806095263317210114549849891310503184272372924888989490554744907316226538189086574874695855983718400238189145282910207096715043130704437761911282589623768220300130113781452377924)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [12008414662130176138370498459270473]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 330 s54 31744 (Replay.Compact.unpack 330 31744 1011521810410290770349707357063269026449042395994965934155923832016181016092462756300924254823346084468178116095817548214523524723110906482140385620044857096557372944779310997794705434761237709470829934971724936611268808193630467927503142467085634316644819479640651294279732864938822392896304518267244304348367716149570776876186753917271164540465437112331891658884174957418049323675924409712040453575658824537020617256439164015933003809956091448746326488210497220879182150522550181525665317196725938285966335928860966734990845029360078393067262344813383359209895878373819534207340836635896397254892004369724198514199320202617856711993216306858759966622107376805680646689789110684345390137025256873469911468917685473012794606955435173712067593682832987015098028781312660835684307664789715136525174418652171119106008717223058979383214122277350673745762374107213012893929744626408920415180015506373464378221897468366287795182463836413086138158059112395524257236365509443449172208222778518531961161793930384663755298577032999357384580992064807440377611597663693540991217289873683431911323076695685864888687285457148022956997286042589824175703879235527352379807077016664403671877786338984432442791495369497772992861873218304310252116088504307198795454821952845990968343925302266753809846820780354372203615077339298103371011875498289343365796347198317769483672614250653967321359220346315561621859432869070986571304743399069319030189905001123730721144306976607511665764396806330379902230867583677760826887297079603114693598777304306822282865386743578663054963810905388207700130112243204115248174019852663678244055686751688664535941288180287140599816533474890851810579015144506285457434900724101487561572628282650769052225098263852773629964550366156027519453253060795552)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 356811944527214692251235211043740507715928064 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32073
  rw [show get s55 32073 = 356811944527214692251235211043740507715928064 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have bit4 : assign z 47 = true := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 58 = false := by
    have eq : assign z 58 = true ↔ Seen z 57 0 := cell (x:=57) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (356811944527214692251235211043740507715928064 : Nat).testBit i → i=29 ∨ i=30 ∨ i=59 ∨ i=86 ∨ i=95 ∨ i=116 ∨ i=124 ∨ i=148 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (356811944527214692251235211043740507715928064 : Nat) < 2^k := lt_of_lt_of_le (show (356811944527214692251235211043740507715928064 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (356811944527214692251235211043740507715928064 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=59 ∨ i.val=86 ∨ i.val=95 ∨ i.val=116 ∨ i.val=124 ∨ i.val=148 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
