import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
def a0 : List Nat := [5100441600,39464374274,52349276163,43759800324,52349734917,52350259206,28589718409224,46181904453641,81366276542474,151735020720139,151736094461964,81369497767949,151738241945614,151742536912911,362875617185808,433244361363473,433251877556242,46981419028,340889143185430,393665701318679,464034445496344,354085430464537,354085430333466,420056665133083,490425409310748,349686310080541,420056128131102,490424872308767,420056128000032,490424872177697,490433462374434,217713235562531,94568470122532,367281180872741,376077273894950,376077810765863,138551619981352,138551082848297,244108494344234,389274098044971,389274097913900,420060960624685,525614076891182,384874977660975,420060423622704,525613539889201,420060423491634,525613539758131,525617834987572,156149175390261,164945268412470,164945805283383,217722363416632,437658516033593,446454609055802,464046795100219,499231167189052,446455145926717,464048405712958,499232777801791,55035859009,60404699202,64699666499,60404568132,64699535429,64700321862,283700041322568,283700041257033,283700041125962,283700039290955,494840100851788,494840100720717,565209381965902,494840098885711,494839563849808,565209381900369,494839562014802,565209381769299,494838488272980,565209379934293,283704336814166,248519425822807,248518890786904,283704336748633,248518888951898,283704336617563,283704334782556,530028768432221,530028768301150,565213677457503,530028766466144,530028231430241,565213677391970,530028229595235,565213677260900,530027155853413,565213675425894,31409672295,31408623720,33021464681,31947067498,31946543211,31945494636,33020285037,33019236462,26577834095,26576785520,22281818225,3664450022650534889795930886258,66311590003,67385331828,65774129269,65773604982,65772556407,67385397368,66311000185,66310475898,66309427323,67384742012,67384217725,67383169150,60941766783,60940718208,56645750913,302267762492004626020765826,274910391472259,266113224183940,266113223659653,266113222611078,274909317206151,274909316681864,274909315633289,257312835670154,257312834621579,257308539654284,556419732115597,547622564302990,547622563254415,556418657849488,556418657325201,556418656276626,538817880297619,279308438048916,266113761120405,266113760596118,266113759547543,279307900653720,279307900129433,279307899080858,261711419117723,261711418069148,261707123101853,560817778692254,547623101763743,547623101239456,547623100190881,560817241297058,560817240772771,560817239724196,543220759761061,543220758712486,543216463745191,279309511921832,274910928015529,274910927491242,274910926442667,279308974526636,279308974002349,279308972953774,270508586012847,270508584964272,270504289996977,560818852565170,556420268134579,556420267086004,560818314645685,560818313597110,552013630640311,3723878398533908730531425292472,3723878398533908728332402036921,35421874411419402932413,19798008894916531484673210390745278,2545510611620262916089027629248,2525695103050705262469591109832,2436495720376259463441191571657,37635789718500081963228,295009779833293012843761886,560802207338724,27747218134252147839206,406217524098393871046938858,3723878398533872701722058199276,30992789678531565876401089637454061,115170185454,110876004591,3535704258564855341206421967089,664309614093530952748518178316784275427570,135204780247999487831008955497707008274907452805364,227305210955804590183977205,295005647204103766481146103,15741011936721846200185857597640955,3525793483072124966550763606270,3525793483219698919154666082560,3819169040028045569,305890850151293329282339074,2476144861367694263810946142474,560802207469840,3525793483072124966552911384849,3459043806687236370,37931064005943440937237,309521760167618547120083224,309522350535486500937535771,20771713134087657903742970188534046,302259497341767517918794016,309522645683402679970107681,170161468336282792088992516221976678714,99599683899,3060335283479269315645158265148,5442024358654124405543910168334980481301483840,38075268793209763008834,3495149591802810692,38960820573146229903686,38960820608330601992520,3603213990211227978,3603249174583316812,39551188485080512336206,3098819629112496464,3675280381415919954,593748628017494,46712951130,31583672463447323906395,31584104822205691007324,340930363831959589640278365,27451601799733551108446,32173968282603196322143,32174472685761461817696,32174472690159508328801,348184804301455891679154530,33059466045735098388835,33060024498686499098980,355439244338615427194229093,33945143970446965805414,33945288098829181194599,360268454363168795297649000,27451890065298370400617,34535439789602838221162,367529978328344006715773291,367529978598566581964640620,35420937552734740287853,35421207775309989286254,120960507810159,129756600832368,116561923903857,116561923379570,129757137703283,120959970414964,120959969890677,129756062912886,402469848453495,411265941475704,398071264022905,411266478346618,402469311058299,402469310534012,411265404080509,411265403556222,48110946171231213261184,3855521139105272194,160547758838147,160547756872068,230917039886725,160547220001158,230921334985095,230917037920648,512426380595593,442057097515402,477242008441227,512426380530060,442056560644493,512430675628430,477242006475151,512426378563984,48701025817604971893138,3927587530309964180,4215817906461675926,169344923767191,204529834561944,239714206650777,169343313154458,239718501880219,204529832726940,239714204815773,450854266245534,486039175401887,521223547490720,521223547294114,521227842523555,486039173370276,49586865893890972717478,4323948278252310952,191337842971049,200133935993258,186939259064747,200134472864172,191337305575853,191337304002990,200133398598063,472847183614384,481643276636593,468448599708082,468448598135219,481643813507508,481642739241397,481642737668534,423142632912737698654917047,33060583070399651058104,37487819673484642947513,37487819673483569205690,37487801648089943445947,226526510551484,235322603573693,222127926120894,222127925072319,235323140444608,226525972632001,226525971583426,235322065654211,235322064605636,508035851194821,508035313275334,516831406297543,442485446314837329195766216,37488107939049464074697,35422054577399292957130,37488107939049462239691,37488107939048388497868,551988661916110,4521756979304829392,4630248007552471506,37930991539330003734996,1137490387857496048809680612583738525801581997172068823,102284038617,696981374102783355926363594151307116155355,85080734143388030406759879796605981150,37783417923231691837920,295009779797257621170950626,424462765625828,37783417958417406104038,2416692306525116194132773704167,2069037099725467520425155169033290692563434,424462765494764,20771653708129330985201923576828399,170161387157183600294718227028892684788,20771653708129330931158728048382454,20771693327047029373729149726495225,2505892907717904720897030984188,114634297853,305885979580639835958415871]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 483819888137167990240289257749217415685330549610783665940774697377188953111843901045569911686001801594698527265980602698129780665175070169582819635506040818606814334505035804749543426647176536899086411858313432504817408367104843437222391818295938621660429960444924228131011672639230935629958594350312269159726122149695925463138501556248639594726292748049515472209056343370763088033179330066451455369604189519059760234223058569170900896513765265906166328141569873466791085326372760045701252692054653884058201228754534660655499638893550422098996210081251808096634513450795386920169110355934844829112641139809710384900679638981326235467721895086612159158444727486748916494004304762250459262625608433391830318413714724017578089719137011125229198711052715218965229303432993523149603904476677808941641572345025520103203268890627743404033472074853996941274661984297120467540016878274729906352903158070914888626617579656672646072816459919124472905017856648690092896687137775159504397728924718269539112821188058650049405314174005052089116802629539655236241526595196293868464522746314691831661997022906579768857960626733632934136025137725825711321253486259210491743778997259626393495321653934028221057760593998611918191172340160076968450332068127937760935759780747841469267570126841492047082000344101350694256151430584094536241744268866922005379094513346117793717367755662563583491693333053493064472839134606813481650978865093876541865744703862330093487205406786712837464266809864243239896918394322607099637501673662129702540433927697832303786933465287718745866562320094621267927398209263748589927848557243388016574755986382093502218331764005222642939933747780501117357931182261470835875800095825009701521862204073952906799316591880461658951095308886222132252572285311038426114657181369890168016528821376888951759404246628725435445878319615785044807984678389867061115320781663194279234075066554240894283610365730293397640581449648738800186844302042099022414273452184571246852087497223247796664810540073785471232433618694409529516545699489871092752754159649252050278159037019921246782964439855199068088336291429548856094634109293009886077518418125860200924984838559588758383845180035932996671170966875765467619224389310580177100035054414245141280582817554385567074987356068392351510516777241338917872016596240887998538477030929680922951594025493187311793634097977261141736601335413371685307451581880264119245666962054971698323535331942435658641438342141313131532580000609211478865114039185814486005624154829961349360617281071107606147999573984772677503638179764613879547899494883799121182814393194125630397939026127533000046649415827971999534885334802566134427627669767851053864668155208484657666689201033014089316045509804928719100761824571281628327828096769905700111019705544220464850901386675286398880545146735343115372151411392437259315032227825035840458091199388450918989615937238805217843359384475038685749846910680113934489758794580780535638493190097971470267485711402755310565289461557909155946786895351189283834048123536089466672679733753004298724547769775348076212397841163765841495618698575896245622246018170413095181742872054247906752830965531321305034130202214307833724331739572924861288374074108477699419114096396147719260397861408549449448017513307356685156068515287129392718646525195459040010400612125464392358255522254416146954194942053312517285561548871639018031284432053766953696478999413797558429178616738105552405624648499594597312119221018417701177742249736752516059275183052465592902834713541381258730349573224703571682135519003192336821943801500092667561385894176236510332136004718251382710990464957359396850095219098377942360850340540385046346998520858966413610007975942203338104462038668325027660462166000193025198274301011101785710889615428561287581854469708271959006306486319061447165888336472831946087212557375962737240571630436754098356528630798109672517731552189589594759497692278482270692884878799315319094588734254082681627120726904265878665089770928183214051874355250693186253183774713793451977244806857990976115638410280543903894995307551546698940967002606387664035280243187567042648245638795426996178933397807594316591335101629142103573747499229265066177654468659910199476226)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [11285538328209528846395558184996720325342171680,39994558975562005877283,110875611684,101211935269,3733769827966429944173468783142,3426771580326703399563829252648,295005647204108173386060329,3367337155829698741366789116458,3367453216250228667713392874027,3050424501049752422387882267209,50221473232315928739829695530568212814998757711131109250339403,101211345485,696978715322273213097510593123601095463503,115708039767,28383391822681348523426161862752809492078298279534397625420093171314889397,30506011840789780536686218076000950,3050500671640547503446277362359,33059466041336783442616,28383391822681349209999131408983552526389261505638075520444161861845160665,28072112786036354249226904232858330,376077810602734,305890847827435921559163655,34805872774448708829977391659815688,18287308045498441775016850191871039664389952272,422945496777912217527615001930873996733952780627152229512059458492,111413072829,101211870142,696978715322273232442685178464663237694400,696978715322273232442242402471338898133954,302259497341747723753034691,95841588165,658863766345693713197981289656494737462217,29370137468563741377268976310457290,305895130336658291125097419,389271950136268,3188915816285049805,2535598624693243963167122985938,382673269658579,170160413096382637824875289554914743254,297430878387738208871060440,114632070105,91546620890,3367337155829752786761340818395,27586236284704917776204965656269790,228897911657997143443588417711915155327941453964485841374058582059564105896948,416362875235621222828735990115887306190900211115792518919662212095]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 142695265685021102644392792690398032290307862437777371583238763333584616166841483084471370185017939116289240988481429165086308803572350684227451032613154519360222455882065037568602112733192879284335068506024584574841369297573430820322282358679999588372782636809737082446779498233244347309855111336944591555492962500947341057553246513088510965356659158132670589929844439654438618512987886066365455519571413350137437297970689046117801094020452858707022504308516458399483762055927818023495256778461434335115528900037769100151894016741901282902205502142342431336188873592887348287615460364553019306833482324060192405099603738515166326123777556227827247659888856960306055391178089337428520604074524532795424354257673776045493391513058705987814001068204714510641198119168948129367804669744286734841405744440880927351564973538769733613994635499108704903453277180755535342777202778403814473364218666381201223084389649683891140336369386851066804367418641163485594320376581025276851427048080652486652778707193482626705211732114249396448715271368276081254902667657002175686469920913837392487480317227887497385467589719589771972287073909875832949097047972381618075259487981746339154157382029566112005905123784245485920128613800950633408538941870122031731787881798066704991121504541763619797703475928848859020507379788631314415882086075930933528243470700231830835722281172619960302888803059707505319366541488327658336711499242717211673035594875788688798798426618756192083049516043198944903576876939424238318760741097568385116399290103246809362641027054528917188496576178690195722291019896311367193141729012527181551338573706609003508068660762781633755200235181811095793384279927807567851727608276786137477706284970228301563364936148969228001924958343011192599644460648639361411050102361185085587990001805185952415319700338288415907510841642086917291862016049377773959277200949136285357170947448405185447841040399065253181979699067933066267107180052094845839693360199760450498295999644188892010714684641162544109896717020189154328431433386506848840939813042420686156106042243407423733160916250822137026335614802462274953565290446165016911012439193257999972861159127233476331984558726059146967824569484187809492039119468293200517567861096781266229874570540515538240094673750773248270798910970915948500688199656960845225832580452758306582246088490836679029743348736200334646257882431180344639013604175838086653850903039591991917275327831465259553605081571487594556752370852465723437515325452664094646036755689919651643021503409000481170965297681679570904046446916799990485728915785678891835137590920035952516478330954552019433652914303589027299169107127967473395555197508008395381477099934897267988372142834258658612654287081430210587831045465112102459447555395184208679694868038936991952716901720919286614430866309633357227326751028889117326463766109358589)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3367343204000643734258934486113,3367453216988530785022095529058,50825546362264693787922013634916953389663159322204631466939618,33060546916242468639971,112483800314,82955900155,3060299007143878265346250642684,631625222361400860412625312357990850499837,631625224876459272601130316808526462850303,37044485240394988852499,3367337155682124784374502790427,4120010748181735229525384238438,11285489327549098226121670337154777716408358325,275159607235239617199951386381386388921,309521168916921917546141131,27941248603535069451945838983293118995495704201120763380477558216544884172,93547390300283407346202012625835242911329256642039,6277859095043515391716502863883270270546208002212323300860,1393963412981437612425585089053324438181375]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2965720190447532052327966050859198781948155538055790322805323393440810126104857620632712105820246679137621721998291587530382053906148359757496313778737403596087954027077407756153785963562014024292096274878341463046650695362066810061965609724630667134587809084304701313609619482109064674814680443426129161424116037658357300878534284983426755356896199116430832748849530058162636336931027194719922385985996294981588318422285396081748100339452347448348431578562865731880055175769853568803793030011141593717061459415682940297428978928204240178269506014764399707719163548889464385679384647531298460878373021238527114027730104279214063151565963904549973952304739735005289383909270974075913418619778829556269290825943817234694017975425848167991789919727926718652226892765338289144432074476274771923078907158908192494682668951723382328010639854670530778730274685452251241954097367646443658383507773309456766251984662161949790413850512092113904575813264236333639138253305234382055324566414703259638222143843698741032551632179675763902731182400495866371201504336241278982454996512683625856681242233103958969583391558764212693087371554510131782695558633403334676548277144602146653387688540504961996100176589955551565889004295784134813508996895560854140762755439046200950294182570442722941901819718301975472439296576063165257051896684442180867294259781265746212954902640271774134336413336212519711128547699466027791100039543557801565637337923564048482006527891448731721689211533846536965798147377160297378975619729352797568995686136717536194635300237300561944099753898598732144570930364106520816622313790126292870449774417074421898531439043325000509223959125235303681337241814934626511347332486083009468218005438723698642858100012310797531698069091501761447713743276085865213078828799896490863525654741731604891964331195040808044599492622180664480289344051523397561149975918084563037198418149111033011647055841562943545049303330110914519263100117647323062601946498946436584379308689633764433800710167504852636842742780468873553002423277700816803174528623279821923639669213204834075320414460570697684913356807028802440564010899433994646345617405925330089036607064326982448878753238079961455406837404015738888632848402303030749666550546428833440510522977330910274654168045520785620230490136501904830754500266503989612582252169087373037621196597897657936873509282150273710740065682997886322645536151551867324312723902428611094518184554664011692256638606454604054687514297280043445757547984029801040324522187670369929829692000321220685424154323157680050622764679773398078332320476977987640456261556017345587700093135019681231342727299953718868199334916630926029933989458006410795800049616321863435340715253438277995416063297042435595444122881267175645526037492380155261534421910188667971117786989248)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2535604669322342036312996517378,11419359132954730785155869614715294784940840628,3297006606999295669,9220600771409246614411905397070417508953457531567163446967,28042366043830084114128,116242683601,30019174585553181907322048366581458,757349060947757231666553532143085790665403144952780751,113023031248,95841327057,249905248999749882156587609855086532573,29370187000672422627866527957063660,240600571909508486167482597028780218349,110875744246,4732914998409767582680432723450757971197304058466425575418,27610180453525945923285738921114948977116056695870762735637589731486930943]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 241868702288112683096933005480332022942021971632910621749840226790740835861973283236803689771709909535301209301988596031367479930620083642731076851253428828168065022270804300393722472602146887738058484702536604953760450727522917703537576494282328763327790369205237596876069214233468683747830692031600591030353796671983567188176262121277368257252941743379933536784324504078239810742234463340213596886894167585368573575634313703720078682916189526903979426071848033408933863415852235228183882097281778586803876516089441264383030759003462748070437470863555024489590923426950326762702945899457033775277680679852481453287254870605857859628073987251781847012018388268149006141223727377878645557520619731903153764947060610637247081693606767657014632976069017264809341233437693702648814968681860532081293520008650108278624624163306820792404287432318715805896654714557796482269580249906064917943408850324480649613864938550605697455425239031091543583439693321865956620338978559942956037246278073860841180820524155691771975242953409947487509859584898931914966024191504923810604241168218117277456106843250944474187722759571262479801873392487281407490254288375764861281260799112090747507643204537315420779896986886198112397539451408924418902631148246819183800044468551862211197843650452824586399536221337871830405959633111847124235289960809541764217844916377387521248575866453045262540241535744408134933572049858147965181533307444070977591207411830268215215566422145321757176369694397409098384007732615782712305713566836826395755321654855863782387157293157523740582614508652542395600288918327350823744535681217659525277867371387664440257124163007292295330874222045215019371822609663569134088144640488040888433352763883859775588410099863235161729979907220517798620550567155889116466443087352139662827933523459936916964801272952896198536622846827605252677480006641552021069138114955445373448527339234001805127766319672331255490222770340116747364468038727881555498213316893736783415501073892439648940828144223899013454550762897942096257146653376306568199108505410334540002688494143483494142896524055793827126119835175433656150277184863557554554917975036674865483022428460196161907844888643600891893719240882465741572951645598140888378139566553091312073480264608124718188451737498697973413264932404668501074161060289952978608334447839975945632010255304418688676073342711868210011318136200308468449972823250720010088141509980986183827490795755365435739004521777962505367556261457142402569234916024980096357677802729304240003493199444634603997096436119572151380053394692446504664537732063344096723706719598562779292583678440497059554556530535819902943956713658713587790166028271350033762323092198326257349415487106653348859054800211075924851729333261976578134555081313497)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37044485240394989377645,4268572015819476077871829358702,3060342537476944929570284116079,295010370147111172987033712,295010370147111142921771121,1911609144309572045046792853660,3733767409819642805337719970082,4060590835221856577763650640163,11285227987367827169078083349825682733993466187,101211412813,3387157498479257399412772247887,36159041524856930900389,92448587672517905919009477354503402241937061616071,3545613823508074340164679440841,10385792185696870062278184732498399,3585227905355520340315736447456,19228992101159451618841958970333668,114096839143,422945496630639982623683784759043251737607835292491864461194205695]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1150471938309410943925673601350729716462762308612567453778716275110841582287003225941514096588914512502906578456606012660433965734069219571990109337089920535581835489255076799803514725195179213224723665036670403600503368999119740492056094357327327800208042741788263988226244949717540396787001181329197996445873707936933452583415844388205861062380043729626961360316174207841925237073522804118285628439154773217337787135698354966822814666348898459085715109927374749758971163413444536129468740830307088701299244086883170038763810866577596526987912593072789364515469725776506724829785825577919966462887803580419286905122758378315421504546177756839599660163202382218728610600956642653949270191878740044946688920346980147031834687671683970345568954575980234212412450177332094733116042316403034564502182109266982132237654718428911660360824531980819965556164540716657596342519218291336174231684734518279003738833289014270723850242001461644869010106352540619066053707096093615410199116998469850071487332558092265761946267031682900149398108758619162804037412416825958085956006793870362309592636082328603216596233719604891253275180913200527282828907119236436624078181082958136250962784575123647245614657229882377796253387034458929930657371003891502359486104355845806392138399555478148227681342156802842987296260314654345500595259447432503162773197501366348463577241965154045851132680924901648132937344156086109649694745033381709129406985609928741007040745809867018226943338245724836904230886920266698768386349481043194440663561313494918014008012385132401505269091886876487920598993924444978922642336549552463962370281218918299267475504743369868109171139286263099508794795960918099700924211850842899172414349703535072945682096815539156513987857412171940142053979107690655927016226022683828297224639182281075015593603200645601306133948601023484572831536244961967547902334160633447109480353548578069773411413041419129605845105169118708836522571334043197621402398085209597207361941905412051604172912611045149383163817908560042144473366225903040320252487682983140427916987449356429994362077771293927613308543501598962910560274223852288640873310961677429727894160212782334237668474797318143082421826151966432703254274659875011360749407270967402532484749897589660613288617712431139764795951647668661718834135296756820434929159387561078958257030627994927847124661283555114587328246832609596076557302746307700023386253263300422891026548753831596806294165107147515582926493241753774181816688259481884619558523379044872281093367421663498195897225044573828315936070383822975773250894634804994263722137449240063046737947007616872737243149193817866445288124415513034653622994795283562340775678903756688324754785991179439399867587292641433433455581238735420699465098643981401622952369974554201772838808722603840636205)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4143687735260191264,1377591307051736689581859119333693878868604,3050435381382128954050454624894,264782796933714012697696895,3773381483992360453135567821440,3525793483219680904740856797826,105504938627,3723878398533872699523302988421,2436545287220325404174139562630,34093060229596624231049,3723878398533872666546276145802,30506893365324092436534244784478861,11285543722875913647634332264822911289283713697,37340479921271341324963,101210299045,305890702469599640033041063,25475914821028758782506226741484200,208698694213905068794435156147077814953,25475766248881231423045769121143467,664309614093431890942956027648264696371884,664309614093431890942956027652663548189357,309522350427382521453517487,4090301396164705704361229621937,33507749037381269292302967672216242,110874172083,309521907308831910357998265,37783526084392492178107,37339615005799291263679,302264220284781517201021632,302264220284744117965888193,111410911938,92448364561596149934336019034319803643020417211078,420059349457607,35422054577399292467912,560817235499721,3837530919917460171,32912918909462147308236,2505894115906268958720464132814,22717497187232710561607077348383440,110876400337,111411239634,295010370147117765495495379,111413271252,37634726994360536996566,233349397187904783784352473,106578549466,28485069856414278294235,309522350535468912777796316,3327733957856800478182537337565,302259497341767517918272222,86177913567,111950076640,111947455201,302259054493789160862653156,37634654943363300268776,367532487355760606463662825,1377591306646068690468197144770350467160815,3763491271455589190032745700081,27009294301716199447282,27009078087144321030907,3327733957856566284404843780861,37044539281387735948030,577746220416337532696017906875058831665189976328280836,32322497081878637583109,20284737199339529108391023922518792,113023687437,3441161381789244174,3629329610599962057964665417614353351086132851028168711106,3367303305168825683815955045316,36896965337597373914053,309522350535433726526888902,3927268625224670153,3724023470665280180544914332618,30507289554499599320766981722610636,3437804614369959755424838211358154821202052038093170546692182333856747,230707162715279860194773850373448770159943042400636127757712659165953120410622,2416724951802412886763663662079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 42432568965306527911436652755447858617744436187483372971716353642917354790831764263682698369675737340573953396514862519805209088100693034553724684995992094654835782262692869964615531458026029983738973841640215178562958057967746089661290964995519508602956764883098348115638085281941946186887480323916395624923829542448121056712459024224959318866482465815697350382374133824974661171096703642593022571613647094055443420681365100828926945093958356361748638015287055832639805843068112172250207405231138261689533836405951490135060888239070105229070785354930725047786254313540290049555660824015935476729633812785811218978935982180768611500608172849295992751284073937296944241711508206622619683359531288749867759000397765252652560157199382932251900539220393525502751790706842615923788345484625994868395238139242174364741709722228341258480015979528664902945421703327891890677710073732291807896426451796258285080332884567549906378707594026029689383701777112183671908108891256779720883635994807060092761239106015095580016205482032212975732517969561735971721740740939095086201717786665414913880692942611354622490572811388828123505306635211692257889699225139749294633260088087257687455056247250953061941719942692461697137711042489439135015024893903586876620672992812011701278675985966710924365959575087508485814195191088059234063632116072452416034738768051035062471799814145486927135447788331150494629961503969971133121190935596627619709479289313070026942453263315611668477904900387317344843749831426068014503881437304034619803864234293280677369814107501333700928678477838101965458091297767706994626691078020652780512883791709927824326984427151399106870530119155137106515680177681935304840394687610686365876323458571033185449073610291170306741685558665814568936061401850632345476704558884996385887655652566475279012926115051802107672107936069460517626311098459702076245103538943780470499799544116908653941495880653216169672085223668158708782357672384589277399431316371824795246452808455799408065170403735727786221301305582928608258343358270750396336548115461860014525927191599736820756281451681512190517310578232757452362500258045101418341539973336709436700368344161829710324713639788801540074057099718853409431608562316153859440049587760130139960406395984095853927444842835293428143534454291796215368280926118954783860052411141930354855279902392415765934210967487844011553501616876842137373012163957452590859146036544744047995162930481300629615537294022967578750557049099932151697060771987601905001825393726234555431270457888969241148366709440035158282279893771710821328816148358666005258782415931645080702222456709436454567111925670412031750818600604269401061493371391166920842595196049720042644727888488210382724822121980363795533246410230054275629660632738857209990255518561641238133249404387437789627121110252071137009889646558888964358678626979123273961067459402963126259862925000077096683704668511349590811616333082398544097123371211823414340330823406962604525670536677687818198364687653166127775684405584512309844084527101)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [560802744474705,4486097646648499282,3525793483219752962342142483539,3377247933536326666019334069333,20771623995149945858724748496477270,3525793483219680904748104555609,30507289556917450959996240072023131,101210037341,102286269534,302259202175839138057362529,170161387176995478397756489813611289698,4630256836665089123,3297006606997462116,30505982130228837687531035611110502,103895571559,538817878301800,116241898601,115169991786,309521907741522755330186347,2535534551182082530048075472001,301050571450086498612485263,2047306887022579688490851536068315897928898,525612465724611,525617834433732,4558128831200369862,372358007887384040822152392,36306561434251078343884,114096774349,54080333490670025000703295862630112534668857482492,3545602941552330284612256472317,36749283289817326230783,309513495017344054816709892,1399409255779554689429230941960204286827786,3477168186423909643,2535534551182082530048612277518,3525793482629385094389398904079,348189674241891351000784144,302264220284761710151933201,3377247929994119442909709016340,112484326677,33669998410690168264532963104169239,249904681062567996982391918669844487448,848835325664537,20771693295610087078066965257559333,556420262862118,2971262836539134603908104985895,309522350535433719812594984,36306507316255201631535,297423793991242611088366896,398071260978481,114094939442,3981525156077116723,3367343199720872966578720349492,290176290326257328072138037,27585225975720745908779084602285366,4558058453864947000,309521760131561170316041530,110874041659,218840516050538265782885694,112484982079,279289906678977981116521793,308312833230977064569085250,308312833230972658197929283,36305462417371856411972,135413860265539705246784837,398071261109574,547623098326343,295005647258153567937764680,57260711428554146192713,420058275716426,10385792149421420763507960182349135,305893211082438744531443025,424462761401682,305894539626554149828205909,23041728543638316726492927288286550,13203435082390792851375294402663655906135383385,170161711675737259902396982686874738012,2535609513881102505116381748580,96378527077,3060334074553449714211733904742,80427868042682279378929997840485326186,106577567084,39993838276458336886126,11062476457633725568531734333339169936258506099,57997752392816078757236,237952743860952050345676086492501515639,309522645737406291200908667,309522350427345136446741885,29045579300823467150449069700455806,79795893108940175497633154,742358071270829260181144402762180099226118808100183486,87786888640,680641836449023830330331105963424449437121,28042438110221288938948,16950395791974489254134321001529378513285422534,138852424307416091686548127681707782687872734076359,3367348039703904180576147086793,30830530399284500837716260341849546,58588048203174784409036,257531455787389685208325581,138851130853304876067664985190708998649013546687953,37783526016220892437972,2535609512847130060672430939609,3545602941995106187784695782875,1949307559597129923700308479763719740759523,3525793483219752968948070620644,862029465198053,317619343625606686644185387757715051657993453631768294296711208445,33994556545780590095817016351530495]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 17488066306486827800212480055122358027956769386893868958172020848779224092237290997024402554961518887637380028255179451968476505925568938299948577810540648210883365644401591030691772280002866564307908963873768434693611248392803324714298054054065085344947096623037513695064993014815339294833405633122832431463363529058861288963222279487902924368167304110141372229132890848378548739183885457198255591339504696185405893413099739339518039518523293114671863646251303834057303255319684274535541376121557768044417815321670954801508512312819628485991083474635809035693598382117906044174298889723100803039945858492416132862301518444545794830505272741478949412341966121155251260128953366819201281137473645833658234746558435177836490098932687716172463758407123223678798764694464950168115386038943699008529865535026962048122167117391592650289644640396672214731955772394341782527857241090228998954195205176070377624803476594798681008032703033642189990070451330346805524178924070812394422981712647917091250148848684871823850068361248645899960703018888346641260262123076766037491256436542408310517663219887221308244806556073677106208498862148957682657204109440914798170873134344390848273855939030227762986945659262143657434565472812380219297416224831765536337127600777901451634095985603086462857284407397560645315617887232118550551506035434839224469243075781438305151873203331959668210035421470350283618228126085040214060439369086449048126003977904189370456366692535368311055954822280275570847618699516538478604851790114639511696939934431855955093327783564997402555922227678265468213726748988697820357039794327061913155056889941183465869296239537631799481892171251317674680730734758018413705446870421804181874840605361353611242372240374438734175013537583647389729660693811546585089657678217579980373599147112848129019027670298639326680163220574481657586656707159472455497441127101843640769978403907716977089856862398848363477232807461335571495983418522221804060111719991264095778048321027868034094731647401467186830694141157270954595342987653267598018248097038395217121315203467625916584623499497500178595779170502752659536947916209200452012908213889965784243250104330059570294674743853423664080303123434065742802358576871052074017931238338853292432771009095903963519221407756208278425112805529660273803395456669226346687433226695994250212381359256261037858975293460387481068709992887681944506041737991317621478565090479098237689806264666440880891744989983444880118395441041628653518170642387768136591657641805553107163223500064019101022746859963456486162768425079192814085454304141462603797479965792473911523074561356913339876020343313967614055301399446167075403158234318808945363702915182143783434799121203691064741811927463716805650986497000521635722281182503840076092580461064683895249325538226889059353146573827320854072297918335618173401992845060043385862021941403724298269110906742793890571356849739356267104839191485460936585349310847346328725039698014466205821251971161044996077620667878588496553825162558123447152954988151144959713395541989598690760600112052526848020414392785145500164727925248738418535513956279540692892389280907045432000321616634095219735175073910686395663083370276590208273)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30830530399284500837716260341849644,85639798333,628659075063932767359349443178804503524658025533393221533213597258,3545613823950796195718042426956,204716771243082480899962564120666578511,2535609505025602478228135157357,3723869935315031414004725882479,6081397319849875041390771219868793198576862251043822804732,3733767402735228284338795323133,420060960071422,3585360887933799914052468940543,264782796933714012693470976,2505892902848324621792047931147,37931063907024174620430,170161711170597271531782439770377953039,101210365713,20771406056040140319321290149994260,3723878398533908723922275442453,170161711735139033661652505464700411674,20771406056040140319319091126738718,1393964742534258987936692394651049270189862,110875221799,81092319711976897402439021695725084459,1393964740424858685848497631381590712786732,305895277316179710721007409,3060318349957280364977865236275,105505988404,70525616890716836489732219644941640524434829352761,309517922289964942516789050,111409930043,389273023881020,2535534551182082501458357329725,4161697735454433086,416362473599282662339858020934887270784912614006677267345860108111,9087470332275108326302838331416402,9087519874057114649233279112322901,305886717540351599906889559,3819318589715685208,309522350535418326652198749,3733774664850516185190281846623,6081397319850633299403934947427783000228606334361158787003,112486948796,3763604910925408868345191473085,9087470327435567746765828206796734,418007977249159964024525710561187678110789480467005564583848681442,5709671416650001083388925663251722262526173156,9087579295179885899371973786410982,3733781919438559667069225148391,696981374102832885620882680437318565535723,5082351488641749982076745728446063035017305631276276931154243395788799]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 385878000072000827073307022991986996672460147474804932925318816197774728151295843995752477861728919647479087347912552677189831693624596937745528416879944692511936066885533893249747821305291745930692785961785594861110385674424820218016353946233456115004888090894780148436348571972827791939545596821958412474463475932009736767286675078096703706652106891742990500243313197138066367459266984358194994277691072989633439131567288839307524941228351816567537722477842455537060091333428784338202846671306049676741828969720995192381318799125561681552541948180249195891541819702983240061679838705536617250843128947017381973887369795309153053179638974477551138804058767621060200289803655455392395157658590935542358977737744819162194797275403151985592237356432635178963674086123945412002938095054307999838215872442869105758227686264169606647562633867483339101017132337781482534506596067474300138621591579133307198719092073088347756728986033750764789305031726556364966684016105487634826444142692939802767845655475906195629827323872526728206106154190306556990728693826183160103604105510943343857076815137210084909947925024891665091874705171533023118664420579233754179891595868351581513986162461026662085390151638576685919397391382698771459679061876606319748474359179835774510787227368414539255941898537184152866412373735648667289805871054025629611526922618871255267550305289309992945412086580437830656079303642530171533087719846136451439983938817009392063874102477059539086964997469595982754432535709003609605860018225696481250148115128737947017998865859488613195759940248819283586806122382148058721220830115296662849517003291225911101933215484762811578907177134627341213377384647431263922517874547584328256966602801767350318622614837656165466799017209397141993459235969499090427226508051553848016027795768863529798354091790651541613046625723350993996005160461819840845401384289890864598223022092628500636279171103155153221512608029994945364376531801562478920842439855944359437917462248015885047221228757282395006799450770287886717865189761180168129173374646935108851428678950036007644663804016058161091153295166588645164608262141874641020183512926949223279564665533205466400850985310024264362234982597257568663648127515775953262930592339327015418551173984768649619872975949990057281834214000908970118363982663928868060055294529486283696790897884002101282376405849401243097494223481377475920416438468956485228083377109028949988953068228473812829544381428211520224883496839757723198940111399084435610336539870680611254091720529687186076292296126475606165145410007749914280134073924136011820594524422003254157377321776556347859849446106511114898328253702443722085620105437986841487762709174673147789439582158088250923272466533102782011564366085046161740301239692589244335338007918605735984524565204135451053816705639617602283176592513330431652804754277711652303529870496221321885725111854639574501291552317671869437)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30830530399284500837738250574929934,1677039790023193112828861987516553131499537,37634835091749662826559,115708174400,3369068596664082498,30830500677841159126293611994325060,30830500685095894923902849618714693,30830500677841011570355420827918406,3065344316451781995058336578061283150234837660188765462608,2525699947904505646831986745432,295010370093067964573851738,525614076338267,658865096222726593342039800743729032372318,6081505074905922505314720656817608053536449667963906924687,112486359184,28485069869609223135377,3477185776999669906,102284238995,3733767402735228284338795847828,48110946230605109764245,1137534238570651316133666465082619741570524432464519324,309522645611279106643566750,742358071270736699388521877425389794748152130254381266,525611391983827,309522645611279106643828950,696982703249669319144240344297030652993753,85080896392779477768539481639159111899,309522645737445866371555550,81092319711976897402439021702167830767,295005647204097173703237872,15879459168676624240752039384354393350372499700,1109316390876112628080234275061,3595125380450553594401579934068,92451174891079184123142082391381449473041653211570,20528264722758957848257424201523637,6277859095046013363741508999081319415199704062854213575128,6106180672852127193817949692836928124521722771010924225000,3410844677747447078214901731734180895285616457494330743678706222277110,15543226268593509438958762962796102419056985689768150248461112312739802662530809766399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 646213614875577604924539727989979585539589029957005574290883982421064681113640111307272604118988730613631542446435302019029463432720714790926373358540148989704837085835049213942609210099755629599916336402997011869088952137761583281526010880054452084971412385429311140715535658047656205997953976631703109912133046171971047810725002845412982360552513517921256015652303438944101501253159677987334686411303943585732443161812391216562629614687480718032339951736147023218419190090173469829788707856070240824378337875276199548312587233603378427734070712370828508546529963234609153755429597516540845425160788717229224357455200169996853830009444287421499775224843707795233747077301568904280385944454781484072424923048542827301775988345527411948479991050802487219804232907901919902433043114348827122754128392091200144259261179632252033591300070798421945481336069737315330650240845903692800169619672336509610764418605463574655966821674882312295453789280353348086776634315308815470034329042413182822115552870443243975628178493179401743689785758576548505900533049625183025849624012126399914389443618662427784531137465260922721558242554810751989253657644446156420490201624537716555114124234204115398156278440234677972557506476022873431208500609089520527729654013797446510009882016703703622554369561701576398395354813591330807707462174148042392781281649205462124534520395567905213404512814649682333140947685681667474387876523453509230599119957972390960256603498643476481799131888246649286234982899691606887927008356753608234020512316277433421438989265101094747327046051698037319082929254239417913699386165524998958054046231668727254543219947195812037429011079515280161364373839825563513568590357128908237863953196304855225620435869423816142769543078532693230670085134718268424852384563304767887206835247749306767767419954608416562077359307068215460231941148360564961421804125241675993843336202838003309796814588251779845082498014908426961356214198265336201160175924941685969754332185790075692472496466725356904898249718261463147051955901573239657899858973945753043198388792694441902241455345964611070525979241653905178248605263592156210007815485506400027476826239743947396553348031262469398585397826373772267495107236073107656435285680184514389748025192837541147458970048950708081938501044428390938751982767859672931947146408646046965887724828969030423058383643879726371364597540114676644914449962458200064875288320433889963719898898581100646619231863096804485646095140331159666453552765622193678749824463890896627334593466278891079381900447443015063692553090932919360720395896325937793072480134212071497060771429567117636465679784341950167086173662431343997655120767961957240977681048101139373425185566458907099923806051753773350904188398959615705343361618527033290907101902347263370464212369147783796278899350393153723915489903507231978886886480770153600316479997)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [309513052259448690256650790,92451085355980138508966829667443288070144849257006,280497946928769688545796655,691534861903029220467111759399973951251050,163514516882745764719829533313758601837,28042438072833595482734,50824148558699377120440903846342995922943743148533836663399039,27451980106500565475969,35126762484450406376067,113023492783,99600933552,3436669055422024919214492033713,33507749037381269292298569625707187,280497946928769681029604020,280497946748621297888273188,309522645683396065987633958,261155133526670056931205928,757337003157786814218355002232633676404795418835067779,305890849899091750149596036,28072063234584859884795290085925765,227305210901715207918887816,125837957720813886606358540356005512574417298121298756574035767740151123661869608237704112,295005647204097169408271287,2525703566121648261446986212285,4558128830395032511,35274444596012597584843,1393966071762383539171636448346971627824079,6253339143735984220025916811075185794560986035762104280040,20771663547568311732479262788133867,222465965343991384744141804,50824025947076178348186210927861240061306157864776237518332927]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 52646512344615464083355980179739060479779904717979153836716580895831865723193675644593160742719854530178383140690280013461387593257135965136863495644405296392194752669361947950193437411778667236254378626224689280626802605021717575178680246264936414800389762546031607874815071202706048694264059858911052718360759864566067368066370099573713947771157293244673732103417743841597537982307889479356870631067053111759491686841661160096571076882698985089772379975226366649346859917770721014484869887052379160728514770271055774200299167978489988198576351144018448935958318083669274456482041656635286860762639188681077131809899678725176237447969285336526709948739887598243927918833756006775220122106225794254563108254806998603886436585636463640517162672482162957880825234527535553844534553905492632117849181796859024515450821845626938549683946080031688094742977570625448606295145777882390282796657501717646481100119867672872324298409983795466666699108923914712031943247724914835529952627177379418301547486581257951598036578654136621199547185795781427442107456115912104799754356111963592754924085085703346827691378394357499708273152272032187860121796686574430400063677805386868088363488933247096988824436225336297347847160674098398355625746857819464479098350053902841616875269600279560489317613483072350180289706139651450795094089953458162138993012663643380770093899781452470402718388684738471634194612627643656937609514464411515678353453177711970121560591775094955477419624225241518814455066429034004364661891042747541309513933634378543357062706749219960335979676387849902759355634259793349483872735654341944659743960082926326205289969424062902875356298618267064819114615762183865619487690100204578348089829793535383567164171464422265185612649387810954875340091792972457266698727466332035988233141657237945278325546658822840497394675625206548676454397974240527171552013911383821325535204750219682352071401948642810181578697183281538022786109078813900811497730268239019671879596021596197646628703873824849412993797096526192278384256684881460426411575939429969997081636494788343050730719956480660604784344639263667790551544270775361476643709966114221595651319840056194969939067285947041173028246084891607003364772541658411898136376676203975102903758493217630388569868614363397242085053730865230594213300599860191809511423531064940968282479718115265989189359032201693251960626999580557033572838961089003145466023205176992119655879091951302527937522774289639441799825832958579234769828879350000083398666692819043769937866460010503735795355320134344629463441625191430501000668687600528925085234115651137677740855124624982130914515947098192532390714948423522183303502041494333953983604318865466660256821950719189155043430107085569353179082471875665960707557521967584519653243695759366883481880425165578198413556485501131863631464866498654351812080954452533005084959270036481930938266503090900)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [30019174585553181871258062949000199,3367459260879326734260854465544,20771693258129254581605860367639590,1393966072005901155444564480752176604128305,3724005335744968292979558851634,757338830213266662024601417048037387908351422255506505,309522645683396070820258891,4558172851124184147,297430878405752597983208532,2436553755013400604274502837334,92448364643263918644398357582383217042749695894668,3332778084201669775,309513495017344050518041744,29045609021056702000208238735565969,44215688104092760496678749343361496799707040720020,5397422868256738511929983410149545717218878614,170161711735139033661652514264283620503,1393966071762383539171636484377970086585498,93547479530516037246098150981759872784423457760414,37487819673485448160529,28073360749284775701188080749585709,309513052259431098070607150,4485992062123255088,24339961183164980600140794237691185,27747594231172838625596443376526643,170159115022168004117679893565305267680,10571217535711613232226671293567623040297215457,61873318823668231261613144744001364059146974411432626496644582,757359659243108338889282290319780007088763810165466610,4485992089235236339,27747505066844438047993996780545525,11285538328206689041655998465495228331951302135,3763492480381408776066027922936,36896965337597374440954,34536448719079703422460,30019174585550968207919423057208830,30019174585551263409874401182164479]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 17151315421645023651807540656670749691896925899247707384977808780572037796512213069470332059588216555458187161357247764725391217257542391169113634945227006937538521654168220829212617934979698307204393472403022828350720340515521661238896684983151916034352402971979833152621935884411700811700864093848064662401136564653330896557081093410097111652101861374178125061782003396206349481117415842397574911153333400448974935399034527610801663362105735297846741021570030364629088286603646147420712790985482019335836005276308218227523214775536021322867034503097221917046772217992240391562859931458942269298195079492953304361323206764553992410217554845114953886448661196585765933223357206976635096810447134005401016312937319528843720263809688646761299812687734378207931229267273664121258668414919416254253422528110124731293698711783884644440148801231358252768083406631998022281290099896464884930835273055763065792927103743487569693934778714480576686861623994962994440374693525443650830839077891906853553211503932183177459136117194716590145767821073766871217869010567690352121252220427360112570282535310481848332636393682835615631815793749742737701725105622674949645218250649455473780198726982816059000594790708299329308857397548762898631707470285158470116527393839544192414108592798802002987072396856531837147423034209383089788150504203382335956105984138637891852386896550171073015808586601759280216823516921553102960255604583279349153857144588196531582161478122719217938842127816221074675641820666881583348771939698748634064983339166874228464310471544212710388007166266917165527029715685565369286393045234762493079610581893967883217713707568428565572474906020788753042953594983762308084527623637138790290791134734615185337188046121783266012219880089027836540415402788957028642015496206591471752195389241729667592014710146139607768226949887904158544719169991828765465301578952676755652380050922747008418285342486617011955467310805832650678871582226099562954331445333325153356597052893462078951456607425347328489295277722467646926833217743319401217364399711362662929358048702044995288425936082410191235951619682410461411825152317267419651991566000757588033887040078340536836520857279099766816915090697515245397862095746479853101628245289977991505970393185302556925917539824600211384968057399841709995737123108869694849865158829576677617701923765598280622013354816406365190394478866889971313075380518969706325367309972755007425273485696096226433491294078706953946738987846844598808393988529904657065162525748966881763548384462602110946543872446146746312140968965101475892243244294755205868626353874851573515905971340572765380566176795092652360935523644103518964040116613994675997665930439772915750043896872400535734008483454269139714324323908203995422164338570362457191291958899720264657302295761582094355710293757014909271630488643888485319915554716349172480617273750565807253824525973881375973571639525664374781)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309521907741557939702277632,279289906697023172663092737,19960188889175517412317796097074692,29370187000672274981851935727330822,110339466816,102285157953,46408252814086013042141997032223348546796062975555,3350957415630349892,102285616709,2436545286334863663240039081554,240610632945336339685722003587032589910,93181881091957907836548401858182792016517165885120,302263924956694953518245634,50021635792834929806015083355536740517455587116720217973008257,68086389986933726063482633126135369264307544927168188623544152488932872109527937253175674793853102065,27499887400578324657798960786265829522678214759216311670250336739027724287]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 666863460347956590771499991045286489177319592557565900715337517274768684508902699895871566912973079016121536066844994438014675317238178362201420866192512961993399979760865438152768288047160667711525598186345730347599253563500953805600437226667248040506600283584758986429962002181536893819220702271319037319118780235063556722808412066610802970900051985080926146876474851315504398380392013026143809129289567385302245877247076531155090294608470253410873682381649085179403480618303036242439111519086534048196386741938524843318361783342387517156124677979348527621407060863995410811755388695125979910457772657837614608341726897998405315803489624492746363821562410329670969894181769239658779728660953809964941284926335887234245127037771468688180186624844388744161382884406093628908840876886284771007737481240358134824413132559140835034536482376376031417460903168022494323956382900160795321358487452430183353720967225118596923994445070616324686792378377685858180711291925700304092932403825942285445684575629937039364800129385463707060871288572222424696444986159865845946396441343947073102708253746999267835163801589157605227045634634060468894918614049247029215265577741589902674616908101024337161303965119193196094092177289390211213444690531330072861519286654641710294321343138787319054846880013724862947992771615189130743028006363281087297532882273472965339021454567976234355718723945137078520895104198464879870382893159840496684583509647294680130586280580657306274049655658164638533543797203878857103893894423446857242910218946961015105124999114234694493260850643274430804518300819965829116805018690126722537536812675943399371370031022279454094473467724234400293624366587495830956230598216157141204550374237777936743941208340717342888988289053250971512663899356185368667796230230859502557447271914145952054362684955537093092175307944354269371633696677686129195815823384284317672617766739374893989602529298201902169939837722745555107813603882290170283179999909901877745800014572960054957271985907565644395783663379847870566414000497335177790920792381964754523307103223450231018426774371261958063501279500750642312623618869079020818342278451237023535010063968347825439886846888270364359868864657241731487834769712210239488368093501805885416426568221194071370705439247064120019911881085529167404415859166024381497342669825201595376224790626357372395725268636593508301253197348718505380757355734033334179958225816950285307906787763680679967023866563537411929765291545121772519768331521849582251081408369191101389488260936698666521939401740722418279474368778274167690795448626789832967182828356241435512334255018780782726022320303137013558631970231958391369824147343167981741770345819366329247764830811968506946929256362914615475288366810847863332028109462310868949123304181767208154790586025133281591881784888706900386267134)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [50020385267490828623763061222927548825298798772428095773124630,10466981253694809837531898367780889,308312390509119294735067162,2232417835927724214926743014676344560658609,311036721445884358315744677791705187561994912338002282774480758986,3945494161643088078,3356811232143817290839199779464271101684020674626650921875454605306115,27451854034301254445377,11463938880508420693707590846356561712463587651,3945617310974355780,27499873879455525049483498950894513117377673255135823650899760485225114016,12083127211642584314395983835623421036791683517885505841748510597305873344187981259089727405599185,21007330830583018857313186678694358446310020902286811924435482047507920369216498870766,37930991801014845024751,1047163324561580768920111356512871778862113071721601494228657630112226882383580850794545687039]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 110188890887171581178491510317662494755897427887904072172763805630641853638254791293193148566837137088840330638569024696598489487380742586429561866690905993453745744041692918344886264243221898717835988525383783542715036101270753095576703959396995611648146980540235933230169312203366428805020630757132464403692494054815588298686436902128085360465792430091772834266495280365881933641126104830221664553176342412982376596861180802233186028180032176567106303884077275796088730634850454969352871732309214925572616878851587625145074644370034912231102087925809150349729871556793395182712322712716818276120604489929488385043809033988132028321983281514083109734326458357192074341970909816228100461496044278554104109711530984143638805837713150673510667684022268199051241618387188483573040222845594097678859010042674495697177270248255976697452576265982935803086504460294219814631767297095698129624335257859161258699959239995609207687287812931956639330185913417880618645048020159409050375356638162903861256290931961907922149289903445526911192798225392206992184448371522310910668712603505033773771717851557774888258137503265556218607435332694517408247620269253806948024023263944009262681406620786903116612735645415185794025208744133264561421396698042334854111214300679528654950900724848914694830242343307687123578305705567983237467502211354794034857108329649030195104035042713382562950540693500802222600355919392221238497728389683842326534483876916024455222658659668885438409568284505243513052911361633489117675349648499383100511684850796961017368558817716453335364428224037209645147769261752926962712177937772645573734190129010294586480198673415994454622438774927216951058764095507680343718420147720109538303574167053222274847355473477684907849265187705167733882057971253032194582985551161582462399689391961830603538185372288655850169585167739020408855533404018430588824650632804786727484588832952705419506019634084918453176752683733196728626925480757104988410891028742541955053765258634229226786930270522800744454136495513683849799604404690180169013027033308813996645305542991524490761647004153957726754166274936576064389628611115759791984063362297353043957088318964143960092492150945454806698346740403991866164552507938657795288432318532606276758054033220985110949749896945545788953143051770998254370246518135012959377625613193522069256227705405438706553555005480158317981262396012192750153165395533746132285293331598789085251176488121537747683601992409507830444533393554596432159155362055542418701945202808900872013181956930213523803576237086179720024757627326112501553755406829983139145341535049951021761164265050326646502605448401545674219109664606086658516819013702141683474019804581574398334480821903585353789204827948658643156202319245688615871159065057138123172713712376766065259835322147765269349483609139341656342525)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [302259202175828147773614808,20284687640629609219349619707816667,3387186512698982193708495612647,20609404308220521720150790431386346,631625224633317973171051116414002421967597,5174273840196140836223299506832253498824469230,37635916100797646777093,170161711735169264629589194559416740616,6106004060973001540986701809439398049962853963051092060939,29370187000672274981851931969137426,30830530401702795198825277953583892,3525799529029460675010841684758,27585315147302701476153288563501859,3801394362704341796,3289416302592263461424721634676968597728074490471304104836463508499246,3723878398533872666537954618159,37635916096400942541626,696979380179679841139998367530663976446780,2535534551182082391479542328136,377182886458144953842547213355093336465102384321702751,3585207351550533532157883100001,3060474308767771258685194939237,231612120114239082964574883570062462891015462515444343274938249530005009640311,51227354442100714985772184199218030726766365073668386319150079]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 818371024642581069791707127806896781832862830841146750198320926445852840029738645208741326823106510579898463418108167108591742748970860027083103477001789047715201436630754239242211723593662399877310168819407213065782578745121690108361994833366105417304912014289413564653307198835060974400531925266656988780817400248855131405995569878735351270371587018374165012817965501978373942601236376383254241390555430043835950077673805965671577970597010281781311150208437101712756028494419746965970390862548258648444327477754342175712181845250547582767145388435557513674427657549543934702230856016414250177660091339568570852670995434085298675829359801884385285666255530399382313536742101467769991411550286378982187653957265794904261413042084242201281260368630394494206307735903134602680556224793802959872374637646067205566265511730433242532007232238075659354379459864225693836040403013037802041147056600118344417874300055645027276321214746073391284082304345180570031684181570962727651701391277656305941585010248875013552588641642785304734407818392195866652095320768541142122515334320502603496649819702313851609907120741818005888332579522669742734804883246362444812532530740892421663816810059826882294566345452723649190610506375504632379151667654877218082746899059876828428321839628660685193986570337213194019833051367749987120367617735474772521266177926204129902597005707173747981482987966805958284815171832112929258098818605589318043424494264894271264397373608078908194742896162529910520919845477995954228461362956017049563420250197836934980709678258650639188051672433151182075961815164753837572964073635772661766786634834974006652604141964500404913337239660292930382458506098087831554141829379411437674907556221823717477073598289037019455310611378847402936919292964148008140548304875696297177238801598945386793504506898025651615952704149696198250930444415535096386128971563564754542064456867498744065056758225610912591432996669168236735523585918030007648722897276177435818464357957865674467440166237756557845534463126558833994975561949752905855056328492261464791736150157224109824834416611017749574729264729568567938896423463778079856624239734906116892750457414148244751035013770476944626971425909899804413948395842832518533637951877472930220484894096071885164382977967360163029134973899260148817112615817515923383054629046033506150796072266268065795579615245629689303849376089159136017539185252634400598563676916804313268441125463300495519430209772149967721006620180670267087006040395173079093370591911479210860410370956089317460374922916102900831250307327194114837848543748933469434696230403618740255043554866675046320801193369783044263903518101545975394307822139583296470992628764875014861355041526110778565825815842297278047865546647812246478152164499793392889350910914467859936062051082871190539964938926845307338716364797)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93182014901839714112182861297865695009643202259987,3426731681347419504913536691220,112912420842963814434476379486744423626535647226914,309522350535363323956407392,295010370147111160102136949,170160656782407118145964350968360611150,4149722516869668241446404435279,664308284378747433824690901242211894177107,93182014607821792198536287248844544214462523944358,93182014607819798356542609875035188503872103427542,1290431828089796526255826673056034999021016,1043089252669605327576761464740235298995122066886808435267496174326139837542811049629376753122,1897368297558605621661587298816046512280938363840470759719759007217034687442890229,421293964805121473126597977862305892235423281258898073072432262650,1158459278584618551007338386542640495026689571688754687]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1280713638218811636725352256072378441814455494207512424230177458893281448431621662661612494250081403255795580658723412887217361462473581465488443885771406771785122880494001536334321307188086503963631807497007062226109090683876581239317722176546875302875468076187119536950116177646112555976000668939434959029631705664933412978407271831003449313494852510298884794811593440942773154922513577147446648576156237444332638672676884549455035685075274079162995377249243288087735621589120275459498594035937598352449647750549568443777965082748505481627745105123254647479533958091856793012897983000453387352417432660538799638317075283094808009292807790304804945044853010784381928910017843765960757333632144497864277477035070937290995710076011211070213418146524761411309773209144639433023966176232701741728762696753785990456054231277292823568249455951430290812792225308131998045696603201815881914955647048042637139464592906593633438687488188575860612423386032157167082652693427899535836553522833404813476031832471201932702348325597136594712205216798783478885018677454522356065513725310088976175340213512342205934796822687237476511718093089420024196879464291528972678046444761223267052459427794465297266979744216263693927948217061371131326415068126360802816109074437035525827225049066894084072015478716007231267598304811604845929879169438765343719355163628936164729282873889328553193003111192718889351199724247027949863310381437839566065819631763131907389624306152146277975481156060522097556424306618579472604854486879854667440983316375344099743401487016582025913726974604121348006424360406789102690001874872998862789367051851318904069613560843008376206051620178297505283575672849603106004121121115005570390871350212255735673288409089681910018909514206693907389475569556809704314854902520031182024156492668754661291570885520628947182595477260022650907705649810892617499697316935991659853692412555376356947185055749412805428533532235234957747928759167373876056479415696045935909612938624805404051959094533312085368937794523356190479917433442199855271936584312922924166642043609180259822180650991097950523296658003765306762010683491079324512645660806233404592127802621751802836331279260912203640673432483658619749110751637120653211370702900983466332689045609339446132068126403102758708374811225508994164314074224063982332616657396088032794322183525130487033387804072127470823072967989030379166778910825577931755869772399405335095503665308860716376786623374681029642988516702096657487367899988843399946008286876891554952526997427296658920062925423467445839632703786163624128656522727211114075420056903910640825513852616315781285230855159625888680835523935055412461152387263255878401933960928006911761327913878331232345195583620107704227346779998506701201852880972345421032)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11374757642554423600611847559705413473274867326,36750238127716932398730,29045668442178144994629058490052266,84415389830200669419930597340799446871,4486062439456845657,36749823435862002282355,547623095971729,93547390322061475583203813336872753202373768163230,10385792154261699374935314304479139,51428221706615112457852239035482740885113540023208280171917250,119644475582395914959128016358909784015,6780085405449532161618991468866230997675716565,1279385923247656984565030173815249486043853700671045848892955048648459800015670500806921990143]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 21121914348766897223726184639784991129064426808730092311217293961912322451402093432924298788836019232466979464204110430637114868936572243473386803840386948963744205813306564850308337871471931052892164579659780608152087749627265632508640717153388141465420595879923651893085193820639607913426358507375166216290668271333910717345829511961457649962033309300102915849859112796597333790204625817548899366908179548970035622508184341692716677731006133229518032795905743551796103183888410385334886606090789379435342990013293491143888088881132328060605878043136179823400078345431978639927133553966301570841991880012308863439457659038523307781063673830559360671586904154967831403883246102023703905547370275030088427449800926398737358821082812416957487169541285192973656644262826650075794495755089721192927879466917267566354352046707190667834533336712321557540016467560284439717648372738869476976781825884443449819206540864012976686818109680314467214044889758057356418882054776396407678683702841956248886877504132055688616978568647118730392562307731396323933021808198272834800182380237341332708903460796249153816146988460489764677996089192692168038408880889668303974003116109941540070941907776280331959862177574384906994887251525604239399959169220725592104774017474375541782587092423493971457578073863873677650655512474837815000917152361376300938031814769662714508878916024317026726953622491965371523442215752374977208501502020351077667992725974901495283770152206741362625339917349297965997118504108408173023571440528735987518352812050816259858965171246841832845437682310476996870017636497439076068222411415807145777215355870161730293966141359797844532036304220964089984907339428735879867541806008050453705379373522931593014523362513736282531506071650330282964088967891816710078510541066379521693757698570145070874807010272342702130494900941658266840247295193052967441480673691895636899149581229095987042303630513287295254141283060312097159648981986132409894915040630169486625457047566660002352705756337734446961107441168032132357419779991797550898800409638801027994415332870875320894400701965349813707158007058268347364850283226594756071131592024682279315112770135802459642292585478827931870159747152138539396786095145663965884393121651199593846395770546297254596080418667045864618880186640345352578679033302511236736210562672609695849959205193119681140884122729875367665657862731960168654533204149403082563242015476757521116140154732839637230276092388534379947782076512840151464432796475949212817648619700831948087948937859390390750306194192154869762365424324964094049986651100809212669964756300456614848902285890290844461642077663178101631782010562105805251575466156578468236952446935387039340143751713202360909477347342120739259374622207899554137615184087417123949305908957611297858803973376361761773)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [24989127079767249437564921353515080,279289906678977982727237705,170159277281444832740711441588470657102,93547390017162493296061917952261037811738189148515,3477185772704248178,766340219020399115188331941210405420988495598504030582,37783490024808610935160,766340219020399115188331941237002231759889607886287288,20284568800803837126094873089159613,766340219020557033456244086757014523797777465165656566,110875095543,1328615904630294619974891931886878963937791]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 179387902376530843555102524196405988427397768725071153931961492185737984992066227453711187614614996193732524175138740146204657059499437816904383699014238509607374168763858302202676114571716210087269261442637193971451438720509989543369745677326832080342490930272614900044849825897549312011082962403912358189977162455537848013328454605437390769582367980256059493053836876929911830208559778850667441014322766442875212398163263439842336690003554633871347358778135241831150064015825990389354260126212685587458058599178116926150374816535180405781287652403379808216684519722487547810760270068016105394997976288019368822746616819035681406854699551549762664407408929003772585224291014648316400721704971436939625869711479631043871601901531615811356159580845022013003683384287219626786392509449827402346440036659566774180685848891554187079868412940593504140508835555303664420625036095994585600916540430118790714492295111311152071292404345516956532535941630595435326519002792179672289241319994632346259809499105650023758161417641196779000220558918562962010639191387290042085722782703212408497683558379962598828319794534044396700940683478241851663110126015361934833100714365625983785088709999876615531287211345483837905334658261184073883077771750501784339627401291773740739474420000363271780941818627320945286927346385375011885047505531450612081428327662315387072589504908821616295437185975025299857316929476139910773565630757063411887086673163744718713858505328022236482791400151274658018701261226626248792514006285645095221083322294467841593622698891851951624570560843139051328804153725174763982153896720198497244433818563529682548740854781009365808263218554861983369308408090486925819746256029999556011210839567518591789672052650148692697179223272529306546460866613970856504373562741527726141093744597224433643065063118714669430537008380297128449117369854940451618088779659174338430062141035545196953885314697353647649188652938415060808264524823258769971896679357166948954644515991509965200808341548541851164608191028094860792181815563744217006688132400297560265280377256428281767946880304211799954401837080047317493987303301920745036590484214569823514625621962738390775483552012761482346974489673654845367640595940186169410014622012127858111190658244281112920969247556502833984344548811297218380486219200325312483325823173936661711102995034973129437455674579125099931130149996869828283969542018916068204548401962630382421910865407999190572747531584809253453108279479005389291392704159795381045985395100582167158341453379218762189606653054225369411105386854831078889876703801294976008698562968317669307939979680137112304544582496627652319471918644203124291473833279326019619403069062710551202153550024957700313234925413754547998454025615857596574194123833151683355493048)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3723869935610143290387059749479,11419359132951484846894918996250710196286829174,24989077562165678022353925388546679,3603317359603593848,84415389671724999216816616271646438009,11285227960777912083169319899523457214300729980,228897248712895434775621666436684137469859169769713014428284600779539020165765,255111390304730586752529153,11285227960777100727347123443704733773859828620,295012288680559031232377757,742390227875252927950864865723369371661131812645778388,92448587569050795887059241417628797576852043379677,416360263446389765086475933241793418450527866976881380013261009913,166171187616185033736987177361410175994,285334240503034159461446651,156866835014797615268952427585772336127]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 692029648453856133859089324626047839221320479163359543301886069294529093463520219186990906491099559414380389860701125430296351013977380147685008663062838567127491198426840716382351764356506396208492608007761536947651472122443427685293291579312617383791836845221749529110454232541048322136695637186861640070792115154933607653807084005474412408226314802241712584977754484212703542936134556204157102356978928186178146977950070174946894568144602867562153723202537956069239122808503330040458845440615159557045429686637136355009178628119300477416836584492702363079533714586056098704231657910908137396165596188102813049102006647773275646588063546288260010296835729370665651848189667339969923722221271803341970542565492711632890164199869328616197459194839315390603377101789516487530188085176975669502911406310018712939792296970597467476718283862784187973225775118888304268588166618151363236973571034352535762209338821588310544263702074840801666947212805818120779074615440018551939015206947590044838231955471330969172449125941891433505068752196405649949183993594844326834939489910503034129923519901744032970032816272689437628314449254977759246333669574688839664565546134493969513585184245438200372425843480192164740221293807523358166896459754957516278501285581339447286337876010908445612663118236648439474298926754673427488467806286001758416291601465518968359193225594914592323717179054481817831239850043145089325314887937782502368587578521775538205350551490593056380804150674055936723805579661404032358795842018678303227341598749373852248670511022020630455315647532519691839593113629962646162069644741593445062299624235985853605434296625768196498624708166020751717640896768783458127370367113235837809522963732975561579531460143860486085703988299098201162168854579229578836707402748917499399662160892248670451996601240560089756678424984054663470951833507357713130821293798415716881555854929183367255708497057864803246420844296128788002441587855042043412279255594367322169915959503308615321925180526546743625319313672675632746628525264477517973340265229551043375092005969375502970635734622273081132152317072541906199982090729118073977739524781853586515233978447875938837835968054090901592942580463040640425524079205662859806574689468239528303147185748868914325961345580684456725183842754060427847010894503921210028224251454656132330079276655389619456103882775240439534914935960729019362547408580994806463357925777482677008844428091013637362455831642946213184996351707955967460410410683460004443711886998264745576446450308294369456226015273418676205200628751360616515403642294884324726280298163100991436150578462690051917524572051384902980193597972922518538974262082828502706363708761217013100576138947911054546563428518953326659749719664086054376190166591394917060526435201807431210531039988909847546307008851666405373)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20284519308590003088732653324481740,11285227974737321057701789372146000806403814762,92450550165294033697169883649763880966249262265722,92450906977217210187140148221256243340033357952402,757349062107423181312979181272647924738071499134383544,11285227964103497091422462388915544324161058240,15879491837113401254352266877494351030985733576,3367337155682124784364033816009,416361669885028321597247629666765304497615875820616712720198055423]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 153777142345177552674244776412079225158138584406290384086059891422370413544769688016208372658259980884157506740079708655271275765063531889079378957316519508812600801912544531060635049633119191773762512513263755833511928007026740031264035807574930757019338261380518538128803733540006820289852498516441897066899417695178651778025041977044341869798298553022446544743772384262890984600687738457679604017155440437057700490751211616368052544414654118330132607150587580841565251847607848879717077486877125079641231374773688092577762294853551778447302531817282010706677414727461500229182876024488106487748283891399907596511068789675528865225815925820206096887872964062532566174555791228045802093676025832208772323568789955399455868452981128466280707413734715366802065416465555586569384073066628023040735487719194621341203639214863984066702029658955940133092795894952993520577720108348108764668419173851600706282474288052584970072116001535603368791107580130100225035415331181928391256380334749244634595624196921164623848438311393232784418342773628790311001235445064261221508356874410388301970747408605631311896965541076404504500650343212607700764766767722215167407074999278157192820134771439069086809783955566064700028440793153379541845465402143539380873512144688519771274096824597762133279225004863934994382042343704437905977219776066520086042408453875001848756267681225770439357802855805816252637259179299863170203132203218926943081253238148481742128080405018025369085112157147555276254921807879385480025651101164230444945868408673813068840845802965608123470957872280367542657537271820710152881217230343350508269117046402617545103457249775694266719046575802501279230023106736215943093303851666673711658862227870858518214868120847618275485297743068762449991098708163127965234453014080483963673069467920615754478390296074175838974843179783620416363575831696191459777357810214655152978405673281975036428247731519518462509904296159209228787006144136956962808054011283205764767627348539958154494232899143036845452965357351568266738165018729798941536281024752165856004007697168804093453912468710152898867279823568061527663027952016252181715778346001824171615259025171917639457709524350825446509945373837111093152266475399608462589054073906940316587821892983095507829692643264639325032887897325147831793014066356492097724165963868314581868198294467082082286075118401455686484528270469519959970961820715652206343466121665429735274557777769309797401853139999242403981706007742052783609724695424452989142084684447223646776588369034718699914817800757797043187091503707001665492593790298095522808409380777029350237652485294078111296433425476326723933102815966156212399966723223268518551586810023817379406561636580282953314296128458514866798651525915505674533518990)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1377591303805798428631240654749105224857287,24989077512599129068293972283930312,23041718632864447039367595415975625,4485992062660523723,92450996152975416740869120458795364425040567121612,24989077542822864908519858592724685,680623224742054143507768351926114704438992,102285096657,696981374102832883203326639481998398863060,139213740610850934896288347365232899535729847383775,85080734143412212908225375046047020769,270832001112411450280687332,267202713473161289217783528,270831999689199201240921836,3981454773641164527,4630221644776748784,4053725682061686514,3981632903651669748,3981659315284621045,270832001112411451891300088,223669134248026608568678141,223669134248022210522167042,310729355677684741332580102,228505427822291087000516363,228505427822304283287533328,223669134248026611790427925,228496573277049315358848794,178939470208971165494163236,3404994012746757927,393640733718312,3404862071351424811,551988125054764,302259497341730101502031662,420030623594287,3404994012746495792,302259202013680962824386353,393664624670514,4630186451814725427,4630221636186814260,228505427714204695943624505,309521907705524744099870522,309521907705456574378948411,309521907705489559727781692,309521168826841096689235774,309521317409670403855234879,37782823437078512809792,309521317409705596817258305,309521317193497621741451074,309521317409637418506401603,37783111678449780799300,309521317409705588227323717,309521907309106805178382151,223660869926533203548223308,23319405004424556033870,261155133346521670568654671,261151591571659518334744400,393664624473937,295005647204031198442174290,464033369700179,2792555049549379412,538793986373462,309521022117447701052929881,309521907705524752689805146,37783183744840985622363,302267467199971058545211228,499230627280733,4305940466877282142,295005647095979992025806687,265995560072432523821070176,295010370038993982719670113,295009779743183624014018402,295009779743203415223318371,297431763849446150641563492,302264220284761723036841829,302264220104600132871075686,268414002007485336626476903,23319477062019666851689,4017696893364418410,2864630251074172779,2864630235773351789,32911783980348633692015,2900667821904902001,2864621430015539059,4053730089504814964,4053593750060939125,4053593750059628406,4017560546137945976,35420937519715295999867,24647768764706844882814,35422054412439528912768,25238064575066624407427,4269828108046448516,4269788524017235845,3405097389119649670,3080820601482786696,3080809606366508937,3080820628326791051,3080829409655306125,270831410744534701980825488,2436495720376169349639012366226,1137490386564041931608235847858963338906681556309194644,302259497341747719458076565,302259497161586142177212310,309521907597407567254337431,4629977527157012377,4629977526081435546,543192570935195,4630230415368402845,4630230415368271775,4630230415366436769,4630195230994347939,4630195230996182949,20771663609228988823114350293956519,4053730080645265321,551988664088491,4630195230996314029,551988662974383,37783435950801519589297,309521907741557948292216754,420047266592692,543192570345398,4630243635546240951,543192568772536,420047266461626,420047266789308,309521317301597208548685757,302267762383909433500448702,199496669594856060234414017,199496669594856058086799300,3675247393647802309,246650385541165439238977478,3675383749735200711,3657349536662009803,3621327343691904972,3621327360334903245,3909588523349063630,3693384937729832911,4630230413755824081,4630230414831400915,4341982445417281493,4341982440585443287,4341991242584176600,4341982445419313114,3008628865952397277,3008752011254708192,3333031001673381857,3008752024140068836,3008752024139610086,3008763019256346600,4305953661016815593,4197722133886154730,4197744124655581163,3008767426697639916,261155133526665655663474669,290176585041610207896188912,270831410744534701982791667,285334240394947768404555764,290177175409447373775484919,229723652944902799149250552,309513052187373504032684025,309513052259448694551623674,280497946928765282983098363,30506893262559936794384230951696381,4341995649760180223]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 781312372664282680791317009539936365721450553618378387381478722929619008868094513140895154752814295722491681689764120297249321393998308422248738651602574124830475361963235375558397975428564670845073948844557728844779024522908825365634421760238834344151820468833172907851151511633288952051834252743542356770086134936507984248608814416856377829889405117142713597403668173808834203140467223485946095710698961722120045501097366007727109158780684171834364707134041077612409175928056542416082518143042588389013381757259523115618622397573985869298528278338484801628438461605060348204847691569221773788242327330766425756011983396765199991242043801095012077637753857333370131494245023202095584738078690420738170301496860887609966219332653393552575734837470675493639951489606967888300681351619693888268881012758101444732259746500282923186275313850995006158511829979597372279287783500518168771426993347403570682964471603623445265394681531321496956884117061817484652455624030974381936833877336911267538278448734974029485281948148063571286172605988123854014707611961859883364333355782228275262647538032343964247686721764049926032929595039372110316837507704673116061196536572565702036916683839777485089138334316875872798753036730841805288112781474760334299736049564765644126284478682532707716265608450957101767878456214712586234427495442142330390498078174180980053073536403708181064314583606924495498594004063735509456453150586209156910314805675344294838674267111242109728719258193872927028557260204917919624103431233257951968391451906220062842986791510106469831595988497304475900972544049052431428641982358697793720261672045751680903213134930287041253951298772963539770235369590486780991007134586534106442005368845883751124458624521017139783650148374566538868144809250915707194896985599904366481105083843770856483832901882823545625926473050560588942468040972585735458831232139471890570833140964243836043026995304141561311770248189693390738826689525687976250913428427880877500868155015836286851647803464423286026424462345988223570726372525575779259018145005485856903347290862622132915894917605379002035922638603310594115526221750098971631965805827950176533419613034542246959637225573565134345288909075221471125532315013004152230792357905194699565852288747530919260412427984573281682846498769551591920443325697222505971248396591127429026851046581340511807675442524374675326144998659351354785957364361497367070566048139395706092337256981219801923628318646114339839174308588790654078501361535408433062339218051693557446434061563058595049740487154061485491067512123172942827954205302636509380761645343466198089830073871661682791834465623360746934288414931959337069012897666459758669309027325259597363219877922454366871008355839715630561918976362213516243369172551487597917453886042141784399709153370028338691376824536119698368149830907821586603786775763634111904465488453045341164788019411892754672783738113183935904603025760778529774220845263479959902525129464677075302427851424834972834205320883423863404882562471157383811663774163231052309192650032862312493528399243811865487611136212370291854766938753210416524973877261496739578157982654162727830178683396627440309447890353307807828630292528124620569795625281938782949031557904222894679887822068244118851314698169552347965765664122486908635833357984113744496884289981253396232734098366866784522282126779188561198393727221596195346937875715496)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4341995641169459201,4305788723266795524,27747218096864454391813,297423793991231611942418438,297422908439403290253015047,295005056800169633320155144,15741011936716975845384022949902346,37044485240390422312971,2436488465935591700976024434702,37044485240386127345679,297423793991231607647451152,28042366006442390665233,222468326815498380091078674,551988126103572,551978998249494,229723652836627264711309336,3981632903651866650,3981632894524864540,464018068879390,4053725682061883424,4053725672934881314,4053730089503635491,295010370147080373776562212,3603181003517245477,290176585041610207357351976,4053593724558260266,3332927624226027565,4630116081994840110,4630116075552389167,4630116079847356464,4341859285082585138,3332804472480741428,2535604668584400202544489117750,3332804476238837817,3188895999033882684,3404862071351162943,538792911583297,538793985325123,3332927621542066244,227305210361250248761030726,538783247906888,3332804475701966923,3332927621004277838,3332782485469411409,3332927621004802130,3332804475702491221,3404994011135883352,3404862069740550235,3404848875601016926,23319477062011076917344,3405110591312246881,3188895993665173604,4269863279802071142,3188895999034013800,4269828106435836009,2972490115086301292,3188689285479151727,4630195229383735409,4630195230459312243,27893765140755343194228,3332927621541673079,543190958159992,3332927624226486395,3332782482248185982,393639659976831,3332804476239755394,3332782485469935749,26270001170362353858697,393664624539786,2720497445846661260,393640733784206,543186126321808,3332804476239362194,420030623463572,297423793883118828311492757,3909531336394422425,3333017807532865690,2900650249314646171,3909456565845637276,23319405004424555051166,3909478559836289183,270831410744459934653266082,262366419826826023682226342,538793987553448,4630239240183888041,4630239227298986154,36159041524852363835563,538792912631980,4053716875229280430,4053716884894922928,4053716884892956850,393668919507123,464046254602420,4017674903131863221,464046254799030,543190959732920,2972734208815151290,33060582938425235847356,33060582938434899523774,32911837981762722183361,33059466045701002934467,42414356676,310729357425085795874420935,2468265076630239433,2972668235970001099,2972668238117484749,2972668238117615823,3693384954372831440,4197796888597248210,290176585041570624938752213,4197618762881710295,4630212847609854168,4197796888599279834,4197744124118710491,297429992853889096216688860,297430878297604634275166429,297430878405691025332058334,3909478556078192863,3188911411792460000,3621195377330108642,3909388381897636067,3909566502781335781,3332927617783052519,3909566512445012201,3909566512446978283,3405128180814592236,3333052994590619885,3332927621541148912,3332927624225503475,3332927624226420982,4630212839019919607,3981492168308996344,24499978430414692038907,200701757266616504622004479,309513052259184775252424961,229723062036479717364349188,302259497341694917129943302,30507289400954952147174474691393800,302257725841576379597601034,22138362821424872438029,22138254743830445439249,309521907561374354469697811,302259201671372181002205461,295010370147042990381218070,36896262505542622787865,26271226347392419576091,138851130853298890241783402906520887787431871199517,2535482557924872072731292907810,204716445486435249313616542980981274916,1677037126373825122167263074947982405974310,2535530919975171037148501784876,443031207478984684549593675344125352298010142889982254,138851130853265659298470146950051468388777293953328,297429107121780425292921139,4610189618132072670626457451343474149677465289671165327669,22138362843415642257721,2476141237542020718676136311099,309521316436785116633446717,309521316436767524447402303,229718043657255400617294147,222464489172058329090505030,23319386809697280735562,2535598623363961233236098169166,286545674142955528822896975,20771406049994920456817099624200531,303472260102078099979123029,3801394362704542038,20284628258196744309849920029571417,170159277251727013371112424793306872157,170159114992455022814199949761973107040,805871065686392617366040809625239585470818,27747218013295130458469,68698784434659886560534643036267668259732565440870,229723062540843293210851689,26418584129381019335019,261155133526670056931211628,170160656782403490482611189653387393392,309521907741384206396111217,229719371822828707705010549,2436488465935465547409900452216,1393962747637560176325302601899714329524603,35126222004113118542204,32025709556336937318781,267202861029015902468356478,297422908439403283810564480,4365041225100251719044941943584502925215189217550938323331,302259202013696357060917637,309521907741423790693759367,3289416301989342872884952466689897199835624521818578152826247926692233,2535530924108268552368204528010,35274444431052833536397,3981454772835826062,36896550735918774499729,255111390304446878120163732,295010370038993982719670677,295012288680532628724136342,20284499476161636622177381389351321,27156453775780901239201,37782931336518767950245,35421658194631855847847,90256111991252292849024126604579023986549618293160,4521897732362549677,2436495720376169354037059402162,154208622293269348842152407516241115581,1339510922384206520964410241282033331255753,420058275625418,525617834211787,3603242577510578636,268414002007379775994018253,265995560072326953523886542,2476109800747425380368759011791,14273484247946580626552973808231507103285524946,3525793483219698923553519974867,22876683146655525812692,3733733552221550857218802989527,3763492480381408773878010755545,30830530399284500837751455720815066,102286080476,696981374102803172645335557707953472092640,113022515681,696981374102783336587683127520878750480867,3763492480381408725488492263909,295009779274642124650592742,420029012851177,3367337155829680722554127006187,85080734143377154059456550792464054766,6601603209310792801763867392231722719061653999,658847813743574403891619203296090447821297,85080409565402373894641550811883780596,229722176664830570510563829,10304563498779165430738455140186615,302259201653357782492658170,6601712114955465407188214808017436390915488251,1176148798294835204377033065901425456593407]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 26394134130150944696464683632582270116217285594610365293761837655629258927393063391121385286003451746398376912962717044910851752800985680214827896920407490076309958448538406968400105242716888257093532139007001555061553611363472077214938830771181997726438206936313876790853274260641686656565409886279600059615765461787990219977226607213193879214300007919577004533348905947055135364966011113857361301356029803017774951878486839065613449704569317874462466343544652007488463993339186391113534822479043039769678853475289681024034213629201389754183282533987052062470291986982447637705966059877940394783768655364198172828914521558318256874343401205728727700561913509673658388770000500626162503630762471276139306079464245610432856513439048648843721028488048497681140679041572606382019793961191554693812456993416029102711859205404924164056234261400725876722245045037102431365848264666457140018452574603712956297816465447681673179156116398996077961731646863276199655208793049862823749165115875458064638699317020322535378885184260982919705525774440008883702118992842427598360918143386953009667357898251668108573018433678501320393212034716002854551113782467212725233957842151795881139442330469085155655731004548440285047958846810545513453079527947554381555879298801686862864348200956010331731495612761492943456539140397878592143757949750058925001233395230806403293199326482646233540565550366516298253287097126668372756043635580494258472349161109216313626039500741470796518587696893878003591358947044888851540208230625530495715402759640046982953643910087626198193945914782244876650845250922545780885643014488511383833222331956398460074767887242989780331702401173921898436452024915867533370840788269058779402578498076285816161819206184566901977515277539920741987567590901894543343595387586810429282822745658127324181900961743199295070651169471791505909743361784437559511533851313278212283860023477781231140285714388253259840244298647660063761871207189227481765660441800850052216194522744343556558037055901693110171066610110223838746413429547895234161297427855116906592721646338756274359697501077741390359220753472159453079006982250151941828593843239141263973032795042973455222503985842548054716008952598550112058692525532653624618014912697497132673059488928818590312134355367015475827299988372697569077502466948956380639647698965321896949907403752964061121468274955646720364383186735267953431597502288861836882966105715332978722236915180562761413231195346195099069775830787688091480772929396181239637335176572893732749313757157230814931093728890362546450597662504660960364396043356879268171150357987431091256984401129147592668280994319881430007409479630197561535117813125723276990672530949866350387376562895273637246687433309811932531656921091259174213562231985482185068838393760604577843922153833895085423888661029137211875853929232788625934324870184481307091193822082164735512206405142663350341569774621657048763877800143651243845120638370388648677477649848885517114830483118180391154828579106780347147096933772678516455548288099216310171385106060452637079832093312438539093640290793190041127833914021033239044450390463403350340958235476265150401274628887825443932736278895145840508866064693278439326248073619018159701321410667147767944568992472539239961577947588188489561468126582636811579974333711377356038053319042593938924000794463678205092126810301806839157989871560195512850489557707071520568006761875826719139446098861394723544430997677326046180018117815109310860314485720636438540332207098611074333723300081028115232648127532617962471341184786467885629740328960710850979096792507893844419195548052750227356390574750337639141720738862833512208217691443919910407031772550288442540030)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [17525982795067873091103265687091714,2476177507087226326479492037329,4129922732009881355036944906963,696981374102832845722641212280020828732116,33207940804014570126037,2270080311458839255,11463808146937209232972702437684910338069150477,3763492480381300652298286807823,1693330138532733206408725856920822283942698,252580580025443056772960608871075691308,2198847496917679060544667859758,3763492480381300652291574905647,295010370147042990381218608,3733781919438559667073520122780,4100204916478988746560422624178,3367348040441701879324831824820,93911516339722247325263219711892506716483456252885,24989166718027023016069490436357078,769323141854999205570685560864411247708779704583371738,115168033755,30506011840789780536655439535553500,31141526850896518724573,6302295182096576584927841508535992123286445369834305666032,10225986603292013375247977443778344257464418307951437691903]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 73396371941262293089158001455326161036253234016927498721412615368608895823789104359087243504158124015744996297877952709533726308233031923972319803038792608112067764787606651305088502771787151194069486663643762611419267339301316905593481394734596494998602768843977897836234636530928170553886382501591261894638167568562502713030208802638394479395518763478984928516505853288991297737674638590873702478599133842841149822271709849456111629473395177264195529315198095423569102780769956754946129410487819471359631290147533664588679408516690784079214082742363032969937228239817569853245435161669120664186586199303713138131154407133057618096247582085196437771542062547183770660228960569173060584613342728326231358654887407621837025530736847860210614408136523640821616730300888220897501214672290765140995022937657952510755277020472968130409956794809813989825438808526031805200394024348393895898166674131775944674539546154745648105552293998606745739817978223671639850396245677774827581221549218312906091080770895592025876662283811693939748818425908227478966965145930459896082935732446115220604620365716599155737319834824157427386139224512999730797788888293785832317860525997048196347095848221350347121627989846646582962699850641388088183363901229164997096916756584876643810077721146702158122271925047508287366215206292704833108131986203995788774969450598456946809514136042298417485199238789288404661132840201523836861660055021729631723595112330941247443783029123914000971228342481218267413819747619177637420374701381686519315710695810610291818835992806989398055455294399878181287200618185375331921144526563262855696835149839139178514016860932773225767655174055110363159038248851598253006941072549284051789932498780461290387378852131148406682876303175683611615137930771048022891319123656381695183017900579574209929963927844409940472932871573210510221671716162019192133584864488095904320177944225642261272008672412920764867633282172352453290849386374694288997781305247858044271211694013912051003955844603107677034600821257029724560052351281681512588440318012274429608918037367295945681678741583593965476641877659478766005931476281754541116524283063490007141607329902540502514171349338112934368964487922984411199908259915572825820410252759356453008956949199468377955539625117362842812801780507352424125065754525661757483781289189695440305435673684795201411478629011756552143680212484514461726015398992061020805643430291166075916245131781879513273642781745047791612671825793375222937486815446322220578011255458743029867153003539887785918978371046543033838177920890583556052813413173566722911674923640566425792060207205248882226467893642426638029010946376071381056312183067038998883180210274313316233938134276923131511351575951684352455057400959515068664094374719280790839512037344859820233609494566540661852739184964870985720033925238670582304953433755135493562177806643537836040492)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [85080490744589824357909921782606412830,30830530399284500837703066202324051,31141527145600532692055,5709682305686148449238528173652269298608847965,85080896392779477768539481631105956961,243560388606651765757184420429617019813497381589418723844624792698,2436495720376169389249349237921,383170293469302620862257116530797125418914051953147062,1197937503601701899850571788709811372965049,32470161110855148256443,1197937504413057736552367654319810304294081,85080896432393559025671659233097989320,3675383750540508361,18012958756416356360324586952015050,1148878351621520646210787996495328345767115,166168915966497547089565319849223994572,268414001088504703246744795,696982703574168035538302628756504833768703,36159041533649530731777,10385792185695836269889766020136199,206705339176359033985440168081155079438,523473735339212687660432735,455773889440793453876886880,295010370146974805091040695,11463808146938345107348557320230432327693417915,3060342538067312797528396545470,93911516339709618036512403757399863431205051350515,255111390070404836789861879,8194935362524659477645683945782780,30992789678531565678233906718686719]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 395153404118849075699280368265906515119509371254107092249627656687626671123893807509688171633818920370598964127159424625735418619126950501497330757153916165769147454239530433043181054763363146347083519227790993922179320577910890311174344312465657247552858585248079547957411453772057925025455347321236267294983000395471432812706346141642432807028380584611302378470157618713090708327062489436531399409655730333607375949511795494542969740801972171062977740571520564939986773607630978968498379603944735517499995044285598892009668422341136537671162187258482584861275362000030746663916947081389496751696410241163133534838775870707182251002690787180074652904839026152626827535166154462271982222001947311439046515318299987523896378471490215610924039057249532432082562790390846936551522198756273259370983624183725923911846084042889068817297075299738018343663915953201318737657046642527346603124082055875739716699252667713959627724071829766382150896463150303440533149015581802225956425940569695240480506486528697520750615776038743405441701099228841286570725385077174259402819489689153496243655023964596557901341653623345981642823588001466400896123731555966814311452016124348322679562909435002134541740627648579016929633244027269624093823084268525949078675965492664666073326541571273483375673332196568442883716864352734534077866773828979518703819095900008601147625377420971606070997628164744325860133595608230677586122093288673490922173859996876358766423763874107501717575674414529735102887521807536072867222334460180305498234890731546312700954085720163710604009973018727040621846301708459180702881749544542033407819745728286121020755568124640548563424724350932353397322513816203933366021479218361215741526498602138459794712644847530058798004279396331211346382520595637567289112848925828469687061760996598189873026625587466139380226750035032103580494846476611784819846490184077234248007036879998958054587878697852021235274009292533861395283589217477506047320045903645202780384316979713342166698654909711096609951374765295941613461809742314321530570074837845814148764292756512328424372302651729301154881214617591618464343234048858142489668113382083240609415366522306455162490516141543660649426969809824925682398319477658691922347955586541607243761017962944021700464295229700716302633295341704363636921210219053051847185659440229162800927131860420209452064375807843568683313070141181232701341763500229340027440246989331606967559736258200609030351917343687684629035320295494519840651229562067495997661408079894351017494607321950309905698832546360084565127553513616616580461319300930602939006556656074707964560559460897557050201618189577993447901481795588910831386353496940948043335476151209595650414155761917663114850846281633017869393297349419394887074911651825783413866631070426482320056756617809934144961806719868814055065634099763863767110931800811352126426662636755949)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1399390642936671048946863090537702875905619,309521907741522747545566806,2014630467737182861723515551408671772196445,2535603468217977900343582735966,411421338092122917566329443827368358957325502201289568957332635268,73116221669571376234639780162105458313,5442024358653637598002861585449728943632727690,5442024358654124405543910168389030275242573451,3060328028448395935792596401816,2416730996874232696703294226075,1393960088856733132930042154643655560019613,2476148492572659843178085301931,10299043573500945325324819131365561896046889809459832340165,37782823377703542734539,2535603459658580587915314544337,37783453952021460958931,252563461612305571216774341843488751316,10299043573502551104206348487871306752242499354837121941250,1883916177877529545514623675055744482197273,111412494106,370268256840975349459977717415291817207073424235605685735890272052,36159041533645235765061,1257207467468377114907814835371772692388536345909182398,2198847501493588624271323512767,83083808856971083366127157694685822917,111411969990,10299043548654391629189107290674222489251789406053650579431,46384858261593714523713270845737572144704902922962638003142539132732882943]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 61790660306921961825049655269315308062532661944260154131055272804085405887214189473985866798788305206490340326210128823465666347254676067562625908631669174094310862789533409016528294440671546026658171872644941805579396103049231566292454233851439433578868374474842040426103058237384483572633691918836973760006702388235796486276709434340498993870752028367192772156822543781205329056945896384474955228413676421010876675009715818380947817457991962057892252672541177353693187642395378326922345338109985334249635099600355436116374685445062098203690673982522840942258713621085062210017287836128611150906356384218305740012817127240677194103265558455879300359910278933736989009355729493582677349657749150563509853608453901535545373608031725112042938502030342641872111089498558369199766629060671686934458359716667202404640907768962903726069837027795754677077022810226154875714358540004425601573221916472281893897417081572280313570336527382337101624311174039733532036957595105671993095723867505068934550745887333757409376959487376950983109346220495247676516841829484339296672331308505191961191802240374415554946927821799826281659077899396651524449504021185818417606693393706149981558099900027780464163029769382958196379345484906589324472129334840286809794376454453861846937415575211374052871569608360767042131798514340587080094633548403393792554388307800367406369308560080143459570851340984142106410697936114554322125879988752040742411003822882373297160485310414478577652996525068285274685921276815974537524789366580294348448441193847426609218267376600954433635041328116641752702720380857828543685426336244833144317949182013330087774868220766991411225884110836179293333346611762200865272353519582251638862570036925461177135950439981171449004174639395723370710353141483232626438931807496480811280083398830817155260504011229115634388293205211415202428629270208878354426053990623181325190978607849668071865867500385266396204119346040487955885360217434732381389399560393282709822242456031348684481938974857179456967434734894363825430253023225175901744361311459300728744356393493765985795134764465367059101220236837730982856664966766252498520092755145123843999702844432619645013100970088078745961837574186187646475583428774215150038908429436799077628372946047162206373190448109463960610134042341992483897682920541323142159447486696548591719228399253533094283386544892613476051847801669060678442690625665786120039777906925160729670139635339979559756920993096934291568809094038567223070471799494764545637647231384020799309947358255827280781210788693566191932663410309030869521351053523034679842195861196261855712176904858175656573946091415344467391490711396441047736567531488510423150094469559483554576641931810684245046627770588435124159420144133190179513842878754954646513156443952036165055770073787583754509706621297595264093830492749524520508513671776087487587820193545035557175244081415984398733117810309)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1257207464435350540672498448568630527329493633213579269,1257207464435350540672498448568630822531446406141362197,153467708060955876546935845772537906168143562063901,30830500685093681044382633667510303,1366672358487311915242711970953496210882594,3535696996449567440354935980067,401540879542614068600257064059801053632865668146650875117278511213,50222797419212176699893300394089347156807503805713128719564911,56964734724688343875736,10036141210405521551045879391737200740504879340,82219324835112105370778447993660612045493066711304,16771499890906812670781910516977536929015546147,297429106329105121245643090,1107561027960061335764775688185915369264844852772290902,2436553755899925141927996178824,166173297333448132859109512674015855026,3603317360408904122,82216068795633392077278733237234702289123226337726,88532643438271900822786635771464678373228241766851662077731579627376300877247903177818581,2535573241531253212169670246870,45200576394911039529824866928853621396933124021022238639571437,696978715322273215515362268381656463917551,111908535399652955410354412404784135394474365892509540892074228966789237671622513550868987,28272923424752832659062280321968467500859261009390605894781030080895992319]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1685513402336790899713088282033701058255356287797687856716488994494779053862387467337668455181113172032626647259067531808354850064851735065479570170588840332388784175441758131034627219555878776064674014681796242452006383541992610272915711352720472926506382850010953940245356680444660388362944940188646337182616309601609993479766354511943442001600306845889138713653581937715694117171177170426245501183056911198284237568051864360113794218322597028511844451613943605871776430251762799103296075732950966729302374138215564398624182129847037636141304612166141872737242303268813969664391037863351531709334641751363159857230843962140715891074818140955260313563399303896457506547163824679171202974471115944472407060125090664364185097514704800682009879883555640890736195711736299966349065186409298083726964728651254228374462220117598217843831778697430308845974081042501496454614760681560967219805430087561574154068831636515260132369524594452605630597388568983175206925625235670835091743118472643363483544390067809686728744300587796106858280019762700054525494133350436380710436432035968444813001316464952018925252783709330069526138098488351094632948371640489913814804143352019508084811945369701800491928451346185369301959992419678517525430387788741440549226429440768073674805271873595128386368708638834599766964204761763088853245586156194732201729575055969563565166868112621500821300368478567930031760098518235231394937462701360496659890756809772485825390534374674928097545247828063650194410419108338770789404328538749604268970790756416143493981118525871579019628247548132980096915083314413766672337848108268220222535134403719950367555283512296104513011213329502199164014244596903163998763321639180226795167105528117538792055132574973438474541580503477039631422298348073108114657758326926315053488138039830043842331888767721116173822007869365746481088891932008816370110281605910562608847042246803620417686960095340392989900680534044132881341013017246763259213752160225582596293640311221987437950031050161699333993800849547257290644233138377952059660921768913397735435006589304895647478716281173577259884256942209917368785873992968160072658159384701878553120864975742283476060784918892268957922215333643665955113331614576280565121550197548560089166482261883159443942102422676106445528338629679180038841789038287098331350092116299514594177055323040455794880622971340257828045041050046975964617799950141255760482505783222054739647605942565086002025414740049009758134740066772166310820624462455819870747388090755374734260973081878176633149176839393997937997704020731233913168650995366194777570879627834647615238346359266245533381156977660237115669325715972439865597644284207519805381959157748608540284094486827577385550869693686418447054751292454650771075231681078483962264373710829686056161403370625854472077414903373001488238185036654863445706040243461243357383575941709031404011421)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [170161468217475607461584790270959764173,1328595298188538749766103072198950656951014,2228558065387196072780221924071,9817587571284296297120094225220332,2416674169685748170642470748909,1225114893848201514441948134261880634917662,1328611916459529431108575468212871080067871,1328605932012505041182344462561818174047009,45200429242406368947395570048145023565010459479459150544421676,1677034467512700348155120205381142634742573,24989077562165678022353925388419886,82219146429147858669801745876168623193902654735157,3070293205454354057680053289798,658865096222746407640355913678749275210615,204716446090554824483308461033375187832,3327718240492745707725420479357,37782931477288739357584,1426068428069245023682572848288398369957835686389451511418091041883183926506107829694260593576,4075446813078528793548404364563229783930218214122143733901497674430978938184866463466191798029615952515388382375083459583]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 66214757827545663835454250027465402676095520667766317084954100291482854038337248592975041657919122775198694358470071584535158184734833000614317270512952447420201810973401084580956344353357709561264667756203482536034292046452160446811590120534176364484920180456072765369568364205125173659168575458120062901329882599819915256222270347123553817156196289546299189451904287690141917355911201740312855724079237635176112384121419040071091798984543261882899140485405996777220321812716093357742943498368166826198779981454296448821957163050265767067463785978535869986410437614701610265523227411682552131844087444699627826942458034578419275930029218345571835084728473915246486247568476213694850534001937731161497482466230563290038772083956914677067566181867645570700948941588314201291559088129131268626272762515206311641266140572369504808799884857957423350641589950975584193452045647688046998507502339851778848484159853167977300965810514926122752197998172880391073028254427056888667547516125036412330463620829771168596974958194687180496341444000730072968743602384381065768493632925070551126356798089880251560585864578004135125517343169444700860288741646338186009017103987064664408309312601853718262384034022673228354717512792167469794155150465082533031735916987252454138568105166216169172496071034704489676901209283637080484304494344029396827238273038313420049305696697450152430937382456825728384937824193157369319005688384531557845702744874054505718256994174252147030825545934559428442209595331299241074927559626374331952081584535765823615227727903186415393236682634148104913173817398676318573775091691947659568814744619296366525970713898068398251871383418845476870057535798441976328535643812530640801912298210335126657696340066899890053173479668132768054859262489650313063408362619254935398123146061823118218018143643168984180840537944208663061228025443892910572556789890229021252549784004046583572143264976842793501808086638491370577064145059360410728721623489656485656303221945614568986411725181735919418490482179223133805990997245579435384079602106103339463677363910219077981288177827982559326631879564640588139189558870696445805075253248662403961725850117696202642350321798867379453577642079938504483784849522473499351901330614111298675385758283242915411128879166148416652046221691419231569392241778789065146131133704199619901256408249173545052274221173088259073156317980006814880349917034760283224778222631963181494325181657658788669070580252173708238506177545065654920803640160920801307944750235461723025379579483404528900223484483603122205380245142878231565407209283886284444464849731481590233530609012836690270022796576072314234414445794741122085071953565664202672765596952971882717117955643278480220132072751359275727079775952856758117422766621117189616382242557329509221208509954623751334534770533220832654591525408)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3733769819996553682239638684734,80427705803212490794168719457880065088,82219146429139218200912635136292285114196218004635,3316445349200857487468529990985688231196582948952534627616768247153830,227085898270883355716852283733112280015936172229967813918697894091342895334571,748371056255611205245986783728880724262059350544008383,26947451087337568998080102372949811649735123926927711171484691490734359821,673514035395471790958479052666547126601652337835427100,30019174585553181979357648145433901,673514035217016824720577620392409599372706446673102245,5517630538101432166835843136755147245724231828636898870700,748371054382125366719741377841245522827918475816388063,673541441093630922592549930385525687789189163576641002,370270868654723726620652253068235648685230110231598904570685507056,15543204014798266485824593707041631063882216695435049477567614946720519387994714293759]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 809855220663462213089041255574842955157824841690437933173641780853969436239045476424378255932068414199144720833683466354547815422362204541450647709315954332226261786884054499303338367983216729044386968805293674256216177742888019724638515376388828006817911001777433043442493686675009395414032882631226996308140300325004375502874896815318276267615032001964426504867671519585260189836761236930431317887202725617670502481302739787281923866653245588336131244523440686591871097388965586309213690743733335433179078564939686070041032939291879271610892456334249489909280288887354358668680905897117246609100238725574883002514854924192591844436746858964529582083169391779228227252512630058700252924957825765702350867408791563970037855080649828290345139504992605112487595288012702664708971585770377259810677425631500363748073993032662476654011229213836015132736305485706707717027804174612258291782376788103386056065852438968815242404168677207302775085599755486858585699137924203602819952984022416799614421792447224744546859464795286887929228411143313581104685619986452671592332088911679412200161298722753190508820817122313561957435253150866241743526217422302485136452083394445954928755774658259403085995812905830875568215742486713253985973562588930352796071983434976405207180426541910023957634936497489697302379598217037742806964805007119716954785202709209171776433144391024631298933903734170895930189046849521090542660633670044709103778739012040825392030883628714938493115966149713152571515379654561848510771163479534189232777672943045255114979800968474570222257200088826230033043162886570664162349479457648159745169370880919053241423890517525113975760928029218481382021671979787844360095783849464031422066799553262336322572168532475084879731741513489809017110378648375739437772310288957682943073281665054159744402421850282665587832698046064991590101354169879542219082997149418849027209743625439317845626540892176661266664202911986189547218586179216673084348181183113573225676961070513397496738050971057939895430472488206576959070811813465112978303516273386004683698894200895842086328192004393850735775821905830462045062714989937728133963643630000813817539975744187711758007466918672486833172098457099652149247429454194619018775344820077048037801421256398604443629833862628112507111463825247739973528666730109356772416305176646906600258258945368363091373675956919863589941791145675332858263798516563759881381085213924147250776780464640311007090745609851359346878079954846221352885373283807958340084936915892076378461795245267323181524281239915180617995236745113655141808323733949549644248554840290390619099967080955080449291971492375571803481545139108307599594163066887962213386696850033868691244141108285743744470522131837552914500080065444356326903458357567707247149741016843412538880879857262968012670780)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [10036141199105541925627867493727632334108149307,10142403232972954633507459765814848,696981374102832849353108091998450303813218,3060342538067312797524101580387,10036141199105541925654464304499026343490406065,10036141207746010814738607370065767016394835710,3525804365470518820070296274704,28272047075080847432507952283659030283432884685420231700449439595742807898,10036141199105541925627867493655568143000455101,39847255166376565753804,33207003819974844041166,27260796579135541762663286320318415,82216158129295907864286027295475251693147684521973,18255664204222306042860400719677438,394125314242974828150900735]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2873915151087574445855831650072158990533982749893672098876628340803413997445661529492466333865361863180956508006306785968392007426229269695463447038941711663650840668735894223889946968977869892847455393627904316744780429040348141188260356547945030859011048867983607059119743953599122397583711228346770959192376761394229075804501149921940649684137786849599974135165941933483254511980811444264287039776273679020209426675110753892976850355000938796898414442714899384952560411205699943363337463600606528049211095057931306671159338729731752155502990140363808128633239479664552158293842171356923977856943804182021561795731410042518405261627783863593158115612698965402813906475157538895430104529952856261779736652622895853397539149823177880765763826039783072028010440669839815667801278350293830586020330759331870784178958989241354802606978261531035923609545543849774091392339659769549479258990480965061076310906944546051593785841516996780159303166416553677591144558701108915511172042189458235328128943741907767379138159175419718468324830202182891476146628401194062487124316511510170047717262498468525485174441071022715859977633682723383774236976568748078273637701524073483838679634245950831412260039292055813918003162342545284263815985680853248996095964794078508865625728090306370125632051317476290314347691537223744285817265485579068542549732644097145948404140561955349420846738970020857841082885067245785318383263815866674025688343288435941645010927737133914404914884228579820604413134587677838461951328170384488049452516908602510098605024225604999478261726500178211628673533480561473258816275680929194361762129471624414933099754235725418221402031288189005131972464578124785227518892245693425640948961237028933788741848616360670526852240864464102836838706078832096265802578685872221082188570549483305242698624623964220763134792015540825252906474208309366566355584360699277605106164076847655185371777287469377926464341332560692632323129889295572563626798149241021233731044846522424655338174880402075262214504850140547734461794906974735412791313092840394784351660135152416353220579378652092972757262034933028937300036676015525769242093118630242766094573790917092552730241622813177982187423201285179035670507275595213729097551232763286137293404382218769701644079924631628919297978564232702481102982109826007214418771770963720716485726313364718864713852716800496089985623489501728399733542843855654430611711923988454391282011196719060594344568387752253462460370584344776584280060674992889961304821409666981514129930439403394937375557768271097846451054689787162731816120011242520724943198473217853642176089910028591894638078510916293141002312106055255451740027709407220488563560054022477755715949259502397758098418851512495669979663087351464670560777370825627467181081045773875954433499061514533668133325226889591709864)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [152334099139443677098625079,1225114892468938223343245543659121064986776,23319477073014783133849,91353888474393166082532395399756465912294973294772,153463247770352723202382241422094245039581254469823,2377073388531291331207519062272,680645826567474810608463695609443868526894,6032575962883533969284762721469141642068820999663761934642,82216068806522427818778503643668057571992269670709,82216068806522427818748789455947749548730339871105,5517537734937885313260383713894444637944474258079612717458,736398432969165059181344181851842337372947395155773850,24989166718027023016069491510266267,309521316905196859664517532,7449309215213538405120782502068241189533698462,49418862317883694320378986293599690069858164226280983261661676,5983536130423093041797352134665388414128402905195422337524,223670019655722149191764469,673518055773837960130701978527077679989948708310403575,370268256890006227667091061133398987334903253364114215998776592893,4090307441383955492474580191743]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 405719488420280687529031875126620943701858211832487512057849486384314474527215726273912745507565474884440503725260200265525836773934946054123694740782160331591212389789913686608264235365119578956642731202209807189336084612260177552891277090102443771068847761484013628893992359079685307488557625058407185103591797817867744341003291374091853592641853956194371811784360837335917623572242648460871128461909217299610903752257625819703443757707500077147587761973939417333295428537100185516249135059096923497055634963480499213613424899041358084325712121101270130263221795656329176400852136711987172130902881246078609610950180367906604074298356790129071438014779497627566246421468551262551088066777868754324400225097540406358251767139447904941820940415191889706599178617588099745325006670827163184314403471187449924662493832170086952068626248081220070715211754865942181045498335604133666728202801330897956853244737470010415577554818879130734489045815843935045460427583256898501765072314243831491166313971201032670668555765275558521968095905632853533394840393815765331600128340692759864904764550350384684086332321108020290865398689025121932990460485655367328407402255234247955821494488167514232378159118790294368417561941558801639127909450300953174857407735346374809390102178287610712663914425288812174279460784749036631368497887111712445033053001450589415390773744157314689532536109072280737341837214599066925042711200663190014935435620472448144942774731502362882212334090830380947386798023078335705898606809043262754437086995287741074264991213041259744418524051993083806048711694743898113826670991458025090676186275458077649841009995666115726995185506660819678297135933165112937783787378615061290974119638868521554712492592508708813575068252009599684558109469047626037008469445664948172130052660638351526373128216068738749914979150963467979856804315438558482573073156577493310031709290948963539193306366694160799337999345976701076252796127186339800783167282658943716584731698188055414218579992605761086528498515783958299257814122050266789652200531891267248658225160248701166635837614852300509159693701152685860791260859549559269266622505340492283547792916337118300309982339624060054030829656515162041735828436516593709363970127270644616103076489176411792883192069574543981749024387924387964980124071987383998450433579015788857054850193246956698724221307280570353652995429836066668802534632635885325898296742752480093551745958203252239192201705413707757623827038147292170957542594397773739874804901447879236669440243593667920337040504885109527108416609099951910261227592356039725674974827441401647865121203458065998230432955560101992183007022370675917960269362820283915498861334819019774114192734565108277219627809119073936374141147335913448168389319363627798787389442318909217095233509757496973968983232116614461235600890658041917225627431565861615522320974285833510061736005)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [459410555597603895490005567,2535528505667360333466458344052,37780084912019614616183,30506398122813768730704140727700173,309516889110017669915691815,658573105405945045063821960328165017546581159506660222,1225114892468938223346344650717694914382737,10304702164986902995967419068763036,10036511478164457033409670653963683935013489650,10036342673517474696035240184350485070650199039]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 38661271198986865679967937317392190001032614570332887113957646524314117871565625475553290861458064921944477125148759846710954654917765946324381104251041896283529439570108317358362410480775232276393674816883342047530815162488060241563548208912141654857372299581550202069069341236368489691461219615443834383960887193924381455494199597626340878527068693136723378059179532017241959075386088624720525616330893404535311233802028545780516228941841988442817913113088990384947508289676899638494527289450783779948722639236308179827371081229073682592311216779131534745242679707293807343871018809319850123351318539917689158493694130036609678825629402843571780904838335952174132950671656322805062241367093220390240277943752772105989572480211840860965621758320664258889707719778355831158616199690756640019627521526416301500383489595451068253226014296626090231630348258597188159841580406339648833582623572508780569733676502252520313536724651508151262760008559974257538810198978579236770008566530315012567762300311012842644309972159125736634962245913843729698751983988057557140872715183108138849429521132964168325791385329074813259439318277038576033143798867748412691622928735598287727698189562219173722574134307061335455546819955287598771177401477058740460055012382427435980911402677041691420829778464378418093598345848641627432505047294149923288790572796895501186763637016395804353594563022818827560071204323343170248748609346131741916193819036830414356215336683799421810367000416850473838299466930973122566875480252088960922796262250097699625757758408213772510711111059725294573055938331774013155421227276825892015863604458490026889400438684290453016516190699135178221724374921334061135818166068622785436417745045230425957005998744818811294553397956639997053677971123296393915751615586077376311962674886671434953442010392344170830125075337452247199435119296881062773477906253784847050636171377816247261377603995515728207569101690793943775025397294268094276648939913109462882635449548143634693639164393568031997204469066259935389216081663223512107686130830800159482489489804244789767998653727528374084466407168339783852703345836191775268864114909144741940014937428830600785657507721470579798252920554523495545705827673188605527539374247560302409168608114060804311026396020266302108052618055285145205867416804972613281331033095272100749570509905630456121080573839022977190915680389660622150636886982061165872834729321053775991311395840962086371858838157253984982424636305758444675079352618170186553272546088085422523167574247946635942592733185927234597139660131104524181616631756769733086188742369269604320552833734415092236966480640400515775578490221147355733768770704815879260104489791428617375621128145331598990745962762869821235192207403447110390890465062084709720469692729447035182713031945781951219130973653446387827581)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [401540075926382564848735763465804119711082622411267997917208562709,163505185884777625321891858855469141063,19960258221071419885235932112899144,2377073388531435446395594919130,149550157772087185466704778271990402363,5397422868256738620907394854782036657358720318,680645161710068184987369803718732501765443,24989166674505693509949444733062468,3060328026086924428792954506566,309521316905056104458374471,204720989300833171141393975295592942922,41523386580945597294413002990998882390639585253699517688415265661601631567,3773396000105323967916474649937,696981374102832865070176764656757310279022,1203323530166581819021466422221275619708299,1137453114971338647075561011593709825949386808526556558,4139817786301039611179030597008,661554934121471298811616421605924623518945741254872478,5419458020323360565034383103593723488991838077808536243625,243559986724967244981731220205947865621592767842989991146732441020,152732541553180992604643271181354560912524445437378,243560388459478309729523238373032141455631679408452355920463973838,205712377226989914992021130986566704250352249710466310740443352547,3060334074257869426083951693284,5419458020323092879864761725795734515867257555555281849836,2275893550376801856893143763396902750146033,2494038627099893659316428418787688869452891483508642429519221383384574,20284618355882403935119550254501375]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1319326019847092961411553309431543268378749333855270754117562571770395540739649694442268530191259699008197137249843291918719848403931283894238416149397000508471626817969315580646626919140074870545321548279923779797094293624159920726441318869476235780038135138616577082107800483985494587998928933039925816761154365069366009743604092239890157359195698691448534655166975972749655950288403462423742760142320340729950680053006531190243602755041038834921933057641758480857524460868631776751190657039619891191359701556733801344444612754012455707848109727188193704766175910075992144401795274452682898938293968627749526384361378915039631089595553285190543678215159874398692122752173086197852146554265403749341479264052040585851095849507707615116586895293700163935050913799490435374591688529959363087079511630890383368021272041736151621210100071266620632794782875969220476521624050631002846450602487924215263896049649381759239071222147869880065546532148283927959230708293911916134221524244534347061134573660636661539679092039664280658225038622920860042070088982641855601626051015780414953367370046043492607903553315632853801323996383344983272549050579040740116675197998347508599630761094595189091288672164316084138177995525203575274374072347729873336216624391804900267853114258490937761354992900013143136816957563671233107000699957545396981668782921907335112134276167390160417931954401453070674272073331182201254119064432749078763869796766071535419035143403561795558268550162976755493874459223110041730604422837514677542996831085469231528759124355051668218130100470966325504697032420514068431805091197733300588137452651039798439219863475009996536338244884535575395074740570858188918217955198532221079565198457732289477391697053299353277500087801682418781327284968457997829057078524303994070712134691485827396839194902451945648516870218450566824606087427194139537455101385865153738068101903210389820199811669728954455703169785265885724066269917887527534738801019869676977388726130724495053168352016866774840864893856250475508174811849168049623479187073527134999525589228483732091075221432900287353782484787461014600049303938040273863318691513236707336880235818267854699779174877083099880497344760814568859826534705911871515362914357167948741429049354803449533716061653144017211512866687869978293356840326493038175444307135467642535341120954526240530645126227500570973551408276341892802731247218996607813877449930009556653350731442142579447191302719845441556103169656404494034149683727958690061346193303516192309720373278924290470007008139614362981272189372503614026820245401124601000837763183373280331582235388450609089122739948711751417728931999348002358979326599813114167874986849782610350955432908266731262612227276428345805804489023495661872376291807677920911946491007143153420194332033352174989450945781427150412375595273783144487538131201198465815294237511930759486)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [5575845153428087382212070769787861850865323544,83966142124183909739603349596214165056674821505436972649205286,138849257198649737191840943798060281487954472259113,80756217544124914405714895215566970644396650712628,625366061151266905750074011070638323914282685490040041042162404921,680645159600410357515767403246133671775805,295005056259517751550955071,85080734143412217483360249268320095828,3773381491076774974134493007446,37782354875778276871793,34677824920989262940684779336814342063045215785456804163950655032513023611,231604499211120752513527574165379450939633427385148835742741236798694766694015,16993826705046599427641610845213841785665834631,41523386580945798063573850953202981913516246490403490116268093249741049504,7181662174496895198657103893801177336578363042,170161143708827887200401932223318314660,421293562849811306741566787792636246985249314703905159248285191902,232507247633280959261260314897590297738881751498728185348541260427415778021104,309512165698576534438825740,5419347263709261987839664681678837398628555889340937326401,401540075190721848239538502897416775628139287043220471979447340866,2979317666907737920088060682892955938988013317657339237732623126908745,5419347265902138897377991602804505235044692317194549120858,11419321040603603778798250189558584885095190370,805870401072394724908104357721709445304163,85080734143412213646149181190763695973,5419347263709261987839664681678837398628555865151412948944,48213438195139382866767345240559622274485629321686818745143258,255107700018949387636199387,19959772941321579456357981559214044,1881891328335020603547405012958,1881891320659878027793502326751,14814510498555090141033886694016216240743953992860687409796507714414972331962676301823]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 57653769201825397462087191246537079279394204720129152945564790013670144554228328578066362222218241650261825750139525320172334435190431163674379990450441326934451215031704033834985477591539362530503420965479918613503853188248042551760145414402206085054703821212707224015696180746703855081169147721816481625454221033410288881311081104972205839316772329060778513630413684256857717570834559596783637531384048796971719372627654898904580535652825867352968187930646237986050209489167628322557301193683133827750003989728858678814149728700925675035808672622678133444762428429300705944642335882136306569737039608567028584764091014915066618995268160654934753199057415143181936011072829303894262706392729299950065210499958083180601746605626958305349250311163850181918265211992413069841941049108375889652227741463903062630263094916667063429154432062418798774092567148035517814570570218968949396173664575279898500377705625495574580726447391612294479919264896471077922218214999603481332064124667391630176009301625812364824761476099754200364776134693031723429701755875893426587643349662974318666036465977686569517067175192172602918073438699873086685284013638510926425458585741588050006613796017186662108051521462842045805302479564194701875923639900158799560190220049368270198461418455647202532940586616220631106956383283409077589459585126954047332842039034991319068630553464802019418917816200206984306821164141475392210134544523553787132187023676995697198549458749727325432649432041153516375097771963762554912383602270098466197099810015937150405187987499021803242065018398943991501047621619358528612491603990351842100735459452365435431431591575406204695525510213799146050319209786479238952218146714499395112141531547329913374967561339650583741496055194431616017237506909625106519039421132592998372103158319013215727739372691443205614686936840128057637307576877228153169982835533389524694287451461724446992263162710947551122021938757126978012381435917375586774037982060702500972311425601455753288246443737212442800961627967909093519938182687504612388920829943450922550763864416369872536403991554710646974315726199739814209718938169146972515080980300582468806469688456545425052093193111732895057222951803650221708858645056568191780527369108101956866293021947024665253569255170897248811011986887047999529473180831710369863872975028835332205642940325638586568380452895681188810395005098300919269605637121495790613297054292701438121902044519175106083174072151683136993784567283046275120370081463416953284377910582238929118270470019648912574075314621145899792907705970495251731017886298524369643808961990789788687099106109257429618110569580664353050171849722333968969538565620347510400689228975234474318730781606315312673488097713910152008391457413484806851720062671948826728060214416778152095131746053085526276353442183631173790847326159801260820374854701869641177628984009456)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [182253670519659745058643130828068013353037804765798686951011783097828042233640365608537960391451258428684279667773487,661541414027009519999959067587748705887274885882761311,154208622293269334970020689312284954739,421295772389705979241345766607419034574827790488303905340010549366,661541414294694689621336865576721830449791536720695497,2535603468218860605868668309713,5709671415985549354707040990286425612628938995,11463263677204340705106874959490401371073171701,2535530923518062800807100436742,9318680482376395413119150783523278119721942176245369196808,135204869450980281953560946389981287866777151820042,661541414027009519999959067587748705887250696626950489,3525804365470518820072444055919,6277763276800707773355789382275254164808242725946987041199,696981373615856953291196198559314752229815,5419347263709261987839664681678837398628609908346941395385,977888682463163049025346600157196857853686710975540158825237782617180164017491532340513231359]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1304498650105472992641186284080481087424585556473790350644489192729490066149964579067209304429289959903488479920559213621471916667474015895216202853590063968480458867013490422678038333518676384744473406139640271731913514080798449451041195130313969442657539071532661422325016932828950282129546062046046425175843740816977536694911196791566848093704363181329534072847511808194551027990532682927637227019038311278859794807480468833079827646052856644935347936741630403311070260467480548000349599067369235801293088975632449232423995878074509908754265527259936611336898802968107504681450031720381426996739090143980768951540513338329863198359408427129384611741982792592588862132556141958419371900610326002601395546781106831079868565865460081060560109418021301009685932089873156752707285927815476139731447002425868469037705910964054444773295604303705683641195284756935368934068043538095953308061157012380262559402143847135732619003153152229007334841955465371188624529109044284438516902216768709176026102866082680299684471107581589034178419695628004362038227534115776417518534568062003750402678035985256896154958075385800708505329814370802604681656711985277038711378675817555221662406739888128212882245878076101345375602280478679221703464272743428993099808112820746918774627249570646260319840279480124989554240233641166617644385447532915164010113240352356306270658648882582542401410966991684492083446018901927408730428989831829722547204712679809266251523435539911266951374485685085163572961070714528713457763662941849343480835340463639861874011841458960674475742908105217238692156404848358294253367758595951447708109055386055592574873696875873308277363078468356053396614465707733357577497421017789950868936118317694930630222472138587128587114180763080954204206748867369152511429171632224698831693372674263378428563758850997764408301434405721028374619696910335123257586374100330342683942225242780164629217215042728896224055929040746274409162590016571807582674457757295776698395122614190134649537493788409364525614427468038181292604186135582458144846240618695579420250152264566905017849666845655819004907326445003040738654310744616642913183690615991593556684614800767807102182451782651243449861575582357348389539369120724042678566084068317858585841116662363551195578975677526425051311954040570414183864381146723858532275175196993317738284109226358449319955156237789013668112534785804868892830314209701940927865130197254832134521619683430744480980115307495839068037160231409119455381968658039647216817124594300356021552538678986045702920088877412502067001475717204630941873067483824602470303362052087130416864154768816802165526848205059286128666588070093173607067476981193164283890038514173725355410876890508439286084135683847263707221716960957654136780256663527490593222788719602579742757219051448625002934438848979709456365821)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1881891328040485209912439624213,309513052097268525870043696,421286129878573321012618380138959370167197877249068092933763027510,35421946469011024958007,3451175975965272645735369770207246182681831559646136559038480335524424,3451175975965272645735369770207246182681831559647464724611787423240781,3235549067211748852847412358787332998983977355664137586913759445406294,80754567141968935546870003367645105699124329501365,93547077964624722723832677872781006816750867862198,84416120135594476058898862412112122559,80754567141968935546870003367645105641949456290545,19797454213142905830286745475502841,229723062540966451398529787,585836585610678959451349029962104376049989838826270781348122481415,222464192907110905883677449,302802570015325828923575119243285465737544429645710286885703570186,2426592200061886076538619450146,661541414294694689621336865600900494470088701512700819,3525852723093923479182240043924,5419347266267514306710717332553498058878037452681703773179,1971085625805940230863716786392200702776319]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 256213021296014332564894166877080223015946789278116082690064906109650610206752350205564315377166880662141658227614046992526165551470030420696455200179320930572208146427394228188800406928753841360890781834608175959353797446721572652724952187432329994853692616300582868373762258073583799650117652584870758277272558376295386648260661707355870428575761209836938995907298066513887235860834166804484133053367093400878088681396334235042000024096808760711552355343439076768364783075233328776080306415712774578324173735262528454938433423898647423046193279780862055309437087051592220235500336508277210479061503117887985165616428460761591299442182551306413096254713721809720374090180169839883837437354618218668645339741790846614501308719983065805668237090184299776575780699984648758542817094364445014985621989593486633619190118720298524410752005065049360280823506528567378634156201293784397817569116160842463683637149502345000396789377476074636673196220594071776944119952816671779591500442789038915415552152357435860678702962922527386731348432051176114305137125704341698402987235252490400564548683934674928825916427347116667592038766737138700857974730513651688524060497004232791333200250662606422827111083064784654441391267911838661713289894317772848223841807584622166941611902344919802445567364229002676120314339058988729617789258629533751209875459346938377227990399096436012272970821281123471888229869143509511788980778511014510799356036072780430509991576208156194196694917334677707073800509443333725204191014686035292720235769447415789511680216594387159550400832941231273495406622537712234271707384298876683270387972098819825201161693467724947252901671475360783498694922984760602085665751393734125141795051557710525959977981469659144288144485493579715903265345827938881044517079425315528469293290934703090276497743549414455380011473608696559379593854649527471071146916940696524107848018642980549949810654099200283309393591924591966051835610276231255899756325397259397268645550451107296109346786804297103882958802710153118690450699487634355473349822043946675097068337779591831838507777994914416115177842517115475232763892307212605428228420166165708219069808354784428758103648265615014132934527213358252244494603638002365402275505364052948522662157587834006823609283448727234945766089180450650259766856800450260241844841876246285557910820917601598822696093745167885189430325993422162603053497639863168651622916441196399025436656336521113208980534910530008442642158055347943803765630903618306429413896464385377252762079773248363268344239471663181495840682393713135295832731034321531954851029013162407778882713125837854920934722190852327010764420983865415397185167743481072845915097651224863208324839406536091879957589083235515883074984807963934787314707671582782782842941993732482042769541338456574259609863301186916)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [6277838121032358253819598299274928463568348733529561945117,45677368190949369993752153367073519962155180807314,285327154935450905557095725,14006169327473730217698784071055212286018245938,41523386580945798063579837263909489305826183898573723929815834796139238715,1393922861709602211814303167871899021366589,30911660032862813945169569738184014,2367171069615529478855508907363,231604499211120753517863848828977451833341750729323256525503547272654461097332,9857735246822379827498779707964490434808305047,5983521162453583553958765168042929957516613340450482083240,29731321050462966053630474236201188226637083632882332486915546,49015239679514918889503648225655349367737305495652676458698209,1995246702461256898726904462576913185461660357338555790887231417144808,29731492731869910855627467601012356325581694298061533757625845,15542759303509477078329900855787847215536827305999181880914713840744971071185367029247]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 27205697377462581520601873631591338024379075882789413413924788315087457520511749662380425634716498632254286640794203044646421854174127089930799231266784214066398070864107717680126552943549090791378190866685960975425317266015341234603023028702066601216504432632599517783179831398524511645752851462681755065990482298110216610264406841305749025184820809454158008170980611337194947441804197944023023779323797039108209946730561941161939307551947780795880402492668060589363309170478822930075111121528234486670517666365054226322665932268896535540181450944757379969880155391040930893264390630773413215806924482451444369592423044938464655519208703186375534737502718491780418950699915326697786843760899377176056673331010159116398689892894896951948501002619050767409496915676137048887050651523178206729099510465029991486591358515794114228817963472050518196177614915301387731387351186122733034086992371408610721699851434042246323181823382482511775806886752275656561732278297805239801234882467623453878258879817552600365306633891525456794593170415946936275247751029844832395303865234788742516328606426676788930563600014903048773381569262278346400299922977800055138509273105730507078546360295953103048165413842279220709426821947305115714891644041984844948570799515190817066467167449586623826926503766279108688309255614347749451589726539027481570628719391414961053846245059428179499643905795421225703992594576700313905273365396955996352600130035797790334805778378892595750684442685847803893451829180577820329379570440412713023632836651004938576860637504150175617601007381206201388712847225352061748703928365287537503317927726754537728708414756026123259692219323043518518333524299139937037118517849003344507369752036134120044421150665974932438108202898350491762144401198919391586837153715553968604766440347326318529413394824852636204581304278476226458918268518737173658238747423268915594235109906979849378555396066252874833622644454059279084172870091135759931068972429439471837829459185533528226864139637947593219005688061141088541882813346335724744672851086392765897654118243322996192185453198401648466196787100059886175821220059932461223219513276490937186090385621744549082770923318475262857372035409262501075402901195196813692663494475708677280986638764526112657260435285880688025816737916641360998553605553365972544029589313538937133372875478383441878205294841571907717853991272685167287707189354460518167229181059795603451249882242270920371685651937239992710664669303061898695752784016141299414990832748590306817079533698249248320373752884074394284734739354367006804727333444976432288396625844701439287357458646569835845460140242010079035184975778408089907449689045075630188707666683732790105366688918641072186580364974285637748214052933671627471867351870803335220633866153792045783121244904922518176400008077345)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [130809660126839788064889988264372361251703032338005,139213472980127157083217403427882744595082092926649,16552427178829638457863009662686906,443031207478984684551216278019565168420032910029936462,443031207478984684549593675344125205120376520519243692,443033400355894222876514801011961768812766754822346715,127823607717564298898583186817418708526801253428230698635039359872012149988870209854527487]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 705048483542218325962757109189769065772578278319588877295290434656661234978319684388722814535648693113038778599472746182491744667438704296041295945537749394690912604120787043281795246155156966494362930489980288423092133620019140987596872088695714521991296801929828858467056177290600916823636319803281463670995523319391966439779572752373522976991408003792100186150765442659260413574640989135498408768479053646962679297889563789117615940451791239309686042185557866573780416484800299893986009300815333343391461697244866419827755241731961091888240413186658183697441774985498139984681910264261376554929528894548971521802569831086062576041033102681887218323050390726760328453837100881097985820154189054192920780592884262099849839280337550941873779679337513565983284372145857611860367633685594808560237733216654494109652562283193412014826471717675302389072056637847331169613676360751359452220512326495476972921637772552982904125188593619051794856781900274528354312310912801232671661463623281867549318581739064385653535683565453799432267594168492188828463714437783484177722496920515409006706196696661209764769667933089982577227233230736681530750063463198298112205607295875204256755270408577367050229687329053552058171467526067740568227543816919364223593958235619030364715277400186076656815219152084618209910969908833522850987702036860695812068778610590016908766792535852908450018296759599888878996297662164707463529886859933062953574864132765898033046249853805525472913039681145061445900306703369002732456289847102785659263265419440575251454366540918946485089097776028152387294303770345698282729968403463285829768354729769241432542693134241355290452522704766212399562244787357532740828576623251270343271469286579089185510065102557552821047438422956945425829397919103357905765514103810029117152330224956084412627475940290913505175350901527968908812889615738023079736799546646701064587531583864122254578364139240880988325340092926359018810425564002110665974846527550727349863083755173552406113669521324315941495270892682096933789536197458602485477650611654697477470982673128121658080103851239574451243234295301665379180977426847478279723171463520342394577234479854535561888545304052006695496705219963912903617596199226857553830387918426270147558148135997946032027694211789840131293946677868329264043374878962226336148061986851162167231072388040049057231470674311072113259393610863270001051488563377944167387958041144049751771827527086205060848929701069013410943313549573566443595123217849683412049897891780773207853184145451514779517686042348217656338699596106383902282618013878035125033964127355844120315610420151450020695875782228141192857806278755472815096885517356184781964291889591972398501898593610432680664414679226612488027875273391198506453858365917043893473822586758328)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1709745439747808646464746079221162452113438,2535530924109403459470811224097,309513050025372972871342115,114094823460,3733752895034952956850417588262,54080957944211997625682821697280908828170961999950,54081225629381619003480810670405489357021286160622,6277670480946542581394970744524794702405134067527794874716,443031207478984684551216278019565168474082702628149633,252563461552873568113075629285903882626,16771554312156819898857082886539733448978618756,401547308079261194919686865825384404204716550889894815695639992739,25070326071847426437350436355594662,83086567591550176815007641082040965583,730383987151844371059025636019632155519528505558620665,15923396381364958473816292288563251880379636223]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 3927105949908146116945434464480010739042933201053851288231299642212195967388221766824433977555956500270019074028080794539803965334902618325978493883039881870377941258283215428058503726825277827210946020717225475627370789978878719448494248589094886733096273618075241995955567638910380674781048496387215292207305589008800694654194570390490404831270215937216777375979637627613946852196813380755590663447056483614613953298776923411592570226538446512359669737039683003823797756150190595888650520068063076490231996540333546900012340592373703047061937907588630674330683539679671803907123050387656818788384760026115660263371198168086150518077114187543700731841931837313334018653399134640113202375986651844554410307494970477881934447283295185244493296485301451177081221100692778439238526942368777229107640221022344743032276891301554717540780005525851007225347150677003237664211125147506383008123423081264174029570989659940768500292916610092434496212615403750825466242196500015660196151465297189574771442828274348931738749174775511481938981868849613458131646485380156988634353492226710988974990702387199630971379148777967908867475904170632368223794826493025453153655196831411052393598555388011430398821277533433054136888504276712296245383028884299500821026102902920542066693765613905092066826970082654007999295169880917286090934146383443319191410535789316313460592621343718309041950661992841585092046056737701443527876669285989939885864714980579729521588686997613588642155206266996660926911062881688922214056004854819566637440247400496866870404750745035453284873628138827556046920485962968008090440883876567388693339979263408598364088586429092904229999494609489080803413856090525822969377014764696287746901186233334246688765156792810742756145753339633235609024678562909678948370114632210296070024982792464504811529181093575318134159444979571533973917158366589106112627866826647776022375456560284737649715500362926808754204899375720347098981199181940472976944610323813687718805754572004244822402803127027865092958293424262432802257858003494200414460778616284330217079363549288412053021968233493760650002279212571451958703816733120308995997992253158006214902531082623550632298923610665420537742738217025937825355701581391788775145208391677385295989377481114759819433129756922776214277970784169073356366120571216354990454837677951682342038321735979148420625882667408952575161944014442429356387056341384313281261038462667008239321049693753767565606993765758457666226975742913584941252166903118474990788686495811115955543983610635087264998861640926222786388253841726222674297249345553413484792940970048032339228769819526740226092548790975754019152377876904990475489031808107474529237533564875773822000775774710322681661098270155846365801003939459909003194955337060509762575703461710522220209362835727728250431156054062475285253723564)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [49017005099412220117898102602114214356354035881981236835834469,696981373615856914605422396938591485221480,6601679436549316116416360070468860935033248363,3595132635038597076284818217582,3426771580769407234130739911281,696978715322273223973710376501420252355244,309512757039222006694501062,658548258986042498153888025389109194128169993931905736,2079954478262291212853502106371,296214868171344270060182348,303468423089032045108419407,54081225629381619003480834849069509656385101421422,309513052187263525489171320,51425646742905133426147063108711355040196654425328167957617548,85080734143406171230948717427214670740,3451116733381884261319090391250050006328984244659571181036617444678580,54080957944211997625880893312935201168166793042920,443031207478984684551216278019565168365965525245680635,3451278005685673661269753448699926250349201550965387529909303742585852,4697636202909979088363327226673120772610171040489281855265957454124324564074625411366318479346044356122139647]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1866665732852018972462012782645683297655631450680507895664136285416764382812598750801471666782491665806487168787831821666425264699162329772864954328158994113678199081608750055690635101306224684884515205611834929315673042925184009473499459069075222459331853029558566132246353197233161934938495549233662080710529941308314373017476702390833114848542065583011961051382489196475608761524766349211556071099113325885840164191154512966467947816613248042256868854207644721130896205227913706861050546227819358471475590379493408008721724626996674210863488470269637938824491806060793467268277307215489475227312344792473355044805977474378554236017081944781609485367179405056576938686619125199949763871808243824949318462253353541030331817394843774326533681922139837681812583937171521323957599733453318526257909795689958652323348966987647749266407628073025790762796104776806538270350731295814831574563362411370921005696882263488895385632416400267876205745237367553434514439120087887952294558953048811668774929430230128756616319634048613298149164029109206297800287683914866911857860354408142670718747326880495155978532364603310352360688728898670648976670321653775590720377169379209161549616239346145131482942101187296945977556085743074343903450961839729685456383625699823671408295161819095160214489676336931855730833316713383683763921777984953995420175490369120297331313266530809536823603871493550622287177199197743363906065823538333910590815880416642068838897146741897752674109186674188750485631603876197245171404475721897229647131464395223843838222176720196044917809736755265133116671796033584736989100975288612068897238415687635799550007826460430520108277999370048409499124720336390956757953114790620181300816433772586811408883957250995239182990873358277659948387870075015371096857059469310121616389495020021701140065008060085829576237325640599496189720625129165180310078343580122298189818023012399850964040029157394839184856641382123052774270555052031159942075526467483289496386129511632196330351990449269012707692558766446614698901185231388551833175243463086284065080666421266997671156429233936073034234487504670282424762773454765466391337004436930641001416124313446834893730391467072223597096548697478723880848638223790251088897954754422477700534956318704569926474412295747798285420470321893625947382674497106080184441958970268154675486912224931698826061218240975484250583620669271038980118109733250013083114242080985636540087533723285736784204986639603667216105984102604608069409335298606350689619096876577635412599111401961183166453648589435118903515965903065630103276336766143245069641240636903234163507339851684791123242195558533462258386205637669853275733204418226396896071501158862204990668966192379397534011508925037296210575889377953153683364378437893857951725769858909705480654841312195931627799667192192259346038991882286472051098648315561237)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [130944373988995464714593727855463259193,51426676753537549542718889120940558570054706013181581292494044,85080734083956028188793194526219590884,805869071844398939992231453914649164963105,696978715322273232443127900230069263686947,87698885795241752504626615919901243784235481750822,49017495779374420782250004403239306205962893534915694273944876,247858868584808738869370157,21842098019137737743662,3773388746107648353987053837615,769328622486150088150826286283193556086103557945613619,7181700286121990343765012086959224040465554742,79295384929149967406205456454251239013829726494007,10705468509875136875857626280997060832798891320,79295384929140662323318479853249220369626681892153,9946992690741410265521783380201351623794941242,80757064972445117025385848243704618264333694983483,9946992690739787613320280102673036356787035453,7181700286121990343765011791757209694618049854,3525804363552057436403429170495,295008893182348861791984961,3525804364732721121328054295874,401540075926433456162713924150499578879268725880400255678917041475,49016122549607246685636683894183894416011134774415245771201860,4512199708042969347406637513095918845161703492828588334439,6130532961784470493471664578401163206271436150016419093869,54080333490670025081862681109791640967420557712790,3451278005685256768598897606789493292874246340730058185392477461994909,1823251402606204295623313891040521375113956262274155576981330008335060530147155361,220749653898136264363742942619293179941978766464440129241528207264148536221183]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 32124504783228302292525978349121645002420687272164160704010669097335025254559108018234144531645013538076389457793196019318980802175198031504417635011465682804831681335146307182454918983096812795041701710553842530034514830602247762059107694240200940167013463317907349671538641780461428723535344265545358979637329963395910502657769012046874318731941748205918965148357688764789219436821963532952877133250189421443312323044866476190517842863314131929610814128655230018965830260656307084474658360341787679207636753662635928168146497801280803267765534718989117261698894824094621955546113890985088678564023069350922829432303690438648074727013277472846116910983780491043146168673033184812207607402091816541023253981567962089988378999383022353043592328640304447297986772600048353193854999048409470464593309226639965520193030771632765538450305661460802324865407745147451811108325367786196427749802318163261351210515327438873201760893109916396090518164482450678494624891658162502565037515189784270400857017621580804660586494188901991549253922499497313487188214400597874913518901951964134950897498814644640203975684455555921302210796645596298958969388880673885533045989926620555741617794767088913146505286910081716209961428212985998480030521552543111408842097803720654808676450092013528252242603730107510772838999989374484715013492320585741662755933105248250966697211020610169969802217406575514997400014280402460867250807136503691078871255283170310607585764283639846604332073624434696356238418384648542684252488917844484513996637107552688041198625998419381480893158543307655930501062928502774311053575637332225326104548692362619116566307747770181552330614914881431284684867609839503815333912379114880217508555315607597973693809309142369126115156742717574954884934228997417409248428199139950767961354451856853678990834652606676422889863959386861876585398952610248257157557386161661575911857361111199577452164422992149202343424707340322742761373320678509076565888840237092413620057724231649087595888681796404090845730818105202566594273623038722852201342589148157893877882168728493213438097141693347370301700100604226638114848558484725442043544547679910223241092452409444419403213782946837263155623761096987370235255489003199811396617086181830056790406085177583570202489155869890368187449869972160980000119601839272668994418676942948990695522757436913652173777439806386621573104311299165445522389315163553813797584992041125455596173757315236461147916268071094049790575764143240753598308825665376382301131509410218562786115867598092251439828939084202377779868575734279968188162904510850308831610762565535273103707251003882079715522976164973825954677292776169558101086244834061031147492365548489078990586723065650650442770192189686642226061800407520906749394884070919420701778638079522296515743154580974627804273261046833742438316682238683801913327667926482441714302495890760975506967929680478356056)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [6601603209310305796125815565106020848472219153,6601679436549316116415150701873314554975280658,6601679436549316116415150701873345341300858387,6601679436549316116415150701873340943254347284,6601679436549316116415150701873290365450903061,6601723004656956749487358455002293130192936470,6601723005986184745272274327906100190473281047,6601723001997851720810209855741112697591094808,6601723001997364883553764626674226251703442969,11463388904439654683151641105854690113939758618,6601706668443752678495425584668011290250108443,8252081583223092074306219400475195234493160988,8252081583223092074306219400475243613273382429,11463895259223140993219349209212426248122195487,8252081583223092074306219400475248011319893536,446454606192161,93912185362077538629959573325504234263798495501862,93912185362078867857955358241377138070858775846443,28041753415712228662828,27156814204506832854573,22138362966560944578094,37782318842579989978674,37783183533708445113907,227299897428562918662495796,553787821309876709646637782334094761748365871470796341,553787821309876709646637782334094466384263720479809078,766316467611502190926634882888107822325453406277131831,37782246789375407644216,89158201480394388316220900611258478354630194421305,37782823236932497727034,36159041238945516772923,37044484954483575250492,430393384069454642135096893,454574999821000794426859070,454574999821002981101985344,432814187241785500032523841,411053227052551430178758210,9219936205057067802659682910648765626733719530271912418883,9219936207614918724444067616343338011641692413366362889796,411052636774753270959332933,1125480493781391236039934906060829459090579385079488070,430395450176852902573923911,297429992097044644074675789,459410703171490512589708878,309508622806799680625991247,6277652541015104010528580484026015842111600645236446748240,766337660232949508214542384223734970198117747063184979,430396040454651061793349204,532835733792548399663865165408608588135517120063528533,3050500671640547503446545817174,3426885220092193398406937140824,3585227903141820966268334071385,2089872509966198230130103344730,3050387024349290319090063171163,1267796895158452968055236779612,443033400534376411703770106460179462514554395941461597,3050406367162404153156858863198,24990355139261861711595941028224607,443031207478984687209915866478567333766210039313129056,9411969097029155306791018624081505,1148878351621520611151496073465548388621922,85080896432363335289399092184634809955,10385802092843223898330745412345444,85080409585209414523171599816181046885,85080409565404791746280773473163501158,1938410543051345732513676664639452020661864,664309613363294855772438741512761229237865,16949600934236530676075526726183762425562455658,5575850609245694561698136528190170769770602091,15967943419271584768132881035902206019940343404,443033034356036802002574117143528430683397196016803474,5885366596299989434168655217451722157758839493154944343707,3629332608871329382012873781882908520996164280166065823389,870825558236830,60212190480347674467999,4139818997736120915357194608288,4199240119621819168552352571041,4238854200878951337349124546210,4278468282136083506145896521379,111410470564,4149729768505872310988493053606,116242308775,104432131752,855432395447977,57407456582457373122218,890616767536812,899412860559022,28041825482103433354927,26270433493932590259888,18595290918178687573681,418307077136165380696137394,9219936206518792507334926169160605217932467588640019504820,3763492480380850224157237894837,3050406367162458202950262513335,3763491271455210764510153858745,413466503827186209398775483,3629329615715886919894396812225050666075512975835670470333,736370298036833938239243036471040090177431874692603582,10385831768338971542009828029914815,3629311655687239723671839654337578761486174455553854463681,9412127572699358420772087777091269,85080896432363335289399078984052727495,29731419175082220660280852145215641333624978069058249143672521,85080733935364537700691891021654974154,3629332608871329382012873781882908520995948096388835761867,664309613363294855772438687462967288159948,9318015922230380212869398887356951431920314147287025508045,921945929760080478353818806434657024329834323988373198,618746676757121045804217442446972429884602308301992820737041161936,430396040382586855653433042,443033399731440680903970980871374722266785763948420825,3525804364732721114722126159651,36454189438824588599100,3050424501049680358190332305253,24989077512599129068293976579432294,6601603209310305796125815565160064044000665548,85080733836329334115085561462459785165,112542227677688835007479857934718700375971673726929,443026091955568845470619083655040195664084045195567064,51428000778794639907908355841096613353179813072083673425043422,1254936517752458738152429402427266069537437388901214612528294001596453980687576876071768612863]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1106137101593348831363267963030598268957459745212431649716277060621730045097086192178430709647748507279062382582334396824146991290775204275056120585857339823396939662091489284374975078886367774607782119056884584763873400280849200558834878186169066562782821412826769456439144459052972635725241642816948513681752599419789326620725941023315697885532724713122281513125993001985306798998324744627458191074603792012303640110923180138122118245028056357725294023343014166574959650236202918664677455943412162875453046327260104133076145145659703542243977770126490560057832559352401186401370301620116521767166175156678251406067389888876205606952012735841735461385274209716372764630782474855978716266269439076014240650682435652219285409398202977586283889627765632272595434640412366441487467070534252624125315553778674341729668368391826106688707697758084001920462180075768043019243042992630658856376093223488147053169112912913395005908076113534842794826255203370423097477229452044864918722037879238808518902807720974434882882530858916579407248607879411580579080230839161210205696823397806101600916957211763432996289601758952676244297717597185114318156187935564033928905927164296292821918271014617573947269549630283875665529413215985898468001492880531908846108521390420205240843244912888325493859738340304413762454801761349197372079529084030910219679280817510339109301176865437595126330357808102798725465509875197843537152461427244002268339492639626482216069425180679347110347855487706068045129165104673493467802435268268492232533210558125015926319079360914911992594796055349413053729871911262167795078319461182761954392113581275271814810776215383625684121920138910955971483488438836417559839543369603004122274974223802600997908454583150483303980718314009920091464634038908669267585616112912578531440048256647113627955004950735075881308986250012154477395722189833789605671135970286319258302918503327618955669750258766132763803083648049522927224431080216233579458925011451203887294369587041194049130385042169915145785225139343672926963802808089620506786787625997410682969562750421356924337478553624828070638022444448256289055876134582095499346575021270595891129251136687186894208887560720160556143189120946097789296801373564541008237781393900029995003989682150836584487614980827636545929138851915872351208693749387389901415985603678226621552779798420110338049493614568575925115967073982108507782900807750278236668027808660333390966536879651861325233681446575778054800953924193661138030111601295783025655810938899149286808434619738293101944869740408689849642540146807402573975422060158964718973985637191760853731695939297714999446080999649860779635942744766326447246582872580793635445641249775784959489100435538853553866989183926681416835966286591749928349550364817768796244525501304598743709829557919768819104218508975815479535744605377153503355235710458184932932910661233849767274683146904901589650947997442214393672755624570447153453516098096050031044628003711739639802142530949967606166112868050245598015923592404621336612408986756735028754183977453008503329328443368900362942784782046186578645033039966336440203684029496612093057677077775580414578374024209925526846300232177713286813416495389323291703474361533520288676326671642256385092258319525391400279023207075530944614746350076)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3050356800613450082211859161151,139213472980127156596399954022987095874661098610934,163510459935291870470231136093296451913,805859766761511938003639595301477280440687,5983581033967316428331326891638560811429393738167504265585,93542706392387097070831955109407327396005806006645,27585315141253940271372237661692278,90256201412013137430486578586606489867637985567098,696982703574168054883624878086969122578818,9318015922230380212869398887317334932811542749231904121227,243560388484031168573563489280397862037487642719379161182339260813,443033399731440680903970980871374722122672774895821250,9087519874057114703353447971774915,443033399731440680903970980871374279400815005866582468,54080333490670025081862681109644067045617475445194,10385831804613682916967308915270091,696981374102783328121069743014836098228686,5321267547266968054241101824186611569538844913390106632663,33507749037381269220240975587795416,443033765998912497984611829631598566957119434017137141,122353052117056645945247995514792020344329830165838288323243392183373957884590096758104575]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 3936998363852042438414219851820786126710520418058214772141741825572793537542343801504942200313827748674246029269895717204939742339028741230053890764803988559324630195638893039530392114159952839058655090622858700758680843112725986035052337279124873519706299579160678939469268382998150066268299559558333415650066890128768636264027560562337848167163484357730918130484885054809430617565454082054963446539983343226409219527197257179298077534980940142593589106238752304815919437747152104700531619301126374878125780449223096134877105822958378083594337111947391219619314698715774305364626157275960947625219229905806305419230938853393046945210030635689812383438905889084243284397044513268824787735207279279336945535251603410756984181058049694037924944019967158700598935077987442404377036715003005314402154204904653458177004172268101106469315527018500150007459297615441119675338510816264297317145392048303106375450732100389531949424337683937632098190557138178028030695683076452214413674419442049274994812688900097078104285615091974636728436136315656248854609719638605839149893401262148557766836613555357042868862196795920309907852923780484690356705324398780262225174846292711495849108529072476423877435347036543193465901323189430090299890544603442587038141725912819128568766310861341223068341401534521609680371850764440052542216315249854352474640853021565229289047397746266075807594219480293793061632145398486430762585574012424182918625655928022332023819939581586356791009140053298357758886263187037788518208757131190955717228230748107710760356865585324711728958538320034586090883888653242608403378692717742065885074683600314564743414487290547421857825049324996950429723476299431350200730523328259465976260757804921452063588362036357696278305686909154490710893781322827224817593317486644121608081255514630709582130084543397625819684056529459882247802545501696129162013137699576307847160074945805081125462530099079821155624312726906699933616057013985858046802731049940210141111856752878423918122024980463740603070393394769020961750274082767849357391171614426572487625769410173933345719981674714393144416790651478666645834191642728706358206913862930948639749986049217081068381026207216106386561423407844847888142721013086755788668790099629609432172155472088770837639874727270261425411971992891765881545140283428297910140177353977775195935533076344239843334345394562225134079810249245152729126387544743839793042826057931985016383407226619526727791531777357549816822048992465397228086528936690173580551173081214116867829614976783456847780069101986318650523788892104279308997936082868027159224272093313805038482994999086193347654027818326405259698956523763998537461752063608927290283630550251267420194859182865988022939676207905578477090633689196437755662770653414523512131685508771828421830618912453273212300047580183691852909456286074098376804767213214102275450044228)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [28042438037623453115091,2436495720376169118737812448006,309521316328595360207102800,33507749037381269130138197520114519,513811922008060474848076651,98371553559754875244584911535824888811,2416686261009979831313793180652,86602893115806475839217557991642009853486403871727,182566099571367946927137780,2436561009454392650077930546165,33588878675793662202545141379064823,295012731132145826366579705,3451278016533682485428952554363737908294902213195410399379118904763389,805873059528386294739702537329049684861950,23041728512206244876067418248209407]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 213565081330274214449949046280936910996599009732874455463435226682505264820719554452941573626500287071271571402278132914957121984488860449438858142073865246297933713717532915681163371016205955051282754644437864635756122580102598598311299323151871765707126965881136373841956825295775982836825985032767437092341686961474999521373076145909017651085284668539710398141513341094975522937519985293202514937920635733795395319645362364819925928700089901169395325391453719022139844030786377737780285774098059693914983450621630195964175554974922334971702568879546397819347977401405620162095402558886788459794222875781162370833801451327993433994249320806525838628016320275547467749251522497309529128714580580630102046162860491524310902739104667477240880098764756532121982932812853403724859765849998302205152902670073557870431887960992963601585294733251786806138508535718857648118684744953273263777308119269002489563258653755034053696267689986004664514109987152192760119875361293160750463760666786502231867484550991627048523798314121931795184806755149053528439454032399659904053400627231356845503726753337947942581871997434622463861113815113322449378072227659040990560304576714151408628721078207480015742026687396946415104812639759350484004757987286419886523963948713249194156346166688368569634422988534420429199801502779006019888702961527642122763197733798517482568180404985626715919281942899075964620030119730179165152157737864052981513788424581528145704583869238995390896478624739066287242259704187621287755895150061888583039515949391340271467797161406224795671350703267939710532879693263203661733599992569026335577347689669414881169246669009082809555046552670441627307281117115155497026553335531026060449138881010362625390062144593999526845349222310110634905413384206027913177023952919230719096119875435460671297623243843825982997815488517451953406993749991646226002956453346625698003847487818877757793848610638794459894912565794892446050083990449367690591012368368100288181595016508141622055530362371016782643119113390252148822199521119317252445573431656596452155737196522476177797463234627188608482647616645625345733872001808998251148193008062439333928314665946900791823526293611075595520138075587556466964371690436672412154916629963702497786550839949624013955884651873240265702393906989472094587898938612249663469522485066180018941998966383847437520890939664433776614219685767308016031015793278960577542478915012775704144177296636208847750943598997020333489946290686291043824143900640232616200622828681514370024245143238323557742293627842290121476952563936971058568283831688483287069320603781023848694733384450021983384584005570440569433751403143284139061324903901785357863910110721521076378463926680213772708286349382815212460567935178046639274885289076866989790616852102441083529247962905886558286805047524528759576299477)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2436553755899456908317124453519,2535598632220308216141518103717,2436561009454086264556117320910,4110115682525761090597178860751,1677058400512723032909057302348603746870588,3545749223199817133236352673218,805859766761511936794270963781276053464546,9219936206518792507334926169150672682955719822802693187043,3585221858660368881321847907813,309521315283769035771766247,766301851613896093162105417905061078204988148029351402,3763492480381300687475947529707,152333951475410298781787629,411425557334391951025622563964121065282967970428324216573598295541,51428147874416934721064464716824056705255701660988211058370046,1871972089624493958834545321471]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1230883141130642156113540266358279132336767935497641343768355194962524499136772677304059440241378620060056667908058370473105168925867117149641738905656481558637428800341997382708219749630930425690185170697132767523599915411458029594149143731674561558653078383519005651090726115420575922771370744387672723388714467484493235615837684156640544927541095193523253027387594798845692820220533133328252508791214061249637475986884718456826980206928881451726275245058413123099420833869536233545090423876516338702856395882115657209701959610744314057013407213327634837765824229918468442011605317930556294623468291524492951904363101220179549124818187054066083385362233308473169909098711286066740354605631288147738450038733020728493920423137844116106683914035028100356895214818635213717811415637768877150400511252445109801826291200963102147118469090409622516604095614378886447848662773609924785430250775280125958030155526421223300324425649529614472876771242124486652379354893899559198734863814212991209353863213690516380111985506119146898993720669951563583986430044611442610637217026342056493778189107964042337797947469315327860220155720742540334137509084802072709664913583796580052610035512605773125330241458756772478035443394448112990257836000622967825554754497953329689087911242264080222233874179729824151686143582171868031419006690884031385622910298126603940862525268127412333216394386620238982417291117129097964802121474413698972300828791535937140669495330250067740083984295925550176009656090761310736543661933481306500892058557677145136172024337262063306405986585529099351144003153851093772835708573777249174886193817697079500504292729358613776116492581257398060828830481781297976363652585155557731747319902747646994436107580376755211151426569808113282402517983562015274211306853947412828589786554942285151490587929838880437265191429477278681822663233360661933137863171818766716375778763795578192067354472223640406686692004128746187370014055016408951894105346238985400335648352945194885121067260546229010771389439760730692809507581442439969364168272417675222608127088111268567056913059061860693054254846516515151671456864618479016698312171043077259724877490660120979397019517716080413860918243154033346140832782394759593987759876002579727845768204061423749177066238009540470280675041861090408431665399534170598548942154237898668849354297449762952703238121860505360622950855103062895618446602957586742469305788897598592812432013337704592037979229316207513418691850089566762628383488661704481045709241342135976438538319117081176853405524982734694857756470029847691633914926062789309301152934824785639587529461596814526457458209057310280004000330209263553975221353756107308012452018443592739224120917098347072366413105395605471038346591924319254583711113022420831556521512450412011511440848353588315543304173463827131342600297932801557427986141981537050403462526)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2436561009452933263874862114304,6601695778743397210572136820228632560131827366,209895360239445536424754738621368680652385342088100999120237170387896660584143,526599425883414162101814772764546560090900507950979335140676527828,381797235261736181150203263147555509094171104739807359071356381015,311030092826448791344204564024512482713853527931116495844261128028,47408301635257025320041735885985621360282292434608240068585409,54081091819465909949006944831313282240151666223054,46407672874897559124588115189997858835401592334288,170990601811984572485626166767534001998842502440590442340467609763837953861600,7356421622613865183479180758675485388891663778440834639841,51427829336837930667822725836900307439449698582958959234050045,2476109802223597346412715403263]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 22856944713315731064510749314606769671930715449949060065963301752140471458674599078726801012361167106998603087497605627571056680905717710190724224434733598617677056172497194693411276590613576034065242574492795891464633117659661569539166276782189750116347730924705965058324590695028447015207751198614221611424155381273948273532014655328062639949702688000717466213304792846418648039335665486483670159972042047442330287184404822435450384388444595502307861102688349079434405886788327518293762121050359934774605891966374883046161757204678481529607958384145932673078325504537346716613992274892094030112534540858807816935763255518806988334630416214932745832907396939184066117185954164068119116881545239521924961321368694912448524441620690637089780365589810157228583498730446559555039128917042550698088558486575330892008450848813225080659252391169470026670267380971154029196158709464954419048167427397945572072738980135511511747031015781729098567811351170836991738417627367145893217259909168587960515160204875854602172174215556962466386403671019563362400214286348193276040045987704774366769125585167176823799338647004777579787867837067175569060767501960888923614292565872284347178786620904539216046390787366835618607041483321186929470715652226366874197468660207066656388914785129990615715072972231318412453572323793034172182099142477250075379962328168185095126693137318936042102192937698561635360642215510819746157517372757282307728895217713716357314651029601743950464625215407740751819111890868277007192506594492772388972672770157465034213858942913397525636100191318551326034078643249372070089096140017594037499025747385960380874087418416309044137969315752391236018023545863518870776114798299051864657495129390513411916095198018513467039526018009687211389175820966972939971309845928821403428986139554874906291273711173146522708856326872774970634990649719132370475540534222652049938334007430484260636335670210490475791544028691048326540482227158161242532804200732496662262346208766363756484441308426178659484903132882726869051798287310619582472521605495960572777107903947925615846591927187146333099587613916630355900702043138281158263524306708593613132583459862210167714913691165711105513958282552538596542231169153592345330022071274318113343000605413061935581685272454236376310948042249807504801139448117109838509689700534957253808310864773313780844966850374630519048355183557651728328944952516117377848683623320765177488439747789313606238112312853409276797333898966982019138201437971853145464454988276611498765244461674177557277981487139781306640175910214194560630931936609792954538105086378309883121548734089633153462721399533424886504420358200314935939412400811503542203826659842666408463567268012968667074939719733513165214985815899836787723907555218828118915116197207466002019330790202)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [3525939781690832548971416807534,6032453254477141732345799912053985440515553059068636326001,77103905656923706592079835640368359541,2436561009452933263878620211429,3451278016533805177860037954813515356357197236162659786611650502519016,309512165590534122772392169,37781093775510749341930,188768306279685759624440308749726017862,6601712114956520151925655083881255994464856392,54081091819465909949006971428124071650758581217685,170161468306544416700959525455744788894,54081091819465909949006944831313282242350689479124,86235198298302015571227977267080926820847454185976,3451263194938571364129801834600071927581955230564088143944027172956671]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 45324140951802325546325707492416469746878939539625933642478648761271418538242971263385376091418318691334437677677190655599423872218448952223420884278675704494841224808340105331046255755450387445854682301163938349397763337772570748960128259099199648607595867304784238447970644792784542005777418110103444189028988753193849851132087599348790033728122364052988693252404366859500723957125604755441980906770955396190390377114824302687701040617385643142960947420361152205205573222807693137420397335635874521430474868822558793684232112104773367842406439082707048064231338109177407135451737323015785138132742661617393329680531416150249451067813574801762981664631672616961462212920346511546052871582089991459776421524698124171332395709173279305227096480994173842757199234090890122963538094926011473143715682717984436877226664901946525386844940353028051241508973590187181219948899556657180438314226314600523913565773630978084555817047907023185775961829000693784246448725617396274558455230386989433028777944621959133334107954103160897940868374612106940906258428332460302641432339458780777610999761240740316319811695249548947473647603764748427463321404968332974027327575281730580024238126311921390354796869832985147090629103813215332361543142060521007582007384602677341998946948561648420152032206810067649046389809119071121508926795624792134062583379090197782033330883703657224860714560645413401480608723984514142487695889030870047658773061289578336380251552534308994668752761085700736936095626726887403141696043596167536135515341806372480043101682821115779262672601438290013148836248378638089785932801325900527173348296724004587561610171539756443538862015835613060040719386042488030627354015810263810414020488606586841825724756061794020401889533080451696836337279224111522922242280149494823477042469969462826609871701023271961502588515674973406234251222861147428353878375092414277548240288645023835415581444332815172887143320204857837942223246976252431777915938899172441827742805278140933565137069157913904764742711462579033117006457924013629645457111976116949253932308272921010754180932660192081986853637246209058590989034283099489268582194436449924335575257633123203414058630433081541555777374714812318802402427405518813668621919221445690547129136937500763194273792317733866471400975292303051004540418518464007105561835836822750784707212104286948267970287607636671839148717851629831432318569245640226391749752122282626146702218639630036208724587163799603468570700672240667006627111118086475305825943740955473175148079101450509831012033265953031786747328268005943103626336644430577072049134208225008621422584232265943581556697032726343530151798625460751096442728289670229151365640191109763352550491433445805684867815447615116605733656284657058774422485567677792568112044057048747819301637429979776126974)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [805871066741137354806169045438062813702700,921945929537073026368512575019300136805266098192280111,6277544766228784339187614909924857625557222966404848741008,243560187690302491971423291504422318599195542311836689694632766117,49216106935046927298537060761387284420451148239078940644141756,805873059528386294739702537337845777885893,93542706501290083774451447676904323075851991050951,62074259797636589630012239873090862747646893935891259744480037,766336928634495606288629319776282383760613414341110656,309521315175594678951897985,6277832119373788006716451387389424213484999587028500671441,20771623891165499527020923795074005,51428000721912264183329217695435399965851782270189070774627316,20771623922597570891108249540291576,231611346228775810569689366374740663326213404675833715704137622803083021839359]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 7832212402853988791545503782564046951221670450927833679481412650543472594298484181341226889580181936182196877030564806644813688499281278422206224224939270225818665666350408479066820545916969964190711968368031003392385849863708826435981778014258824491877913327893090752493264102238163925340634036125092702857506657992682443306084581346334807518394269596686717453314747215272555188867001515198704950664450998584982502790019181246570221099876463297337139522643688241514155298260223109038242669291621174799477773878777522209067603689112414111780187968767856478233706855137085177329729041118585548402490336813723469630369739185359618896340072766779162497453004741347613524596291680755278268876201512216942539583780238324552642720248555438381933530129665129155383974905452172148152506918898068181048058750236950995636487204281665363661676037832747231511104171375383954996829284309728664013246144223271893055284962084396385413588757578788328694169679301461022177292639272289625570149441489375045388453462782231468976636447107103327052156603604588189010729790044118667530109878045720031984245652052964432478847895778769553894356820616080152568451159942502194731796520138224389362669214571401385612728786478480498665246506441989922741704742365693461788824479743432804869883940871715635325587350047408385668360676955624559896626490800556737611991083359044004983396019792248271738247557593022061665253172777287098705156437177250140056359769983199774885184948812414507629057187907359281456799442252198143867255999538509720600949121582189207747069129270474835907675843742039694426930842076658738246709029521238788835766589127296709799010758809645541313103033575741647882342349372651120963301744806726031112323481692520949134126961699552446267252423894420582194950739101666241106464691422146180629101906108011764694005375591081524331584811316801111354268891240019061345924895434905601057914808353365021828662868461608405490935920889121948849426347959062364376813198177504183540807742299231630240556273414884183882215748991162476941505326747220669196385613261572985579593206801419277971170235691208589701731246701174015562466700097105705252012723336555849578000538848485747677145593866015795989770474678301984260612304328748760307674222185656661449725357057258983966901050184500506477579157560312066296489239381804360543129038518136900057330643949480767561191193069200058125411949826919066421366651746806842106219303097388563634453273811067490539828348597703150437951927823330316705115951068644063766414292706071894662392010195564739066896369083961010219951942445329555727920036539245033748157904278464286058792571803734318575730813947712719077193866353311396725424343018458624322080222754072508032101690948251084439167434792865532053867425725027830567150480543662654178346131777056423872448323702153600612)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [309513051142386641504398349,11418787410054909449513821902969961031719119984,54080913342721600564426631478162325837201550535859,33507749034961499083568468100476133,93912185362078868182473911899803864854014796426477,876672398208250774385377415985987511577838,6601603209310305786218668030696370766057762031,6601603209310305786218668030444118609121570032,6601603209310305786218668030660315580759731441,6601603209310305786218668030660291391235353842,6601723005986509263825932754632883346493861107,6601603209310305786218666849924579675272572148,805859766761511936794270567440319320485109,6601635880406350236291827389779448100568362230,805873059528386294739702537337845777886455,805859766761511936794271035852064230927608,805859766761511936794271035869656416972025,805873059528386294739702537329049684864250,805859766761511936794270963794470192999675,6601603209311117320290928860090675748282363132,957863794311335181251021288864992894323775967956233469,805873059528386294739702537311457498819838,138849257258551397308755139780791356185244414700799,69062554065099783684180585158202256924116251503872,805873059528386294739702537337845777886465,805859766761511936794271035869656416972034,295012140764128321248980243,54080913342721600564644512552444325434228535651632,34239318913358515432754,54081225623937101132745794045622882103722706398603,152333951475410299587095952,1995246703264823967644113343694127904186298731946404744068559742496189,50222846354302836108633677698404342026499505687166912079785406,54080913342721600564426631478162289757826728127986,54080913342721600808053234836892936605993937071613,694466122868198610544190423308962011135063967780498943]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 173517681247934165666384165553584630336003857016168064370161455547550260231811389892350270388504166266995609993197669916794200836361891573447686619503934146595790252103209628864013078666786600137956632060180732223886238658239743756377383790353094291158877161303786915750080938738286646915165896734502915669027833720045714487305573404111464510999299442515978640576337256635335175286072425618921037365969174520451008601427372456401367494258977402111120971422571171227980839545854765735228345937213436406545151896613748168163256467453657696343628736437884593815457335895583000494921611585526049051115280804308296074743138224527716035132611450772796090347659707513954189990537445463586401976366881683778635812006819145324969382455095675843613020479709312230172482748732679647763892528488385512502452915227413359878707040370426530570987810577041149323937689269881636287867158239084899753212032913357692855325975749278368660437323024550791911424960317737932083858894792848268301512483225950156734474779661033880425543318357682950066912913576198457963018347464299856641008361448063218157643130016378090563289253620274130411303301238440151844124230969556293291147752354016242442065741285154505865629287197512441445310837285646803847035289471060808744617673211006269149990560809137862668907568778404275872120654315739119823728484873252935170763347151092231272075069735744017907410290053030318173361901123694095699281881546328026906476713386657607978382091308801768751104403143058580131074357882626380501320805547157953526968137115369104477011530118061044398958571216100580366147517293567536700758688149576331174613751777754488951187035320890648791677205551440814750608196670884717941429866576161334478140195156970633166214111037499586642670250938923023728490669507687898647705203147158418781627843445363273233358140285901653388077270856143579416311246954336006493840122827867379611561536286050285032545561859353601528525490130306354287406216025698593778337109758746921258936403631517065184918604068068224902935601971746039609786436117602388789690078441365421189969084501218884846753511733675005726896484596790037224069348634693268597056286495099319873044763923831380146690414223809770193238084228675602456781292110723745728144130796509118532096929891392388979795671883672718047230830025486485901194100914908127024719803957630262699252176526232045314942813604679560648967552210914104042262777710467714364599243005639736201983504836494764527908028616767420949156113604792746005127197594834047893934064275362728904331747057357709795379525593470608640908725978074006028223648725750644629326209447973755777420314384297168063768281113756315854672031112035224109883980265518100394114164464179358997808757197182877604682398054221834410060947762950378990081360902548859572510570526491246540116473435271011434082019643014663582561041855066961452747806827202741657046812449245809041628035968388298661023730573159230169392019622340603793736664316406655705939859260669663306589)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [98372608304492315372820724359053111117,78929295895980857906682392972134222064299654541136,125625920423923577723664406496713338740,64281151102970308737452640907944135883748823354531277733556087,229722176124323848435167096,805859766761511963391081807259267752718325,54081314859585002479648452680979971037216474329082,5983425369790266261030655415611913605040345647714619027453,31480548039737127913384360850780159]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 12042929804128221434609376679000978106305981595182354666062578576620281209236159291470411247790060321755993887630228883034850395261572529793970399827760153823743844353336400072216028769383063202717099635153832200711731144643157745786422945295864633592223228975017206902966201469087145685594819677840160457398622419495159218062649096380541462235226036860489486826007139060526341052083370096270022594981194091594810707455575754014762032209694115140904400448395138346622310656602810148006066333929078782945830891863593627759664961619836935232308244831572291633285602935386183614189371111007379101910358943869437971373729538031486114448820841576051681819302736447617675207539259996002548141624429696392977517616304803631791552098782161434449387642886345637074001295839584137150225832863689653250099897803096331215792327934667733512803201213133170275901653017084678776824477278956704477771068118767313682898455519139923391719551105172179068272112124331085244689715084084701400478827458526973373540061720258173140481417547801353899783095749880221914459581625503510287339562313538276278495506599139208152327394029589638000747491040211538916971797143466115013886566537237803663227176461102204889733845869894877770217067998257720751291708407540181886123325450012361914752096234440897088250156770380172356409121046852244893257402795212268244852336197837434149263588793563210392601412549911326834020159730035645102403625781066255586736756888766309282300890615645601882601703034355589070223367769958227316716544909353680309588947460140033275423064638008469919298182390888702058173058877690113383023778187515297940025709739459799865803241252238411930492102666496649539355244352635618706132953497015625009945202421965229739442476198522604448573927893207631482336211555373241740889256005997776693790988088575052129390947444681137005678177308808212841514043010724645355854659490894485883080188006644721458256193682359185534795609589875452767078377526306445866524061021051971422003295663295099998596813653661627873646031662855545468057532279788721485397453152212788293749531890982518235170956252715396116510834546491449144920450029868066331999999078741978646926196095569124761999404999991652039419294823997608475997847788636857483996735869357386785817972788924824743961496148161156586424458911524444564745910755802051809953233388130123450535955919668383124637086882581413866214053653131117170161430925026993516237995929035268040726116639016851065861193951395693863697937137767834786868737016209470021279378955168522377947257862487779435191706623858189145328264017751286538361798900286288603686102687261912721740037976308177558707420884891906814755056369494387478492789830485815796156231070063556968854324168986595447105943180706295601171442407533147270035683470343426394359205031941924802156756841164)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2436447354487362119921257050328,98371553559754878343637915919029563620,1128473648911577579545711686100103522878885237705306345,137757681030514551113789514374402315880849424478457,2534478546698958700659833121227095979063310415761547909458447626596617,84167009400668370996876382883296034498442758978349688945438987,274503512661497167424969625784716783887,6277544768421795053197131392186699236614825492430549971331,54081314859596301404529133252602134802616854442477,766301851613988653954727953147790434103037795442291189,75532071601334996534064288730297830331021070217298300516463098,27610274862708835891441731727677211783380798051357869281661351996940907007]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 43165796290153502461327040104188828899084536820843917213900645891961287706888153953609882617106408166278973582641794875080403280264510889015270440335314592918602781496370201537798491777594928632077732177822145422898856864913948310815519937297398481915650479858129278733209334040746815091379789018416119792559204870441260972591820409899662413412431161643764310793182702435724026274644078943579518040895796207340183657207462468881612043719967349813051366464030160000098640208589112118532253822281795922161059387421483110328093222078315640152779302302445672767998252221789715006909160025680709916088247386171954274403499806679836067540001090737699051101170506433416204172674716436306466214128781599852647714829413730169461097902850225805983239159447330135541247942272104664041847876568520423843652778189856990324749885991182352756128778199361488657062060198628380951181347713046713938891937251767304869412238507740921790990086330466574707491234252471711938309937889745382806151439017743761786449218993172347694152573071135788829574875133619694493311524450988068009438755082340928295277500682928537032079960863708714923740890375466055939154681649941635566232872919682547881071853639401369815187191562146727584312745758986266746556266056285323183305051886011866357044123869461964662335980191132787777475283951718584629570887665621487100129271528162414670745711609369956483625332175956690929076532625200575974776249111233717280722289067084987628940656290603707934634970391006152576277412306529829852730941794864477279972229523065688928958661095686398053723665493402968047925420509195028976171119309673441910994636854483551588743160008090499877259062910653845735366147215722760228610156745770007883763902647915024975230395238406289483833316331718805793331061105551511089361041441260746280236115745771607140376339569213684484946125915588751270220429439630040563181107695798920486308977844389021936797610826513419719587522768746112186216796052984144772102680120325107938228147133907135134143848233687352040264105329245077277277714256349442545178524054833222369376075514279028293450320329955850611523376836832697300277106554049210917521285665418139446589388987237632840716144841810042582372173733932028989204686154183253644404956514715579885804987155979484254727641437262965034586788241821101741729999893581254771474437858534408315286574383317191702649920739683210427877458494137591010348751724524997554194435504845797242148202527156614171207918417767148358887404124650669754629208113576318672568956020326798986291497193952413638748481785601976178273215451217343759803271229669961427520554059936765436543020157526040063656030543119582079522245847918782260752293445417678678963905905863457048849413614944001965276553130318842976380937133982774348617857784029863859264865715834998925255009237170593)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [89161413348519555892520042623768867298595360797196,33507709420880832247218826127176211,54080333512457403026754920718954379382188852146909,805871065686392617365893181614061217837944,54081091748683188809411763764203384662717505500030,15254135027501320526734263063442304,6601706670437594672172799394023724079693886446,6601706670437594672172799394023717482624119791,404832289508894461046049442164183828044013396482764442151999697919]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 572716634224184489687070773960706520928372941874705481223996503544532850748520492148817730083675178884718588914100846819503826744085296270688835236132984270060875817499857020549411132695551120194418861814780402909044063634844233929878160066962295204389428965818642695830352979579256204201553605690542754308987297193494359104724112141491117526709560871203412558144539263365992790831377857045031629522719789171260378075108946539673697496194090068196358342710813502120846227625348641634218923026025600023751058699583284244270962332050525690667508200629290667566528947855894465984580822610915588843679396544117274730364534662105430893851452462833049835800842990948293314288976162327137129968188572200003408186677843634921549469428282992077499407272599267566900042510036800476130066880156362689504466765719946994660885395035930846914053232778914315719508127453617068826863403595306978355445218695836923769059175958751672250764222698410424065490904610501944299907913456650801879801181083655471181211879745496791237074680544417214190324782865357695141163657990283866255869434381729279097011328030407001260813498421485203254635744803352377413066691270349633907361137434292923398752728255976428193261857429806088098209895453453924249222557918747250606324402832360623680014208567976240894410528998050284244576801329475168919511117520047952943580049083341245368774792308770778467018574027955931931992930781301511827944806744458268543732803616576026599423974906645320564441573673226807382598834775115993969055716974977479539461882127126773240689482405035071337945533717146580888007600254834236699806857456410494778414626817798658736334276492622245007366879058768357978339769254637025955229848218292093866591034669046873510290269556077469923454361407915071820183262547194817073591362505892772393714987073689194489975699045788751663677757917956499698619217109985737960036094782216275270384316592161732691369980656568180049639381379952886963576400092859470696781950265030613775183738169745002155841827786917965283358698027607239111001416496288679427839094769358823092497293640449308694835173757763275133804663123716711855776530672813271190209853167183424357775713975361559482369200148387789136560567905303958029289268586355755165264710716759631731613877751128672616044353042269453389432711347455586066740777040468187785567159632474061545900699165902043168474431358324052815878988121687487212347698826502480806047082211523655954787775646187690515262792741256183913710553824518181588604441169014420403613956916741225697098594305068104664859597730879023302427064286112774371113609184953908782937609692122113806588540015796740679933317707594598289821053081421862735381609759642681480798766955547656532100701155115366992369683323839033153836159948953806860130812242169673)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [98372932823045973799547507515073688819,98372364915577071552775636992037680373,98373338471238046832955986460099409143,252565327445418165616749825443717117187,6032345481882494577848627848268928023029605943900671767851,16770966249061790114371654412013339337535845714,80389191759858799170994158027167335930379660883382,89158201583844216680216267023465034048315256141295,9219936206883543403231993875606858821054274580540585440767]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 84976444757870181010250408699162899061658789415830958310883749240021631957542517453629786454765439329351588389580003236060129295022279461855557738962180344264363711963821979468053060540574137164061940157911816949279725850975872609974715675479957752148450528021350891047221133349102586474308699226087057101587794344033530498547527586975744847845063879025241642079673366448693809258746352738812375457192790784233474583433671811801929511714105592209693579738718897632095818565913589255328984038030882190352911570871197797328789963000294804489046528504415604642024234001906687872598711170355685151539144563567965358946066529833908555929414664506395949060982232260517027678421808379146108378511662603083630198848722829632948962949106353276708384471982770428013593952767542617629953946816308606651187750497120378962163632200553585900771324875199514942417462018580327231795327479800007991838420239185566607178001192443853519857395860868179819260494604751074553136707720167359102881955797216139590829438295509707736462093418946972504582782683931192100731681355801551457997617079840982231662483494921591692529321119001953180170760087513774507632037947968659101540547154163470833303966520004763643319196034438067401458559567041079627468300169422115483200954778022650862225142453321910264894817316594213207937934387101032487711686791213215945276437960760185010636822756942691360818399347647246590574648839082250166056692275984060203891721495714756698914348940836261824958211190402408356615247901966952624303395109655414987957018708756158801458439432653593988899915519114725614056772868201502202887432533136124468766961662536863690682850113417821581130181866968455841513356219291155821187600273648270392989302651653311266046320854557917790307394513906391017194642889440608587234495681001055212264186468436562598044001666138536806428147547340981599680842008734323757273334732770757471781667786389172434379948507440084548765473738577364808055487085058055631441413998324162540958436174683250086959823865095257930044553273866246730804643908073062663787574603020626766085652301604972082046311248555221674085977381523928124372766357418604652430405019676159582488380047746222453169240194106621765163700207205242283769459848985310330078124593876226610744100274872261204160319235208593179562286279915140957558400870939494230223614137376073721408960793642481546424361994000252266373976187352163284653483872929602969208531072317194053722584868472789487495316503590096263047945899354047959676859159648935325796688725233028558786151287236144039262293254708436441638826268413603680953611384077188738457021192024116391666775227197518113466487535978583793425378515513184492149041856926415696833383179021101059447486903915577017183426268649869797949621380468725593187828893373224569395476412806817420629340976823113589842991607127577438873232382597567170700863232729293397083061079520)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [12008246284149765026483990451648169]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 170 s51 30208 (Replay.Compact.unpack 170 30208 1789542093913869699530424492989096001679135525763579669489805897374546473785225034543000912668119854874466269128115002658209931899582453150960060727640731287791353875694760399021877014733936516624318206977472028890526179750660203900670159930629955826311138949147076417547668486048839146755814899562588600015779836311493327203742779363789944478513451122610562324988679119556894145430084353816122309717672105493905231208731618213424507382942071597762479332574119419667326146407993818389165011463915154732891307777533092620937765716689256311962543917826347950144887341061433715638444217504040779247814731216097997978363238273131110827594948511726195492067255611131082148903522782717252436877489873318797029528132063980999613380596969532066957151324143767383271827681401388592103377563502479628653297495839565484799921884481528638931872615097624026455957367678056109830701905544045376063881582029371580995677062962334683354555554906315027220056835783930115972125870)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 356811923176654764997343677471534432947011584 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30377
  rw [show get s52 30377 = 356811923176654764997343677471534432947011584 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have bit4 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 53 = true := by
    have eq : assign z 53 = true ↔ Seen z 52 0 := cell (x:=52) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (356811923176654764997343677471534432947011584 : Nat).testBit i → i=29 ∨ i=30 ∨ i=60 ∨ i=63 ∨ i=87 ∨ i=101 ∨ i=107 ∨ i=148 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (356811923176654764997343677471534432947011584 : Nat) < 2^k := lt_of_lt_of_le (show (356811923176654764997343677471534432947011584 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (356811923176654764997343677471534432947011584 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=60 ∨ i.val=63 ∨ i.val=87 ∨ i.val=101 ∨ i.val=107 ∨ i.val=148 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
