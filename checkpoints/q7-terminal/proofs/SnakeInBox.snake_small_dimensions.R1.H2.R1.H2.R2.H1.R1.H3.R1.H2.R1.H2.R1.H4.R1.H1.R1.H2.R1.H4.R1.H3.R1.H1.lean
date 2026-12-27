import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
def a0 : List Nat := [39464374273,52349276162,43759800323,52349734916,52350259205,151738241945607,310099059052553,362875617185802,433244361363467,362876690927628,433245435105293,433251877556238,46981419023,340889143185425,464035519238163,138546787487764,138546787356693,208915531534358,208924121731095,354085430464536,354085430333465,420056665133082,490425409310747,349686310080540,420056128131101,490424872308766,420056128000031,490424872177696,490433462374433,367281180872738,376077273894947,393669459939364,376077810765861,103365637017638,389274098044967,389274097913896,420060960624681,525614076891178,384874977660971,420060423622700,525613539889197,420060423491630,525613539758127,525617834987568,164945268412465,437658516033586,446454609055795,464046795100212,499231167189045,446455145926710,464047331971127,499232777801784,55035859002,60404699195,64699666492,60404568125,64699535422,64700321855,494840100851777,494840100720706,565209381965891,494840098885700,494839563849797,565209381900358,494839562014791,565209381769288,494838488272969,565209379934282,530028768432203,565213677457484,530028766466125,530028231430222,565213677391951,530028229595216,565213677260881,530027155853394,565213675425875,31947657300,33021399125,31410196566,31408623703,33021464664,31947067481,31946543194,31945494619,33020809308,33020285021,33019236446,26576785503,22281818208,3664450022650534889795930886241,66311589986,67385331811,65774129252,65773604965,65772556390,67385397351,66311000168,66310475881,66309427306,67384741995,67384217708,67383169133,60941766766,60940718191,56645750896,302267762492004626020765809,274910391472242,266113224183923,266113223659636,266113222611061,274909317206134,274909316681847,274909315633272,257312835670137,257312834621562,257308539654267,556419732115580,547622564827261,547622564302974,547622563254399,556418657849472,556418657325185,556418656276610,538822176313475,538822175264900,538817880297605,279308438048902,266113761120391,266113760596104,266113759547529,279307900653706,279307900129419,279307899080844,261711419117709,261711418069134,261707123101839,560817778692240,547623101763729,547623101239442,547623100190867,560817241297044,560817240772757,560817239724182,543220759761047,543220758712472,543216463745177,279309511921818,274910928015515,274910927491228,279308974526621,279308974002334,270508586012831,560818852565152,556420268658849,556420268134562,556420267085987,560818315169956,560818314645669,560818313597094,552017926656167,552017925607592,552013630640297,3723878398533908730531425292458,3723878398533908728332402036907,35421874411419402932399,295012731618624758158037170,19798008903380193011783305884504245,24989077518643758166367118157287606,19798008894916531484673210390745271,2545510611620262916089027629241,2416735827854622320786284351674,2525695103050705262469591109826,2436495720376259463441191571651,33797930334414243958983,20528215268028465947680331072147663,295009779833293012843761873,20528215258356764188438848204869845,560802207338715,2416724952097614850520433430748,27747218134252147839198,3723878398533872701722326700255,110876004576,135204780247999487831008955497707008274907452805346,1339507599233503450331789311464524487626988,295005647204103766481146094,3525793483072124966550763606257,3525793483219698919154666082547,3819169040028045556,305890850151293329282339061,2476144861367694263810946142461,560802207469827,3525793483072124966552911384836,3459043806687236357,37931064005943440937224,309521760167618547120083211,309522350535486500937535758,20771713134087657903742970188534033,302259497341767517918794003,309522645683402679970107668,309521760167585557207355670,99599683863,3060335283479269315645158265112,5442024358654124405543910168334980481301483804,38075268793209763008798,3495149591802810656,38960820573146229903650,38960820608330601992484,3603213990211227942,3603249174583316776,3098819629112496426,3675280381415919916,3675315565788008750,3675315569814835504,46712951092,26861305980577678692661,31583672463447323906358,31584104822205691007287,27451601799733551108408,32173968282603196322105,32174472690159508328762,33059466045735098388795,33060024498686499098940,26861594246142497984829,33945143970446965805374,33945288098829181194559,360275538129070279925764416,27451890065298370400577,34535439789602838221122,34535655966782998516035,35420937552734740287812,35421207775309989286213,35421207775309989155142,120960507810119,116561923903816,116561923379529,120959970414922,120959969890635,402469848453452,411265941475661,398071264547150,398071264022863,411266478346576,402469311058257,402469310533970,411265404080467,411265403556180,3855521139105272150,195732665831767,442057099481432,477242008506713,512426380595546,442057097515355,477242008441180,512426380530013,442056560644446,512430675628383,477242006475104,512426378563937,48701314047981123604835,3927587530309964133,4215817906461675879,4215848693055983977,169344925602154,239714206650731,450854266245484,486039175401837,521223547490670,450854264410479,486039175205232,521223547294065,450852653797746,521227842523507,486039173370228,49586865893890972717430,4323948278252310904,191337842971001,200133935993210,200134472864123,200133398598012,472847183614333,481643276636542,468448599708031,468448598135168,481643813507457,472846646219138,472846644646275,481642739241348,481642737668485,33060583070399651058054,37487819673484642947463,37487819673483569205640,37487801648089943445897,226526510551434,235322603573643,222127925072268,235323140444557,226525972631950,226525971583375,235322065654160,508035851194769,516831944216978,503637266764179,503637265715604,516832481087893,508035313275286,516831406297495,516831405248920,37488107939049464074649,35422054577399292957082,37488107939049462239643,37488107939048388497820,110337102237,551988661916063,37042233174465932136864,4630248007552471458,138853807111510748145712965403288394262888424837548,102284038574,3773381483992306403339210985903,10385831804612796554405292660101556,2337458099824385562577063776693,37783417923231691837879,295009779797257621170950585,424462765625787,37783417958417406103997,2416692306525116194132773704126,459429742229202728121930179,424462765494725,20771653708129330985201923576828360,170161387157183600294718227028892684749,20771653708129330931158728048382415,20771693327047029373729149726495186,2505892907717904720897030984149,114634297814,110875611607,3733769827966429944173468783065,295005647204108173386060250,3367337155829698741366789116379,2476109802223597328820529336797,227304030166014491901694434,4558164018255499748,101211345382,696978715322273213097510593123601095463400,1377609913728114161294613526773420278813167,51629088962140179938375795753819103819669444536397401176216063]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1746660813066599709908837984455568150762379275478973913429111718882311466284334970123386075075958075517171584673337470736095968526972120559433200541617005056266210258026894941752094745991858280404846447318765660756125272856704172081913511785892255643896038894431608676828002227350725731213258206980312330330896171146339712349023873034263110059224823401185024740593430261294020704446626568222884412428585147882327583156023097283861896793943284900946481207918828642925807303359673169766214701872380652058732434245932694466651112454857871388232716362779329872398475822483697112568318491514959792122986963239249664921877223867660258365428014793356264641233572196906633403047557554394610953797601787229193238737682476917653886455342515279795090706925020277869244093397816638143172617183834550569803430735096141827982615210166507763984126073458523266547060734038779730524889060963165356929740870802329340960638655581540930779765749663335941033664388091480852924042305407283143462806731485758062535062853400711025292619631927864429937666641995903406445058901986275243433675662725431665628496765324508549294512060905091566245341514342035179477528461230108319887320195421221179786088979815160875781736006156533837478282487807286035424534481488413758114924774561935765698078072724446718663592691936198253619937761614275975369925582648734904503952226491500959713811760824653345356729113720767249832604302877885292434805757785925668557359764745922796705049229578482596746110699089349917944833870470893000452385594699394958093360484942826122757849024371906520375747497241029927027130976885226454588641021359455768691248279424558077191295240607890711141040651133637263210482656698490836150980544505489635725082691314347593389042766192701438233040416933124669667628802718461879783854378348496797968843565757062391578473403287405714630544629536927104204891933126305801755998992087038754280666604113443598762337514549971724661847681890616798509100929210881236997412420909374744675058368099012704950582926457376934661989860503757746805084919387209688494410032025602709828700040800941290098053917104852507147656476900133176465334437316777364152977820649024789670630622037721601953529246711860271732007111303093397027417922855409958879818310323652012468678025527309619686280358196714099539897163193528713492844054251180707882967998053017540060990098720281833134385934421522840774130758238661757995488011030616595786214952624817969287670190274534675750486924087323582883819973656783151263304673524758810570272962523062875069262779135457435585933780045659982164889947596944552123362646955509303805304000104804550589572265267458956315884895307307412064472290973575260057899806071125008900686361486941278629109868514638944128463755438796249535795733322832266263841285264149512042366549921716728906705382553424873763139840683279995305387917395544428323442808504537867928819085569842428173353840146238695613128009043504479747185719365756657631793527360394993756182171318732877514967571047324953683973044228561317278812366480622408176096392116828958609921349586408073982924165695533046683629927976295672287152655076339819821666437849519038663647213399039828891081827157352570303264988974585264151446774469986259301578639403573247552577207074864646846935449295738989137588533281387464233515939449141904822395357235558255712025498608170361818138998992296414945783668763524353802176003455420412903694686958437889659717609318840644148112194767009679689295921016682708853109170427386333500621034782146452172509079926918969737938358316013289871365662321387790215658788382555906081460119258436477662694947852140527840793160099014928994174741351664606671186515810405902813057042293687356789008795718350120501057420396361086707603654518822164480899677191434491776784798501571899730018029706866947787958899029340353032136866089697443178760436955692321165958419416822133894798027796560354889815588390901908734638528778617352531701357381791204230008389877670017970377159650576004841198296626736672637437303639045144615757578025542262190728540329064080813220992117540257520065647261734444164214638112069056869228258718059886473179921328138052796024562470924999189634680566047493018407947104902184962)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3464769509604656802176045149261817564950964145449205132937860718957077,19798008903380192885403207074451992,402469307617836,28383391822681349209999131408983552526389261386778902507856367968429445720,376077810602601,4233794912984699516,20284291499815709245587423143727747,305890847827435921559163524,302266581756268718383764101,111413072630,101211869943,696978715322273232442685178464663237694201,696978715322273232442242402471338898133755,302259497341747723753034492,95841587966,389271950136068,3188915816285049605,382673269658379,170160413096382637824875289554914743054,114632069903,91546620688,3367337155829752786761340818193,658863766345753137946644446753577419543351,164844231745512195350458477219698381626,3367343204000643734258934485825,50825546362264693787922013634916834530490146734410738051224418,33060546916242468639587,112483799910,3060299007143878265346250642280,631625222361400860412625312357990850499433,37044485240394988852086,11285489327549098226121668566015081288410502109,275159607235239617199951386381386388449,2505886842278969516055316796401,309521168916921917546140659,3367337155829698736959615800308,275159607076763946997125635692680582135,658863766021086015771747518022146104890367]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 20704076731334237615842771775827342369550263099376935097885506818756576942589184417605501179937146628509281239371162001714552432549852919693280142704748184580793232183401168149750234134410559199829880675110794728044400847867863604921074795933375876385323340046231535499196344819736137369346648040051028960588034629578264278835566227992276449834439938519273151700062793717999011959140232316918870045792167059663798050045387220111951204785890081987372028543367069176879891097969815756671566799928774388853304483359133526132548665281694958987053049040807361066639646330832191322078658985182080769127927928594205222116888627343580234923174652731790808458473340806448560961062692902092444037755279427715625707690146229963635192209427061314906280354691845229924638166465948880049661008599287536107361719710591859298154758709168794653446040299152761939352877830489484472680760001951611786840348642245860888420567727840929577940104182450376120579281934743189260521733078517433880278925826320651191980299155826037764999045876718317649039932060347507576621547528010967713240084708342685083993025640005772910255250084091932837784332444415898520155015166405015973316623143444838179511915403890379500654005348239083221863783955833585521559307261206582142203218753391040485402624897749409702411621131079787001222373533562759892474851373303167817483747271219374201615746450698110240337170079591307505340476922669745611292136486692498367785793151446353684265222979512421248899487260966700630410765331299954891391802836539495510138175483178293472557126846730488441634391137318092602072013403264599631586290471618739390290063336771220784435890311181105012044277400510287519832980338384628614726537968862919863878413383725512633092173591173862937510391433950485281365879163695576504018953279463283688971720856031986469592411624676265850409744156318855028492869172567629826819152207997048067665176034937992650119778902060038669588596945351869866140238718824254819664867545560378382588192894667752394735050437535136820660677212930347931044287536574274458356615154867595601864016302005279861947819962167176568441727130881793234785711897798659597890473767040488164630597567692266723669628279280462005659626840286677146238121519597914537678548057619454177214763443278726306681403829239593378797667040535078417518859359372243309783733145632480073292085378952839580766966616169205813810477293106747063781952744698910959374923580754933511529560867437915342273136569748201034735986017549300684253414840495828247379503403035793266613031792155429706396264127074528898262402289268281762230315028520308674341220131778051208243281301885371732986512659538906041568652922468491095329530566092336782448590157743133624332423484163769476845153948702811670236363491947038027542415802548383452574452782817801667488149181425054144276923895179778066865924118571185657217027779915558114663989812244875104235857896715912461318703555194090423660)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535604669322342036312996516906,37340479534194119316524,295012141214655439283819565,11419359132954730785155867843575598356942984252,3297006606999295037,28042366043830084113497,116242682970,30019174585553181907322048366580827,113023030420,11285505692343544169766191274552645283064911017,29370187000672422627866527957062826,4558164019866113196,11285467506272755901034289770537016588308714683,110875743420,30506011840789780014169704448693515,302259497341758688804050197,37044485240394989376837,295010370147111172987032902,295010370147111142921770311,1911609144309572045046792852813,3733767409819642805337719969150,4060590835221856577763650639231,92448587672517240169087644292595599818716793968015,36159041524856930899369,757338830213266685288525638473582694772810251076801982,3545613823508074340164679439808,50825399090029789812059789947232589982946550561750482166912475,85080409585228759550182895928864970204,3585227905355520340315736446429,168166570904559894440344553648928626148,6204290324865878839651143038549740568574151462251991963122,114096838131,27941558642921741708838377199842878683943620683256661790234719046394091007]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15982614246044479534170232284089465013587483957260174199382542074498661279096867212248139949473202956725880978343180755708380646318671649906307247583014970258085216924047919132467282406389935477090857291441259742731132554568300574821131256114102353810823149941401263936006306536149711364749000282597846079445753356703363320155332193669366658436133143517219110445967992016630309916712616171021776029199090871695526806287430215802518158235307645325151167851812595563145522819941028648916418633664515561946116721226046252008096489811874994430973913316018132336683960342496217036154640148172815313975516436594921762854893356590012835310189997141576885591112577840905299954634261142710944195598200078234257296849904733669661846460770693303781614434775601049597757404826552251474758078428901193539583883614471493241521141894968737333448759388175396703931880882534448213097833741374638350098138025549707181647691703908252191752645445299724283159859169060532785576254988821922864573578724322503369404750149984057796700108877441012904841605568471174015410844467437424090830494858114220093006197822972649163677683732631978062566032132218692885878737188880949602677016184410399723050454596282724087552421663232935223133403990569017686695537081403878968830466963037742274993627932435986840462466116268869307083327898944963619675350337457362410075295628576516344368895781864384117423825275931708699062701567537373256418387144742027512958565941613787355945680380868965191151226105087484329996617721860750777095722794743535413449894590563447773113617767226119531011785357081119509520723424026520439368800928296575316157000422415026480000072045009205430908229285010828456565917953042466944035717812381198734125087822889101290968082586463481410656155182481830144704130533686374877336402816702537716918121732102619231983543236852571416744172726891555141100546680156782911980654985395259421419119638253273127553037797005659718580697965445943016643858178595477799828461115255408259900783790483116070752164052700315570628917236982112357267224867459084272699785181125469502285026136106824552828843710364449171774443630568809437295466991004047272354402829837537022589242578601582601513220982368860359260581729434110830145233442316420284072271124369319582893138875050536643231235258680982480458717066057957658615620826267446330167996135915739481990042884003397202461334711595286899942888316448789745717649295769432676830319951445433761992349880307417952535937725716325036096870072439264246526061840191346829953390617408587047000533221684386555525109215616504887899787772971990076219391142803862163531799067958889859785061426529001573953189379427139968492351481139954851652653706366857922754864098251658887887333704790742871473321112679523759553562990218953205962807810705880695346570350028284561493525571654680677835894465282932240339318373530794047957237173748342385199181135000374436876132281545093940004)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4143687735260190250,1328621886399743802755765945558942977005145,285334240503047360043423322,35421784286646000588379,11285227987367826961040080729188482098008069787,264782796933714012697695900,3773381483992360453135567820445,3525793483219680904740856796831,284125610047548079492994721,3723878398533872699523302987427,2436545287220325404174139561636,34093060229596624230055,3723878398533872666546276144808,30506893365324092436534244784477867,2416744296976998177241022371503,295011403236843491831715504,556420262860465,37340479921271341323955,111947716276,101210298037,28485087901599113352886,305890702469599640033040055,664309614093431890942956027648264696370876,664309614093431890942956027652663548188349,309522350427382521453516479,51428221643751543601910004926554026109133010881851726926616357,4090301396164705704361229621030,37783526084392492177192,92448408934396857598928566452570860276637904803645,302264220284744117965887294,28272963881132700214000894680036639071949631404204726200568869318220879723,111410911101,93547390213192391415430911622250681431523628849029,664309614093431890942956027648264695846795,421299991705591691636980252061036621910734233781883602226585180088,163512082557791278237451076697349265341,420059349456830,1897366487313117147159387775405618980229147036665255707715979620207427545413228504,3451289532052378789370648125637570662704102152053632181334746021664767]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 551043164324638703110256761392523989272541907622743773597325797070441262866520991250251937442616770018602986003989811423126787861900286872625843135881275673548119104971368879307551317156241227543536768184546924256856973183124808907879935114119504668242002585008079205848122838629409766426504337826225985310877510565481217482659557786048238351915576499680559437394728996966598774621758512429445621446392118981258055262492184688621823456278699853549466711165381870723179384280497948585771088457290307167113189373447261826431830561310048853283463168625116922824559346364869889174291270240681253309099407268122694279833811430861427437838224798882950786369670938306614085411696268305696282681367455824526114031600298637926717653417016560562052255998834205241129123678341649611187919295537589071243128834595681574006414167692441261164902917662619285646361210986188927904168841786281734282170744623443431878346642316941818769470108799363619491470945091191988987598378821549105369357174376453673191337210459430511183351918596437288687321974467742825719936357754388114030429489991955335049963387446113657742525121865728460662680771404658482055267816597788205675885033663475947601032410899834088313487737449250083063748281288462466206778181173401325638118985840585447712472571415615495176780958989812298584898923101568978613700895891496925879840702911655805489237237164582138860559616903633305436861909132536919473390177784979973687371565344868247799572805963138673817590828635482807625167212424271490869434973892595548167808001984498324580294795059872672760839292848689520087458337099676185777269368207324847110849965683684420283097183507917907984392533469200390965244963692754059282676853298873492895190451622773798341235323743559992303484387819233950091723625365055961238940212969226769834016782434856770548091833856565891675444151737324029721570701878591960845464122472719450618083844546198221449300224117097393273727072252921097463253641960886082553072814218876962145905702684149140963448269598968235715423900771677629218801724290322523917571601594184957177016438872144371309925701580391029494023481935034713956170977699461224034023297975002499144282689578099888423743838334926746269585249662904929663211497886649598226082345638592000636389482604849904740446667976972213313130935438340026942195828299256149044733338016780728645854335719823349282884485377602962178480150955299344490179155862904208331832204792720370803184802833252203144258151521282981510396823254806746502391328497719794215574942560920252568526323800896950523302405311344570606009318771399271239372223713598858068895628805595657076908551326068921251761227536412757005801448315505157464517661294319515550348562849214266493873501116090823502251095496902852303142757591332150983376560777464485088703720608071944123371255911191640603584533470171808418051161533500171758257763629995309124293110298973612)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [35422054577399292467253,560817235499062,3837530919917459512,32912918909462147307601,1328619227943752234133832572466012485130339,20528145930087048698744510937176175,4125668937894860912,309522350157131351112620298,22717497187232710561607077348382988,19797929666753426852461062468540686,2505867516882050368063757490450,34388856743289251207444,25963376091141152090979393569036568,110876399897,3179184782133857213496648735003,305892030166734806952057119,295011402660312362194180384,111411239208,295010370147117765495494953,111413270835,102822943028,6277859087371836172073622935211896805949475332616107235674,25151445798270825302425736919587163,766340220626406704354015882499237916598442644319672798,37634726994360536996320,17039145565221079712573118878980577,28485069856414278293986,309522350535468912777796067,3327733957856800478182537337316,302259497341767517918271973,27599103485792448584174,86177913327,111950076400,102284433905,111947454962,302259940045597693493189108,302259054493789160862652917,115708238326,309522645683396082900244983,3763491271455589190032745699837,27009294301716199447038,37634672962159050955263]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 21638377970114032266308326904115267009926713259024081746786593214887195956686970424531112025535636054438544719204168583595301546748642909437231998078008884485963286250574812957996177033973597199946120445296545550927058321457115333595205567472903643079996333106974380807559358054020250051076869956205588005748080606576328005299809920215575996025952379489466417255077675315937746839686464214739289652007812467636265850685265211160370964266650298336154596922714375449683562302352850193071812777990598901357589405754426646270527360267914478350994950994378700532862131747834254645847377776611176058418373229789036838625101743474691914679476472276474589623893043221216017319993668659975185260013239200452485679418357669570639878923004443596909127585958545119613919178143249341134101111304050521102754478349222335542823927062120035966589568633363106718233746253887191573361357153984872059459716941258355182666811636225810633397966858670174321691687277456262046646738316795018735491125036372000578831732951837468359066242342374126804153514185121053926917233419974138641648015823182025749287227697729680295536665016148782304316476017995323764652820908524481347414665483994204496901269097017373161372346296453534028146772503570062061280718825851904569735812415328988782168329656061764715561027583172351295065617715366100114814976898268292581858093429254568602214781156281190930825549736810502983628721838429634634331694822012893743503608982060069541235703144873802631835519867739606759168932304229484987116140968357477787632521217819179524004626177383825711100543542371312690160306120448896247895452585971595991508108291920757600572976316831838453494627503322142750728167931307067269994200587066372357892828461646576018265844672219947504697029282007556510295964792136561105471615001712863123575609319671251106584538775169533575218584944019320491491604117814834706214151170981179415620009082410074921218213976167750153791434551321319114280589205062463721478239537907159008211967661469293519733263244759832131805406955631662714558572340920904162945790181898346739265401651907118053139871347696615387725426716407157563152719729022492502650854948103734799237540976343557774093115392329484718036507987918412436736116695837125960135988037689177275692807248119902941038831004525052808240043828530359706739744036187957980049451211148124990419239723007259911614873173540040360087829835849464791968963413936225740519786160256902739265625108301013573973939116463990518554230646315528183095834811079314331561930933023297006071812127165989407413790200124239861530319633823884789714500979779477082950033217537503858002851404963287709270552179312529320209858363822807843250140231284939009136345881149649870510229928176659284068611774120203214583884543755464159076907573342615832353885970984233840319424338005228780737246658966941576794694717060856732270126594458614933163791120449970855071311506057959766562047960399731705651278581385628571797192072724)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [27009078087144321030663,32322497081878637582856,20284737199339529108391023922518539,691536856232068149970167837660586129234445,3060342538362460707106332809743,113023687184,101210692113,115168156179,3367303305168825683815955044885,36896965337597373913622,30507289554499599320766981722610202,3050435380791761079496077875740,3873559716936423966,560802744474144,4486097646648498721,514598557030946,4120019211105230444883934452259,3525793483219680904748104555044,30507289556917450959996240072022566,2535609513438380739717872163367,101210036776,102286268969,302266581756145547311454765,302259202175839138057361967,170161387176995478397756489813611289136,4630256836665088561,30505982130228837687531035611109938,538817878301236,116241898037,115169991222,309521907741522755330185783,2535534551182082530048075471418,3260977809441561147,301050571450086498612484668,525612465723965,525617834433086,4558128831200369216,372358007887384040822151746,36306561434251078343238,114096773703,36749283289817326230089,309513495017344054816709198,1399409255779554689429230941960204286827092,3477168186423908949,170156843362579415745483772752447838810,2535534551182082530048612276831,302264220284761710151932514,112484325988,249904681062567996982391918669844486757,479409889450598,152214780576929233297872165124455012968,3477185772706830956,556420262861421,3050362845242548135563302148718,2971262836539134603908104985199,309522350535433719812594288,36306507316255201630839,398071260977785,2505877187993333316507334777470,114094938751,19798008894916531484673210388716160,3981525156077116033,162184396035037337925051031696498924166,3367343199720872966578720348807,27586543299884011492598830340905608,4558058453864946314,25151356648453666738968737533434507,13827855985172577886860988621878318171516639894,309521760131561170316040856,19473411068359431344913098601667227,110874040988,86177979037,295012731618481804732930720,112484981409,696978715322273208258412699375977610353315,295012731618629172310710948,20528215248681076870153557364742826,279289906678977981116521133,4486097662754626222,308312833230977064569084591,308312833230972658197928624,302266581756268709793831601,1377625206584855772932120388746023237393074,19797454239742374013706674375662264,398071261108934,547623098325703,295005647258153567937764040,420058275715785,10385792149421420763507960182348494,4107661106390145744,37340479868448875387602,11285467572734236879361380868008287090986588883,424462761401044,162184964378319173952458463128876817111,20528175640647991043404181798165219,305894539626554149828205286,7602063950224085729969717507731544006716293672991536061162,170161711675737259902396982686874737389,1938418523693341162266463522336540906887923,309522350427380325113797365,96378526454,691532202716999668798188919050690333285113,80427868042682279378929997840485325566,35421784280022890715904,116242750209,309522350427345136446741251,29045579300823467150449069700455172,19798008897335121065679019956116233,538822172089098,28042438110221288938252,16949758826588878379705581992395969566388165389,3367348039703904180576147086095,138853539361006912886645670751543057520822320012048,295012731618618168333966097,257531455787389685208324882,9318210499984561166271027779690500296971633451443944332070,162185288837445663945639202531988314922,2535609512847130060672430938927,3545602941995106187784695782192,3525793483219752968948070619953,28883349741809341921746410372471602,30830530399284500837716258462800692,24989840239634091834669517110909752,2535609505025602478228135156552,3723869935315031414004725881674,2931641501136716885981953989451,282916241343917505790712652,3733767402735228284338795322189,420060960070478,29371434983276348355459085185129297,264782796933714012693470034,3369068582705437524,2505892902848324621792047930207,33650536565400670444386,37931063907024174619492,170161711170597271531782439770377952101,101210364775,696978715322273226391857163640258417695594,20771406056040140319321290149993325,3723878398533908723922275441518,170161711735139033661652505464700410739,20771406056040140319319091126737783,1393964742534258987936692394651049270188927,658865096222746400382963514737704817695617,110875220866,297430878405691008150117252,2416732202847744537838707055494,4090355797825615492788354882440,295012731618618159744031625,309517922289964942516788106,111409929099,389273023880076,2535534551182082501458357328781,4161697735454432142,3451289535868881176379717789159447613496220539530171449434667565882279,9087470332275108326302838331415466,9087519874057114649233279112321965,309522350535418326652197807,3733774664850516185190281845681,112486947762,3763604910925408868345191472051,30830530399284500837716256315317172,4197788104585780149,2738379896786754486,696981374102783335374034364892250561452985,2416744297419774144177620949946,3733781919438559667069225147324,696981374102832885620882680437318565534656,3477194574166563777,37634835091749662825412,115708173253,3369068596664081351,30830500685095894923902849618713544,2525699947904505646831986744265,1306836503757139109440037721794332248939466,297430878405752606573140939,2416750341606096199809630346189,4341991255739341774,525614076337103,658865096222726593342039800743729032371154,112486357971,31436801094388406164436,28485069869609223134165,3477185776999668694,3733767402735228284338795846615,309522645611279106643565529,276871759855834542973262810,525611391982555,309522645611279106643827678,309522645737445866371554273,6277859095046013271192680889752773188594742325245529201653,295005647204097173703236598,1109316390876112628080234273783,3595125380450553594401579932666,556420262861819,2416734619519152559705705585662,309521759861305602737970175]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 937801051592134160755593013384326673071017840786994318382488313743306089803324784964042677053377298517348862936919179558995539456673728233198956378235297100149988250806634822566629046515415632240110173377647372748667065194914645124996477724403058413748175754935527958794567528325643556449848675980382581165836704233893498092990731241801899511997860634345439141718131437162054332762363084448506027566819719931163808038287534943860626203275511267603709649931585535966620522841829170074586334479013323508037144847013181936902020816077961341186636363177133778148142587460068177140843205397134129426874886945407797144801923832891048818901990027747728822585462503448379895572055881254631639472048333362797832175498710076899283734337908539203168116259655926085722036333372040755218864788470498452243350094622253150855393834909241689786914907679307246159074240536915015374742243785460566222815202287950838734407214740392822964800577172565676964970999034280745322078690320439226905172435612590723881794843252348948258855798971016877990526538170766897822248948530053579577969844356609270221859548523783702931950083374845635263480683006808165203342735135516721881524815761659330495582911607813899759690041149562211616118361877764285193414794242334143100239446460202073387360333539925968748763498139325449239889809694982441405282161340376724896319775871154292280401945802903755055272904334922705122812076398190975035593369750162583643403153639289793233847230237197714541364619705745689459809450267573967599664697384677248784880597101897514685365422474116563276012940418658716462450460216098973057029882720055604581257060379737938497126599135479963656980190024965826316252191989737711470032405899843902302958899865954425118786491798828729492750451460636693485655605207531445486383474441096339399411541300523959185639347148062363281788448116877999165047295894196564901953018393510965908467623003739230844968909004692048440563446851277675836595322356249087364566057255713176965116272742038551359494754862176458426853185059910193859706981859304382337871353880951382210221665261833019470619689381720854750248633437582868397449486006260638949928371131772823129906423795244555444610697697023662392421846480755842027698517937100214280188451856489208876072506629309920487203658861170316379484846940802321922480129846689152551293078901520448328334336281550869029857242120419759480635656225741769314353560703937263755946742133773372915170487649658968314101193919140879691601411564427446515269827604861658718954388364783396838671866287425705856582345790691462295849081689680628593385726004076946146808697082527921134350941773899096538714474184634706696849122388795469484271255636187866035618216526793516950041495407702106694154089350225345436080999145768629962458090442171877344317203203709607042517707113428864657550875196779411951236854307663030022900049997231102833931461659246992583717861044335635874203188532049572840155988398030988123568888127549294986639230293479299846754128495741163197399916695766848309275528459885454292708321079143296744765666691040308995364443705408612526855232389060660772943311200103417067492048010142957797298206385149923164241220534405674606616100455827234779351491155159539091372872946234426282541280825685782560920385161451455515137337211831090862770026239426662929037700310078315840371063521496615108364106338708556121424135628937400662656430046788146656762380932581287722370816708726396062552428733598353932208106192061396520977769036158703579922784562735514538021516762736322302266325343656)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [766340221563234017966235706503055031408929315013532732,9087519874057114649279467459517502,27585225980556892053241351174528063,766340221563234053191102172739417988229759836068158563,309513052259448690256649387,11285532880368669251582863178499376821945933015,280497946928769688545795288,28042438072833595481307,27941464329183538770005066077238284039558479964963519565552042330844732655,93547390017166484225997474654301666956527407111431,33507749037381269292298569625705754,280497946928769681029602587,302266581576071948140879140,309522645683396065987632422,261155133526670056931204391,305890849899091750149594408,309522350427276937195003178,295005647204097169408269616,4558128830395030834,35274444596012597583155,20771663547568311732479262788132154,222465965343991384744140091,642511599809138600658772494793726065515838,20771693258129254581605860367637826,757338830213266662024601298188864375266452760928623943,309522645683396070820257097,4558172851124182348,297430878405752597983206733,2436553755013400604274502835535,92448364643263918644279498409370575144088369012081,3332778084201667956,309513495017344050518039926,29045609021056702000208238735564151,5397422868256738511929983410149545717218876793,170161711735139033661652514264283618682,1393966071762383539171636484377970086583677,93547479530516037246098150981759872784423457758593,2525703575272476379277361487243,309513052259431098070605224,642510937061181814068339217625901857283501,83493559726,3080135061992547499192058256815,50825521821370795600613849933071331627645209077107725624581561,3451289536070214358456500216544011494028621858784738142828039087496645,4485992062123253191,24339961183164980600140794237689288,20771376345479197524226893251714507,312791456317865600246303506407317730784617290617607363011884057408671027068301331319506327612217837882251824679788031]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 165123779516415589550845630689844505737533853296349507022661659218268616750210553593874587466817617679721812945189632575749164862416137301687976077410264848174024320539110265592741427971454862176419004900807466099244573085703489086208927207338740142283216197290158903341694237286679011663112080822335201783645446321051843408226540559097306249532340216374689733689197327079856446514755545264927187667872355119007066729892351277164686999403650973579306834945432858635292336398756872938751092733109160735842544120130963313152619580373592242383328905974490328863266958616539607332204930470767967255182095355707871221971703098814875860693970507742293657988173325459240399497206268478590298641806259475795352932952550767474450892792206845358761917761264720730167568972410247155886177199469027098208773302269666738197077088352121219422705196004426225564640409038106727920013437518762213727510288854727208367004183080583654975248857960940979363347248439195519476882197139701073623215896840253538972303478936316134047852370074684363195572391178084884896510083348613150232605502339439029378818492786603323831530788344069894652887138029074677364991109979244994980659575821196591937537989587230153169708998988126932023467727609270371337866783560467544145397066325356627912288182938483163061979530285261344055237448230891854937394646483866381368810086176673575273809535208328506494217668913620711583932262981596325881620612150201970831155774735313282049088273939013929971269782840807573407187445498934820843864496263336490060993427094930243526964823165820231985118448482541205721905081313713636274473487809456521084041627071184061444633640379381044853417128215791238136558880393436469526069300649398182713638973650419491935871520133999608378597998644349469344540927320488875746988999264606598687214161732858225843725059865136653336044406774531242298486677388619900362234243494956971251064233670515133173435462212552772383804755392559527687540579600281915390686076260061129382495950754155880669089326445367531809786738866638824668743192787220885775933845948689894135349804787292056767866560028416542181167659703436393348643129885422890308213806555472519211421989140551819296026769617282862233040392412558639799175111430583293823790558147148899040519067391565502094706497169355534305142569784178793608957334444389151852500783070989647391590845901795391970327851142630750449265615150494836332872147133079933253476703484338285368259188709530377256055567445136788078367931333733764714623164938326582172427265091032862858816811549284147019857856486567885439537794810575782558913151227193216203495702494779661422971776137605560255154679165535243315514694230536951959540102570039764463586468410093447501714668731001645524872259958305677499948507358401188701145949764478103710236802255645402138683902077898514191873791534600642518777043470706192973580610404804264670102981280217628334784980385882177365734320390745306012599777)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [170159115022168004117679893565305265769,3525793483219680904741930704490,757359659243108338889282171460606994446865148838583915,4485992089235234412,1677079671731478863020802715933140145741426,112487014003,102820978292,696978715322273208257969869420820796481142,3793195786736214438385439809143,3783299521305050705862248570489,3763492480381408776064148610683,2476106173970254769057214930559,36896965337597374439041,25962752021863695313052502594985602,34536448719079703420548,696976717179873870962226688604103273815686,30019174585551263409874401182162567,309521907741557939702275720,279289906697023172663090825,19960188889175517412317796097072780,2505891698497297526441281986196,50825521806415252156109008731095687036309196123674479399182163,110339465067,102285614956,50022003744428449309894560217820236925154218827131173106261917,2436545286334863663240039079840,166173459780891847896168860593630814114,27499846940906844969783143883488960389931595433996682736260171604423516159]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3471145009333288379477905006546240509911044825054084960614460430097260005653809690059177409349150291929340209284148224536533635733159165230858653315907018981866196730704559660060638242014521576668127495575684358240664377484885729967035791170594692038307177189612305924623289354636859452185098617282982423592899363461350389073132515738454469961862399806834208201435397935257580247602882999231307463436545887272258209881087555353273317039352643706362502130810664881335884775960031857741646470451498253626981675134514497561232659257786021332834120406880384199762420060168872450539187547000728544467760468711686757718864199283099709242951438665088624793799532560533699155975789625124138984377418818252745132679615818649347993479024167761688331930661034765963260853995680099057084828757183715852838174419741745975602865879949019430208163883160078222904688663896014294316089803609427859698405549643495869867390054094486641787799422857848400654861258087501207160015416597041326546947969136391160185445468415634386378618124097429239337122595604833243033346638903362888054556676539121203967392747706752748314039399413549552943232105348621915420837135830757813909852095344855945745471612916084398751638801689323901017033423256928742808505584889141790462491422696892917086343568076385261156122420249039523571103184674545964155775306343406292672576622590221754483675477140016867411241439986611608699703055751544588082440472859645917701540192911217251077803702826918404656060806413736345817088626235508279120843485392428384326892251263910014205661727686492341824951505722872213519186207290344110677827598172303959738107538881975995846613462965569615505256171359812721200138033945768590540588479404985318218991420569847264224119073932835374280702776894994456412391905014896615426322425549435397227787957660919060150212609337926045615011786095922440369379989115143251351259574099647429667056133313532454462002532960736089258608088565347709023061584629057865565443664643643134308504877562004445394512318861855475137200973821571459557304266170800969641678205724195498822165028595491239695916450110887294776672205099585339293854599060676229539718304498705769460127181536414744481824879609571745627431117062849842585438928062849001375160898043875282571717376916932388801938331683841489981346622983911548412961133554448696363569623372145579153532622466878927112605514594015220337955164068385252382695931892520280044246651573234616229981823276381838160903290716489411934819969549153559870326831364459799331126679155339083345360337728855035180443612471077088781716934985676780163682315026693776349793654129543901211321743427180859842820307234340451368824405706317700026856358201664092948969210035056241535799625309095300604442579557505202593217610878906453000448823669418905815797734468500245314170711526668444588342909003180452666357702504462435537)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2525666093996663354342570270724,34683968483316572758021,93181881091957907836548401858182792016517165883406,551983294259234,212796772684542991620972642,302263924956694953518243939,50020385267490828623763061221953854511408504121714257949532463,308312390509119294735065399,30830500685095894941917244101140792,27499698577272412741312549218970437516621512949786893349467624472012824922,4521822956445049184,3732584106211217168709898942301678234033038222205188396150876798357273420114398095534101714560874144659341968528164135296,2466271570397493978259209200004,1845472627237470659556699772795017200522053806011661527720913734012240164461388221,5527198847019378463406030977802758357226445875721797275916082313339347,4634649685141032559941925104850139135901983429042629485031,3945494161643086315,560004271934454282155243596046489915876737643540565318886491123513574978534310910903474341115516637127163,3356919836649926650207313622909494319769756475227482438407195770921471]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21316206537765944199488447113246053628413309449847379893794843129342181275288959443093683807213038711565741228680144656342604651621596472659383072324213837491487422633916866077105208958179035366436883448921743817462597676437000834381635692950236545219616002146106886777610229996665886539028887827022789650675930605377807529797799667197880297023065135296839825823077079467161522307578702556985290783729885274405407477338796055342086728239849185841842013429464427855367218379268969948861048602571861186122627342549022735937397598366054910032290587065775691106677437096264612593722246518771832288247946051604336975968524301132373572386103114477546767588026696050595055065955905187691200633149498172975352906479640066914738672733059677742848434145378681659968098895399721300192762800361914823286538306068036262513632751908130770425729254090978666773430325061191231616128703595398398341364613905089045294760014129833322808788074710260789315486313586949675824922666897097087051667503316998826385906887608873061369796054909369762718799745239215780845495139220222735118088718848025319059493474619197068693228523490688220427480733660325419718117440176814827674457830897210250125949826176217399580350109046667118914590551211095834043654350534922879893155259358528399508405181436452779349061225834721695085829400742977642317206019482120584295646236535269348744137509732016423559732936449023858533515360088337674083535149251914091233589670055674890414773908295983961815169445384763390349936875357104391180879711413001760096485022616704213185699125953964409213111411826458388321736189181985357303552605159232475927152197749134899456832340724639995612947049437794152440747876353801109607753485006396359166318184423276622112975262873020193758675372702654108439835988362890753560194847202826389200863558999130003885826865949221691075134650785532680158451044493614546391742304359592570593217712094091023291901727589478402553009559122261675953751727434069006161170425365925495583185096737954946042606976005702836226507242807925465018202928368997983021461578582577372138414352614997610039297972893936374475932091722074337881685798367672465516033210179774412947451569005251187264196781539064890250388489823848964162715134458485730997770012746349945594874582934686427412777874347647062097548874737487767893504248290037674059105436460625592832065455475987856362910901603115241514124249987220183483438033922273030240389918622751232066136208826879364877766836649706172668106155274243279600418601024504562557252455165023975472785124689361775207109686652367012007517381956228055641348695840986797392835509512944218682148086318553016258668581560688642448195352756558020338024432128006517799206929147073264145074841445158857152853253637323416979576760869892119708139152206115810014429915363775100492363764199866776199072975143408111624560312039923956832629453111804)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1388518229604536188026694657193358848565816,499230627406474,3945617310974354059,2738375498203308756,2377131424497985585094594012020,302259202175828147773612918,20284687640629609219349619707814777,20609404308220521720150790431384444,631625224633317973171051116414002421965695,642511601837438983355489249093791047623555,642510937061181814068339433798682897163140,170161711735169264629589194559416738695,113560757128,6106004060973001540986701809320538876950212064389765178251,550806724549491037815764306033924089933825332128686992,29370187000672274981851931969135508,30830530399284500837753645079896983,30830530401702795198825279295759257,5661990340177634389040891615739292969126702937733672621479363093636007,3783433712218764044866278073256,2505885644570463920011001799594,3525799529029460675010841682860,22828997911365914151735272251058243163585134865716377934555529779531020494403386909667,8430699930191922465533353134152622122594968556,19960179023132051111268490948584431,49016122558597675881158137838280416213826255742140032423568383]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4073905433308728289001039931688523107254397839243293047561529858637704751177238752619753281198095665777985270124929906771700590943078333152185801690621062843691313369823717476105744745811668108954427282795323598551624121006939571841733769812669736397779930616566007729788151441143477161448589283691627524478576387963148327269651135916638238205602413986767793602843569809290189362076757271149777833268899600009461751414427428558542750380988746020284801079765476718209800782903264831311980590451795089030336823857304757872610140929389755350384136243960897074548306766248284977734160932141413672740679111051858921577858787629988371564738244145548675859922404483987757004010032955147260742452606774917531617246239847325878704258817864175757708215965447247004942750618254092978837929128617259240592165459752540365241726021004096498528062430443146587673460639258487448646536193440770918759036756463821857749230197054367098642546564704048133384180068374633313828689220389150249378742797826238534785194120661724359945257083899829211206957692540155116596074019955754421826067099692856017066336471099136800591592181846446292883798961437461100986072146965092376624435002823361524006994767102491331968698551486754995938895565762428839639370837193238318609679316259335000866436563001259358494826698347859287075660564881311632550704874820172470719337329112048736606891023636740187405698639020075054967911575254831289353730065880669636549867912872288376155594309698543825355690080871772755726570189596804331320437006292917275962648098966871000989087219659960293383911421027774799654531415062379599429428974340801814903803892508311409391918362083804111970205520536088392886152832057456718016111088558453449323802577912159639402374861744362304431112875096781581084438540591035962078941617875859566956592452311824002145362470770167601131131167167082282296547287961592616691612813312187908585385981603106898511364907907310701725151814813427713001560029750662223049479827121559475632026469772495007517001044263499045204047774208039416782549670482921200606218798873536515758734510046559928482623324038135210080295783342933815421224257424185207080289372700970973095330809329683124081254947318057426931874629016219816964293863066972127252507234994506614979867211202981717049669207952481694768140510953139589326974360009446398173244337745172815207340210641917537468877488896149421667645300840488575844701465091080090716213180855257969171317672996667129162381838685394891610436252650996019342047959211890156983298394150982414322443543825257600214458073559724345004857013405668130880677037982673778097395769714858812674207512438658196296286521925854964581580867490074721392617218127156593351117486059062659535733537858410231766252622326806347398908515665441471122323663971617467430854958210158184846328840578465339878875900928623061889712653136)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3289467313836215772134971793975271306681989729209998869326208282043416,27585315147302701476153288563500118,3801394362704340055,3289416302592263461424721634676968597727955631298291462937802181616794,760352814284418429838828994917528240469971541531174044,3723878398533872666537954616477,19148783571141401576415857472316576,37783490022612003595425,309522645683371896060454050,696979380179679841139998367530663976445103,51428221616809123215120339522741731735574746591344875919025331,309522350535363323956405430,766340220626406690394931169019223013105978913814652087,295010370147111160102134968,170160656782407118145964350968360608955,4149722516869668241446404433084,37635915977627375838401,36750238127716932396237,29045668442178144994629058490049793,4486062439456843166,36749823435862002279840,309521760131561170314995106,3367460469805146355487904245155,547623095969188,93547390322061475583084954163860111303712441279927,11061997270267706689821433832448518973616530876,10385792154261699374935314304476609,506866831876548246356339640136509881213119102299644245281961059820,279289906678977982727235053,170159277281444832740711441588470654450,2416744297272200191594118555123,4305958076245026292,93547390017162493295943058779248395913076862264831]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 42299027932948005062194692209667486433121270444338862823265172624445608463337229607558043312814463154365594982809091952710047280889582833924294551786383988038053031617018490567436062335456880732114674443081142584251389887476088443885264016720354122395857478736995895729476657068795130144613487759532100993624390487459557380356210112016691468079792230924522202214337535772555934445741025058297793945643951043621159297039184117608648212662012509041232496042037915534744502493657376435748082616252833385633907357080784494706019957047485483296192808434516564062036102075569146990079374275125985305660949540956675182603548785907416451790465838597377047713991089658071724277804460102277996488305109262260866165776119435623846316819196309915670054357056055632396716466050070669375946773404500885155955188753086694311606160914544958654355095038626497376322035996652463604099508984709626656779823834489975662158279556298273935662158412630742412001719608183765468166452651687836636550088933697092130271622484833058517199048769164600228580669916665529835317985204413176380617657520682729497143708600559589161023018045652416645605240751125664908505764122765629326514190897541692627380844804236764093884417491371258829078797421675039686123614025710008790990134095596525579930012331345785624814527561950514167294067124867267147185177235328825361818405490286100088176574056416370574327015555648130107543288849901610523610054121332749814969858122595608623220498310850591674564730134127871012073122718011666833396619324608065588149594355487750377884360586554082680369615814185645723493140404564378385764354949335711744859534422213901689106240416929999949477432153247780278442188630709128692928419132977128081432901213702148835138781745912172056362843828683390703123750370007787058948423669189443264448178905991218210115899621891630882730316062095438007756278169399949564431675835881376998404227675752852791941775131295864327875045856917671517898278226079023702001012887403521973984006671306147375783765273696755212471868909390093067558950580637395794926074381215719824702743898068070577425438752618984744755191406009593856709078272966153257437089645893297322757410779758819355023232872129195972294208804942950427559019850301304295851297447045993117645020661420091028923504207125667045390678449185677376100623428729994349526426424164573981919375968372227786395536435447944176798007042387983948077542347580594992528851766187292545335160956923267739636744708429260835449546673810180179232564177704691652789755933731553817805433158468729808243478275795997574568126745457454443026630478676926567431218027160264141954610243809027046057503493298153380669350884120119615661389162823994261953692077685977328533980107728512199427363875023064643234699441008256121494209446886411376384557352773191037475846860695015718708887671998920236305499867243773488913833128771580420286624811692726550352579080347172114347417067165552516768065396733)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3477185772704245248,20284568800803837126094873089156716,11419359132951484728035745983608811534959945352,302266581756215933235701385,416362875505457184965156284742329305784963536932745667822322886288,24989077562165678022353925388543633,3603317359603590803,6204119697107080609653038571089765729674846003814873343644,20528175640647991043404181793941149,228897248712895434775621666436684137469859169769594155255271958880877693281958,10884048717309465636845983480311356788608640684,255111390304730586752526000,757357464582068417914051056054316753455487476416030566,2129499888817248675023968479080,50825399170854849931987175642503350011908037671193532833900440,3410823278152825018461482628587155909467427401620047090765758617954233,3289467314639831931799706859916744110053652871354308540951293259065275,295010370128971417267087293,69453655354247870578210683913116579656295638654857836671978240247038553357884212369693302286292264959]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 286528481019982952548564381000687802147606924438246085332591416429504073726601890562024100897796824779168011003886296007598558166637323998679597898497829482343644557256476770443963617884070725912996755672333917992578749224394862450743988134034282320709098320336663913849900406043434897441686807987921037568735794505248438952133310569116430646604494566825253540760476233935795901541000709579039370058627711544798848648609059195230650976029142600105438443808274105531937803426470288240640096260809060627987822061309296735095214134322161822279661242918943026529761008174981603745629890375711449252134222448006258413264043289576962551652767269012066817906280389843064204418008365791305787177596730581414412567103823330630352359123853292245849842179909065835648636042087826241737005430791303013221174673676271836616342494098924683610776230613909770505727161884474516350122140472856448164964501628132087933096906097550647185005986434766317721148963750173776191606311826731468304488245356539752444335734461593978289081081148712662335249076354696670772245214532675928233931031711968501711620087937149337707379999359090587600436731364058539638255575809256043411072374641567419818708116565880585835062429977930060467586386048263862737985294832957649606093779783164526365981241658728461114606482292638338583377850357609633780911013682587552654926682121703984916466963432835554581954684739102078619702505308650178263829520953284504463917784497316886235698041319908515103814584891489377949581908768093828255881491846206099491305331523526506600348248349536877416107493647221461266296499880960502699148438523354522282711131797942171834313962575116872853122818094527750150085788847791243601182396236440900957216522099324715498907266180044622229963420446917144872381694685987503694466043674124560346431830000014369577304714001871645021425247660889947255638710300724979210619354099296510638136328965649241220007529857059225350672480108966286801914802018095220667482356065343642711429227107641065100704114587862405465148640230892527524328472796113455690942988169835105191942650804021553869255085936360841471375782781612275733871362221929644032290228682606391522622336354459100807653094471499723899751337456036045163272068355232899865147145498205079350000105474431815025334604172871268446429820807648228308365452763323953893470443359979009807894528555458547940431843910759025248210405323687944678647981035688303954315037021749838175481887169568658032743432850017115055431533804280756449706306058082139781133927294510363223783921118129060943547206603592677112688586009200082545383661777383289978884233996194145811266453570485760713363553880656633006276221692074126481346103693969563491037912334572092526288203018190880212556882391718088475470629082147185339048697417342421700065309691944532171374401121450415470873434971892490145750405503779326)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [285334240503034159461443610,156866835014797615268952427585772333086,20284519308590003088732653324478832,11285227974737320938842616359504102145076931048,3464769505385488179732609889566759044709215985226906770189351432137215]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 213419944642244149772885576181587546909338981991454692004923897555284863978747002117210861916877725731479155958201541584139005026202680240827019432113437179132546721416945013363089165569409983598171802273933225327555708927353284244991779935230606609582194826568106795455929074281667354083875450381324620184983457832695569336175636089855141220347879769889358661445176965940767864982102412263010624540543548593953819724115252242940570553043521875626379644279816239894575580292975531706956696063363858043074302302877849817423497987478456065630368919213306312229660122894289508332579835647172590673378398241789533853555951962710650363177165448981512825101789799210009767864481290724404852485285414455215929231273197319521299228141337653709944520556520938635202377729410119870711457748711693125145622658379927940472120760349203013398868085285322807649861167631757981831250026352778078901609402489661280467024570455007080090904539500140883221613196357643516130658557709445489524163926537691115042657329280354483567940819980401102949121121499749466260383726531027238564313215053932069943469791050366622794876268233635674330239439293630154011093057778038936702262195396009925458072362031943945351571629257398276354969649385672199668872718996950796152673702387481311422353767828467895925950902592522019098671078385357336205430310805981789751483621603839867013910995681837209562258510642575651835591121234320456762830519032192404897230573514289801738701553693713946488928750277683260675994830880049207263571326816250175967831925581872249347058594521611669059712355866014343446178829060144604687637851207618788804179902105879726353673318282950925887106004198162695830184536891211955888047232500466561203951676315595427484344592206599597014260859962982839415999716443531165048274505143903718493453419575398021152131542823906019406270469322141082251103635527951764062630948436954430279009052578909290499019150613148392486458787873343437062619485493368388066763655658971701385831993893844269376808602677990485690115829821116634530851225504032543666407986003690516345124855939815275063726280189392450536326565159234115737900026226184638080267002244129138729253385131468615324163796151414456954625212001845540308848255102799832389727247902751634816111803111833050197520315033328625586269667229129079993042816400169767800383924080907908414109139315339026495074472856651072469335100956844851449848537713514207556163227725012449314411356708348514490767102797074467860541039581710106852581764908311052274188673017897030126597559167533166263170250730686913694059183664952209994360564591534518574940040294289009353238516271584583980449756589017520147848680156480453942211406884217605092785779513680498873970046682127822741300399650016008487070991062987139079246596)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1938414530897631989056673202812536770308774,3367337155682124784364033813159,3367464096582533135183515364010,1377591303805679569458228012850443897973561,24989077512599129068293972283927354,3070215825937757376390993587003,23041718632864447039367595415972668,4485992062660520766,92450996152975416740750261285782722526379240237887,20771693327047029139418804737715017,228897801176155453139850609620624350004871996591564208427620074644171603749727,20771653705707346338470061759671137,24989166711986083212767897655880547,102285093732,85080734143412212908225375046047017833,255111979915791469944417132,270832001112411450280684399,270831999689199201240918899,3981659311526521716,4414013677215820661,3981454773641161592,4269898481625082745,4630221644776745850,4053725682061683580,3981632903651666814,538793986894720,270832001112411451891297155,223669134248026608568675208,223669134248022210522164109,310729355677684741332577169,228505427822291087000513430,223669134248026611790424987,23762252784846697704351,178939470208971165494160297,551988125051818,3404994012746754989,393640733715374,3404862071351421873,551988125051826,302259497341730101502028724,420030623591349,3404994012746492854,302259202013680962824383415,393664624667576,4630186451814722489,4630221636186811322,290177175409486957804694461,309521907705524744099867582,309521907705456574378945471,309521907705489559727778752,309521317409670403855231937,37782823437078512806850,309521317409705596817255363,309521317193497621741448132,309521317409637418506398661,37783111678449780796358,309521317409705588227320775,309521316328595364502580170,309521907309106805178379212,24647768764693959977935,223660869926533203548220372,261155133346521670568651733,261151591571659518334741462,261155133526670053709982679,295005647204031198442171352,464033369697241,2792555049549376474,538793986370524,538787543919581,766301851524769334954208492483095270859776024592165856,309521022117447701052926947,309521907705524752689802212,302267467199971058545208293,1328619227538074325445190980894776087555048,2416681425306701300229326777323,4269911677911313388,499230627212269,499206736456687,4089714909279235056,499205662714866,499222037277683,499230627277812,499206736522230,499222037474295,295011403236806095549377528,4197854083873385465,18580935525779334989997338699017215]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 69099446633106110320100211578963005562060471682725509796030327978064405714054451058322524996122517539353211900166487498148915070293857424804526137450031247440455518835132172145717144197786534802450858982548005895254638114106017896320148433339887510601319124358457344888888718730336742820025487506247277504064887318323651041101231481842313671019115049189755182741721328828807271330764731914230328332126413880095328737397503774585928317464791121161908229722118580454483028331687020770112335008068813232235517011981353549154776756983251654935383889450248441825837542238050083766193642385897562155653736237464741040163300277779231289854590671947014195616716003733556095691331018167705496786768032959577258071079924491844375733559247853634599276223860335051541076530180143722450552962192845952447124635918633635087383208484794077635388708622006953262105698769364263384355262067997068255779570771162627878612791338487228074548273333408524248051715701796234266240651218528993400928342226302928648095879261517526361066013522460011528532691668451811044207994830572511326557970436513668665041241566112626487732074931423751881531645340602642891670988832551435911320747060844685069725452930388039406293213469903946579485510540446350664818183491084300847283427861790614121403165294130779439943399595136380857800211831597109700694740616337322983717873793774673366446299762433855765453369154566339423915696076998451740719667897534417290752527545991362349309472362556084972992480904312437011664280411881775756701547320227718034116274254844562832660084491745169019070453370622039077821722636116877976311422839075633121766737137167064862989179396802069999908255267266788533954868718017211692685998853069711943632021442843793444346468889981377530283855213212384588283636199369335071901837385899918273735502495403701358403635862563042029247471554393395077092909411245710707128089825898809864080100079040614220555855395481815154287643824040505188249566212684620809145561981122160976646333691966271451376253838192424393840944757973948067898188533168443594426969860836891484695735523574540228645701359445738537716040558709277565851586220104052366990557863557208711946604171550238761928249999967795247285123680012578048889191136747616462229001176727094464226739327733378428196107532419390676244414186388515323003547969534319051515097799128364976117704504986669361341994306848684556534121605749496640343795192724792092489179342165043926116425845441077652902051610834692849003705212108068068112258658857568638064487417194735408537644875090558637216605598359294692761962910187280402491086393410351477822662145728792855719549253373100918515499081944409945887368904398980573595049713968624600206903051966164132862320496271821795771460111129087681352752882709228502689495936180442566426199987416223141193902920290216304925430648079329334727763126765492431672099852089686753011615889545941245255075596288788314526811197559499349900315425082600342607820795603855494873775588196348385929165917231189031526598720009876946518461603228040601436331990679096729671311694759223595979895792522592661259709640783970304536)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [18418309811444052360123961214020609,295005647095979992025803778,19798008888871312018718887296773124,265995560072432523821067269,295010370038993982719667206,295009779743183624014015495,295009779743203415223315464,297431763849446150641560585,302264220284761723036838922,302264220104600132871072779,23319477062019666848781,3405114985064246286,4017696893364415503,2864630251074169872,2864630235773348882,3405097392878201875,32911783980348633689109,2900667821904899095,2864621454981016600,2864621430015536154,4053730089504812059,4053593750060936220,4053593750059625501,4017560546137943071,35420937519715295996962,24647768764706844879909,35422054412444897750056,35420937519720664706091,35422054412439528909869,35422054412444897618992,25238064575066624404531,4269788524017232948,4305962458183707701,3080695257157217334,3080820601482783800,3080809606366506041,3080809619251407932,3080809619251866686,3080820628326788160,3080829409655303234,3080820614368144452,4305887691393018949,270831410744534701980822600,3585291941550206028,2436495720376169349639012363342,138853806953618399854520977521846110668990039632976,302259497341483809823370321,302259497341747719458073682,302259497161586142177209427,309521907597407567254334548,4629977527157009494,4629977526081432663,543192570932312,4630230415368399962,4630230415368268892,4630230415366433886,4630195230994345056,4630195230996180066,20771663609228988823114350293953636,4053730080645262438,551988664085608,4630195230996311146,551988663495788,551988662971502,37783435950801519586416,309521907741557948292213873,420047266589811,543192570342517,4630243635546238070,543192568769655,420047266458745,420047266786427,309521317301597208548682876,302267762383909433500445821,199496669594856060234280064,199496669594856058086796419,3675247393647799428,246650385541165439238974597,246650385541165439238450310,3675383749735197831,3675383749734673544,3621327334833532042,4269845698623712395,3621327360335424652,3621327343691902093,3549265342749093007,3621327360334900368,3549129003307248786,3693384928871459988,29074536852686927867033,4269924872050846874,3981646117386988699,295012731618479604097100957,4630230413755821215,4630230414831398049,4341991236141722786,4341982445419244708,4341982440048569510,4341982445417278632,4341991242584173737,4341991237752335531,4341991237754170541,4341991242586008751,4341991242586205361,4341982445419310259,4341982440587406517,295012731510465797989477558,295012731618552189046369463,3008628865952394426,3008752011254705341,3008763006370983103,3008763034288270529,3333031001673379010,3008752024140065989,3008752024139607239,3008763034288729289,3008763019256343755,4305953661016812748,4197722133886151885,4197744124655578318,3188915817355160783,3008767426697637072,261155133526665655663471825,285334240503047353600978130,285334240394947768404552915,290177175409486956194082006,290177175409447373775482073,229723652944902799149247706,309513052187373504032681179,309513052259448694551620828,280497946928765282983095517,30506893262559936794384230951693535,290176585041610207894220002,4341995649760177380,4305788717898083558,4341995635800747240,4341995641169456362,4341995641169587436,4341995649759522030,4305718349153905905,4305788723266923764,4305788723266792695,4630226043360193784,27747218096864454388985,297423793991231611942415610,297422908439403290253012219,295005056800169633320152316,227305210901750399536606461,37044485240390422310142,2436488465935591700976024431873,297423793991231607647448322,28042366006442390662403,222468326815498380091075844,551988126100742,551978998246664,229723652836627264711306506,267190906926366589356518667,3981632903651863821,3981632894524861711,464018068876561,4053725682061880595,4053725672934878485,4053730089503632662,3693398124621802776,265994674376409847071124762,295010370147080373776559387,3603181003517242652,290176585041610207357349151,4053593724558257441,3332927624226024740,4630116075552386341,4630116079847353638,4341859285082582312,3332804472480738602,2535604668584400202544489114924,3332804476238834991,3188895999033879858,3404862071351160117,538792911580471,538793985322297,3332927621542063418,538783247904060,538787542871358,3332804475701964097,3332927621004275012,3332782485469408583,2972595670350048585,3332927621004799306,3332804475702488397,3404994011135880528,3404862069740547411,3404848875601014102,28632319499235529207128,4341859279713873242,3405110591312244059,3188895993665170782,4269685154086530399,4269863279802068321,4269685152475917668,2972595670350179687,229723652836662449083395434,3188924613448314219,3188895999034010989,2972668251002514799,4269645570057317746,4269863273359617396,4269828106435833205,2972734221700181367,2972595668202564985,2972490115086298492,3188689285479148927,285332469507516692287597952,551988126625154,4269685154088365445,4269863274972065159,4269863279804099977,551983293214091,4269863274970230157,302266286428166768788057486,4630252435397291407,4630195229383732625,4630195230459309459,4630177654647827860,4630243633935429013,69061617428364239498195012453802542408591368400278,3332927621541670297,543190958157210,3332927624226483613,3332782482248183200,393639659974049,3332804476239752612,3332782485469932967,26270001170362353855915,393664624537004,2720497445846658478,393640733781424,543186126319026,3332804476239359412,420030623460790,297423793883118828311489975,3441097576556473786,3909531336394419643,2900650249314643388,23319405004424555048382,3909478559836286399,270831410744459934653263298,538793987550660,538792913153478,4630239227298983367,36159041524852363832776,538792912629193,4269863279803903435,34977260665727725252044,4053716875229277646,4053716884894920144,4053716884892954066,2416744296533735757756079844820,393668919504341,393668919635414,393640733781463,464046254599640,464046254796249,4630243625345494490,543190959730140,2972734221700443614,2972734208815148512,2972734221700050402,33060582938425235844580,4017657310945816037,33060582938434899520999,33059466045701002931689,310729357425085795874418156,2972668251002383854,2972668238117481968,2972668251002777074,3657351735416794612,3693398148513082869,3693384954373352950,3693384954372828663,3621331758382001656,4197796888597245434,4197618762344836605,290176585582215885478997503]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 11744981172451744666520467335466451882205297070545163588619563795780222498577555804358569631229845511421489673502295828869820333767261916548199926097421354881703720898017629709416791354660323589014922206207226483679993027645888387832323335068711532745997570622833983386820303075372178353700203620539053258483116430856561592496240715614659631628910830295327379346786813168966351220358652113897828959884761024173843873641919424541616490297107924414189890957294963508714640991904895624731525513196086806589283729277202871845022056518931120184435963881175726176704990823590281675201670829023983196937334865828027857501716802567003550873123118178091848005532068353541930504729203140653211131194793882986624974608788583434551569862697197813269356426134537769603122193486840948525865799382403059718414633589309381455599665013651754876097576263856574360631250332756915017543559752269717442618158178060025638880564136708712717724351669048407941236410204064629348278169042532602441577627707696357447214636817126672986046182593724959117579180586287328787380456353553449253864613950996815465855298378615188433799516397974138001895935837719381362000218057736884394513899051138102486666146905726859500228405378722126582832119211454122788577684915955380436580623511955647136014164274065173762279562561019420029027780250304635921713274956461780798726936619813588089428534576683223561745139189351189833852997624621861664365660030750585039369865700982187035747354947660827513114969473522160656855114959085335657141971622098125211778822632009769001748475078418029941163632796431803442320421587183718492134607056297351721639069864414294352926450259838831825470492339781733312601864823938738878576400472006763788666355545990475678605293017001888757423441505405970898400838251875652879103653190627050189062520535936648173182334170395589302599471471337025657799610774269466084712042767243495574838759617691089676210213613118889078651765308206845147298711591645981970115148500599659664684210771443885882689889035855352330015440891953379205930586789504434120841521266602491748156384530912298076138291092546337301519627053396903120104258041115402941717459768172522262666772523919485909648636474432403769794477445147763798018136937813231755300591135071823077739662411001573506451063338401332029225479472350607991863071825708662153117315003738619310048095444711827532047178614182917361385374374660291036986270002166252254928499311057718589088470377958782733275515986088168697700895556383841920239905700844341855420355532032990893298155765186865825365148023701297896338808347962573960890698590138117063071706754052139855143618420732048918383107629930159190620850362842639576816385764147816518937098590925418593959159905229378688033219636851240839029911895681101179433624129516664340015942220324214766193221140455040891799983374450460506374159081231813434859356784843589936519676142533971746846934988434200097234115760303516799561935083902084571723378370270546949088726274739307192032374024980073374123078923469047056999410924846549558440447967415535948276643862695904760483556596370466034556432292774649764133110693042689389626428860858428696794224333818883995173893500493720795341595836729144312507242487278289340672043324029451977316365935734331083576230694693897309424252450159490723604621281004918755929948085114479528001451861988069231872130667989790748062924590574048068666364793912220445352682325248493042967612874671031589124196657813568944092439890659582559993461865096712937067731718339138211081201910852859778968751056778251063640004497865476111544530619557369038695784368481618097991040985015522428630540643480430653760465690910019632862862999273252724178922115009738105386281997423603729186656748466119963380978091325474444976722643178581493047255957537094698827618690256080784423161498716146447234370974482593372372306652753121508235022159110738622574100281734992362246893979193173094371794462984483372669437)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [290176585041570624938749440,4197744116602514945,4197618762881707523,4630212847609851396,4197832090420260357,4197796888599211527,4197796888599277065,4197796883767373323,3405128181887938060,297429992853889096216686093,287752387290181798286274062,297430878297604634275163663,297430878405691025332055568,287758586296972062819036689,3909478556078190098,3188911411792457235,3621195377330105877,3909388381897633302,3909566502781333016,3332927617783049754,3909566512445009436,3909566512446975518,4630107283754331679,4197618762883673633,3332927621541146148,3332927624225500711,3332927624226418218,4630212839019916843,3332925425202245165,3981492168308993582,24499978430414692036145,148890087796595600361562812088629603893,309513052259184775252422199,229723062036479717364346426,302259497341694917129940540,30507289400954952147174474691391038,302257725841576379597598272,34388766627288317177410,295011402660274974500728387,22138362821424872435270,22138254743830445436490,302259201671372181002202700,25963376011343783764992455565389389,295010370147042990381215310,36896262505542622785105,26271226347392419573331,138853539311969029122829371143607828352345989623381,16949600934240587187717700550112375668002958935,2535482557924872072731292905052,24989800474418070210788005243399774,309521021757150937992015457,2416744297419719823870529908324,3404862071351160422,1567320846757506663,19473411058685072660197194968870506,1137468463950213633117471543061606659674658930984660590,309517922199866557123800687,297429107121780425292918386,27586226269958409709451942761737844,29074987313809031048821,1567320846757506678,22138362843415642254970,2476141237542020718676136308348,309521316436785116633443966,1306833180362531979692373342414268229398144,309521316436767524447399554,227304324917462142935248517,13827855981847235821748609190906284972401307271,37782318842584285458058,19798008888867769306870518056889997,222464489172058329090502288,162184964378315537728825239904514780820,23319386809697280732824,2416750341162257288770757078683,2535598623363961233236098166431,34978719988140865662624,20771406049994920456817099624197796,29371276393953984314038998061624998,2079987119258970392885989289646,309521906696472109850930863,3801394362704539312,20284628258196744309849920029568691,20284608451149031329361088131968693,170159277251727013371112424793306869433,170159114992455022814199949761973104316,805871064712698279300181245670611796012734,68698784434659886560415783863255026361071238557375,229723062540843293210848962,170160656782403490482611189653387390662,309521907741384206396108487,229719371822828707705007819,2436488465935465547409900449486,1393962747637560176325302601899714329521873,309521906732505310017302228,309521021180690185688592087,51427412243623840975725089516490681593148767433497084385210073,506866831067175084824706233317178499104953844822305485644366786266,309521021252756576087944923,766339122671359714860590827455547419502966628482297565,32025709556336937316062,267202861029015902468353759,297422908439403283810561761,4365041225100251719036965439507645072708469296870921776868,302259202013696357060914918,309521907741423790693756648,1361263734154008329477326439827453052268269,3289416301989342872884952466689889223331547663966071432905567910145775,35274444431052833533682,3981454772835823347,19148783571140663598300402392411894,36896550735918774497017,163514516952075234504828303810550345469,10884048717306301521517017722195604377315323649,255111390304446878120161028,295010370038993982719667973,20284499476161636622177381389348616,27156453775780901236496,37782931336518767947540,35421658194631855845142,90256111991252292848905267431566382087888291409687,50222110750449966349123071617676085016382049562295394418733003,3451284599556272651666611579066688891527909956509116145346081387884543]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 86776415942099410457483015104270307513687647284289890246610447684956332087206124921604786355630353810935014821219276817032080580981073154063525237089097021023866951802973285975237195815149346270992907261955043607035402843337207995157596978016793452873911611794700016934373350535476582899102605493111372603020892492460779674145077479932063537197606333798774093974116855801221071683836049958847911396631829788509763487284706964437520790342853543261465759766503219479838897596946234768663482662328580728633720752039893103062045057132864831983155726909334819917443732799225539356527643180433363938589388887897666814148404624521089392051450856517804199322003798373418023688101497022371559450584765189206427626342702946512828213715926844224312816811887805904916216277125992058596357729256006035345930824636538793276189167672359285624618859741847306922720394607643560363881470220312873893698282997242130465194490854284983930641073329746666601359145342547519059907085903073092494782385585730654221304351944596631374054813273021222462007438133330827244793793930164664443229764759000352325750765712440680001508626677299900589691802109239150650814454209214976591511333203425995402419089265937924805287186859021983393464607570315253777273266682479024569961137717568591339984573808142932566428005931617513294272685875419763321990442466666289626738114136781123194201871394051120893449591828857659230819957391146040789301217214515129484979536356531553853899303345081613490355495861797135310972930003403873445784791482999476987739790824817694305139039032139680102743472281735763396183566131325508272653263901829492485194194752129142961352564024603832771426639111848075691715051027339514589403009952683008014650196162185598682677024105221133954361838636896238833369217957834048070707511754543089085481558818049322240252965092525600618866683870766550404583920175986714317046592964590583280482690308292126356140038983623054348906189914611910846307292137505716431225775634106454059159374713139473059173851469369069809847302784520896989870693647397557258483694262031977280140369425555665673318483496979367141326056515185982853718722666611141997683184110365855810533853269539632826456837042824103383661454273137775293132005145705214290034753188815861939613560986174503405145259004859172571511329150173201691851775542885554085180024003434809798049935405588106790883760756911613473263573292076221221985043201417434970993001291865594128324413495934763928464003277906057273971392761914591819864496598506344137464254366189466298976742170352377557907543875777621444355406265601308107654271359345680096344088803499385886833961968383870465977936436278285793170304286937273158413478559162779578088096307367389134312321909385442724428140174962897781523354129932804339605099696212394243754159715498273435295735191543756281559832138783643248185596683869766141167693265727502010913626759535075526095641673069874486450581919167839409711481095356110676296350498855373943482827464346998143252435001945514095060184933067818947702163327038210587087124215017770089054064874128619343306031000034831462768326019730221316046490251076735456959766966032082073035443603854868638578152964552037524434047740000893114529317892215998047648747358868)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3451284596341292923890237227393474210282613192320536096088616386605058,2416744287382799546939723788294,19797969274787692766322438696087562,1361287664152759255295745901274572127023121,2436495720376169354037059399702,154208622293269348842152407516241113121,1339510922384206520964410241282033331253293,490433462775854,490433462644783,420058275622960,525617834209329,525617834340402,30587745525025931247797446598340661,3603242577510576182,268414002007379775994015799,265995560072326953523884088,1742368682610666580389324516650974104793149,22876683146655525810238,2436561008569111050928561926207,2436561006207351190410150883392,163514840876295564154697851095248973890,138853628841654126432736118168084929226944191311945,2416681425305836516741895041099,166173459602575275924135525725901566030,30830530399284500837751455720812623,17710874126709763059798,102286078039,696981374102803172645335557707953472090203,3773381488715303467134850052188,696981374102783336587683127520878750478429,3763492480381408725489834438752,2476167837747353129880640696417,295012140674153098612191330,295009779274642124650590307,420029012848742,3367337155829680722554127003752,85080734143377154059456550792464052331,10385851606818608204597589185867886,3525939765605271714498201563249,85080409565402373894641550811883778166,229722176664830570510561411,14442759427285245025228146965655684,302259201653357782492655751,2416686261895963906239368540296,116243083401,17525982795067873091103265687089327,15254135027501468551163363710087344,2476177507087226326479492034904,4129922732009881355036944904551,696981374102832845722641212280020828729704,25237938357724262510953,227296650657646893189443951,11463808146936235538627382875611318539231605216,20284766926826318731815126020272611,3763492480381300652298286805477,696981374021406104120147189494048882340335,85080734133467588820405101723669934583,6130655704541191889406007290578136655777047363893214392831]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 31930494577518623808950367171582274163512379009708349987466155190690425949798926678251946273588484514588158505327275044125790664622598711227797729851473685629910308746132214825443856651326331061241590416393590332417475288680222489536168577658025137529960473239604004487895030550866184734102601681575030192097549110850037996930551943692781940991245105322806328107409256031633816934782042061067031290087605122556082010515204372219734898096226096221949800086232438555733278138891020462359961720892697432566980483954407156736812210345803664569436972319971577477080021771819072858902235410837527003019978365177816870423490341356002953156319335623983085742731351910858989206787171196328791455381699971813400417536715564607069059285058402405960489792760068536362229473488801915577496550022956905633137549139199600591104206191285470356270566385236077053757501728520205279850431291241133367792393546311498845937055478571630005436354351126447734037163833531447299115299801986881802220512967850444823118864510452302425051729392121830919195724568290213424096372030691894281799339483334990961984323336887213671875877003404704005289538122395417310361538132274772231674471906812954577309826356032395296470262005782367511574708886523442771410601578561579115523982441376175844824252057823407818483926177064328531988386964709830155634755915271522875309500932406540741822747784930243620018637793980165949882273255826349410833396091392903556876371884362068423630756048980564373112218794892160141458706008255057096475131657954640853688479860412660567841582718492339735704731132121397040201511921886131261811384201389572163610254213605040677752525854870523538029101336903453970246795604145265197455612317483154431196680911894310610465443173154149405280791012462882816539136736707872731661962341801801894153166728228278585395609933783796119600499847408759468842596728242206383305219309164324952540719029829184199349245340196327160374777257090429493672615512920534904380724973581294672118068679288323635851451268320555679671816962180072259948224273161404552392034269230245971263462237172813209314191216506872499513848295450798408813034643963658326569344398837290556318726733232703348180284322989913944975362079527074100473269806568118913836476055939350333650572372207607661472122005639981460552253670187139242484214277415138486654832259171867219897569374919262177647870096009178435232174430759358526434400653470713883567628471617797639780365485485831925553788821780777120807672354515460274163034165429116179287712305594519753863444332664706781995676253393319314579011377627995180387633058916008325801881844434081606775331724468365601941090457051976902045166509038277925229483649789943642949186575254685958114803095151465941741865809563818842818409869483218569211852058528763934377773252466723132871629459857626154633005306978949591662094800649919530464414520595266381980780629150808897620203703851333797967515400168335557061116747756541950816778705287457621744885259708355304891906283775722566700525820925)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [7626356384454068904238857409619887199167561690776392086038,2436546501459059388247142773288,2198847496917679060544667857450,3763492480381300652289695855147,137392082308816233767595726495869074719706107818553,2436534406887480372791766528652,4100204916478988746560422621851,3367348040441701879324831822493,295012141214655422101893827,78433863403456934176259075675624452806,115168031431,31141526850896518722248,302263924560206647998689994,85080490744589824357909921782606410443,2436457025451485512928756675280,30830530399284500837703066202321617,31141527145600532689619,383170293469302620197643158251211520279560291095458529,2436495720376169389249349235426,32470161110855148253927,1197937504413057736552367654319810304291565,3675383750540505838,17120235596810344966567393003057906,268414001088504703246742261,36159041533649530729207,85080409585220290722954982036606333692,252563705030938630862823896467777958653,166168915867436953552791589935794533119,523473735339212687660430080,455773889440793453876884225,295010370146974805091037954,25070326071847426437350425349239559,2436561007091750057628170203912,255111390070404836789859092,285337635063987575125619519,1399390642936552189773850448639041549022028,3050483746679072898637832467277,13738587661523051016015466404740540512679310158,309521907741522747545563985,245926570768699079800233787977258054485,37782823236945384190806,411421338092122917566329443819391854939889980653697475498111578990,73116221669571376234639780162105455475,5442024358654124405543910168389030275242570613,3060328028448395935792596398966,3675370541366031223,2416730996874232696703294223226,35422054482813641798523,37783021606457233388413,2476148492572659843178085299072,36452928226402851599233,30992779772592809460152083490485123,3763492480381408740888366953348,48012791606983503347590353144846841247395286675385816762463113,2179035618962503090717745656716,37782823377703542731662,2535603459658580587915314541460,25499382094693127322191802063051659687140561506981986227064078795126785013847499387841,37783453952021460956100,252563461612305571216774341843488748485,20771663586254233053881821281924042,7707006530384613541186855134153090904225221088892132539162960821804267558271988633398622912250733918965117951]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 156031498180544263918973658709756151054402123663323528352085773596885832368907904474326038655244159377922347135149938410410967149199795995337796658693451971906144205707036808086481014484249443223766757359762120897159585417980082038905844477109062578651735149517489191733985111870022178265519563239020535383032943903254577209780854896154929878131588394908454061871057678951130549731162919537233398307864416260883671932366797098904731913443013943741422995957616364783762291632269585943019519720822669733557696343279508066529927175187934868629190530964515175974969581178790668762553207317399760163133560356020658709878546059090794628001336002427263082328182809131208991370029459314017189729403654731938365709630422279402919503853573167506093805253423613930963215843709978629489266995087078170456479405227370104773479975860111618524969859687365675509359564416306737583479302412736223438923427687117027146790676794819194068766608826257906145872595354505904793190808400172241581546779359264444947415139635144869249907472265405327136953808338014100402511522984083161909049261961377480173531330658280896618420295116527065844251034811117858864265035949590837970642315586164611392203748284720329181780770315699662791850549763083285048101896368827251245604984952646816520962035604811869942052512770950722771693414425540843460334420282095800257248953676911102006799678912276510694438524111079679718539841261553773026613507309296981904884702981191957728716129807691107476299734134063394165932298160337957057524322148945525330190852359597829685477165912690009202870651885048349609052217710628706974424022675702489809644607066271757774650743044073708933190677931944755526492942950685631165294719074835519511269495002018626071728203447568001232067116118352851410718237629389283617445531447592730172804064956117707119802635635821497341257892263659480823364903418992213835972385322482502458804030399941266767591988273264600969969543661031828805344244784514694840581761563222931673375831172511618329145438113413871072625004285579294834169244710277335791726385112491676925466336261748972348246497502806245892130023155372139143740253292165688429067592581685540070996008077854453079716625835938337643866307466366377068737475961563361843394598239411149653360083108304379329343964207165213604002422252489253087855151127863671051874734862584809354246851875189766771744294113945765663358266970820901759456231937882774403345472320409974906317599070307151619189566533155540850496295865750608884589741638721622865000401437169641133473622289881467814401436679578318378608626727130472943566760599972990144579636816466550986625487531058184488481860970674900317780273442946143865913514262415222995240297031288807293931827601260136398928482054898094852417461212389812047404414886952396878963246054456607372078328639031971768026653655394520240779826338644771132318558653162024543126584900596143412061560231696332399168418732787998976863870795081569911599818409556379455519430417209877766827948133182798246559647807650054649469941108788849746562209592324051034882661040416)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [111412491332,45198761821408123713376178231417346969638782514774402908730447,84414659633743161154322140174488384592,16949595447847491206862208153594855487972488274,19797969284462345914264404980544595,2198847501493588624271323509860,10142066510860137600106537113400426,153467708060955876546816986599525264269482235180222,35420937537307482043583,3535696996449567440354935977153,25962128096456232308585561372669191,631625224633337783837866845523132459660554,401540879542614068600257064051824549556007815639930954437261964607,36963940008289466574047463671597534258236970015842223122199873,6130712575587423913561193895644000587339836593239497815391,153467708060955211932819094141588812365952095008165,56964734724688343872934,82217674579967415159291852617771657992081893144049,280458814902512232313536405071746729561799506953563716211279878366112129136117,15543204025654437769958172634993989127633042983767627905155189639690737558479407330815]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1078263075648531441241890953182591818083098239643010432269674088762868491227130801728720634582756842216269430665827272618610610144065912427544241893091216115357085773738281120452688009285259552093935133862414404996518206217154735956566960749108440534162825705993686874221026797423686425639555466935801532744715919070779287382862828255570921223537626204324384086743374754528679427902190216239675902001693734480580850932296156849807354364285268229551547013317759390803523075710741502405066607144662627186100139275682710782031515910482184532592885089373885496539417613309223575797290395020067519450517955352773653804918572931067017430647496467483391697490791749858489148502986808762152595422766911343444941200925672187109982721341019561649356581669185898644415520780683976847802404452515886764678204625251315889991483126492057973121077381850008835763343949483775589824897185669068814076039942527429124534372667380757931051697569704406534731307394284615639918283207980918447075003364338837395454056646687882740215083416470795931293040340599955007156665656743458313292862617814129354845385313235165482832629147723677017065452584157058315228206882894739054995874642053033765243231125126941713164150728435909884534131677349189895898927194376374393604312431629658138667761445351182548565609675166293503620517597577645695151771251421311018685844487379147696241920190210881270505969786268827606921058194129894363626582800365613564753724425252552611728227430152238062050029240691380525792460793475415236907241313713731187481566735663777073340418614040218582532571571305283001966230728135347565671454256781322720601371875663984535475249898277286477188725819754327810339429502996234013707366138585827319594655841659309788086887571748164077033262835553738195792942287799178186188762087577920225913701401515637459604780621597015811079896558553651808356389612927057461960614296184388853816680149456588244871329190197875536780554274658587710818687045565256566986987727704181659549089145510366927432041225652343821955514130929522742123730853108910345509419509329348099569115734374760808260935879727591127356898024672841158866126501875631063763204222710760870741277961884252995126033528545913840281406851503904033385775688306306378516058631968041543864534591579228678957258791710236612657831861343631742789629473765153675953890740164701660146910685406415259314453812489748162752153096896896439355741186250476138205449834376089590760699711947733337832990097303321345421600327049315793202030020832300988814950824126852835953251594740123104548896716456219200958285222338041804711360844564359312010711081446015338006339235748057200595588589771075271210210365285360041148414989413126589882049780416602299284859289479024698244920046684726965952628262869968964810328086429275477174708372632931914290698046751613141577056714242450707852738506140529868527772657603012081969055373420311765)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1693703887820462085848111167075,1107561027960061335764775688185915369264844852772288132,25151356629110853625134670737815295,2535573241531253212169670244176,25962752096817538851017276966025041,2228558065387196072780221921161,2416674169685748170642470745994,1225114893848082655268935492363219308033931,1677034467512700348155120205381142634739596,24989077562165678022353925388416909,2416739445923920648079997679506,2416681425306701300229326780307,37782931477288739354517,3733769819996553682239638681494,80427705803212490794168719457880061848,10201218300473376920909326763647431034658673347777375385499,162184639800244037890757035745642690464,748371056255611205245581066195236249626892740156372901,40861371679675789403314812531620431338904407515814219349249808324098963370,10142403232972954561449865727883182,673514035663107947953696395981667236843367735340480479,4659349211519984075634611798324211144051302064194593929196,3060342538067312797524101576685,5517552700715275969902059134156655507961004110880095254525,33670691660731418526092411054077951]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 73395683497914907400129262100309953623188207860214577666203653990022506490251302024021795110101441014538389957316740868643338987614777944976913762057639871631220167473101010380268880316559182437930409826016263530568787140436520380420621543917794945447149670378119505861120237546819243888337164638252958624167739258640292130510939689282063960680244457173610965657715436482170568183065151022173983544036145571116022122097220978171046052681827654425516638457376118874988395069135779826981620654645336587288931535046515845799149588255139859816096082008764954614681242666472247135561665457247397935540060520192831919005707944021321122576718994375088985981998203090385718502584218872921381200367817615896549216984556127363104623707815018154054365699658097048536625989451519244776759621916277136006284702085080631935134050553055801211228310747209655664065770934155334426402759334808588382948127479222499914596977332913871150484387269652524925457666916302208966110254545323527820508127300841778305694260372071027246481604966559458675255445086286596209351139864836414528523888846790517160223637190901084354104926367070939169105460693345689119269486588243248473509201523795298700909514244096837335823097789210695535752150763251164727091765773913148740573014799745291171322915069663594494035521770710473503714084839230798168168026304242541562738617903329631277684315443581823993921208999306697580123035173275684274871064103572329742224594845334430478128477201655586155736235644210580010864957562449127961474440994202824634947916806759391739927424718431399940351649327846635556400229153646811325934264200312762656821707685854131737493554262209447606432961863427083884865160929402367142567818415137684944553964140893208991261902277280611182364226706841712014562827845957797205111642928306326269666040372055050325071210191361194771218231973951306752370176370563905357698527201352777564383905179221072747995563654257557683423814344339839168528479834734874178309098966649157147305132145988455515453872097640958100328632461584158285029850777714265429088398699574483967161030384537739164516890043863815004887723229057756924135931674249128324526276393170040708894992102960566919217205667953674780934453563785584437804560644095871261442152715441194923439437015660682550165195403445734600821322986008631341228752846688714900188735409524686917445562906014954295597271387593004161046269083329358205218683574520492554984696101571569671950988164339292492949293767881152792510642480586121436041078739950897577907190404634538312774528528394806941540785767523292139488905340956931084294181744100986877954177592135175015690762110459549116752035808519129115754151965950482534647459586025794472962556715534833150517608422889167388138333402587137457068359178017958995303149039238752153762393554152630101948009352205605133544111035876988005047317857246323707486200780799706120831593361906708691595001)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [84416120086063570990229068343508219940,10036141191129038116167481914728972852084521036,3525804365470518820070296271114,6277655515169731684227460724755454226065695448828939843907,297429992853818712708561260,17039108837282380971061574783131665621480356206,9367540713824520818099693546549743730491072566711944952175,33207003819974844037534,10036141212397335105640493363209536526997174705,1285056437782573975697384869704698832894390,1393962746663826251978461431859181306853825,13827687137980481591630169012566088054393977287,930953530930703848337276050796698250235446201097828863]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 22627418202697254761043685178588660013389997571325189975502539890074331018991393389836865403283628819320721899498467663513050416737655742806922787796421814283211242581881473884309516688039916619994572416732557014038523755647709991971533335018756786148946429624167372374278152144726695444636149629618959273259492426825379761618429268897834420632985543628147646644682044028605046668049127139104198422568915049151726721489220926367927884969037421026738817619113532558680121716832643496405529327126518142310081761544921931902911416872487341099558763865052717837767304086040924644789011599609630927098823656563053191133146146194257070353039269026898566994871009457476132727184746479703847482769169385563230542292048505197018017272163986292686299059301328099744155203398336196546146005285102320290344532383096464086469612760072619103554719702487390865593620707513172054459955842682256504777688794400899891297123412239158960315368195167251681872275614048477074146468349298771377528560834345340750920462108237308395282192529017575064040695628593264049980639899984261336983583457722093261691469061943670984873287427569401257834813055163925132851102508091082628731986837504144799325329242340804878221012240822654787798334836182362118667734387069088538326196293229826575014914536584233822189500448828896382791708138962900046794549333202389114550492107964838161227799162968102596684648866067604711743943567223119206570561366119183253697868974696315566970761791073818844625862829546941710775427000463299875233489406846729246048668406664691061344358431198875966987236575114972964523763499340064743190723829146361253626603463220562206668327198366142198044476934461157669954651583528103491457019945138436118852762839869305470052194982620765950365675166990038551879084892406632138432239947616693732464780022817042097916311131889179220051223237098924709678796127129009475461629237167965155633071486510858228494980332917763240644078525460711381616809204651938608803926862226066074555722621193245788969576934700677642685166758253864858981561435431629968356601220846595699600064533045817531488375706247993680402949542143095222739896780157836536806411265232228614155108467332959815458287530712062720312020589264212714433902883185055257434079702802895573907935408788730112321377192163065833110868764773967258554278838991259588910806750037156263626976115832794072190254363532815875535620751462417054431421190105001782577851455230961658324661319219717086961935892470503175781862268663101727820151461620107527354108438848234840213789188486612877532705183686185001467029826251288988828850694482007966882665227229622233817949323803337238199630724242706252548991369438274762431119963657532300289949732718193355806095172802230062635885227399656530293078929214715697650928484959487942622121562292417826687869178205599711655569100479410606973)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1225114891495243878023683524103920686119432,23319477073014783130121,11151597714159321912699957285179935550308530705,680645826567474810608463695609443869538835,3585227905355520340315737504298,309521316905196859664513579,91351301642396645926135422827269756965287808940594,459410555597603895490001474,404825861266315858121758827168901379645593059191993018946151037557,2535528505667360333466458339986,37780084912019614612117,30506398122813768730704140727696096,19960188939952910881536812889389861,309516889110017669915687731,658573108171346344691575324174526254298072066079112108,1225114891495243909456050000003857090788287,10385831804615748646023603472481216,10304702164986902995967419068758989,1225139486513115998163144573492770617867262,2535452325629742603246458813439]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 88210848443301964704435566636466411806498606177563391517179187485322320959062891308997696391064358940594178442127013955822755511921274628950401767223375083975117157709405106618104388527545120748727561517111784678844747139702323897790407296901310336359797050720513701061885270054217016230348502990090500733034199702496462627234912491926383952720933537466516907885364930513029553769704819858224544340022769433902156143319453883051559162304920183353222757197407123389313162981111075172412020390040775632530816278157544254063876005732680597952806650792514678633631709276440507744532069669613027962761802623768802914555599191051950995302221795202977104651824743760686533962586688099892341043693879703745199651276607080356648650708510645389701996863668131388720570341634904059383321337993990882458398440250359344291784331363167767939860729317001866509123533114081391132579722450891088746064057781524028023964520572616609173884185345711528621116621005595566058936469427366304183058371902503123324414783105527192797714045881174776793443743389988375822576247531380731689432841004177644118387983017369046175919187209581864351567402901360811349319991166693603619662218803255127175197557289404963105259163894561574122574346068050372802752008785816739275300387549339635945697154630540897482505161496216792457861181543520545353079728959060393719917130856935302231597746166573188878682327826037142859805889005199531951382403257704476448606758210179709756553456059594768091770881056067278520532239558355453404690564140339381055958588107032427734478104772452712106843017137927551661335727955285214901560599825362982291145978239512042767655577178962778736649123258571804342351189972418061462493361019671410639529932774206084343800461391846989281616584183410639739321382330457848731666005466127838935260412157485304230006224026586600805285977650699583904277871241037494929069472023477457788613949427200473986027369777524542352311294212285244010107925400082394590972124561598090699855286401676134122181709654193857813992825488140908617003110915423279022888311549429599275138825870951652769613990892413033703216705242951359365058391671898504148349032868124919319373168133241904966443436897164163022763991616934831061282653324936103542922014878064201162987621069719484740150007075425152309738349201663216218487046805149225938713931269457203497209091745190123238999622955436711723845191964208430229317794103687448046027525120132767735554127063957207815869699752578138229678800378733228457292212259204489884920239179722651354850462849720575530968283161725425152047950000111784574602732532377408125663688611849428003134318613725922247840639731308240509629217557108976367282161915741052316806575150888752742234306055339694166055633195254102885167286312681452500903287791265790400139892093628029684164630411412720592420940511855376840783369099223434716977378789162714033481412)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [401540075926382564848735763457827615634224769904548077237192014848,1822462948467096125061457394692,10142403232972954723581644893731862,19960258221071419885235932112894999,149550157653228012454062879610663517296,2476169040031660489190756138098,3060328026086924428792954502259,297422908222992987857730677,1339505602713875144689261292103374764588152,5709649635920062122046871318620105915516632186,3723877190198439000239320611963,37782246776193080769662,20771623968536751586051419958656128,3070244840600149985260215155841,37782354875779351002276,29731321044477021079360698630944891424442065271318976505232557,3629311647282713077745433887775325641675047432036251647173,2535592586410618467304263204038,5634872413822943222331341380228893879104516280522612297467450557611214,1995246702259752047220182035905147755911076388171390251347396923112670,20284618355882403935119550254496991,5885489336131566166603807950616010781053501617898016128246,243560187690344393953848778212162305614541721894391706976447806722,2476167837745191388865363328278,5634872412416798810961404781800114606941265433499776471216508040559924,50222600969423856611624452290571692315461348326704903156448577,5122811145656739466778523774931637335025126971131646754615542670081388,1749123659103341018543782060642256144833742923226716353620079714759146484209204601,661554934121471290835112404172821222822068712746433964,16345060991499331127113815935249104177564042959837246215462055869238132147,295005056259517751550950840,44395292802270321312026383908802741670184254698634148374822350,85080734143412217483360249268320091600,363686238489001075301781079939583117068840020695948368248952372698,37782354875778276867547,31141076592100663508445,20771623922597571179288045741719011,5068772775994360115182354317391787576580731881321023920977496121458149,7181662174495921504311784331367343746771107303,170161143708827887200401932223318310377,5419347263708726693729655914409834372990256177711424650731,421293562849811306741031493683290389962015433804314771312018898418,274828992565388249842489898340921994275559985338002651348028276219,24407055690274354058097089816224940895613701438091911929426128838910197247]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 61289771292312467200832675077786364966192136081913713683014061553662239392823231281189564637837111486626832194007408175413532675804620496803733938026843913105794611845896333188991923840436582675530328456374588144706997940652853418111097590972918368329124115386754433764160817582820366481141908459985163310274640379324085293776903109381433567816843453733260317359900081066111687854383061257232012277205122940829537485137085822025332548385306978271810074458749345739902118287081358395152933992592236035975785249555099820108102215561886290026345394856612575552532615956862893090194490555012690614093739497309175582586910107337117648838096766265970527723251631787272588912215834399986064464874713053207162567898985093430586351532026319278821512764975162094017055997464532338349356277123442641117657095966425086319014817275783674139644198173536316783986803544135956922465771232318835537186437715060299706061450271017662702334720098768465125728846809053086286570920166919167268990527460094667418553042866442453518834435938731855502217236629988085417010751029856153898887395686871380657873995855001140372956668024197175688674421874269292433051431855359492180126327978269800745518117175833129052694336256966860211380672664541052900915905615049771586792245389629278312603104162820623724438520478607457805410109647194916883639384685857403788583840085868701584225226037798882145305782799318498150285918827654334591797677982593604526335106711756317168681329103515918979728615176029594309138487326524272298300607330834751243483170056078359495819753415043679842834599014297545914860493244192372314978774662243640350709197561226257815789414242332614281162960210637671186719829077905513178349205337228425806303470634737362378102663440026837247727334385660559951885684955868355348529542833420308218630130310198740475594962444590478046908501048508367267988395337723783496962830689807474590502224050219070000762386144214912607599525062664758331851312955984988542598205496040611405672815111447023823846945787397712700930431423031829902300805746009637181089847395683678759632491853841211762877666115639689683483109119518483528504626185435964555920823836075208090738095765171101643572693228395014584170288074415991171720900939838760771800598282095827303021835986320236924991700197020884099908013824282548814997159459865765921472872624246777226729455155604099097561656738856066283874996161107180442085285081651440703470920653049862241158448646110003140274611696464629102326756537861255783476674464732812018355484533217082647664296472491875142682241601682419341549499439715580465145277521749722401476678945758842636126693445645007278078350307883177684651839975598842310215203975423445541205985018077564577512860092039009171481938076828801481278603058680370954890512900094021598980603847213594818877421610577586043946024483538997757791910026854656496981355800215191609847643809820929281838612216055348098485207948634032399679066619177666940291751241163477005298)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [309512165698576534438821384,401540075190721848239538437553895378008613971320936939054055734826,2476175089826243219730703007288,11419348279146289680491114768902450343736262207,54081181038772281179687122908249375422457538592321,85080734143412213646149181190763691587,19959772941321579456357981559209570,1881891328335020603547405008484,3629323625019738760323338278899406656503692268412269936248,295012731510395413407612537,661541414026944176479048255604690197358841541719670397,2297877869818151944528931208867,394967700379768124896036240952473102680512796901627615650299952832,421295772389705979240810472484117500530526199454285891606611246788,661541414294694681644832848143618429752905712119234329,2535603468218860605868668305179,5709671415985549354707040990286425612628934468,11463263677204340705106874959490401371073167174,33264320470570636332972636346761091,2535530923518062800807100432306,661541414026944176479048255604690197160683158115368906,5419347263708726693716363309913622097206351767536438919115,2535603468218896788607784140757,687872332397027677018321154825583342695898675320947653157401313265,153191099803310821260349799177642804475721902073140194655931189519450021613583693593198578,3451261559075642308471123683419521400633394115580053977928865753776120,3525804365470518820072444051449,2416695930350087028162329755643,3451254960184024069611338896654324585202055878333843859026455783456766,19797870239584550512497538511421439]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 36087737096706612233183985828020308097358167862358761368702820489386019603012669830073505193758157065827126243523816894499484892549707632309970906460225053905494619471360474668544592196919700269908753977975747313383298342494883839952932275791075605774676101161184433570344845018390039287682490246060381384463101863059213741892034633968440233058841459609204419298156146265494055797353831499998409373963962639207863845126319396845517177309041129645468757197763248275709092928303593210939275674895261453801699104197582221662837309599059274081808473854695447711696270460402004864441167008753084413505013475719655119259217799618384337564657078882861542785273340235444546622651015680776625741183059598129771709350283400898939912162935134876368444822143221087941858092656939595790809610014614655881915489514423813505407375527236846956319908502653982436525648388759090404762059953916350815271995356682082528111316603745586472645169739512761666667023919242440648829467888427804228571367178657211429321943340824108132654971771369046687745029487966993622966477821207330666941090703451338076777397559977445142510194432982277896398594775718315542894730981040409572887265045943594730982194352831145284664269239637841128894393172208010126342576546910875901450319091944752323896216273626548580709304924897633092836991850388879453214112823066301195580473866477972781961914837091791200182853853240163606414103141731814555288693717677980518767798047398978985252938835634241624835536653162450621205027649341181315039948654210610884927885215727017388901945407692410908886788997954137462828246343158875997665267330117781461097735145999581615854523700818066624424336662920858621691245300442903570017849499254841120425934012279769852801893096932803872309155679851824538861034648264644769831578509993973628731370594416798911797339675846216826429977782911695139952634916181667799197145736696602385573073261057304520757642093105744402819153533508177912725743914653771328483425633037202286449008664046075189034552131608197998616038088355413567043768986280974965494034317309114156193970576237883512213136031839458841947708681959630486253005841089820597648197931018668260609213765178930142796433521330994726524945818524494848266784913231015342956579888229751754509956044264818224572579335919459478072633319715860277556067528322446148814847737834314859533612973134263188622013800420088794765414795081912816975307692909335282610470693367288521947548310706389453413652520837224713726767919107520437044524753958586002431950232322895515594177405505474134094101392833547784830865767133847109495953027768563807900466559084790412907732481788235729055090271390624997838112534128839919026776107782435573486211304136396033745499422948917237117510563725633672305145595222622127433581473403868133948211423858331691520581866014978258386337749234120727642787105401559072974511624417273424524703183513198835332)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1881891328040485209912439619822,80754567141960959042852570264244408813299728040207,11419321040603603848124106185642203939622633745,1176142151667682206936470973597905098391835,229723062540966451398525213,222464192907110905883672863,302802570015325828923039825133274589058323706977911781666142994720,2426592200061886076538619445538,421297580194921944716959705923694893791188761803778511581616029988,28883785507585421141353158126354726,6277838121032358253819598299156069290555706834868235059496,3289485421817968791651775161394123347618705760125758027256365941965102,45677368190949369993752153367073519962155180802353,41523386580945798063579832878780145544565449566621394485357860902698500410,30911660032862813945169569738178877,5983521162453583553950788664223540663737965580999629521228,2020559958353227350800201957770,309503605976980768979304862,443031206943690561248221910128823930850521664971522500,2535530924109403459470811218375,309513050025372972871336393,114094817738,3733752895034952956850417582540,46604268639800522338002357536541028920046931637843384822153688,1808408307149000768077854435439088381886624272613947571951279903201566400407978464,3629329615714950179681107878124775508839717242265328861679,85080409565415667355714291141016502770,2337458098200855759545030820343,3629329615714950179681107878124775508839555110479183266298,93912453477435192876989684045092740006169522487807]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 11860544444162146220442759926518195734514961097974737356759591902955543940325589176191973504755847376043410714650701249760929699607036421716821025493807808111141791322582786006702528477085226377197664327797764743798721685586637747621346182230164660070389078098890434177034264363146483777447721726714022093949420707949450744945211305983360219403182910999112685668395500945249439425068420273744581639168200381221706673381485521601410001708290265384680707474872990569929685492721908077669589489701710348627037240489347559910045271416788122464034537661204371625920005739782129610545052449374003553189782469895793083584599863171708366294446334776644825152062627065019065355400152364307260006954254379085973401905155246420130006820398138111400620762639127671927066021163723326609317468552667703460161310583702486449926214586788580560711469697105306644857470741319120087630901810892490622158265565448353281805674892590808813368550505942093524421223010057567656800868611716651788159517148823234873615406462312655981880578721373921480646486975520404843641584992558277256010387766634255270926541699111863894213708010984395645219377639464492441642267614146234728939231082812766774579053996799899818320489320087928454883834691206311245018311279580767067556730570290038987915225881383743903055414629521462032145743490936810986659431091636452313368168380278884484829309085291074042025526497556581864891348394444728928939075398621007247972065388245029936765819211817116892100030781001305494016882753849502217534430583660971604060285653899804768670351407044971693483999266391925776315277365200424541984215890793923659646857580269607537492287975448794409632037532523605480531514909153482090799537777412541896668397253668865273784662894788885720408756814044543103671241438619489734342209042462478743375629903858912681393701142457829457431740046165150731862627170860611339621865180080535651970305025476458906743115628434782855334604009349055945651495541895807834711338450587125953156598302522038436487085394135531649527919576809200778067711469888416289120744338829438017385390588659124074577109030198271516648699009629789610984620699657078791424912096885985247386644858393233709639561129203248386014529742887615053704256704772822190916713916889003870677549718834568408333233768598366866152008483501978511841385377470705597737280235504098721062474498158891978663665002075762289615364931345235632111306282845878324772077418664426761528570115982330167751099650103272087913643796073300464576855370021318367583677917822956010672125748264094669826557152416948945472427436647927878732220655054080476974960863287406736761980929715185798301769578409816464248496594195356427326639541543289812885614887150535374292851965469655292157861608492482534746250622645910776708570822175111518676709446463953139001705726469905700028437362496481881112295462068126472148522261653561341303523423292)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [138851130798820480591119992793402846063261771547158,49017397663725133232839928085050551752928295635081224399012407,84416120135572709342965149794418213437,443033400355828879355603989028903260356391004697182858,443031206943690561248221910128823930490231495221625483,19797969284458065981307768846697123,3289475534126432418275005892053664583690224742608741546876035792650940,3629332608870303433383576963767525187571137819199545459536,309521906732505308675031890,401532843331986567888413428404079392175694452348371545389844579245,1043060401546607088466922588832109120282106657179775585607257454882435313134249909662664901564,265987146843692323823240125,421287334542665097196702243392658163503702199176343380272663151563,51428147967196712234593779524347062207680441794525649993778133,3289459079080761120513658218967525723013164030117280166151339696374782,766336932113825695787278699125422643348740020739261439]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1052537790561650289418300561121959409933197922392891657024739501076136467715738880047527811297557816602492457587784332219556532330656420743614354288510555325582125497312278711184639957656681691922015924445505393588645463526601617791238240330417374262474800292810998333710730379501325348435243941451665000574360629074881810799701468652877765988834348112533750749933164865074880080190292816863697279198639502472089774791870165093503650333737621588758024690960345891229176428773374363592244220247282747540782766589330348253818827287200743621665378644560368298447511581094109653554235632329469386436941838083183926977342705654418276862969815476440479473238245953299429194573931985446610346854050156540229535280785686437546742324167964026839154394478986388250567903004314226084883050949867067802323972296474231864561971057399779064674721028362191909074922825912880150589670322827527942072884921882779726725321418964716835294781905230718713102491687857441801485890584206450396400736786716461714575265279846105315451531280562423633469078249797793150753373252793887763896873158075765278575869383999395998486774094765961884838455105453298417211656348804643752422995793697047928016432641266498313511926311680105433574391096905902999189373588190322451460112248758548519398187917928065355764787306195000882853430267408340928074975188782529005088861362703486060390731465528953961240997325755225343093341364146032606848500883384956051708748390984456548261451450293140170796802229416596063239681548216118066983270009520399706656986360836997071838950186413827371926049617067950916377073099187110392133152197466394456354762650554401318421627416598166567299750244524154700026979109148993507466881108856886993941356661216867581601227134350660331771095367008994498417582634368790654581410735460618248935448335299234789649826348583347219923652911990318153754685829728556680252357596148656171414027354895250086122756269312402181036518224458670900108246318339578088415237130111238305509785003996906577996248387567247974676035105177452734562227214931254444045151428747200657045173502064858540857489546780290748405907910670076173187708079749937857689482050720722964838933540034625390637426956384899290122319119105446931842146806456843664619174187984609496306908499983662401957855200820426095436586930009653154333706003282412241242214241890500505832352647042691753566572277946398843799538365257027076560857599689101078085696194929973643047251676249175646266101366275097964167286122097753967366933026776364184295182440817078855978467888686628573422702356721624913127615731568821247683881395364855797484232224668836955428958999197020669886795185575006878099219750340619716065419429594019196999693105310329315902821216148951028906490904724959866347538457965611938580682534122962471083569683110450180617999032418572866087074191804350768)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2535598631481681683525235721277,35568889702121206858868,37782354875778008728694,295012731240249820347253879,54080957878868476714870838638772452452420836836474,3535711513152898823089660249211,696978715322273223973710376501420252349596,309512757039222006694495410,5395012920553382287027770612129103406055847326581731411182,372373503224470152516617476,285340733216375397418681616,285340734387447644272870706,2079954478262291212853502100797,19148892548545614436520215792862538,16949600934236530676082781609807455463519733128,443033400355828879357226621413694797927624417783760296,1465822565728443731951062107564,5122702542356005325001096630650960198733136816708999642191147998037422,296214868171344270060176815,303468423089032045108413874,29731321029508686328398653646212448216491852884880875863197112,75529717412781413253905588624231634545167191758725874661115323,2476177510334213595597859079612,309513052187263525489165789,30505942510100737325512315856799198,29731321029508686328398653646212448216490229571402389422654974,33588938105381128015373084637709823]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3539724095383251379655502778255402944525502100790579799027218285463729697965511539595368314516122554886329259527494498901566048390627364580228217122221531118822708641799905379074192032055275090426080819422410259441449821633252868963118832958739833221390132678934898652173321492066133678665829455726441065049654901032811680570834532522827187572384067620621834819778483911507758654195539382790093997239385778647993073791036223505243234364586138260982290100500585356827093018954635557229886782694407277957985075608250169901242448173595260595055726704894925012827896296328846588106729112392166381012773539819443499246201484492668507433668479895058348722378752670589602047291856861689308165771138970110858118004131997635592144307019315229847905946200889571968596751067331325957615687559780042048070189162752204892701002058526622357096529466702001969509470730818802362468360999097813309437720187605778444469330495926778358946708110886300448506367788795097712113890608995819548241205841821268835045657881128219820165557366923540668566480905369000301843281122319251856033913368316423560891179360503489504794577254405261218561758628984580049307913258150409362241356452235242303006900260045710621953116120956532099876455660430971409372279690727591515238490881368310043900213879775528100565515896094968317754178759058833307847109659498833030216538929181708323934066635988010988038622833103714156774273969636859568349697795813129819228615984192596733919290990668037198098919395171184000687364390996334270398330839229398521797642542574544023853294173588804363932865397724839758052536660760108411273360975562099793693988320600936063094474087328591410682082449162426648567002601914803767926379911721268565157612032278840514738365555642975781396674256366516008203717428780504137400618773220404994529289574549486319565240468292554199974960311422727566670455734434052241941410639241493581145888281164167806849191160110829332096253672528879963120516821495087028236075444456803374497201989422085613568313275490674581012324996021317445100800095084911542979644503131784064889075335868674379078643815345759905882099850875474189054020878993056628727414223352951254025905262154381512231600051706334366257054113080861590565304414172298353894786193547619366255599687871385644292572062343232136275636821275952912421982776682290734334713100805082244457872281872615113665789357410740154812007831704479233022051748563788929366302096977899715731457924692340581676073737082475360373742977421877279640248262774677727800291207367668436917603271905500389470756833185644215556602322127108130970544328276818365462854031759001071980417243194369251382157704122662857709366305307459135441067937083270039340269529192631259456394351985763460539372570376441408297645486026769601057642210489232682621031781382814602871650834944912060582906038247088592206010335348905346842931188556241806561644187376)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [85080734143406171230948717427214665269,718437676738057440512814839971996722691955344251209385,20284826350367532187106053782128402,51426676753537549542718881144436481712202494261041886474815299,696978715322273232443127900230069263681398,2337511298315580491887725397880,19797969284457771121734125011748732,805869070870704601926371889960021375502284,49017495779374420782250004402265611892072598884201856450349010,21842098019137737738195,3773388746107648353987053832148,24351954234409974253525,80757064972445116051691530726189786848839318030294,769328622486150088149852591946336474767810969654446042,7181700286121016649428155005640931452174387165,86602893115806475271250667966771597882837779269600,87698885539317510134487739524199196912261234870241,10705468509875136756998453268355162171472005090,79295384929132685819508992870859036037745847617507,9946992690741410146662610367559452962468055012,85141569884421209456355241134634772589010389747685,5811872659756198404570528168735123543094345231613114992617,49016514826561533273806524567905340839196176235248550287427563,80757064972445116051731147225298558246894439417836,80757064972425177307236203329669502959779092285424,48212751625151298950334180726653738866503304423576211855165428,6277664515829215615957028050533428244270570227270310217717,9946992690738813958619261696613018917531469814,5542090594148460661234842944806304785596219344044006754298,7181700286121016649419692229323376104810792955,6130640734379117511857882093003794570966602779956660324348,49017495719494505823675571535928177011830810337524206237829117,3525804363552057436403429165054,295008894047160938942580735]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 30811763069367188463014762537976202193171005875539888448249446633494898957395255486134075726254250457331630420757480523167345469152118567446804073362342834694316259551711529877160703666924146407910087392645821962689798760140963450824403583938775340423832958022642364268616300071816012821451170314448914137292330773331854296011151293207416459534522413928537604605897227536430785823624119891802544044605049787598065852303969534319306242727823040548800035840736919008125546474723468607146249075126100261362547201142434335240166840678213970709423172694590296076591079690432300487097193964626266765864685309716475790824152374037789583918576336227445123852648938547579795044256804677187894446879188318407835804865189741264381672377359181156360816565956503354415843347512197237275361823118219324850838601411778092198732540928075658110938227084605912395413283432839577814801284928803420092734399257598542742942117427303520130996165833433569891294389796702067941867424967670387931768421870574843615662447266539248154508350389124181758504295280238304299389209345693197601996324601748197956879752209693306504202651747685282330135574050329000109404236730086483343163946521634566197089204252392275999506961557309821422143546049085814346546054644808923110885190170501132596306493157153040097344615215767832845578763901252642914029432031276508365300405243118836187978013576633160286919002055943607118922606553737014682892415023941319660291668201916181399823176621317505751975767170081925441018354475507448512744811527126149148776040275155654652548578674786369396926320898321373527690651835643334012703864609664248180501074789056672565409828724403341091985777471157703325167266673661012668462155517251675293506555149424241123334353223215273320405061676638603662773645326811586235141450027589540037999135241826619747905555256558728344515066659078671370397995564236485990379374013153234895485316196739147085666255980403033983442089375095626282510427577015102633361633856777126636096359304511434056058093645485486285081015896393805867888117864546103005825481688167055934938459467174763107298723844095353187160320474037437510489868366449680098552830856371843450154051172233397607630042999205114422708165109536042578030176600842581058476375343494151085838337431993540913499293064280549351819853801539064771576721829183720048902247942697083833165549702985620414141894816162349056218971799165358891788318267024952048157998740000247497741320509507591599907376302389984783195248797407545809297431792136597360790054438939236682531774835392042024947211835891273684895343113834682925092591526226558345390658153263054128781735327977783167253354369367436211822500056232570364977460828388816143017682635086266966743227326404736424738460693425922613834871960163508409437216893576118189342154075104060033730301879846071158058242643436860644272391146437284071921831492299660461540232516107242360347309528643943066155825286032882603848914625186372292985456)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [401540075926433456162713924142523074802410873373680334998900492290,49016122549607246685636675917679817558158628054494565754652675,6130532961784470493463688074383727684723519839165200779275,51629039904329782905254699953273478811418621003135673586075667,805851790257494502482092039280795812022294,6601723004656956630628185442360394468866050071,6601723005986184626413101315264201529146394648,11463388904438680988813575246290735486150297625,8252081575246588056870697852558884383274846234,8252081575246588056870697852919174553024776219,8252081575246588056870697852703001770910992412,11463895259222167298881283349648471620332734493,8252081575246588056870697852955203350043740190,446454606186527,93912185362077538629840714152491592365137168615460,93912185362078867857836499068364496172197448960041,27746155157168282290218,28041753415712228657195,27156814204506832848940,22138362966560944572461,37782318842579989973041,37783183533708445108274,553787821309811366125240162809986194234882513968089139,553787821309811366125240162809987965284445376230639668,553787821309811366125240162807568342595653255618676789,93544490675224224536831549206004704351498762373174,37782246789375407638583,297422908222992987589298232,10883569508673201587571912609091681210730465337,36159041238945516767290,37044484954483575244859,430393384069454642135091260,454574999821000794426853437,5885441450033184562422132857962726370149882057876390725695,5885369595302419765508442312611214253291598490813554673732,3723878398533656423386828163141,432814187241785500032518214,1881896164038821640171857725511,411052636774753270959327304,430395450176852902573918281,461828554846783757162072138,297429992097044644074670160,459410703171490512589703249,295012730393408147817810002,2416681417483714467943953647701,222468621837166408423983190,297419070489683290152421463,5885489346362077627920128378041804610067482755489543931993,297428516465756881175824474,33502674305455872428124,295012730969827117337167968,295013469380017607924795489,33503250836576921077858,6277652541015104010520603979949157989899848505541629069411,437649890538265012311771237,766337660232949508214542265364561957556219085736298598,295006827435313357928188007,430396040454651061793343592,532835733792548391687361088550756081415596440046979177,921945929893819606023604925757344472145188507578157162,48213536340690260399562581350753101462132965342407585188989036,3763492480381300652287548377197,2535598632220398332131711666287,3585227903141820966268334065776,2089872509966198230130103339121,3783298312083885018863823177842,3050435385071423718998961735795,10385792165138046732327299279276148,2198847497360905413836845959285,1267804149599607110458292783222,3545613821884706816270802405495,3050406367162404153156858857592,49417856970869294461111531987094404589957744961988111436269689,10385802092843223898330745412339834,20284846164659648968971856384968828,143572039641911601036169980231834945661,19797929663115727281586552215062654,84416120105892372283584253660419344511,243560388459511239919173978875854472627112773247776471939927689344,84414659633743162039783881108589168769,85080409585209414523171599816181041282,158196469005401442247471547499281205379,85080409585228760140478706284349245572,664309613363294855772438741512761229232261,138851130853297562636410100470501511465100186142854,5575850609245694561698136528190170769770596487,13738544102721141316718670392890527277299353736,1143498622293032326428185247381558152072130437067786377,805851790257464791921149208168596742523019,805851790257464791921149064053408666667149,6601537865789151575418054313551333894780799119,17039108837282381347396556389648739557519083664,152339707526094039401908374,29731492731873930297416790926276339634323200415720666358007969,4139818997736120915357194602658,4199240119621819168552352565411,4278468282136083506145896515748,111410464933,116242303142,57407456582457373116583,31878135707108065429673,28041825482103433349290,27155408843908717103275,26270433493932590254252,280504144097781209816549552,1125480493959813538492059295225910370191846766151649458,459410703171490503998752947,459410555597559907776645301,3629323629404243694096114548964249262306095955899264714935,285340734099217268121159865,54081136426392848377178782932584426283931246676154,10385831767129455318485248510675132,57828314449995049487958794723474065597,85080409565415668241176032075117283518,29731419175082220660215511948916311626698105996063091618400448,8430373221235706532855530884670704581012506817,625340747904518101297245072265256028255662859483225999953665902787,61873392464254771096765897621725871194563763154309717703968964,454574852319145377717307590,80392225118572551842233315934550425564389353769159,430396040382586855653427401,50221963681761684139804386484989651406841128604008351833966795,2476177510334213633000581777612,54081225487810859082328727608320952892765825321171,302262449072818556007991509,295006827435302360934664406,297431763182829821968074968,49017029900729996927490940099246593811512959523956506596657372,124239058483287623425694902891930217694114993555691,13985722871193026316708974898562042763265851897385728649427572346683543521690579594495845787650559]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 15061458386879600947662751997227399515726917095168370453761879907204848652240729301235682647382745266653363965403406903230136848435234954439856995873355828958604694108229607994136826018341272350298078070698712899627228628825945295762514451525305831090357777011264874756922792038825041172268636731030020420792058364926902757473778231617773485007176654493686148940949985423698077565989606614095001140896785624701517252744766796597378148969857595162657532154888062222566396636130385431643615580903690821858662477534028021539004885866287448730941221415673852202987702550024080460723586581000292893759097561282418735948376195314810769583733532611694265987874671157025279820452748727585649608036255443895381000758255597396745019188127120246891729626866701692726290086829012084201131973392593834963813390181726179210656854566748519810548356140158281996418054453586974424646260312367096067907992776426721523784783104495086329646880129641156561437004701519200323867113192649622251028290906920472144611040503625566075463593704600443873566770399835111247414555393065730623679337845440062893597536428759889736985888905234100320304546661661816649390516522585663900554366659393785195536473482078474240251119481430083472214432220003527217608772785622950161021405313716830296424727914186356266801644514785607268796540730908593743680960038981679763432727496470547080842117428871922311450439455423906191659143974271601131058464410569542828986517278319775919875569753592377554285414314731830904770093658422851789108596948611191908334780296720224399751435249330739769178755826053964392439635260840819665488157104286181104029862020087811552733658954089507256723485075493845760020228697431182575740174359346951451946879977654154449136367092906816020000781103829563669364907466166149348798750658482527481589115098478814776662297717305892867916867510304571385351085963460885245706198258326654332280464145298761730459130070835853474156253750429046601388129021392061787836491958553899306966747790676170801439347692191170514490760174925387346164553751349277968835661724831558844117642080897305040623068684072271423356757816977125259852777464942371454200015808392313664875563304971826064113166806181511981793363942913312894953311717912738537638970132387923483056831697471373081377114114507570057172888672276671343330350242752704396731660817413398857544032796933746568718581675001666317326074588863267528404807959215989137837012489826694207932048413918319138637624355048989449012434602787252470339256422806942979647404545498752014782208788104742184005945817335932949613053623026874703253162823874454223328373712210101776227523957837778383474203630161231400780112823606702321495478154713141001078854767479890262918924512360181567778263151807068771413312574631752722964337988045318208959632659341550690338649530585671883544844698347031968175163982373520688288465462260476492755072780561614112016785676200324057154394600223210457327047258275351710301690715229158843299086809117035765193999493202068823954938380998549547377540368930263759830574358008208097002420288645370019639540411321166374413267792527977807824694883712477513179230459373888870808439838912437767873533297171293972269515250771582380797200128773509184199855976464735628915722602279267779163785659019365664172892237617424663855588831056509349975541197751334920623724707800)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [19960268175372817058301346541947406,3316468407760031182256326714239195425219616123178918227992298191243792,48212163039102340669888704298969267128558093603363380144294424,10973273476174827403229743978531705311156554266,3585227905798224174874593937948,49017495839245568960824462737614521970218353037344847357200969,278651662380605352445788232349165116357590848298388499519557574616086701984339,921945929537007682847114955495193340179238006331067052,7552581054767166937883565715396813177260934353827604122286,2535598631481681683530337077985,10385831767129455318485248510839529,4149729772638447439439625865986,3451274710056023573506236481129486773499106089960460196715465842543468,921945928600332809091894675546608518376957639230376877,805851790257494502482091678990626062126033,718443887674001192879604742770389034767763331835939794,50222208896034826783367775594235392643713368763291266530069459,613650928642553987053317095039165326084845538827488213,297423793991198609413721047,1140481351538145740030682645361366135895017697120504798,411420335276314324662201138925372759993053502417861379458411187167,139213472980127156596399954022987095874661098605544,2337504041660600870256363588587,5983581033967316428331325917944246921134743024329680669677,6601565093697526663657114829044688203595828207,295009779274642124652563441,78927689991854814570387026739950675892533155777525,11418787393437936542968769847491126698798140409,27585315141253940271372237661686778,205376029833015934594805622174114630655]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 913908430596350952200352776828867092278382114461402482965857017736298547305605328581988871178764586272284420629705142855058892563121462985021495763409495719390460957490578594104660005192882546993522478099183154152116119539852867292714301532430882051447305736460008266182922823666245811755136209468191354634933936888689077194885046764820934103243192331661374788252673135429229461849760896534355209560304890707409571808997526946057116077158332599569864127294642319235589696851808945269436216272580754651769600807880874293004996657191403208688923072939773907722014347611500771216070591234626644427356303011976221692840105151836118610447116500060826933128950220746071267513455302326971888650829447188523623585052427589345970086928691747554527301357483004565217025965705885246150711374682667509380179650102854486093121100294255282753188337226124852101414897712039856483598676206977223142204171003920213510635185127936357533019420689001493235233661287370417629233109780971044890082330518970560172689722798315182565210438841341892057703327858387983218625188016664904026882732022194169100643543894444942857206892521990700529833880160457791290148320727614366423892028930825219425901252108850106195310824711111974377385737724901898787287552994363636602351505765757311996452683735901554152801979921915174907201764222542108768212893380425540518440649070079859221599742802074442633695617268323066962263818830050739847452333352411787693249551043360887464129248070264611889365812202721402630517813742224506853129071108005250069089615796291936052586382360357608350194521061526305159981142030256150719600403078930038410810709832468339649184652168682124210225845711781172608651092088512091553560507431223098665011987690268748284004586807588675071719863132844405818097612118091941875884928673689445435178599409906682938938356864627900609362420228850347219997479207492533153615532939667026547921604371336269334044629289805843203673642428215097894850856120696395998409737585984349617773331069385746872948922157210391375755599403304706209548251735273185717312943462374289467686917757978241476270560967035209702837501369949264777152553085804423931540174474375037179496158333438370380122882623514794933757164350628454567149288700231677375829758368827747143924448613380935282930319701745631244271691292679375617827481138692022591511124719077469614780037745972267050429910779552549514350231658707365955105401091258074288318783546324745764524513742387667083349364221277581424274156901391940627877667640779263592164346208061753930482449875967873195231570705705858593284006727411720904375991921322668555956650902264871715259229108516925438286640716663741935943068143942041289987684328664695922954302381613975861176501175904850191823814844450575814461133681032784142454057226566074969428266557110937510707260347050776972980662001925422141975498221136540428072696641328651313793205293004478250934209629)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [375994821654145085757934719,696982703574168054883624878086969122573464,89893234744567835771048044759817388200389831347399,10385851593519833838892952197582115,10385831804613682916967308915264804,696981374102783328121069743014836098223399,43591823747206617170885021306236078229623398843486308888661296,6601712095680036509073331006676940343858875749,5983539098730286684355009961791344797364277502597525327286,50222208896031903780093114453012983166505872649155484805156279,3370394880701909498935833196484319268029224619863433044898874200608184,411425156237584636507402120001117236374032702318626227927634595258,443033765998847154463700997839081430721501626735971773,730414678998536768080819000676699746796266520883154382,54081225487810859082328727608763872908918458863075,443033765998847154463700997839081430739516025245453823]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 45712335425752961515125465402672513024991990472741541792562585799971748204262499091431613359804154103573158915892866026423689231018984034637263131714239098441041371596715373808289199087416189558906570847448238966279654266582777409650288343840109361451938783212035762794213084417883898191385831630513459238099596965914983279058501013937349996647034356989578580622797439668707037560850305880806296119526025996275832392353372903286660102817808867776328725879191216102562420629819977680759037033408510149834467254805040687136823084019816764970778290467686601110777717825753813056919579291706452321209500795618843396926294794168974367108062584635213068717470100974902486816538581822970946641823489983362011377465665789953977990110300849733643950365920049353349762278596153059449536235462825200408824973407551256207371897779873664031662501098294826042398681369546426105216982429458992282453772079373020819774043871746286979348839359036797854363701185371244301291855924906397476157659854489774273910561655937267519162813342597295077428176151274376742368635717296556368748605303574055018521325482151024930714152075312761955377074488950845277251679339140700010877752306819961409208883235241455524042827004959102830431523981051957706521113812835775584935557727393371245576204533143940676185393645190401540944824082506314792645526695630616699468980353280792728675275508256212030790710237843670069379880077300849073536860238745475893939243086406231222767191937260920412811335139355253877769953561361686586967814827181697189762977062164291962775990257015707593318653892978655266935943589917163843896387988304951725657671329327867135713315169466458274153804070167581243119354036190707012534347885337890146284785357644271389450799324795851675201532798127008752163350462301384870780216679464242779749178645574215195011639329596834220025303218577962274802209035302627967268108993749030526184751772321691012475692214350803396100367755101996534103428514633672616526120367715204026905931511366362085854758728046954051398787085238253126432900491574521097156743455903832611950302117634311175828548841745072919371756358058454302814003282374764343941093648798660851986184621969612004378528986255907304662987135105543595711661041773625847156098324922403667095318726099786893417340978888988898449737473921902160628154488943255317098077756443628330012973800212130913408711030798560824191571077564090363557713998866390325631029922399601591613451364436186200233767565009678856566540973355642778226396319103718867779069932675095205781310064404685123672359602584728699948457052628362445533431212613080770220428307735830977341216794258327361535676351292867962657157578506860283877144888014683392696642132292294981709570778410793581209343179049707331804153610130240992591169258221867480041135862526762914239702667335280241633175391262500641644946520070343568057)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [28042438037623453109761,2436495720376169118737812442696,98370579865416809385020956908035428095,443033400534234840943362156712992445998341575081250598,43592731080359474789358531313934994760605161605225506602405689,4248750463800889492696113762112,3629329617176451817008022787792834119537055717315008450409,17525467772113437109274126711410540,2911917800239934922297741392173723753859676641406259788139267806383984,2535454752336935972953032118130,421292558538053573891561962032898972030399871127024437373187313537,2911978688126841744860829924290109695454234727380170005049071398473610,4089547767405498252,28382475016629697418454132007065472649258234000461988505283709494067384213,304448074572644043636941638300406220276592342840552834531643543464,309521022117447692461952938,421286330745831852753093477310766417222282973565364626091441835950,121361441449813239001172610580470090340470884529165144171116812995681488811485838076465081,37164071603105961421366576084687946702591963168181074197925865,2911978688126841744853156817643095052893345775653600993251699219943419,1295879669354970228141299017538626395230207]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 2179209283460792896876264711462029648007552988570889917668393276337136782562830891504787251047760944138018915843820397399689192411542413287092052261235271678741661456345756948867448857664130674900149589620692583663781968649681649583257222563326817633151619178469916015654218879195327136200499881957097747595644893988333322443186880897548526824369618961592550763905458500274464212995865927508382700163985821786711035058888611226403472278148907623897477480317545304201590915103460232946721097656085200960344970842656885570744167990414173185093020321274591442208803105963866648412586863762463768587748414336846863392615336540132485825642406244464568236022959962948087129567858954522119009080018386794507335678361750700070921017192399086623977953669845189016730029526052571600826951177127191544890900181431448931623698298401129051077213610106104655399012200859057137374311102639497788167117012096325765021733067906696693323406308373521328864790362648998562637229676054271716188973134228020131228729763159788261986427952671627178688946882363158558845325244554070452376718089272044370809318685384784382672167631861148079583869466209450094900713298666930607811945072976407614912038200946006436378031764844466496993395672066588452048938037058162488315474435752368313011981251393387875709929707931515302404098178151268986685259881504733107946350456268965168998442010761944140684558585266451597560491148097381326038690636028160867510582930783004869866024257256793143677235330620369474109175849561080385019689832570537784197051674372100794100105647154966359076021742861899080840468482768696158071833312762105993437884450234649388592548143063248369020503439135892968543734696598599853955776400795034686332455856489066673704268797120365222465575329929581106759236422239328780955904614579874651034865247866325661588647435169470215721718512534713505588544389321833963008971696783944755255998582175917901375893247584904567935156822454413730320264048445810933637249193287889839009967127098526355933220011695263196184794138141957510922092125109646334071131339193032512381012918593434597182649067633529425883218634875131186345480988389415320023275610617645304688518242926624769232353234775661768714371955718811831653439214518721679054230416597561165097707107552186251544163887930944909125622126673827527634251818120724646861815241967606934880821528347857655556025972283102558684269185154350146164780700317196675284343762196965826228415115902188227475802993646959631819121031616552472335492720896684879057430206272545213876337477340588711448519065398567863772638760970449144432427731658234165147329510023438243256692732060912636255192428778492346574984996524352872506806954242282503030824502817918456533011237957465129594547652403139114280962039116658407932569242008606994323387328799630743938837598173716711885872852592069830495596577859052804847349)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [7552581058055545621878097281374914718278596076339362451496,553787821577447536416226078047430589442830584943399205,443033400355856107263735609119721147587749108849234355,3629329617176674868035425028112440475378599329621276021201,5321267551286900487179390273560433800698121719170305282525,355458715849604416425992289638870466443076430765714099907177927167]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 33644666751065734711798805428901241832611229898358459017687703516599923796136369139930527330222288753365546146120324338922205046552509962731532542408554759015164371665899064328642045905287964775513302617557023896416062568713532355814615687284913734273732063837031046794668970184252420730711703828109489817316032435966201015294318352341349459835669457481586053046339263453706131866478252603267715198740715224187958407216983785300875001070045639693226973281843312679902577066217830382996061526121725842023777918171969628165395504729125729808116089777870485756753732455270915407424513913296561217684878060877223695467003427866531175354264897186189079164936638956208740222890373177267475408814701836210909398144711307047517621522161649259102342004354521635659882555272026144805486225970751872853149324867884650705072562014199332915607951664726676361448629860110612866925230478771784996541437277379773068451582171594219682013319153083418735456414578166200778519208161269075467238575751832786425346581756468653852601041788876086443315170831886075159813172763485953951147620897776199643874455274813955960898269311927450818708804767964914024428582142965663754975155560564385799365114945606914206027838478069844780481181367478235599609482583326771723119769164029747579866097841448236561362269975248925065976925908807297309325886885565317893614957302496285154122831203590067032782200274286849052252322817213230151125875810474366616607413379651081509534296528168339876510117931199235824579576153098682121082715682220937570031178635473414469904249497549141861857181574574746172364503077173531067444391712851681975390321559163478196187660833687629938471606753851791537795237831850518198946344390102326285355538892084708873685632391323957474309441064118019578285821493656783113557013931483950402901679933396426326146330256273931144761608281522451566901923946111399738822379310558725606150997076256574227340864676315504859178593195653894691837621078564307869565130879003576209883054184021248086814890984172711890849322878909471113021041064477211520595848205506117096998176045683916715288417525030833870369315426059160589455611953417230052063579042659217370268172783550134194963941343650310702183641457129433618708385387922482567505270729267855212229236711094711834780569696735532926596960041608993519537498380220462946654621758703351380645423771228137786834663446152004947612968096896243049575972344361816865893636018654575004687679542565428745872825201969673778617488169278814641882107496112730598486174189771299717439719409754983585436772020633789236684355427270137452041027463408803956557445323348611374412198039155650679411473756889931641497922219480266245928363034295836334112854675682419231167753876740745243593643136738957690819822386064361820690889229353034313054000303373849181259275831220)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [31879288672606024258072,54081225515038767213968627885278955590863060652729,4021711332632403629841528734389052892003789879595085255358,3316463471246138371638038429931496257066561110169625733266796572496584,1749128177593044446875501117390787407260214169918215981799105792132914280521454287,287759176592580082392257232,287759174430843465161396945,29731468223914243522220864965523784712860424611086623101080282,297429992853873700101116636,443033400534234840943362156712992741308378540579672894,86602893115806474865523212672079792164091676513088,957863794311269837729948207702792750896856132966339394,47812218701356703205503672150819307724031729777661038222562124,2792563845909893968,182566099571367946927133521,156866835044509382479182071457368691539,236611995357473429665434152799663444820,2436561009454392650077930541909,124238612468380992328999541979175940989559776400216,1862077026182183209119203611484,162181069620787241209298345554559161183,103777589507629409378043840014440254083703317025638,29731492749827015830493979368270941696471119882093530769708022,3853619673854841078689764951741610825926630656567974108657271287685927695169686335576764261499347658427613949455179371519]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 70338328241131688518231904458549331267018661933313365370992370694166405263545255506733955082594294304824838724849344667228925225079138264796887082132986746439659509687042084150683034163550058976898340930311367637753803861642564738180537591660136879199732601969456733482385541129560295811174355780000276321589604424094251967758725001589919851305180162488026461886836825474090127418239249013295692160753195664561457680240389150812426919519360388972570472854595643554888801330301694276403680163111505534317481677996668020543481029762397616706714834757777108528759358077466794233537165163000806764224716924379947602300298221921637417351149359578523443572826821700181526525429907552740628225045889302610988085031292842890260830650970746223681056610723806740497035186120315208213144129703248536411685925342831921477133881091026724326938465034476863099023785762825407841377960721881707409601544714923207111173264684295295811542487526096775787414890832386997221677262698084741644555522736283573621919464617939588179488474742674261893743893613974299477334898922907806100912814070698322384433205036087404001428745472449201386130471103846275511768625284061418049745815176889014816918020906952536925494389556198006965693675506129515519415449246894557016600788009338304568514781160243896011408224912450616554401954330939581796157764934679932556246243086776448332608801302514051554304621023701392080056673491169741089759779629708624531887080382812607663696210618851101709921484288009327497294899512014197025381130128978526959754344644515363644697674091115242022611328114676234267166125844214039604291251669134728550493655097750646328320140134331906929424193692515149283969816485244450795489603138714878017503469266649244294457628601506684945915204423156864114512363542287093540353856363742459288379073606891327978091940920730887631614237104126711542319658490043082079379966332071181443929408396143606318146885146060207093570151885426705957432280771512084764282223514450290844164205838000690296377778254917895389183788572897148645205479528013623386292777339050165951308717162715320429914861183914047865298853877341342904442088887490230616290149936031570894739440172437102281132542692184291526872223579140282991011837452684044099691100874833877934554190780132562728009224074886657178745374387093768025329088516257890814736468810740394339434090251212388258722772228430629632045715040027173090552380650583862368629775875937025750767195326961070430509762597615830248116220252343210300521811602916755570692004723456724968135087355299124263249255911707062610678464354805703124499247533312180885110971703593478929524262798696621234412579531912475046230009034461803109591989801578598174154365989610262745321112237149350786306602279459541006126925311435376106457407168861038803988356821908412054963019348450306635317600517087890910980717046300611969815605401066575247494345918903210105261762362365)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [33588878675793662202545141379060907,295012731132145826366575789,2535603467922793871795249632517,3451278016533682485428952554298394386897282689088613935458623664608553,6601712095680036449649791121765505300675089791,696981374102832885623539588053488385709440,54079798196542735701561842004202293686243825735047,85080734133486928239318026227102832008,163514516238900872653389720038103373194,3316468408965234772323080678559521016625126831932468020067493267559823,51427829082411687203771637707960688820098316086151455724983703,2436553755899456908317124449689,6277850114115240151653112960654794971532156179479039759775,20771663611648464424212892707149219,2476169044754063022817587910094,394968503971530581078329608930774271698504288778622132478867854802,3629323622827753956827503076945382159947321839409228076516,1361287665045284356579710550381028131132903,766301851569229259243646552097882845213809517811127793,166173459305469665462752720999245567477,35422054438827807987190,2436561009454086264556117317111,15903172134817583972786563248313852,696981374102783355927101590028242425763327]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 4026270714959012278289192607583634121651060450586780647288608726927449281592323300966296325976531356586335547316193282384011936735278307030818712609462379272164602252403678416168463269363209337181573161153223110643359425585074091520737773189968164803169898039142869076226612105829968688135727311209534997230249655621388063536396517779394649612290721336442754004334985902968566050351263814937277956633116266263986398870457250304905483071312221190895748679015367795194653958027901844430722956395298370765209631130029254974109366932750891048246292891354002572292707133965688488764504471669344614585284642785224580486171495647015226249669810635322338777474931777659035863218763421906255973162273192880766389168371523878003717904449639428899100228817415441590751527547773994863786798293909351166888205426894831004303422016159897226364052614913556368873294581823909298261250141158108899450331820972316915316322371931314208360181649776940742124462612289080090977905046410733126454444429905094892371167518951163709445561686210400997416867487393833839844122429038168737333377402357208815505028278350395043941010927849517701602121580424770481412073352291327007621188288696461663237424259544421288291695781824233342441351340425429375167029762327257622291052693840362559467803273590064348632990363333346821482738508962758888247119471498090226542210925344918176931657250897623111496256024889835602736282628114204215444332305346240027232354249119661114351691725740656512503506293028467604441004024468787551069046624282937232268114036715187220961714803557813042184114666217512444849104539674582319947364186513552544858220987822089062153965278943642868384912607719611192605338248914280338146253419784116659790322551534009329925590967041318210623513901705419714224394168902842269492800574129997274934544847735260406176860600637602348305059446870747820369853412329855814199747745257406724688153993093262861170247682592966609216956160971461755749460583814889514521733351922014309567117447521435408052666252468541338112048268536226675087930995623671576210417007820489738385628442418560362744935978235714518712025357369152464786448590412837266580852670944360933594520168591274811895089071824280463718263898239214477985620527448289682772414589030239589242185879554971722612506607310096767009775291808171419704924866169633568714316090711819094741075116035399577479909548448403759078085317950404387571233174670381898607466544757819717948798608750972610140813886300928760649160396240365229652447023043391931697210488064356741552037921149705071701600781249584752153237214563160677619827570334514693104874489682696758986830308834765960444614611263776225009504920556020590370427572235645967666079227476148056539949519935338083200042948101311975751451637300903276219338783932963203484201990684725308755297177883195475696045180127784100044949664033761087801499052189436871460)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [170825757766162021859799837332712805930,158196469005401442246895086746977785387,4110115682525761090597178857004,2535603468217941781359764330079,6601537865788908166694560791474537316490336012,170161142599512709235038012847466796820,163505510452893620888760570232463218453,443033035114360143398575785217020731096326817576834847,2476177510334501896353759450912,3629332610332340332157380937982959377349022993904472872743,45399629073945880018430814604512844470362601361938778216650576,443032669605037441812276507277304789446239280882964313,443032668757609124268112827898947495085601543655708615,309521316022363785593575371,51428000973345352115579084966532262641233427013731403630041043,766301851569256487152264989636896997674366978128533465,25070266642262174233776140985128923,278651662380611951539965694615024946381784439530238684595908325246257310128098,295009779743183609250076643,1778780007970985749430999200886112803100966032110594198484119789313105865605044213,390014311577869674523085585029330018069866410966139438140866091007]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 342915891079235405592472506000519616114872775396679248355674549166663819271104455473935877737974675120733606453343443225762184055279912805338161326443714131512752892248128305997946065148706053440835814664821617023811978773101793454413632777362284782637920760287311411815063153344697271774818385781660837488681665420029356950768275163120607036770919428073156590144024744954322724776549026086020496158870014925620439468169066714124372782122647526295180687770616048422948953340265048434227004413464091075047346114510210107247690481045884937194491548340410273815813363635557298063015052028250866735020783836733939752151314593637999249294489802474116245220013272829151326851978859186887719775863209188465020590957478673962853569076662732386822205811962024488353030523442553461838935348063035451789367449014133479916964682297769322935249722511659929286198551932804645557037573275892692578637460147993321932369752800553484249823358019793586809929908639750141922853353519853311758942517258771726656441842958147977885213714224490659794641446200097688127518816151031850538769480672913478963807454804747518130464111615496242552779289082540186177689180030062281458570370392325536699677883373961714869104105936130046946952609146774561364887190329287323692890427822404419094581114638283024582638234205371241497086949347354899441344749761085791402777373166004231944199684430824710055294933333974426627253428688130579554355494321746605854026388886959967182949121439549011553547443151724285576563395131598075747714238052313353241761431617787614226394785218291303088494290496519697621154846913380937290104903287900655939040107340768728903592679355291049240460198513028316228164461199960136540667728699912029589068932702189961049336776240455966953521521668707771518405414829323403485114171900748597564541742616409981295560196309776088510647373625757433870270244858671095667421389313192380436122993723291962353434625675183837108242466562541768468711924097163106940947213809904407644734801462196308783783237726586809896686958159795241954646232742420298054846072798549423361896271595929077696653605743196916710715561313253283766625931971716277049504626029596541089917604772928526326212707479393986865181713757472701320793401541706989468572040950825205569547957282000704120068042882427341419073377429525734237645724420816824582561638399183292277364975852312999272029238859585382429962523357088671976973570976913979345273061016344390361200659508388376689467409890660574283018780564096584817468862863440213421189393788348038988669286685892542055435199002302041523252940904001760833570775205457117827436170810916363914706942650383229774156273544112202291132573342682150249357329181540467318092009564378091261556277952200984359656127351795716313026511198748186400993824518029679575567357875716610745681266396298529094024684791193399665243055793796705433214992627275400)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [166173459780896679909233674677873629257,3629296684794682430439841174611571270133255128572926810273,2357311070483304825872080263409,6601701206644294979618960293778067484092324129,61872534221854555900172656710819793883299652327947918138857764,51428000973364718261251568811918234469974409217034193497676145,3451274723113891021495326017201344820819649369556390475049708691577222,6601565093697526604233574943935094776807741917,37967540616253067674507789383823666154264092631553036696607198,443031207523569846711820631881712570086924409212164589,214412635262498174042852545406629593196366350134254146180347431615763401595382,15542448034470737366574729779115701204686866349198507766434363958377972707336391678463]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 239583951374456660425800998145735969976969371194941859673674689146183400936198759901351769871589554939256392398649233105038541548519536753597651174577162589797150720754390243358898708531129836837094047259765079224998980034847871431041095074510909240637297419604451953288107836247550527689032129830768876589692850377942582140772534136297870208317947032252798858114427012191214283375715768081318219426622107592001503398287857181583142565497887726264324470944857422991465504362447308691311459645411112366642111947341291547271680682525089196723516143805969836641959048421361462319019486002404211216886595295028369162320517567883888431650186313650584604714393502639770622352208711762317335677392278227475316981698412426575610396963782623942317590487790898814601297980714389804918295627213128072652222489194311717691149891551294617161229101929115177328863908641642924309765961494831024056113215264126013210918106394835617897712740852925130717320824535672133576813362528352415423944891437381217475289393535396133355675349227414678658906436090104261588785963856720983316350122622617138471442508020249917418045707389488574387930300284540827869277017728733714812834724355747337794245934108436665379940646297524708295818150847633083531104728025481975565156837962942503420004124126394458968810627641984673589509973419725268456323975090898431608489785093582739909308751747145190440111236684687214466170656764697992234183642860170632266532548570833155057153439236385258458627001368747242130080431511695086740289302379574803042977149056319413937279380999892352057968801674430556802394557766840978536250488846020956706974627075367941904658326579956103206895558272526866220533760957996406337552124603360099986990914747933781332806777375480296053670242697079439840768621048509795483593771213304449245591758041811833141226053400435876546717272365412625275368287695906530291280453968390377784977148063277818858586655689025226177059685576121267703121719979523879082351360427514672348759982986019589341754126014512097244550030342950417897889694589540346117979728207953775112274325326949549355695663631842845004250756425991765597056678806981167652800678390733367408366059931132051083363904496317692748499480676599217948024753087225238445981655808335093231637698839788559490181590011357558531078068028001521870979620179100102283221078685432764945294527934624930135007658575821684462029370607022548685436335968895736235285989366259342894294994824286419940111990701110586860771354535068878203441825701898099243534882387342283885691898384662729130284026621192222495501150349977779694403540806230911900400378347613014913378710240368442427372853335318807426634463732485993185981691705769185967487715456737998555829167628717630987888332753384082577757795279629763585419526697545579032886674658111626991479115334310277599026973)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3545749223199817133236352670349,805851790257435078942206929687369023937228,1125480493959813538492059285287330911559727377751530189,309521315283769035771763446,80756752761992397878512221829613685882718008564576,51628696337942233531332005972499863254167814222387998681389943,9318015922230514017340589584278321017303042928216227371920,5689066478901658421471534665637577161111566829279285009388,957863794311269837729785948425963537533464554956053486,26046980488703958764625899760956505597265644201747671412915890565959124905713160084479]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 14326996766876063995794241437539258555466278958559246737534465938428953659588282181926806692197479567082483651595287752179814096317523723487993317021012462964306762747143647754214409289158236513378162753876079357733427985053172550517374155646197166117157900237314558565372138735031521689610498986191806279988121333569621424342907418702892036552222648547670551598843806571071595191346714165995676067354086360555467181311506491766360382122432232426193859746678274657535333739542275965933500822543273940699468341630971082898511322172474320056004141521336274196615370937796918840302887820751995164019293378376441377844909076920498669591061279977436956991633953184553815718333058287518356736279733386684670435323721921997073732398366938150203367493290953280602826418229841731831456643515059610289718677102243825194939518041524335554157536569558561491484868921803989364231379977238982090527723048181505191332251499926257325728480048939589991682797346700624417286800119618657741764307970538556719092951472208161830150099995915428947277440153310824393153975185139060314781075058765946059056083720109788506393381787337561871166036637932881908518817788439779217805632701564642737451867276568313751939315807259458659811727332500685835228092945747932848512992976033790027529401236895793210611166406879052641959510191988519310641110178410230917802417434818155449396012682038876139556280794157395113326880567136016345458131845206110685632142048899891730293504507502995309012670736273719362277966830312548446302195558155093232023681843528735328852780522960577138898874938721878818281129623061993756226098015183403370590126926641590777858614669563617836430250925949119642962343853437998952688814169685167013949909767831945372217257077831661141545144275317874333138742868009200858605282453585003785571454370062110961550928191883221559120627140666986334021878337952941186605397708033741604741920106483210476496523887356490290783684085639606680444025366128683964139439129859953239663019873567026178806472617098334727559893590398163053436593514433169656501320852703756686484280698901433065520890146519470067825191218744575694762955409189580409213250890021304866308622590451953051398732322387004029509589591961833294012201607511156562999124817495610806750297000651551064548038383257985804598690537102631590371694786318584814057325474539726581981005961731640580867227439440623804828139429214856295960025493054348156220137788399077808715285296774745911815541405857000616372486379654629072659054613978280356882515330981851684931417420879837524598884452139857169714910222411979329577905278627900002873502854360041238506859824936688976054910144448523287060374341930934846292030288659845478670702773627566686766684715177826404866012735457320571323784488213403848393804918351255674323353496919421236456921530578645153490414207364823113719423257857)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [1137453115506654547119106541950291706184976630763412541,5689066480363784517782945255748107015929296382771818585255,4830868977112574651128351662444692573286722842551626161336,5689066481094535336448396714849949432287437892599784856816,16771358313502942347030266220810410968808611059,3629332608870660288864889774794139841034919558098143075580,390014311528826829175279645758754696277677890263139324638245346561,50222846354295892459160658500620471877241203508792594342534409,29731492731873199323558001063184112907198565694636280941305101,6277850082326285976689780435460575116646931299819525692694,694466122912800100277286946488962055601573635132677486,1851290281426547458974125163243141908422017,47409503174617326595196045923623260773160228607087662418812366,25622329237457505663366517341008113783673147269833243190696438790993403391]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 883322918276551540112122392949531534632091143193143285818280640054320012410107167998964683334646182602555180533904350911112079828100972771725096528381161803542066815958169278660999174220101437916872217280412285830640052188368988826038636149309221462596930901522971959721504492822396820282158303987579796199150346645835231270602387255339424313436138843331325478934287232332119621151611295134710309457761167832080769321943631937321811941094386272993602522421366653593725531655226585884759997310413504356404412265335853821956712797703671317041933130735995315789579813324814067759061718098991324627584842663679505533120487125532105727401800783327229255979316307237945059243969610543771374764044727694745546204955615324586951968147305330156140620405952774386853411594565000575663960484223200504809612342902306836922892703258069053737883548085751918327832535707942216046772667751035317676746423197877799177969757154576005817014059158403572599878131546257388585885336836609282012255067104657921921071639700251211878678870736321581362410758536543559948471755543109741441347663409666274193485032265554478292942685296032364852493016991086630832460436203661262602376520997967788014145383901758936841670109975440090924460405738617389325589399108509912393752238093592631199650143503659403070655554794864738793236104069786748022606636606920851361061316452130619188119270171410055073197699183022149102452436123209483621402406362921765396375673663270907408316139258304473520813533390505293290160308956405261938683771709098936400831174619832264112997199757635706251764620269855071073214147088171336307112761719245855205087207239362207385579512362846797571217566008096768432407484517569702675185403092227259026228224893312769657501761700501690701613145625236480767400929467284633989533239061633251845764240203639339862818798214824314801573113202049940367784012795882791942532030369686094516574791728552160485502751982299872684943694830620254878780396676578771099126237864824881789997651341388486534651646059584054390471829292439402670933793562110684174798191628884682238918870891836920899396564662172078588716524742702735867663651128683221843924476941617046718361052014268697375540369189884853790681488808835410640503209067366984436832966283425213452416459088069474606026667614177261850994518931754657411248503421368955161322476187488502622014962600206887440394938175315680862280162888026169633788356484022701488219338737483844192548600642219018358572257091836979386418865473935370027003825070477462533406582200645250694515719931538785026676517797302228483268426886625280720547271257903727567182481456403822603198435735154098229825137089824022062650555856886087109249886613936431291543758046115474345621416798821093239843643416228055924340486986012273336066912188405540972612314568084666033598981485363560960323340949269497342139386850545240030844797)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [243560187616769643311779877034447614970252705189329035280832716303,3370398174925292509813339999022699874608059288841045531972152025079336,5709682305685905060341420011986984233476906552,1871972089624493958834545319545,54081091819461257164243861092898310554048707616569,246650828335091789369040816,47410361372121307797699576720563126999338318156216979375972295,373626757990772827136583061467802773990719915995029845176828753746557016137676,122355905767705400401027337665046327797925009315052884307912125997143311921199733680300007,1830651236170284562740105975847221704550158586051968208648207603118325573698215935]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 27057535619926436926587265322186987577722950255374492803925536623863546686407467003815782787966314277770555849123756770387443346779979176874579746172624516843813588579089940343427170098919009690643409843169869066993209188931117987509576623920565470907671970382357501524872068943072433519245562177113166722051819368470527425747634672223958524549228333561562402841534249348881907460676949036227832966950611898689584106868605422056423345408856882557798756925029331864066664186536558114202023591745237010076908168207030271081434826174689783985144122589770627524283682191771008152808336135557339110635653587684597463047370273481926043201150068693738548077426635081225757623953173688176279784210802064925662360924989376616424072653354922829891353296918345221962420295062782118903114860793003737963301963849520045944101302685794888398652149285339898334745833770249538392294766364177052200449770039144642915303946830807263529454232241428400594656043400589446980687874824102113926808472175197913036184512541089635223688556611139365219518856071219945339678241440988594707869141685966521145520466687751280568342684920926295459415542946164523957338925343436788186267578894853823906276606619008916178072785499287514364332027921129061038050312709945795340389471910755326706801681332296626584008634862023914151433147096661501371912268096882030643272458976271989421845866935066128336855072682323798953582998926214778669381596249440063962814183640567683849449717870136782725890282234302161123850210533395133951111675309844348016959062657427482721438318621783949097815632571505181716592540956253456676968630048728738705441986384184762449769639537991617220150836671962308064085164498863128843040419759149203700185920261299981964153766654343549904342656415657459720502681815327864127999915262054687839179035059127170005753761377734157625493941935690216167255637531456851587499303641332554754568541815438739628799607587210750930841789083433316675042506998683821961868657606029655580058422438810294569017607293406535448699858509152200048913122626520559000542529184465953989052838063328769778553553971281771750304469165801813808079783540088856871431448134762468515932671592266189923210667166929578702657492138778698007556500956694824642322721787826133177069011897422195042189744374158905362035587910731775748188388860112247595434577064694870624790074733875591615433096914916245081575390431752018024474670426399212498702872593887355951988641057031817725902913071442115088637577969162338780360558122197584275158453344774787646212621018110211507102484709894176818685668817599053915368610128450260985361740881125449094794549479696976951150136868766497614489255184101623282859754506754312872607457796505667154197356930713179098215240611053773838201636363467602541130602052909142171590777105590423034761115898036706555849734677205326346985848582230208310341)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2436561009452933263874862112820,150906645766511406340980108769078149414362295492818,6601695778742423516226817257938894367459565785,25621992216729191458099943679143248452034222705415874090003546632086282495,7846942929676386149246684888560433103585130802907030937859,46606107820036154925561918447303799023323893427968003995001197,4634709549344312950358913440563883681271786102683828117872,5787146195710086098629930708835242187566528436817345044932,6601695778742423516226817258155067149573349841,37967540625235456336086529728618188579576114442759727567495641,60263805932448398453581585201553163856137962373067295182217690,6277811198344473958474452863817931878963294482246765830650,2476109802223597346412715401724,12668184549128187725855137439272274792242897407]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 739319114634473680826553064861290330178594371521107412354823437712404071136598540225035026913576830549446780491729925620328489995624526516566280381432591952868005692373623052334035768304619581247172668383285277814528651352715410255549540707332412620615296790843175220694389879398354794598874214627289657033474566319179698658520164063007022752620372872102974558742955456309389756082887680546503629720890243341338128239521071147451038524122883483351764848581033863416264252732133994058569844419850724751417053127295361170260701360528343125231533317471338367118725103119732961809395399320590167654681073789566512512044584068842872142987260121065843841328601322997072126587749311941432417653998521157375764383888299196421102739488575173341471152441697201020791517077976879197162700646625635540587371539222478513036343056849538650041799687176642934504358448843944130835799001887574392403669379589877902726915132251485715985079723079671480303381553237633911685469805978680613983946740314017151390475112646083189663963858658886473448543533241677140053380610076653241668540127558159701843905701865008708208852145907802225983727076954361536523061011732237611764300071370840445019462849131277314117083037232035240395684061163831537512724617894920835496084687770119995411296182635224026605737920307022028513704715661358327465305367294720459185956427816530345557612802217036091085442926034530657589920538438519065241487692206680313556664867383443157270708362721659108928918615970963769446805926015262239391408674101957827300805193290025065040878934716023499051411562197473565280921805448290142424792347170205765179271632338750771844942856702247024499794983400484749721851031245607203047466652226731684671289160883866484736354717641603814935506903394743059879648732847257180780850158218797100183073711613339504942909092296681878027301925201465371217051687253609172031413136609203360672319101172805688398906745127158839660046233010433866711947062089172051125411517556127242039310650832762344191291670918557562748230549080233356906743442172613664863287393279210697810133254813864239392625131418632980676646035261464449897652140771596671973048788299462390957465399968504885848388401435616906378581271257642738138368566373398995124343241613283036060058855859866532144032436080334551914447395557047128811595169717918358122722900871237475085818559991144850696540395357197789874065968129304002295761235469195607215334172273047621462881009995062366235828848348077022116977443347116516923773337341051471177933118691093891961101516090074724207254224431585326273912995695912102165481924331772173130853191859823082790863071080126537814013816596863084888515180602644904737174407392250032403267267942821755466394732640712128034282713953846948563186195320467453374874415963230601372739391962631282985698797260114896399652128895687313940888573)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [6032453254477141732337823407977127588303800919373818651257,27610301862149622242944092362224135718472441898003499297139652394264486524,2436561009452933263878620209899,37781093775510749340408,170161468306544416700959525455744787311,805871066741018495633156403539401486820283,921945929537007682847114955495193340179238006330909629,6277832119374100287923975451899126395366575212864188900306,82961805864485723575616332155145508070589847137122325262951384,51428050049120524063066822551573149176791740075872101505885151,54081225623929124628668936193559046141811002106860,254226326602591359769060307084975104388540066369598283425428389049228657091583]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 814379051619900041137501561566323098491451183543940502432978288262945626637462278467432124497491599228848180423357557383190588305868642254324573922947118810972677854524040730523039977639427558592800883040368451964167766691966632113740132816706096731435206834473545215758553285194806296439512269550965024065877729961581670041056946417854446768626811650348873368173420065090531391804643071648042265080678133250950247455603711467614873376928741606945762536555353073731867428938728361616020205758920657771005487079523610726916867302726734715860599147647295980744438664148004303817262625672280667662996120445163591753591054786863346381227909809324986493883135548297879152564680235435843452874490346312841901698633693712219404917815405449957806521758735931813833301923874027073405614436703111535497928469903127533204712834853125140426528832122804398268225326220370053712412583473338046899504163268951837104147548987748768042729834909586856989764840346984327907225855602831940511102453668207422800200906496571768861323530753421627976031648517104960810490615243326409026345865834799100483192628972792140132967175254875460968460755613893564579360928701202821739009914944918250631997473942331697633416235542148603601213311982745343496949274837409097293932615825316171265500296955349232292884031865497045517659109901787866331188100146802119622119745375559115808720040988103761541437206840844061427181882918439382149121823454883369921019175987208809286002165868837235104114394592417503321340339709238025311855970067409135254679098356859019944477114212411782089113748054933783685287131366455624974337186452536472327703594656142361526965856731962642360968140022341207903299336940930653571140308595907871050822275669093801254151275950247342037621057790492669063734135463723110989358493443260470551928277922429508201469140414353210403198140821059010337061279864137186926014378652622478625341093046502264623814307342329537722672050790385890934634514940671714436419897231554560678293291254110679035467514424704343397399240804374502243066431434599921765844159282436692996008293061607469652256494474722944381580068816175707603929646013346300250013003445212469997712402555250747054519415428225090404951032526178818550567845679101620961292938114427173472181644432225963155593553123537251647469989818358335745050042104782648010320674064960895283622624771273569653392796680102468436220307356706945482115796214703242345300952144784259605272454828061316367165533473580613738836845938771778451115413021096928456413200181478888778399392536501984016430611837373280023163530231552788478172558079624343195076036894868620650232448221349010121754796872941438654186254135511213587117520230252717508649725263490763580385693277278071998168387288982578133365623116420552061414928448452341534553414784590836358224465357221633)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [733377142772777777362509570599915579414749934089331816,49017471307342098675839571325962926337981484407571182387127521,11418787410053935755168502340914381432367801573,20771623891165499527020923795072233,48213438260994646644859715122281947025217735550185600281666795,49017299649859935587501484602482571583345429316928685273441518,15879524541439171201557897476721440560489063668,54081225623929124628668936193559046141811002107135,41966082546468660232447230617477193273777209699057577001227219527942464814,163514354573912641961539791053739877683,11463944325025804908398554343401751285510006073,54080913277378081357327152815448407472223502132636,2816385683947050916065869987653565448620102072638524430728980246418564218132293080,112907603157796305372539195210556888914145538139629,4152236629074462584164872595775379243632000075837444636172894803518967,694466123091276837274132173047534534782789529717630463]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 255859040176500665834388696669475840362775731577847183284601382503321343693471628065864738591812434593559892843352642063834408403706335062966326675045218812955799922706792645774629030162497583144300990918826526279857572451407955480501358358789508590178877391733091195260405259436623220039951763015958619278991581204158587983456923522588310513494954675710694291579884180293354128057883839287247282466719916878306550342222266614808268361954504843031382914007957110293910912381494854141517144312347016590337872567249492276661340649253841653868702935105043760850481103978374097798451193914638601402870598582110519291991443261253798149502780030537560222060230459405088339420140892954515121463382900326990123609551310515228961901653651435745998386501371642121268032556038970734916617611151206751055043318350631821591350235668365549875416470100294059273282726653541522765148543310271260344910509787191521763105516917788694234278422807994899641202807600108738212240263800620211301382225038893771098883829057195506317080863594168332789166587754106225536807218975303011068347324907401266335131792454018179553866740127722917512644561114296368199052072594430613021380655331442216308970272918713807170982927859261690151131406528425051013537491797373545867397484294026970854788907843508797333668480789588088769619489285563598985609608214055112972868134188612495247202679095226768484804277179485809152097195222529789520559862980813874411392796511021021106276963999447433297389573400258802821228820468158794412240611809931644166926483730768577753069581020006937064463679512085975888667846372865826427287644788114974943574808082321039396755352130853519576134714217279252426756933913357065352323637663061952511649045037270495849635669084025197951101823245954693567381519719687573937490121925804629571893654821801783606257876935057626362423965808976432039067764658128726849003955178196753072138918719345362972648936081542495460966466670476690650603709208194802939049638646533797770297824157511732758519181127000501918115922556511993322382850464421572725030999207230908971100769692243346904289614656855418910962840474775049104482532153962521913940636599251272038429074224543128329771961311453241902543486094180830799001780687633584452813044954698966533449249222447276924726856464787244807912371288030178641751484835964238877867211584566959619140225859567549576498922619439127682217468716131731675233566342823272805308058289290270883769460509400955403531063259274226633646504510897489229406116040326280715637986559875187513986140056900594914062779104189949979729061298407393045908458286734170067616763463915622712335010369237037345927215986326901858517212818959094520978960150531075253132532749603196273505807244763580653218117042388373595727564214339792752473607650694015238158115942222033581298193677725100588273275848628641)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [6601673984054941304541883224025645724749194799,401550522347961910452061737309495062177485930485355903818457343555,33508788911849972164056425696945799,93912185362078868182355052726791222955353469544100,876672398208131915212364774087326184695461,6601723005986509144966759741990984685166978726,6601701206644295009331939236056548711810918055,805871729326696168131340238730254412080808,6601537865788908166687306203539181413707212457,6601712095680036499169810692646099723798636202,805851790257484598961777810281792147482283,116926732704012431363519070741241803497743712183980,116926732704012431363499261282466306163719548102317,957863794311269837729948227512252854541749065708660398,3629329617177477776535659456372847846932215118238864828079,805851790257464791921149208168596742530736,805871729326696168131340238730254412080817,1137453115462053042765151339892962311674047224133641906,29731492722886059666397412905965685730323558853832969795888819,69062554065091807180103727305843074898641590085300,1137453115506654547119106541950291706184976630763415221,116926732704033699660736324719918794032000063694518,927932240734131455567750957683784594704154890129335991,6601673984054941571939349708880966950985852715,34239318913358515431213,3316474987367313884421681611493309931560903166852875169821654552340275,6601712112296035721273063500154238272956983235,112907603157799629091852969324206023403732902799327,1306838493704355467181665530292992338061283,850110201460332558845927426037270420067271146356926442,31141076592100663125996,84773696639176424521924020346308588974549479909363,343791780018774728885358831928181412225029745456927154614072915526755805882362,8778972584697659830759436865502832940845146395300976027647]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 195315364526984695299022627416936434656861274553964795888000236415395928765007902158677798126306814158988718162002569266569855388771848751178841483739050742462297774992177837194659740253076142442622365770007066007857588226152560345872370486863934584690009445230779731010549218706529804072954420221312338944049541672673687054436030391101624228788300000793680666002827697942463727584567768860064267459335313711912942478119199646802400957627009950842935760828469337293020982503257258449946685845610198204541423473358867280842898799660548594101424186434902239691400339839600858075769607199215121665434268544947508038829826441087417607758748633216130268564329367987311866553337972111783942861389559396583691126799456914174421729394531747894158415317806446477921639302336500775341378944386267714904075591684585042923820712395885476372986151868794008245711585846978248588112967003890794271332785990932438010304617873138487805967312068934740202264384097655249277102456480302501408836009900369669136308330854128693377869226014412143353462582962161729950649776284959058797304786954379874715624185879323326699707630552900010876258912979898459924869797559009192917311867326550066297857305717243367642069822029787291397523452195126859125310486582952061057248557926324485142980881032659078970868152990835564062965481779097452763095556166733071394020149223385777318808871971398818099879177556237823163921406801704167379259314368808886667142470375372900345365424721014549457618635795634335605677674649409833765788423889964920023608233153872600902961435164050407002428505889757567409715215484709911159904404174309671681011045744755758745671597919473080446065542169858710138805521666075026317275461938563382410917293048436428969810409563848854678894662814726993600513918643411563249729687320466779271518030143207019472033345460692550470561566371256668356962026294955802171377007661755474612772580704721731417734248524984155589705109848282045635142674538976303062112617209527833939504405462316552313570972181351583555142968666557569292675370263045324524084305604371914939303556238280493003173692031777304653903687138845489872263214297913571983818469279368363842016455387639571035778323161085859753497856493234522821895897534219383205154448732708453844428061460344582450515231238644167433419033591118569836118016452068931814724870248861997870539382271040056716416877070441124703609424792583815746474659238007285613191454481017739707882064918766158943016949006840959919529246689490464098490321748650611555677129469087308795494753155970570031497793966594866779798353506600516817571862145416477508160041576402039393548137315007535887611001689269890410961442869964297696022731710424472965367239243886673119644629284872447072106382511294835783732594772672306399525229024660762023141155442145467139839156068275412036088505361965135625960706682471678621616929192911014441410005894690959082005904903160729505608489546649325)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [443033765909644176329900478526305961753445287364192395,297422906277429148981684390,2436561006207351234392226949528,98372608185633142360178825697726228908,78929295895980856932988047652571788230709847288239,13827267874879243782831087536133801089317136818,6601537865791098686740005169204053198332946873,125625920423923577723664406496713337278,124345745148299464136203798476583420276622485097476036557314187630896865231962670379985350,22717170371062338806881139238267335,229722176124323848435165640,6601706651162165982031842192843280400734153189,5082242876300566987907108068099514236712979982272341831261209701804543]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 22945690059918767815433390900819073910844250612428450784884988355329112786792397404272053622078360390474027500928051805018549489406474420958209640992346959818607986799926757860562924581480280713978059550358624852702548945623224470025038008391106050527421433534128734341567682801023819137960418712439153838828560496786500749478552037149143286776967181922675900430648313394313069661584370805333391586215436056040293654448853065746419830473044272368282358171835207305664285067857703004859868635675346540791204860953540416875600902919797983340571187011778005339359132314556202431246490522568126480476259422688483743009812450174888271227646670646408528081588919414901181751251946003060494298785154344315540653210731403788938927221559799190586221286879833033526991925324852148611023448161648950095589055774266083656665486457343920995594337654147864828487695743258764594709019232634395541615089657350879992821620251304098847692247200244873451233042479554881884735037683496352686139174449004546658147097915921584305161836073258507173343021157196662159918971533085830306580799029807424742612204425856336702651342395624297494257656003970774334294961561757512991652622007754333658869977727184146256754003741923717859115631535333212453152282602224040609106190735200322531238415102138989367544953190823694851579896550418518847184276694381981134471693246514143853647544963172129362872926768012361087245869267956158269871642686896520579344356732633602362962230244096541089031508718212293699870970215850675932364940655680607095725241705081239747947098364200633087426200809068559238195276704428370184179838912591482519512949451201996401995767471822397087772171387007941800060675571406525341020159073580698053411712131007110212425596991178425413354421401863882695676413956950832613757306318523492812481823941431015977115723842564535745788388116222331784603592335181489484775093776313528057227746512430283601153978516712042093604154886455211635749702534849205309063808050033533705926865403681578806048983218342986682670710915265346835337835260016798892491452446103048918685232343113792119102462708056249627249361786080335966080073162148563431640255438362531702218090149941374658434734044520805880982003754894148971179274661647181408121016697638508340196734365321358933046729249105683141661599911263261803419050942243946585740226251165018011154982323325779619425008230979327033754214102370116700349828139553850451692631713460376593162060511134350654170835440196634616630176084724789527570774866599381110312148035030198001906755188178015966480658753876792038098577232738889514622204348618094199620433459377516394070506223113043180637344141061719248061401714116547415016437167440212869837462030486793804348664944372465001619364382630416996500094290178967767362988097071509830425023167604889607714947708505001299833018516656)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [93912140760587141568594431081055047068414156663308,6601723005319461178658641946835082871871302161,2436447354487362119921257048789,98370579865442196827232864120704264926,137753130856303388948863990041349489937510828763873,295005645690614989957917411,20762448254557869675805350736572305321749488454886768490046649791658519286,6277544768421794987853609994567173920449639977541975174019,54081314859596300430834787933040079223017503124359,6277544768421794987853609994567173920449639977541975206813,766301851613988645978223876289938370285090282247482282,75532071601334996534064280753793753473168710909220414531857326,2965939719075051531672100889980609393089479580646679815052576273755069,89161413348519554918825697304206433465005553544127,443033035114224019816766132508360526140944953857993677,51628769897730753480071539449693004683434503644068378848455654,27609897408641937421489090479892001646588932812498241349495219710566624244,33507709420880832247218826127174645,261151444087778921205754871,226183371675312437565242118040492965329077601474665406730466242579915176963071]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 786213833905474363603093512802447803520041877254438673698461399217034322008486939447995778742991492132470379218223206164750047375542680791598082342681290518804548797561335562359177230320514832544458480015101063851732660385810887581231506196946639326175606556968216713322208527845511092787679600056666951492783279154776205301796751528933283631449100859737700706347495801343551936395630741929194883391092395831358515693126941483842591797084702314575564130480575230053715830321359014969069239836774184937369036564687777189902064880974096533032256003660364554415913860155187503333424581336518117427910231964369264310986882795992432725969587369866691632471532752741323917628742088530867828943779416845608473343545128815451202211628931956062101592976184791130867909544944816204217718787309656315928290314383439177607276492169426020937621545409920738978054341007561857633542707207293224260717988002090407027794256767354996366259232648863712458107736168497203923162402922115924700507707174916733362529447455973254070439029048867060441257128256911337418749632526745399037533336676389748707501536065050899875826422055270797005808180423692973961262159951278929543955676466663849107142389411966043860170638186554734343383218553633982331594013854420649846104064373474430002807198467048980921315690902334705329950922849564533483907124481762926741056208117389286626871368980345228786208861912149991721911829880670323391720814047581574439831538567084474562442017156380999099785440739177624493821448843032268426638774214733959022608744247314591699972588997295286258156205177509906347451256705942877271490086658925630385517474380957265956753030987303167064600806352182303400878780858178115120400408587213480048215996779964311793662222733374570127260934523844496269470655596313665843043422988921862261323767686215627586067025426305711817320538223310239433284672225429167394169954829126776972893206474887065438167426568191587082970109802985751474360116780424675598570701457079426256853403086592211918318791213491980127271902446848153789082525588009784443082754717367812768303161243856007352589202814350363871606251911974075658155045999926461365308060727578560971539071407718721956457754731760884988141195832546100607668380920542783095057495894685624243415083217101757507181040957611190463659710470567661154977109336463018123438353247556191080983486297594020704974460974623430160843807999593365526391045065554726674678850326952256304878894369387693960466689527880610252407073309186053380446749058775588411983870245360247121906484187280930087988504033752188085281627495819093437871946297624320884430086609082325364218931522263865564289741885458619370778774546678583560738655004988929052189992804269489637189967255980151187585179343205990194428863249659468883048553501558492585373218082291900740179339051913933228796595950910936960281033858791104)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [29731492731873199323558001063184112907198122972778511912070238,166173459721432030938356900265022385404,112907603201352448338458937451272025193689897692414,49017005380794035564919210995391522267194334160034316776402258,54080244287694549737285415728941216697489266863475,805871064712698272046331126034461866519994,127827250614569128731131869778452929365672197874984084310099977918036804628052524070268415]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 48542514521370588922106272699239750535474143652210487312819298967983296798994135187201434474630942899030453877223576510796347259176666547361608919492297854322023114533393282467172945576721942709748452904274337309872439554325225377748253671134792044669623865602141199021575695427599035792594232970737915993942263328236923884430242461189425550839797163574209048356627816203927731735770849393081649482603848301685946002379911412757861704766285284480013229426164608092479302293495516302075886227046162322542766684862524993508592519547142676200530996280626934332865686139604751523369030416686747082860853048915384580393335555550607746929816548080191705541274094186659637801775621935592372909030776912710204922511666631599735469698692980482861920167893674643001312131508982924536383416717381886009513121663716941700542470895741344219026180085919813949035590915322958363058422968799689822403748633785679262612375544595301592934596472916241713570776818691062861185381633561872524872373428726338348688670202114980696986221631675620206363982692818181694383623974144402587733555463044366732040316563891931170899997809792221242328064688933906688882335506338370069776703679307157622892819651263776013846200888875763864225839982990304468933632234946102888065397287838857658348267491518103926217864449447196790512323119024393781424066430611308360054941324842965680380067799549932296052283502917374411885292027451978753098912989512677367991007592610517279947790906033789345861549349388304568791460398240703209389954135041665228576084927179529761364698022623429407765517602132815857137972300684444092922701993878164211887979063226560183135428312738989239727695903583483912945089260277216207914385002470100735996237746459088545569304345157270444084261605685399672280611684319715559815772864249606359759128124165505733493262389277181368707238797276501464569959716253767817295869828749730988712265790122293092257292275575990469577256190190680513922296627312273251749404768395389195367998018823057932871396251405869813530568667992760122470997941052195148314144817143926532694487879675613413247747193822422217002018215767700671838974418173201753501160449869447340192045458085324186350849446468721016111290933918211083118636612487977266120784154341637465823121032450284765899070847607026999607588668199355490805733982655687963888982309785899038098537248103737898736243376425382793361371365083586694816140717360477901158697902990494738970845295112609287781000487537033703665620187342897076584710144033487242801302512315127666601049845451184952891878802852741568964342319519927642197819068007575084563552929221171969873166563490670830114275659190796526888432388956983665915279950328052924430688238640569143922402815664979508397415956543440955711056541307900252323822950721174195775238557705765250588094740395303481077)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [49017495839243373943076061765439946892540212804418536716824080,98372932704186800786905608853746806306,98372364796717898540133738330710797860,98373338352378873820314087798772526630,138849257149645088184411069580621421737981288312417,20983600749729473218581872258417998594589342664627273937164510447069490795,54081180886320461534284804590911686060241723518581,404832289508894454833775388358379997906166969311658388306613169807,2476109800747713687719314812560,404829879101828064155841983251919192930958364810805327329389112982,2047237089976231205751196161325707406667504,29730683478436053114389511118232186072592330733771648098037505,5068871520731124584116683378703094422041018080504021065142541700853576,80389191759850822666917300174808171947890811269001,76335540626440839756107199092505578314083854022800498815332297,5983305624574473891279277895443519631873473946435468423161,23130998396537847398856894180057339900781882456463046080308298565920782832313276592127]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2291580931417165035153106952332939408805644467461590672832898181783943612110220522971863063849612172438186861117035678606553130077536292910353996020707017906632511635232014654385215637585434624932371219921493889463110534094735846645061061633953597984111373380559802941147643384929285444348787340305687571661489171476930531489207292288886530846053128335751536231153058808313674521993350436041560621372454408237160106112957020997258246224115697685825501953163004509693687517916442209526688696185621591859821826790154188780690965724537797194136537037187093665855967784051435903372307602897138086752055771405348988026357320065361533785597073376717458805309744950411220986256094670831416537363422330679798569279787366299759332108503291272888523426678213349685286271878191969392146539428222030128917788428629760881014788455030101080076097655873139813912216483973649377674820657113692555666880538926222176766762057099695457025931089133081700973321726549357456313907040974660303025049096296312365064201654141655028570679343760647533288445261111344424169189254570954789726719431500606131865826072305161750422669775366240326865952665474652779404561734805989162016451562095426814277192458104811053199171227760821154843237722161373966185565198087435520913274906372064970207821193566445275550555500730349973938978099491372400153121196601976539279955840918030411881244626317831819115761375224409016193427507988443479135663432405164702905366808746669978262985230027074646187184406358387453497900757512746579452024344021515249335230776930671272851373293297958624895147794825821563204351969302295539521667506730835842324577264662034444564768005178777090103768214193757808815849755013762595051452036312347655895719352871885233695262534166107553295671598706742509319292193894310480689350278223774993024901098984656793883059396140381953817417527001960906748930870975663752088415461956156876425331650415703857761643634639395974249179216316681903937113093989576000245066602339663755626839323282200393366261601917596020666569325304866770931652498237496926582049869381988304763821150938300840225383525882424818866016084499009635339127785599995237178775814357055005516170443836175214907943210912637135333419320764045877654365519574328013900458999399943729132076939111636590436005164056455041029175625653276872723510164916360543537744149375199813618693460646743325637842902272232619783820180176314636818807163937522557386221210106832784453400720857546948713803832648395002644631316873702696452440371103568445805956678129000503258743304273198042496526706593677576977521076096374782468813395752851075844034495448061929041834594448557709443229400805616477042863262960571883116522710061597366775500585536331133711778081323138763618103901920899838902168689994212861593273449888331036463073542431828655470890830684068235212986981414395289777900140403117730289914230862383412)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [98370579865413182607562113020511318337,98370579865409555534667133577482662365,98370579865409555534937349555124892126,2047237092491329259825661907309949317214714,697488144127745666999882485087576567724410534872019455]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 7837619761652624374228107920042387302201276844028879059351664051684698259641242052506975893092527860241859977163124517808163779988262386952965334571511024302936006173158957832704328339274934286848312225484794422706781330136123514326065527807764718804057220687432836864104150065490920726755225520910019238726928665111418451999377147613776879306128503588997401483235046731999950563137973596916733816862688704620759080756862287917907972524859359977164534353302403640930041321278619668361516330032209106927304719726146602744652520061184441794365990184912154816624684126653787031347119001049302828025539963217869680634773798223488800422064041481322383422724355926812669759296553632427668992655341902279425089953525738803030157862972295548257907767184731268823697462810003080639792275017219854712827045257846055284040578289373126474123609844350639034740388855197588716376150893081043974992398790224213339595965870006134048245386888926394864458552888869499885482007956012971510381718171625665661376325551189083102804881947193367432317068973116407490814705024345494646880565146239499004128821399240172467271393461772418294907264386734312869673791750483874619787554825827585943798746643628529267675008623143202102175614227492797166694610333948889801616028219899317791892136635443383858576932456788732240607960855669160957672396505975186342650811443709782110272742331355338475427906395459278364775431737994473889970634882684666494180414987193735062563923168413745170194747013916340853109168926060905437709323129517935456533602239216503681495964170576243014751548653536596187601816267326676287745302169082697618357975662478159965141837111338571707258194865536522259450836562548955725004841244047724387765049812879759815685394666373767875246306453942701485880151435526615020327682151208575947486761497204258273024781929494018445447682134327740429994540950025770548605198947404750851421873271962123157548204483402367339228040943494828341309895288536694868953306170952067266352207009926135044285873106073617337633197734219850919697771532552385438985233567216242389601570480524458781854839269582984695284695653552896727791170655713286601435578293561661065889358851062231175510304809326895383835003200075798931631513982055473979927893085814004177828027569734356040822878224896123902694204187149304891804412109314913851883035650406125638534189877633618472435219972093265528455262595092607368127985652392998387166803361298676950426524504099011321528847360674149295930745693477537885555144346713888721026624949766168180049268131336253480330643078433926987765352852036319959955709045522355601520092828204638524397698937687139957620618790469258333206407943386155911472297909989495829712517797291464604740286110747746778562191273289343886882549454826311256074580199586834556436321232709370902867485543033274481374413193261)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [12008127424976752384585329124766471]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 264 s49 29184 (Replay.Compact.unpack 264 29184 22227745293866838091634486271843721420649671945125596085197208263119211921804257994817799483698819390044856887916279400129659154184846785516536160885839930738338667098525408277949375832502334257478755846766980928947161843672724361607223720323025611973846628195198616226891245844941508332517929248259785127106120049539236099091085425342803724058795888298916454959782774180531954844679401970857607070157232093816248748863538103916797826181410490356061382887124735473575525416694490701526722040800957128175940460243569204105327867175471220955724713208026796585816190120306078171912823222200710894357233204770937097128124501258553695980535641500912107980083885340251326057813165997494035764487455348714881959327805638779577922460146136210857720423137310460294037843644389869460359617590510666977086453428830381440313942569027853406710696172263579156346388246995831443208191783836434805078961915617600398722916019490388233941781759042437426545077416293592089168729229496756223921871746986973137864926021561506324157321056088497313192247320059045172170089859100101210096844729163870427621183908039314386878399744916060178732968190839300861843179527047744212077999451133909327296193078602870376051765024561549791992436503250961641954152458523126221778902565900488376406606163462767576698763562006709076336798342757328345922853495819567375072570812055069420074094376120422510985037781016552325521749526541599700678192761142049365552225477239786923016090393841185157789)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 356811923176490010033395254765503092399013888 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29447
  rw [show get s50 29447 = 356811923176490010033395254765503092399013888 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have bit6 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (356811923176490010033395254765503092399013888 : Nat).testBit i → i=29 ∨ i=31 ∨ i=32 ∨ i=56 ∨ i=58 ∨ i=87 ∨ i=95 ∨ i=148 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (356811923176490010033395254765503092399013888 : Nat) < 2^k := lt_of_lt_of_le (show (356811923176490010033395254765503092399013888 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (356811923176490010033395254765503092399013888 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=56 ∨ i.val=58 ∨ i.val=87 ∨ i.val=95 ∨ i.val=148 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
