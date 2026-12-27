import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
def a0 : List Nat := [39464374273,43759341570,52349276163,43759800324,52349734917,52350259206,310099059052553,327691245096970,327692318838795,362876690927628,433245435105293,362878838411278,433247582588943,433251877556240,46981419025,249064399554955874580762642,332092513292307,340888606314516,393665164447765,464033908625430,340889143185431,393665701318680,464034445496345,464035519238170,68176969437211,138546787487772,138546787356701,208915531534366,208924121731103,354085430464544,354085430333473,420056665133090,490425409310755,349686310080548,420056128131109,490424872308774,420056128000039,490424872177704,490433462374441,367281180872746,376077273894955,393669459939372,376077810765869,393669996810286,499224186818607,103365637017648,389274098044977,389274097913906,420060960624691,525614076891188,384874977660981,420060423622710,525613539889207,420060423491640,525613539758137,525617834987578,164945268412475,182537454456892,182539065069629,437658516033598,446454609055807,464046795100224,499231167189057,446455145926722,499231704059971,499232777801796,55035859014,60404699207,64699666504,60404568137,64699535434,64700321867,494840100851789,494840100720718,565209381965903,494840098885712,494839563849809,565209381900370,494839562014803,565209381769300,494838488272981,565209379934294,248519425822807,530028768432216,565213677457497,530028766466138,530028231430235,565213677391964,530028229595229,565213677260894,530027155853407,565213675425888,31947657313,33021399138,31408623715,33021464676,31947067493,31946543206,31945494631,33020809320,33020285033,33019236458,26576785515,22281818220,3664450022650534889795930886253,66311589998,67385331823,65774129264,65773604977,65772556402,67385397363,66311000180,66310475893,66309427318,67384742007,67384217720,67383169145,60941766778,60940718203,56645750908,302267762492004626020765821,274910391472254,266113224183935,266113223659648,266113222611073,274909317206146,274909316681859,274909315633284,257312835670149,257312834621574,257308539654279,556419732115592,547622564827273,547622564302986,547622563254411,556418657849484,556418657325197,556418656276622,538822176313487,538822175264912,538817880297617,279308438048914,266113761120403,266113759547540,279307900653717,279307899080854,261711418069143,560817778692248,547623101763737,547623101239450,547623100190875,560817241297052,560817240772765,560817239724190,543220759761055,543220758712480,543216463745185,279309511921826,274910928015523,274910927491236,279308974526629,279308974002342,270508586012839,560818852565160,556420268658857,556420268134570,556420267085995,560818315169964,560818314645677,560818313597102,552017926656175,552017925607600,552013630640305,3723878398533908730531425292466,3723878398533908728332402036915,35421874411419402932407,295012731618624758158037178,19798008903380193011783305884504253,24989077518643758166367118157287614,19798008894916531484673210390745279,3367464101452977980398979584193,2436495720376259463441191571650,33797930334414243958982,20528215268028465947680331072147662,166173459780902727638303594306700218583,170826487952702706462795919429590520031,20528215258356764188438848204869859,560802207338729,20852842766455126495980016861745395,268413411801764570440962293,3723878398533872701722326700278,110876004599,664309614093530952748518178316784275427578,2476169039884086556394440331515,1339507599233503450331789311464524487627013,19797553283410212199752756032049419,162181556497696458340464649410822934799,3525793483072124966550763606290,2476175090564401213044498731285,3525793483219698919154666082583,1377622547479747857947681376623301908238620,3819169040028045597,305890850151293329282339102,2476144861367694263810946142502,560802207469868,37339525026180752970038,3525793483072124966552911384887,37339578959416260268362,309521760167618547120083277,309522350535486500937535824,302259497341767517918794066,309522645683402679970107731,309521760167585557207355733,3060335283479269315645158265175,5442024358654124405543910168334980481301483867,38075268793209763008861,3495149591802810719,38960820573146229903713,3026753237907804515,3603213990211228005,3603249174583316839,3098819629112496489,3675280381415919979,3675315565788008813,46712951153,26861305980577678692722,31583672463447323906419,27451601799733551108468,32173968282603196322165,33059466045735098388854,26861594246142497984887,33945143970446965805432,33945288098829181194617,360275538129070279925764474,34535439789602838221179,35420937552734740287868,35421207775309989286269,35421207775309989155198,120960507810175,120959970414976,120959969890689,402469848453506,411265941475715,398071264547204,398071264022917,411266478346630,402469311058311,402469310534024,411265404080521,411265403556234,4143751515256983948,442057099481485,477242008506766,512426380595599,442057097515408,512426380530065,442056560644498,477242006475155,512426378563988,3927587530309964182,4215817906461675928,4215848693055984026,169344925602203,450854266245532,486039175401885,521223547490718,450854264410527,486039175205280,521223547294113,450852653797794,521227842523555,486039173370276,521223545459109,49586865893890972717479,4323948278252310953,200133935993258,186939257491883,472847183614380,481643276636589,468448599708078,468448598135215,481643813507504,472846646219185,472846644646322,481642739241395,481642737668532,37487819673484642947509,37487819673483569205686,226526510551479,235322603573688,222127925072313,235323140444602,508035851194811,516831944217020,503637266764221,503637265715646,516832481087935,508035313275328,508035312226753,516831406297538,516831405248963,35422054577399292957124,37488107939049462239685,37488107939048388497862,110337102279,551988661916105,37042233174465932136906,4630248007552471500,138853807111510748145712965403288394262888424837590,102284038616,10385831804612796554405292660101598,2337458099824385562577063776735,37783417923231691837921,424462765625827,37783417958417406104037,459429742229202728121930218,424462765494764,20771653708129330985201923576828399,20771653708129330931158728048382449,20771693327047029373729149726495220,2505892907717904720897030984183,6277859095045790094953995450757033963543100989828510683647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 40161561895306876050196099619065299594617457861915416159513335119457576381014829471511789572068185381385296892668660987006621122990351003081892415993518735849505212614802329371737211671794624280529592421556082388796989706828986297346763937575870065350307896853468575749939474385308665697968095710342436174031144165268551927984024056946138890911934066979640289121109343715329220365843323728915111414908982124754164393508742311490232912646862127587137962472750647659461426088485689385442409336447933398797177279717228582778720991598146381186612121883606545381353217487834590458079736758424050133234053081335611153684394218281468319583570503060021983592216020386154434867990632988092978547189724490676863491793338491849537706665550672150606623508896898731096168224048637237646752348137270919821745758830764165116294329176161923567147395850313236361996705874883029016939581926196565366711640920802958846779791196783576432130873592128838525542326713117627327240185921718010849911931141616065300968400163529742546207966728484142974019864499274589446892273475040708710018374782992947346902005408838728126898711899022243911928972152867915169491112163457470953198394930654226010113709925277966174566275662758148540521542072100637650192173357442361650938133025226958599936043919091329139791905717500025302546276017352051728940043304539157082865911465940460119645251276483980331495691592627007545138790710691913730846877557568989300503252871738028478023815530696211115624285493575748969661268185103475831669642798859590151611263405011843901824968645892457980930636662948213029934495265721524260382123671146624873577879061972552793529598608624008532621095243491382835798514991670326993196964151592092795927555528053986259058073344395084699670665174189642703990090096391570471989927462635133512765080081358320867334627806363729877930280851482534293711600850182467845795562708081521747410421386360793550506537523480502952453969243655053130468153461704951790118872340552781335712295645341826029827145040170887272637871890591587408915566020456767293422660739847166259345298630557298798546077521248349802568535519244271583486572542928222784727386862258448523214647278514247401583021335991528299092224915695910717088520156644534368800877112898541351257116368692491293120296130620136481467823643013623692180743272090483624240653598417069779188635792094908687230477227666631062222543204102752055767426124618040316666191102109049013558331579268419429596845547777794061418536237774940351807089009529290544440661906167581169208589303693558857134540379838168224472663113190756459380708093989856640217346231005221982880893253639044198238057537439391369037171327653596765447256924229490139291665353728325965108985499970135532629692483480815342739481746360464668870452000008251889614892293115468015097502559356583007774992318363309093695196044053933428090689395294989712256186509232885852663935126730727113474068531213601586668205683540125627823209674026820245945026354251933049538918897684261259110350326204084532190758565108501869698637645843628059603949831599732791990247713110453553742738323443892803629978248605867204292927256242923275312144364011307537029532876673602181116691223474357444759173503491012514654908323478300719387180776667002873486437240374450939371028487870846951538009010634829711592799824620656173789676203078807425176611498534925076197133949624782919987831116338184974133345501403551963012144579946966528322766995343651395783408859249683309229428635850847004706465043476623348595189778933591746892557148142790411525062054209974627129769260137740842864506720387154849164796012617596806551024302011524525813652600248029347133016830948226592575089529883448487107807971225549255491970849862564582394908010049056534460219274445961329644197459878144770869995804715022049150310787255442773347569163454952244464576882533797254086649690552824368604965259094509437610899984445888775889167829236497744024658294548165444606412729583258617686759306485006478445552033099973855086463067699738172341565956692482593581251762084092644028559525994612509625551818872477322313730)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [766340221563206798700276598905369363137731407322452480,19959802656719111316161719268184583,110875611657,101211935242,769333376916460487876757745442772753141397205640581703,227304030166014491901694538,4558164018255499852,111948763725,3733767407458171298338078069327,696978715322273213097510593123601095463504,19798008903380192885403207074452067,137392037979602913309452565247773716846504810680937,402469307617911,1377627865365445133047878256378329244537470,376077810602661,297428516934245598341305009,4233794912984699570,34683824423110789927603,20284291499815709245587423143727801,302266581756268718383764154,2436547708761781862111352918716,2476177510334501907366596383421,111413072676,101211869989,696978715322273232442685178464663237694247,696978715322273232442242402471338898133801,302259497341747723753034538,95841588012,658863766345693713197981289656494737462064,389271950136114,3188915816285049651,2535598624693243963167122985784,382673269658425,170160413096382637824875289554914743100,297430878387738208871060286,91546620736,3367337155829752786761340818241,658863766345753137946644446753577419543399,164844231745512195350458477219698381674,50825546362264693787922013634997964167695827596491897881662353,33060546916242468639634,112483799957,3060299007143878265346250642327,631625222361400860412625312357990850499480,305894982618590513372828579,37044485240394988852133,20528185500641663067939083619406809,92450728810796464406788692400584949464359819154395,4110107227867452187326191244253,1897366486981725423483987708251130568870266397238376050521662749418506043140117503]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 965452775630157168469604115059745868425706232050509795189496459275375167389410076586578793907741727376686079179740091238996851623472904542574680661504679225857891680895142761495474002987010475221442051111497415563683865562057552611671617923412088357308994443131911108741790188867230303226059420037816570494952437924067533555013942663095013526221323056882406753416639328492773269077756753767947112298077571375731843808244505928096664074549527981693204017247028614008563505876620782924949384135378920701000473023414016990470959081008269146003403006955635833923217954519361316520370771776209088123722450995513506067701568364730779077343638047453655776086724589213773633083009622049465637662501049561846848450649798037624156300871928283391939062049171540422182159594504115946375605597279904560827861486835879755811308154343724926802545696481162261380393730327619883304285530075618112633770782572809867922126730804487544133906834472006730718174905369221111987961392465245429977043393163205083550939296614381296852427729948115373430300347233853021914077015132655229412851012251778535584647483565070732218427818689051223054018776330047720565582195533465304915114347712314191727357469169682996798084493567529155137634677256780031666953187362901960793328322814582888756454452567731957663801121184238923540286753494501785352813098490739101954607575951996163393033718122689094727355572118451926710139096814801966501587762290358812577200711835965657612985062164064513920606622762227264256622216659445985542512992269033953149459330810079855303698938851180157867304255524346827748489147624237424586359100344259323748695331091171816767228556815385983284977037368565931720570572432759516473318170393031238310211649142295567545573134788884106919903147448414215699543220508408413250835413162911749127474493701396962041426571976328734309835546538047847670267623934928022620752599883309854064782852530521539497841975793802942518707547694933251374254219650545007884064263780052129382034598563937050654138416615078829063986552384205743188209036019365375996158739886040328535485113056582920064654228588758614862386238390199533893842874358706700418369122419863504311382767149384338623819251009299310811749996877687614576296740294680435947009906754991725889795192877223336025277726650653174409279896268671446009785529999173294610837123053271205257486727652369166114720843212712021802635347713896957899560074471166645323809685778918361137222253191915477129313418717565749133010482551665245138169519286931214338657809403654222526695070518171937801769855132720441083923602536144222997503778587709065033741673825342139830100337211612072079538729151004467871843000696517428505157740958545363604458216247847648200715734817726193186474799690139070125848796840234445682629950851778674488043335136709965545400553985375998281697686431710449135380681738247006862522243503857000944170379349660743982810765619552277665787538746826939383574263219962415765540536262014226049539263465539504)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [11285489327549098226122877491816681519075726350,275159607235239617199951386381386388498,80427949320897683857131535528916292628,3367337155829698736959615800365,275159607076763946997125635692680582192,2535604669322342036312996516978,47963552415404532175989,37340479534194119316599,295012141214655439283819640,11419359132954730785157076769377198587608208519,3297006606999295112,28042366043830084113546,116242683019,30019174585553181907322048366580876,113023030431,11285505692343544169766191274552645283064911028,29370187000672422627866527957062837,4558164019866113207,11285467506272755901034289770537016588308714694,110875743431,1125515575128868954213404265464267478295057048871408894,302259497341758688804050177,2297893583935381533662893151494,37044485240394989376776,295010370147111172987032841,295010370147111142921770250,295010370038758670050956555,4060590835221856577763650639134,11285227987367827169079290504487586536660833594,20528254882109575451477268050908478,110339331391,36159041524856930899280,3545613823508074340164679439704,6204272349857152076667454827552944289569364187479448393075,3585227905355520340315736446325,168166570904559894440344553648928626044,6204290324865878839651143038549740568574151462251991963018,4161768112786183563,114096838028,11285227987367908437366989511131873114367890916,4143687735260190182,125837957735648841536944471570557383623656266863703020252301036926647020158841775561938431]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 19782778905238321530931580667046911844794412327360468060924342085314260571481743658805796370406120807410457914655489772529452131650631320958270879138958156339954522137680412210744804861428934968248923961333786912063275103499987778568223326456363389894972416271392253649436344512394709965036102969284370369803506078960771856609492094244218326098164276115255290484116644167393174304563559335514814109757602246822283336098866473880624242209178417551160408256291876045241779593604649079003158683259283328822238597513045669122570399114312348092547065927464731724182052142177706439087375159844170564509180632694592137670958256491797424354269080771178559362310871040360458079272396912324846080566322556921584126901597897667242224541119725789717786405013120264479161805224532978999773355784051103818697933907597293563162612695121348062229860077176957498148807659094254413335734044485718751034022656745384214447972663808927273227521568944054895210046880100656587063329720477263496853673230704532032954577798392449437971550917564131948138704984423441307690481753746670578535455405732292669561290959101764481304066514542496857682397458114778380715878109871818377509414362684445714572285680083865989804765363351549231255643127880930834460811086074234129809162329618059458969565727113958084197133656745030518748866543789980345514381025641961901856925699931400460518392777336930357296018817303990074601318273488100845037791065956794414581967030004383344007413157578886358842033764803086085870961721791625590459353256602170023553179679936744805644742525779550968804315384872795677181761105023760778567938453906375876951667197524129265691458401706319827727135040041694815387475831876078406978518266872455316963609707258000508908058002553417600510078941631559848543763433173998560709663288225579263067921334797106382418889866247000615437886012985004673327389994774274658966764312278966886109484346601475727766081041926778593077251895443093661928526566098021165878166052424204812249149363323182855652752429589862446478635380073907131760466442863240043586851520977894945168494726824488320498043331937647331208222430566298303210283232431200427102462067538964510720528856994883368528473590654593250589740119461895756586829563710539597760933140875178456529009537851249014730758491014069768600796156928560474245419312212280645444400117581299304353564927617637345781591029278062158116577890452218735293480940926996605031197782321739436134904317760616019961812648313905836012266293668416718776833290464642723051123991399185656179625287232537893128724020505064256805493471457863890450220721061107111212532684472740309054527432271811856195160608312296164158019189797756997915972734377113229788877838534316024917544826043497593683972032351260291107469138977451558050564815661343773957560631831581126640768577169137334445277642452505380641207006096491699010659399621709902600523023648057232795651511837391832037581995280103954816343598743271653892)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [285334240503047360043423251,1125515575128841728958130602754941147455775091284809239,11285227987367826970943600895897571707524650584,264782796933714012697695833,3724005351684450394136693708383,3525793483219680904740856796769,284125610047548079492994659,3723878398533872699523302987365,2436545287220325404174139561574,34093060229596624229993,3909592909584471658,33798524879930579916398,37340479921271341323888,101210297970,664309614093431890942956027648264696370825,295012731564508976067548811,4090301396164705704361229620879,37783526084392492177041,302264220284744117965887122,111410910867,420059349456536,35422054577399292466841,560817235498653,3837530919917459103,32912918909462147307171,4125668937894860457,309522350157131351112619692,1361292982525214582860863865667549520271029,1361291652729232089999307235295945624721090,19797929666753426852461062468540100,2505867516882050368063757489864,34388856743289251206858,25963376091141152090979393569035982,34535403758604379985615,11151646761348331598317585911633837668342339283,110876399316,3179184782133857213496648734422,33798524879938096109394,111411238739,273244834714931881091110768,111413270412,766340220626444845223830934612002482415051243904735157,162184964378319173215183153337048143802,25151445798270825302425736919586747,25151683493646522053589219925366716,93547390213184412152599732925630848537951671850966,37634726994360536995800,28485069856414278293465,302259497341767517918271450,27599103485792448583651,2416692307115412004495775012837,259946650843279549832828904,86177912809,111950075882,102284433387,302259940045597693493188589,3909597298772547567,115708237808,309522645683396082900244465,309522645683343304463063026,309521907309161797134522355,3333061792832952308,11285227984044594722204482000274662478813501433,3763491271455589190032745699323,27009294301716199446524,32322497081878637582333,166172567136989422456677875910201972735]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2917171511106628391964822410916802382760363870479774823931500388023921460383893806539651916897259264178214976199203892373487776095111214686811735474948129837540697468456998398474842654583987284723830964674480632241819465059290888976697959775484009839224737325357677823463262771826064611500703368065158825613522162962288471667648308658609018189963832948942964515080195351817096807244532468823062751896308630138941235039836620652215944117763070524077761875057623796992133375469113510499072958311725672544836778142723819787741014248350277021293737301748707302453744617652016462203182351895176079856416367238748489701727026132946165100214829997234477847195040322519915883948290676436801804153464366716619214762932672006557133400659288347495239709632511589882229400002855610051871182163341663815926015377496768708858255857006234953091462340958104736967128652557277992039151036758430817760922321286390947919890826652574520744407356985054913906824165015266026814158695889182819349985299199815127691023195026678713603422769942369683524218464054984884906872908074611002378839746311408468544331053385082209961751943665000840632697036267906340201879869699359103057161491305764668055353277337498362605945049875760959046288303304836376833255060218291552004523097841397449573265679473062233927400493306933428070080531662849760174652480527883492607090039162034872507357073600894722742248559676016766699860873763559604510457488185540694706683909766486560829171875116227020643553082781981949714416051543718511325330967850951268722290622621707240259385677721677126778784652648830867481047474869602760782323158225275256758408668035602419163394563077728728126329181177845994812841905147335112468405545477685905440652623256283416760851505417936384688242440694474741183503286156237039849298614828663121249780131536380717611939389175963341853409915272659129554855040792741231281283566551017066122467349357404365020422588859303266267994438159623435777621770629441027602563640062492984088572734296873529234271430333159601118591765410022573310456388333273464529639307940254111667070992617114390557271164469430687529508122308218047108488752147346057145021721611036464739869709775908667141968626056263682313294471841799603174844215290779466961895172729326601003102538754236412538356324439136095715572352406738447959600409127284645528852329415585752241289319694766996659327839250767699867668860221740017790178319303088262302330263910655797784846524069079128310534805795032963083000716509056593607679431493040565160517760854329826172387724776346263876414493861609935537698628901906429306265171808922250890293269639584712920621072252827422099500303231864005152867902593655755039499174290398986494874960514607825725440282885269258081931904092348385951889793940013635664242995934948761554204243977175901166558074636106008977726815232836457062056744468916983247409985998573887379916546825547274020012112733387418292170853997934954814155064272053968483359754401423286282578497677969236414501799282083993082677037633537793269566030280)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20284737199339529108391023922518016,691536856232068149970167837660586129233922,102823139331,3060342538362460707106332809221,113023686662,115168155657,2525699943919648548762325555222,36896965337597373913111,30507289554499599320766981722609690,3873533337514743835,3873559716936423453,2535534551182082530048075536417,560802744473642,4486097646648498219,514598557030444,37339470982985224525870,543216461682735,168167626342667077481096016652961880112,30507289556917450959996240072022066,2535609513438380739717872162871,102286268472,4017560546137806907,302266581756145547311454270,302259202175839138057361472,170161387176995478397756489813611288641,4630256836665088066,30505982130228837687531035611109443,103895570500,538817878300741,1393964742047372194545307803202066469099594,2476175090564401294441648298059,116241897548,1911605514727631531222955366494,115169990751,3369075193469048928,309521907741522755330185313,2535534551182082530048075470949,3260977809441560678,301050571450086498612484200,525612465723497,525617834432622,302259202175839138057459823,372358007887384040822151281,36306561434251078342773,114096773238,3367456857047645353179303516281,91547015290,36749283289817326229628,309513495017344054816708737,1399409255779554689429230941960204286826631,3477168186423908488,170156843362579415745483772752447838349,3098610698277525646,2535534551182082530048612276369,302264220284761710151932050,4060585991253355815747913455763,112484325524,249904681062567996982391918669844486293,3260942620773980310,479409889450135,95842637976,152214780576929233297872165124455012506,279293744178296237845059740,261159709220032413099563165,20771693258129254581605861172222112,556420262860961,3050362845242548135563302148258,2971262836539134603908104984739,36306507316255201630378,297423793991242611088365739,398071260977324,114094938285,3981525156077115566,170824946321165830320366159333484271795,290176290326257328072136884,4558058453864945846,25151356648453666738968737533434039,309521760131561170316040377,19473411068359431344913098601666748,110874040509,86177978558,112484980927,696978715322273208258412699375977610352833,295012731618629172310710466,20528215248681076870153557364742344,276875449492844469414926537,279289906678977981116520651,4486097662754625740,308312833230977064569084109,308312833230972658197928142,308312391139695820265953488,302266581756268709793831121,1377625206584855772932120388746023237392594,19797454239742374013706674375661784,138853539361006912886645670751543057523021343267045,16949965757480597804431524399953739252820252906,398071261108459,547623098325228,57260711428554146191597,420058275715310,10385792149421420763507960182348019,3098698659208009972,4107661106390145269,37340479868448875387127,424462761400571,309517922289964944664271101,162184964378319173952458463128876816640,92451130262400761287717448157292766865372964526341,20528175640647991043404181798164748,305894539626554149828204815,170826325673629719019530603120256784682,162185288936486913341763872886028015917,2436538037355279008066840500527,170161711675737259902396982686874736946,1938418523693341162266463522336540906887480,297428516916231213524130106,766337662775544839578062151176573165548823774724036927,1350403945161003216425340221478259783309633,19797761285142696344666353101871430,309522350427380325113796936,96378526025,691532202716999668798188919050690333284684,3060334074553449714211733903693,80427868042682279378929997840485325137,37488107939049462012242,168831915732862107413519435681663064405,1383075706306169596243650524668088471034207,21735802026009447979176904018893072293961801016428852966508110358574315541756635945317,33798308702757936339302,295005647258153567938287975,11463960657251325120805684117071213408402708843,35421784280022890715501,16771559798554946729451851602696545087358540150,93547434945363846906447504788401336618920149457283,309522645737406291200907655,309522350427345136446740873,29045579300823467150449069700454794,472846642583947,55543708515826834296160695384813151999692282501520,19798008897335121065679019956115860,309522645683363095672461717,538822172088726,28042438110221288937880,16949758826588878379705581992395969566388165017,3367348039703904180576147085723,138853539361006912886645670751543057520822320011676,295012731618618168333965743,9318210499984561166271027779690501505897453066073119037891,15416493386690197004341560896559557,2327560624582138650465313659337,15416493386690196860138407595448778,162185288837445663945639202531988314574,1137523270484680907589192322506407843723719610005592528,37783526016220892436947,2535609512847130060672430938584,37783526051405264525786,3545602941995106187784695781851,29045609021056702072276827889768925,237952582958634023889197812457198098917,3525793483219752968948070619622,309522645052775577440393706,1388518230497081077013788591812261649783276,27156904241304270871023,30830530399284500837716260341848560,30830530399284500837716258462800369,3773352469772257303688146196979,419653080121117730472568467047274398047074865556741209420250880511]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 565002600192475876071808301511216604256216878291955889032453804599872981212325960882757614531330970624831642757526076409857325141998114693176972539237060006530140810326254396865689912895122764365314001079912046719734007285482207885213242587308281476972001452081027451021685694491032481107162777329535984302024162243687257399106831179844688225730473538132448007363150330573323979543103056584047880165463054554100600222055935895965341287805290130217728090831213250364885830239402435740406010314848800861013176993371750638782516567793045592377174385803859769138022648854533500707824427344613080890407332958236344424162673148100060747988480799602018413314499392601310616578837506589178168563957399529794943476666593267608313821758756084615692108560658514239991647580945286569525998341921694647956351016437600000695689611601424975731695964028841410488812639031203189265161754916612767409754476743223793366841639037761930993163330672844660007759727010839496894033107869565711612449151190855671069977116208948439230058649329709591710787669856799020622778592676188619537183605460416272643898609994646228098703961851997202847296962238234347402783068197489739085793458936197493050754320705844999619573884339309058457819109281241680176949191634515322219020735280555704642958181353073237966947007140828651505714566969502029843224614023399279595785324245276665831157912315995691715988766643806040933851200244589754867543330205088896315352847906245836305006978813554874413118769809022331288209453009548467755474584770887915057167979382294851784265391748754108626938362661739285114232617610881395805146754059638867911559817618133294142932824687122445538033621360521675047219663233314780505813480678170879649213057304045329642314298987116421619550090365878740520655308041888541583839497754172797270693130916256094359593295423678934728067517564339746004048758100745553216927239631353298072023426634874125738927208241591294322998256362129040204125190005133323600871216672482823294831943107043177476237800655885288330925198089065521817174862011263006169274337938093553111356244432404728407384411692509978865154111174832697284596724410295402033513884043436882772325095413551042223027746113114440410194845286204012557370195996383289549003147749337199546280165154041803695017318982325119911526814354053382137614112034328727040273677275771440245311767917979041284109710370113226591836823594352079216230239113763462575784900150160580954081792575614509860631436824068902362430896443902577459604898868713195801110109829065252773590257956158391452312085556715427601793032830638874936997475562463819058585163768488870208940947631629903313083284163907295137741963786913514721655526429012270993923855312023805838875533097678865375343944650337735900973084439221442779788882276453189051691632790125195242929220711125861162043887796601623610658862802668355214923863644006063314566483366862823553834022561934714916766939358308951856495913312389264854053567277870865726612169444202333893112260870958297548530807131542563985976336077208754098326490731930717719452825677865326063658757380810631997388778718203953584209734612504479219638517014381531273433743007857008757866743208120170168029628900831734177300281415817887817097300932299720060475704841756101070344716316715459240788371615892324586999324650678679012996374496252791042728674016757604482383101009463963579707162891557)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2476109802223759511187971021316,3545613823950796195718042425862,24989840239634091834669517110909450,2535609505025602478228135156267,3723869935315031414004725881389,2931641501136716885981953989166,282916241343917505790712432,3733767402735228284338795321969,420060960070260,1377625206584826056320939964848114458827388,29371434983276348355459085185129087,264782796933714012693469824,3369068582705437319,124238924657035037933445530778989215924212600543886,20771693254502477122755375505087125,1399409259918265692885807814021342661614231,92450862571773994210866135141348891605734812981920,55543708515826834296160695384813151999692282501793,91354067310532817338011567221285623628526181325476,2505892902848324621792047930024,37931063907024174619307,170161711170597271531782439770377951916,101210364590,696978715322273226391857163640258417695409,20771406056040140319321290149993140,3723878398533908723922275441333,170161711735139033661652505464700410554,3545738344195912428440079604412,543216461093565,170160656485297881644686187541478513342,20284826341901952054494927677725375,20771703199131434919508350338865856,20771406056040140319319091126737604,1393964742534258987936692394651049270188748,99599293133,658865096222746400382963514737704817695439,37045061771524626389713,2416732202847744537838707055315,4090355797825615492788354882261,3060318349957280364977865235160,3451284597145644881976825841198097236306989464227561648505783528856293,28272977366043350758646113281292521830475354211132915739608890393983097635,295012731618618159744031524,11330156181407113200252971848566998670645566245,309517922289964942516788006,111409928999,389273023879976,2535534551182082501458357328681,4161697735454432042,3451289535868881176379717789159447613577350176735852311515827396320067,9087470332275108326302838331415366,9087519874057114649233279112321865,309522350535418326652197707,3733774664850516185190281845581,112486947662,3733781919438559667073521163088,3763604910925408868345191471953,31731876988162606308180,30830530399284500837716256315317077,696981374102783335374034364892250561452888,2416744297419774144177620949849,4017683700298619751,3733781919438559667069225147240,696981374102832885620882680437318565534572,3477194574166563693,760352079608189403468496383866318359984193172379769724,37634835091749662825343,115708173184,3369068596664081288,30830500685095894941915049104415625,30830500685095894923902849618713482,308312391085650408263981970,2525699947904505646831986744211,4288364540335078647493603498914,2525699943328902299274969947080,297430878405752606573140937,4341991255739341770,525614076337099,658865096222726593342039800743729032371150,742371224964107304865836449369409929993366234303536099,112486357988,31436801094388406164453,28485069869609223134182,3477185776999668711,28272990834491523273777725563803367017951503703071410668597318693971172351]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 66686161141371463619784052956529860382319782215980114367380679271346121060328061884822571144021492148384868111247326615117526722380936018137026055188817348880687121942105414150991633905815831085284625575409516672160865974929004076596593916399732202013470485198625624744336928244225487120075043996778368139270673307833442597330783784884233889372708420216882651437641188746074005053701176813037854437141668966914973898677040735695153198836946521900063442420288028640088498764525241473893228295849336548299173199836728587099768637504212634945715722738866344380394848295760992836217182007749358773189404698602563679751502586895395911137630361115564370725246492813211388478496522460644864497600375223813028485216600658550928419285214156672144201644487021370980449480560557696227528499091010903270936091925722285523437728511351688363176906492888110841078198418508952530483077307855853442386563840870679566377689348131107120213551831517867230442522328879531860049781596020637783108547360161704963059985218556885907638938484985088459055593794217224877804408888375712662019171643300863550193141890394301331846032249361004866002932715038293891141990723833821613537734076052318254750467240702426543882652927541458745598593618217693442456346484346960750848049536601127631559416047072924435645174026509513572031948669058189820156754541337104026439296955587003159038170058832787939597530799101063171657884416079595162430935006370630352414042205595978730683872087144729049889517834951276982808194991415194520372354958054822352053396399062247636178905236083924673898754985083650852891084864351461920852686321345036535119590878228697308337259482460983645146433373497769145053712983902167632016727580196555313476761996543617664735073490061932739800032851430275466461758830456811753768335712337575137001413686368232881496664185822142841946774183131908029842641681458870616509181219161114009731808487134473899125841474273538911289370029800667949619420433736690372043720164164574258661628934948187066068247785829045849596582510364088863483954944329460834419976379740018879436267014827078059717475456285943241124365184239042639535034217553683818835200891636962729084343846215657520153816810688111687755644482945253834216962636809524499703891116880005891555187311137771697322091766396551515164229222064125002265857931530624226009347441006879447196303408768171188656613656265869857389077780238759742442712603522913910143117235603958137163316010991787250696029280917938156328112865384801269548063995944057692449357066679048272295269402771477494966573525970221405748956352046872500344319321612436031326196118813147718754947639973807357960899210254610794238979717163417634285793592791601835536041489034253900383117382260261373594410413853354366286489924408835283100987469245483342449368689759922130370097944781979066316847496547847889404947362685634066275376913666751643902257518478892701625721734392771232169392585535489170093465425866276777738112987698093292932857671798619897149090530565952329325577547776798558625140614348812312547257511602114616355248326705817029019150290885474193919322375704)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3733767402735228284338795846666,309522645611279106643565580,90619881752352642285163365969663423334310983998495,525611391982624,309522645611279106643827747,143572851294920413806687008161421499429,309522645737445866371554344,295005647204097173703236649,15879459168676624240752039384354393350372498477,1109316390876112628080234273838,9087519874057114649279467459517489,20771693327047029283534010799823926,309513052259448690256649279,280497946928769688545795136,297428516934245611226209362,163514516882745764719829533313758600279,32765291012639431531609,28042438072833595481178,35126762484450406374492,93547390017166484225997474654301666956527407111284,18094068563609456720312966654598293,302266581576071948140879006,280497946748621297888271519,26861684331329453530272,393668919434401,309522645683396065987632291,305890849899091750149594276,2436546502197433750092363537573,2756530658900352168,309522350427276937195003050,3050464403865959064571037162667,20771663547568311732479262788132024,32765309057829366865082,11285467538842655356257430606776038338855574721,261158971188027715060702406,20771693258129254581605860367637706,26861305980577678793931,163513056390783463904783859103946284237,757338830213266662689215296080113385898741661894089938,309522645683396070820256980,4558172851124182231,297430878405752597983206616,2436553755013400604274502835418,243023460274142208930815196,92448364643264583258277389658381207432989334478061,3332778084201667824,309513495017344050518039794,29045609021056702000208238735564019,5397422868256738511929983410149545717218876661,170161711735139033661652514264283618550,1393966071762383539171636484377970086583545,37487819673485448158459,204721314463197860641601115324068830481,309513052259431098070605074,83493559571,3080135061992547499192058256660,4485992062123253014,24339961183164980600140794237689111,20771376345479197524226893251714330,170159115022168004117679893565305265499,11285467536179980158020959978836072547340131680,3525793483219680904741930704225,757359659243108339553896169351856005079154049804049762,4485992089235234147,1677079671731478863020802715933140145741161,112487013738,102820978027,696978715322273208257969869420820796480877,4288364540335078647493602975086,3783299521305050705862248570224,3763492480381408776064148610418,2476106173970254769057214930294,36896965337597374438776,25962752021863695313052502594985337,34536448719079703420283,696976717179873870962226688604103273815421,30019174585551263409874401182162302,309521907741557939702275455,279289906697023172663090560,19960188889175517412317796097072515,20528264794089861336606986535083401,102285614474,552013626416524,2525666093996663354342570270094,34683968483316572757391,93181881091957907836548401858182792016517165882776,551983294258587,560802203245996,212796772684542991620971956,302263924956694953518243253,301056769502021257664273851,15118215565420306770390597856076413233307663241390371286015628421592139923396894825960,127329927430030582104644739707487012850779784103960452938345559856028936048115026936897023]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 35386517125056518787248522095917125906471760186031632328817928215546029925924102940846206584366116636203915448589757145546294490843120965878231757045120228694932307738344046259543171294955562067269496771357822832083801316938004467207190495270339028953584312681017631513153174881850263904731712757568021916211064053028765207356702067513877747008949405770780601288469742025294265443638493595484019999079560175797162792601299132820171997079167968171222713566313036766135685679208197685231942428570406341821398392654285622994154498525635341520680180771297421831231512883465147460794496208763965255882982059922732603309847602203365963781290306838406897693354721153108002650389488750771947459197602647938826186059924003811961379730337343460765618344862400058718994980681304675038766293096058867177104176532912151619749606052834644301771611587306877392094136992602932923687320055718175340752602949315328123504935058213777538044612544557569962569795225527175016252895307896562435342226018348774201828239493923531998360775579985540847150909385683801393836370201663948687647270973880656371470220291407833651508642788527092283139926588491820198010961403471436956718164686818744834689519226563241457451006821960688313647678829500342392754427064932737688114785740488588761419426705358641190358154508930279777091057782670229720708456325845893943463393322936276852416705775442013031402062006423009678870402559198146549516492103898050572781339814092965755474962683263866620241300311387086050828592737339146860867107970646419276339587105804371525377350012132631919591715586571328202667841126956975819370751304418742083343294367485820610398029581412126471487987069282828362594611404307677173952077890366615961936692086566661384652457805952814019405945466640257305960583528580782255197502741845282612266200768412618860265010668531894702674865167348506377214382756388783350010960766811134247271309446791235444728259596519030647363407400310856656473624012965271066387863223908192394037438871364052449560489553676291771562099478334113876394733901550532349737306481993853542844132670891209025054471258702232785874057468176055453313087365494874380724562922421092859784861621904040377031797641568651802527621283370758900493862737985997195195177692706697560519064685145625753763857144893652583133588690018013911264921790601618593296572015674158932656608983678209130083641156819279320414602159365034615181319335707008519829735332543646474772967662437515561627802534673213514640130901777753174443996949478152868156240539948196672065513014781858284527314505275106165646904617054478832738484777147763127767245351263825750062380191668705137278296406081959650363007784646140719404592410825856596790871020663408407113188255784639748378384052345467676958365390996123281279302694177993731017244071247543360119947455057114543377733856133310597695309965760914610267992514955321143808649681404773736648669987413439148898534842910560390528453156214113413812191035273047845429638761134780366804983325141804907436325782348183576276228005004031043954629791428160895713076317275453350035363580418502959438283764683509958485359838079859940629652784312819262373595262359549)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1355805258659180526392035389601483473198625,308312390509119294735064611,2466271570397493978259209199233,3945494161643085442,499230627405503,3945617310974353088,2738375498203307791,90986550762847088888099300171332965321621399052178,302259202175828147773611924,20284687640629609219349619707813783,477228047835034,547623097016220,631625224633317973171051116414002421964706,2466199026878494892778963312552,90986907591109800840932682108170302193344931864491,165508845783011474052212215989414830003,37635916100797646774196,170161711735169264629589194559416737719,113560756152,748378730789848953780543787502205438670696678178889677,228897800892995375375911629114973995166435493220354676852826635710513193852927]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 23008718583811212459733287275632754058412038366087868018002891851984572946333951445198855147830490565245450581101034790463781241240570900486238947314678530913045585065477813750502033681851273846699469821500194390038392371805552750286678045177866215681758400182586922326010055360106733578584590799811490653765327092167630039592562303478436492669782684129549858316160661704072788729167029815832384910553448531267517400698373970877470288340497642583224929613221949542765932065659424456844805017842131952864021872361763304899685108710708295413582950313692026716266383173103780838678388824189929974161005691914506056967185992434487959890663923404519040429988759119644913918001071755741789643741214158757507385064188245871287395248578336200261704451951354050353460113595446473275864692713717718206177181225245692637945215887837619161851050157387804913336281459608518072901769146323731778621132361117302931368445811230271903285116878532440093218002025070178099518101825055456937996579840505830469418721358733204088328623192417756291946153799329170991819557972636613997718436279259439055028120671897862879285975978476719184114724421342663301240797662300516889598839875042742057699612546928782515495529343441827068808800167774616511512143833182198140791264531994697631860608023618874904462639816115670347555843062738591876136560933295794815663715169114391248810424145132093822889276327283112179163969078695346880045336211720141853426788788022622755784480139064407382220224741547778595260912307244870087359487705412601341319432098419469182180888981215799844211482277099085421227943024894863471811978943620403319181046397480319926896524256229835863888540639493070702051566441978207748870830902249449063176082027315342877302370720459355116942676591631190573782915250200256063106244575193543135912023912559726174134478178290721438509221097700384673650004490213155734729269545955732927820753022614361601298956701121538118859891221988908437930628299693656665833057587711286070850411595402955749188368104083630218809493718737532124603137501940924370306571568221088779309580105873201792763672953201682283274463558469950244208595918377137915917212322869890346694156402664249273302045854952763717874966340754774798788839913643281483570254981121789518352972450463685037368400117940442620996959688899605008991690402110614498229672918115192675333525266149633093271668034342011695275251524605629033405160963871562753587813574870472757512638836687210207147281780105020805481165884780715710330514814569007867077253003704003527057196153970333253091751843658709252619270534836591707369982081093741348898964946980796689774318778906299498916897991381795782522207961632946307235711976525653705566883534155737174264014001257883699266207988150249609161850926619893100577805325673645386736104523542288746899776515556807096563626131869544843244982194728991471922949036677110291358335901693)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6106004060973001540987366423318430125960844353290730643582,2476175090564203125058901188741,29370187000672274981851931969134727,566723779500562404487978239822757609662163190452667186209550656825961243314275190029594631694264931852437,30830530399284500837753645079896277,30830530401702795198825279295758551,268413411801764535808565521,3525799529029460675010841682242,2416743088346128340199023387002,3289467313836215772134971793980715824552724743416487043430487398719884,3801394362704339341,401540076000032160818447470615045533637623206640574551884057977230,305894244460654364786041233,3723878398533872666537954615698,19148783571141401576415857472315797,37783490022612003594646,309522645683371896060453271,696979380179679841139998367530663976444313,6277859084083144929165261710928249226297921696735444246941,4594197233455538591,20771564548633681378251501148053925,93547390213184410529729623748161496192080719815078,93547167260164314977869343948278128226771839918503,37635915977627376755116,1377620548850095234133417353613191765336494,5554170313425227856811615791365874220582740550597688198930121349833144,36750238127716932395450,51428221703603322735633437827637235621588152051653422040916449,170161711725198035908406958902329647612,2505891697021846266114703303167]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 361782902886911508559685264323845585667782529912094099897756422499967002845926180536686442002171897178537140462007595746345018373949591828784527291803383124592244719360344487218000149669532609646279124030878286345571998691855770182016182045363558790786567713306556254112102544371683427262439814430028160540794496129445171604570630514117192367043521475074693705137448081159480452262132482462768743330541774229246671029613559032218651230391697394876337402946464309689018499114273142566636529080526556748413945701241415933182382844387254873355963863264427409085432329035636580118391762082592751717917504319495717237711071215518026437282275885280628898607759412376679922567464202248481111099477781717942482038183340206193032767086678030100241083175585641937418693960432938983574340580841406917443376712589827467485886761890965221622704461193917151015705169099620764325794083775420257642947488051877447101340810992396974175676772031745294037959845343130710605845438639786199444963240337378238543301831371788536726275581743571071441447938515643654637142025700154435098671218775396097973069596479978585816956449149320030708472979982029696352161138806722250624853916982044208589127543583197525288268650666476569540252847522133995882614088733538761854888128463926830590480695976928187096645240101906391461074320838918129876414092766315758345426046376759673143893295754866568468317671603140410853507028432693566783272615610001969437000723706766054057680127703782278689028576047852368408544263169476593426003655102314298291685282255061489724829455003505706208609909949880076623788902913728743700578994604729598128081416240096556138894572475219347555613801965856483987570448115476335690552514395639890539084501638880935908814555345395690209777323534075231959071246390642032399697851701066882475643794167892526652127048484751492581246726081242055032036655087441085279756758444595749673829494458311188599547846958125564880313290136940434999886898071750439511809056839743690785383555924519145578099463349771289199711836915337395222743539886103726724186897174607925921104037898566245228016417074337760708042512337681765413935938045917661697835766864551046862042226868179770799062881222301172945776025193183661104556589540497389146507432327431551495892034089763831179247649792610754028845361438641299768650170553405561344518835476320363309762936039785135174585933019337447516695406369335082973703303804290174756400083395307618199286182259675351882204422635935012895826206543921122514279278465631533287730128581430014315382581247914555496782095386311762417143567449942323009396699168841985567890310609040254379015841697737137766981206345327118169309125770106386162961385653823208411844154996458138144829225001941487059099777080005197793571075104530390788570521520427326736155241784884239898757939155898440412422894427273478595837250989375089630722064429717510889152509)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29045668442178144994629058490049024,4486062439456842383,36749823435862002279057,309521760131561170314994323,3367460469805146355487904244372,547623095968405,745380821095596712766393408207460835867501739457061539,93547390322061475664214591369540973384872271717039,3343283533351752136275550832470077261062283343108991944210688504668952,1328608593064991703392811674775628544549737,279293596153924303213863786,61873392563055205898646850640946049063320033008590070372803439,2416744297272200191594118554480,4305958076245025649,93547390017162493377072695984929257994236692702076,3477185772704244605,6277859074215288186250166313352302808266146052768806118309,20771693327044076849694904331543465,2476109802223759500195539100587,8544983083797575591344231073531545212434523806294604049942721969307110811622692422644371036972008,1043088257840933192420424067599171592625138411244539642491856092285769272574783689033276597247]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2457817646540277611217969529927930836231783216670912366746961052846612375314120608535309996740996940515883198665934866010533421252500953603375744796980872356207204452879800036331971483779966662211070559204490737775661905434755332228809592367370072462577798022862734496036024401991974072124472104019833395206724463739799870554177848379773859187295827257734402530998215430430253756354055847451642106605368436463158625097754024200057179207375836718701673772776927633155057729185392289146316721022892259374672523681130405348529745149105017542349432996424729148083019734998744426962851087104698793548533336927880569232972639112337499964975622173615003584087335727888439084648129026282336637809350849382355125148913368421919741331673281899018407622670316478236346303919529065389743433011502378642117285714943971775585473488886695526684332592057225809752362600026582886415270820054300684702864950778558878692522145145648304890414118330890770789746405994467619736552948014458390111881394995624658611343888574054046620046548129009776042554180290142292327061584234360220052341139465385759900220080159133238618569231785632177113545391010906542080699119750879077102090169903132100184908534520868030027018675789557346272307501641871835072291632197673284620468088508363692958281694265622020798875957691158242614707967623569839362311997841752557090619082675593048553589060045764745377846408297139654145369556130796254968367017875153492368515636251452668340937108518862476804583459101242282332116603936117168309376074145055819440316225919778151566862341944457922229941190635653595409768450359184024093551491193389516987918653575738239166815358714513641476471117773052785248239228697894671035716247689110107915457260118712793293243202323038363922835278925256385726977655476271272676639258786375546611473756777987338796700369819251939667279110360189332059644376500391619006564921540474925216672654687243952957193548289949987208023071037734807968932159850407941913889732639998179779142767923134938544362317956981534640600296334228903275992450899394162441943913474561445997994064390090196434153320613911106433475000937530791659828833363160556518720605525366834869219187766460509251880202821482407980371908286657399027410817493199772149761005409322272378383489143591635411117375532537041388062638721424920425721327583841772752237225064957046592330767902168458577636651923451875465268553683388086771104251079555087973640213755735724658271498487036945843880110644500634611199867414667784811307012745071843051334667089242007274730967245366661296287639449403976564325660057140027280159083778692925056675666307091024596878950644429216657375067158581019570864872422113788991860189233188755337071402979257620924970691181512289717469015900766378682221335957992387185341081078321979705139442346163055327508297545101221029264450505795868436669121120484929972718839307010011813593503074)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [163513299779702334502341846748961088740,11419359132951565857672951664470892694790382839,302266581756215933235700984,166173459780900311410013872328320656634,416362875505457184965156284742329386914600742613607748982153323777,280504883805369090887066882,287758586387105641174181124,3289467314639758363033183111267921720634992294886602930546916069385477,4269790716600919302,67236212388796002448579178283105525177158678488329,6204119697107080609653703185087656978685478292715838809362,20528175640647991043404181793940755,255111390304730586752525591,19797810805165366242174784928130328,11330139849847424168029233195932877995197539616,508511733611342689872181972084706525564451287446557539414397855057,401540879616191821168116350500493311805321007874626264974918329777,27941558642921741782401154124684861867117048811355106869970005192485021183]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 16321892084781971306318269988192439663051370935352134778507982837063140585190421640823008926846976038480417884565651280892288111451972772459377900283531234798799670959718494448895891817298434385616765810983371690442921746634124498740298216895116514507558923551636215993618797357138750376593170558229554875672191239396752265106619096979781737317644508348085858243214202386558040499951912805964942688917289616137520698176520015931529680050371696833274702447846935492776339667605502232291204492768423831173656509467477512589698917018878934307191436673063772179562221568037668666748562941759544081371091703385659917629684795816182209461598942620124040802224494198837752098929288010665037548473757729987436882595120972900541104597465379663338126819623794152283261535017875030373694321297412961979485410107659517724053808716468334741055561506158827583406355385629542953799970597155512458067942050882788178357728957253641210393934415868049435708279527634217103349112547897810141002545535969957165796229876077982578060362131823520196661622960940072444812089606326950360328184875148455103774598539419587223798246148254323814180719494334806408820281042400151161371638440886825567476556263551820564176736323739746860168760272464617837994989411501547912937830589751725494112404813404671790832563274204565327161175702077609606679197071594732498973428394136600913869702275508995908279358138064377896698141587689993341671004715825235353396754910145898824924418871991439654651943141414781187297114282521433946769846185236530742959868479713139284638145612615879182435813646704016859990070025474487823586655846660841513643875429834918409305218490739868001143180448052309506324208107773725684557708972657696953115229984014953728295572540890161520424511422049697374444357478633293458686879574050595943158254735092485288299188291641156755051991912847436704935124434410725466109901964251891764568299468571251579234592683396369992440529561910846308289934748213510296281097066584357830790222555588428156997452651804383345757680859697973656037666322245737136244296455679636458949343762028044912789399182780532738745730881132964636693638847114294266614786787377919783366825788248613584827987270758494125325602911857850602780397357342565216728501616320783724730022454752517860890085067419228399196055277347855558609613591241987797602408532404751367576856543355353017158677218403469348711007044597035390511405956552130734120177018507603102691059872823870808420828337351460926799079520334672290713179391761778281771928207486070998760711006079717706530725432530167269031326123487120997774703244468019758490046140384734821639833094105447976880197793599797964475203464455025733819403536735382986301459439860176809884615173955992076888796979777384107087659122156868743730293582070529769302403308445051350517873073202649907408)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [50824835131666366213973120388908592434553290523915478010603130,757357464582068417914132185691522434317568636246468273,295010370129103371549583041,89161056416842912440032169386933530720605177161412,3289467314639831931799706859922188627924387885560796715055572375742232,20284539115630631654817051710465839,285334240503034159461443489,5787337779943092292429278167093292489270271858551527745450,70273874376044981008800186559073305458351645120729552669441801254641332655453848698075121046476728319]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 670077006808809919027338892448557362088505489300516868768482840889331252035932554853460377386469305954054194489228340764894101422501078018994980205732412842333678989161749954130060574908316524898182978540471064835863534493728825942610970239979189467734768215632381438983640104587387887336406359960907473083923483043740711845370252194736338620895379361998361691062843374047418042923253794198767899814801084398929656070098151284196051894037039643650223333999797567565382292532320292016996674221485068278576795876394239580800979397667567547914444190011695511923600489544787529015565689714248901318074812279708614019719697073715065916137478788407720580244034199392989043519759104490617348778816293581194382142104813024501349787324402118701170633867152499912019572352114978971576171405328012115363802142115107013955268714566981338368314314819306222681608498244660040124625810606618939271922109870946303156471155319280818479370697647694485842984987865784970908708903645584950086699021913953705188029781785834468706351843029084976747012761830274817529254361111555902879627575961643214884070371529975017558463664239120641651211324704110639505333709764187957077803274710587256624188459418360403668594970133071485536465109301312748532214902951206269962869132691268219811759964893391672552981842566697944840528340078157223167803635513701877750123037045531695280227491843672176057880148009101889854453939648389108439706693483917333518766990706256525589958697174125597074395765533203413804683482108265212459976380193266303554439852746107155445206299756805106171698791049128449121730860267452526608525644109318733120938997953730939714609768202762582805681506884960290583862703377921260044517929976810201840147387474682699092159579186596180891306733632078673584027385781038915614895985863125194611160839636972223996611529770079012189546725961343639867223272701255017457504372758193757238861937617408013643319579497135592939552084916501853054030329875172278154751597733403447640699052882803579524014577468986591939327454550682527569750159119571066530591373950789257270536482278303829748759935217083717661897459519589504260657856819194978756748680191469242584036716366579155025674466748139230800502648396874667944245001063598392060869088057719036772867729771378893865397119433112819136455377573179208462500864221049557786782725084016579339375262947861411183006475064832554393822014046646294814409174263904724927093034560998510956607117621596832904617884334180514255412274390624649883385492121279536468154684493648569720714405493531385405942662552321021223676795704069321715475408384368817824367881938020622324685094933980666571259135329913634701531699166964722547615280697866447359099314068023048572683442424936572662228486605051297862987584584)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [297430878297534249156421648,11285227974737402068479822040366183304907368568,757351984263269526238292202907574123056754805368072362,92450906977217873827433791839316356621764953811158,29046688515652914812053868636317919,6228810256079591262602577222299411855252805479567363156260,11285227964103578102200495057135726822664612221,3367337155682124784364033812872,24989077542822274594695097619360138,1450495453107874905501040501472258679123902753401685177982159389697532360063241274474491718137,11285527470413972325483586870712430176760965631]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 535909752550048567319933519231267192441218086416731374152732563875826948995130733265174241392437918262458495800536243518962576685650883474586360683139730674603027103598671078848395795855548623177863135644632707605574245257309656013844508110932958840735778398336484785786487743042084922666508552003337569661984087602301469869302982631811002112933771057301115060403360090323636320513034128566505346936186072125398789585920529827295516592942062780649861375699835856596422232978936946043233219766578838818467801236982667127943369793331295326450743635342848506599079630572651946480165719593233169161485143371151808509643105487375464908805498268450914038493460697704004315638978406159063697402977041312601659952812573038973374254091062502757201893914752556847184138758980946840800566045212580488659344257097321074470535874526302997416131397035650797835296448405256385474785614562730383437622798142332000937874596086093487960348538125275780924311533174281976811870913197921197731161063746861249926767993748606004904704739060800349828971593282785448149942249728548146553625756637875946669298241011807059605897385451306282589209226061817154060573884279486800618472491074947924900624718791890772371448902589807293518051045295819452644384881440331160581298077611061256881846612440275484203469291282669934022103838208128560436448901781907160936852330774142560435410817268917578154504100254956938950537924138533750988315374739953155658058733792524543835185171573433311169930089266865471752659442298870455360448915306803086740681849769663090321067358916119791913129528541293148610886846225928060093793642165479900652340657839384106214699261969744188588269081712583284542575422161599168265281699884567429823081149066045762616259895563585228475048018797405498832138430457774105259587256534385438356718183871151438132580265701033946961478008271695616208663417587203623907732543842335128454397829812095106813547356829204602560215808782546958747123647394365497213319968372788050960123228666408296094894457127082842716617535916971844617944557779955883802737154582509073278226793422563376869846876745648569691841943664082269428217493095797581267121454472280858750665554935185699163188349846301072158450775232725518979309020604325979435877516214752322119627274886477345545467670471182048349813421618011190919416697693524727917282080333050436940435938000359206389839673702850343480441338853213605450912355936608016886342894524007525991507031824284009900864602522125454987947967573287021715348419041614628619948204402625282231891623540972239486692812054444519528141785189565766745159739387874117418619121369676462056925815134906300809389788417799762346886558736911427870377984568555396355156702462727706958282748733565806816903649830526204584771755104)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1377591303886809206663908874931603728411638,24989077512599129068293972283927543,3070215825937757376390993587192,23041718632864447039367595415972857,4485992062660520955,92450996152976081354748152534793354815280205704188,1393964742453327452574239092429403242245119]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 10107959481674243177524068498441275154301923861844218522486273012979518078585045866946515899555331563239173529735577417659610604724497421139454842050682163236116501549829045211291787647538273695373757319069747054134010188115400705207560874052959319136522872404665068285808197307035995098988608646537035363724680567030995857791137660817735332761623540721548029896392147140797055345855042154242551054220043181472927205233403029054257804598162940538901955834494394052165267723050347473715857825179550576121741543434390652418329782409062650851792114180189646764283292554959534457866788348482505195872499351289768565959857945567873083494204855226357263641609267041138642785069199146338206872278423100495403428274949627873118419187200813089756512357223007573294676876277411098757346932148044121985232601291403795290673090889755804089003719872141597885931458278373614976780730634229657701938606474290047905835517232495014483040438484148334850146798216609528559435321501845795693887607947367182777386683626521708830395800349879710835733328135606329325478645656612924375912368492642669073326992505170111130130166392658177454741810726555433773188113298645894437084558953215330085675781695930245540772728267436787744747760521582490882638797968759224230545868082080272209571582082526840297775682566761902354157234439044109565169866547282596036895339152373026357338042815392736382285627267725487093744203216610921849165378867056430801356143593516686198504221871665545478139926315154018288051808072880363554399943602825131127323125682710917865959444417568707051023357671168576941513476218648919397010244622687168368950179627220472725069303963725316082369273279575810940074679446231223509343986174573590454821128853236060633800055748514156604461036828741136056544653179623921857989441386161840962258556251178288376718341787813077622337938168932108931893833536363912556801777228633081175361312870784760930717568857293275750060274900756341989743891343372054617574870978741597925013132220951175461906805763581781508960867144755046324229236369591249184788677071368854503406994232177107516760616377342438885748026291402472026672022635720751642397231488969655815290211852864752543271336631101450265726779638277665449616054606387434631301696090112998214604085996839164860914867863981632451211373059893217328576971856311132294438862442610348656989780116914328251505555455637953558151897544539812837234028164692060984201308870130080872083611407977810698009739829322018755010279692935865118872144704055491822323709965949329707859946890535498803256374620804559978250502327423519931751591799735588905167102408598318803095576422102988200841380089897504775930358732534686707179317071875170910598192735851777786581780081251713931532079783214080396751230899154934778366637866256384)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20771693327047029139418804737715206,228897801176155453139850609620624394606362393652800587978742336898695422716956,20771653705707346338470061759671326,309522645737406291196587040,4152248146803483372593812768232584441070503465671578675096473999911975,170161873994442458505015513127258500138,24989166711986083212767897655880748,102285093933,270832001112411450280684592,267202713473161289217780788,270831999689199201240919096,3981659311526521913,3981615318176508986,4414013658962209851,3981454773641161790,4269898481625082943,4630221644776746048,4053725682061683778,3981632903651667012,3981646104502086725,538793986894919,270832001112411451891297354,180151495297674999057132621,223669134248026608568675410,223669134248022210522164311,310729355677684741332577371,228505427822291087000513632,223669134248026611790425189,23762252784846697704553,3404994012746755180,393640733715565,3404862071351422064,551988125052017,18301314023674074606707,302259497341730101502028917,420030623591542,3404994012746493047,302259202013680962824383608,393664624667769,4630186451814722682,4630221636186811515,290177175409486957804694654,199496669594750504970529921,290177173986309891526405253,309521907705524744099867782,309521907705456574378945671,309521907705489559727778952,309521317409670403855232137,37782823437078512807050,309521317409705596817255563,309521317193497621741448332,309521317409637418506398861,37783111678449780796558,309521317409705588227320975,309521316328595364502580370,309521907309106805178379412,24647768764693959978135,223660869926533203548220572,23319405004415965113502,261155133526670053709982879,2436547708023749857408210185377,297428516826132819005353122,297427631382417280946875555,32765309020433084525732,297428516934219210062245029,2684468656881675431,2684468648290823337,2684468656880757931,2684468648290823341,464033369697454,2792555049549376687,538793986370737,538787543919794,93542751086447591269434551625558920922852628540597,309521907705524752689802422,302267467199971058545208503,499230627212472,499206736456890,4089714909279235259,499205662715069,499222037277886,499222037343423,499230627278016,499206736522434,4089706112112340163,499222037474500,4269911670932188357,33501971603159333481672,4197854075283451081,4197854083873385674,18418309811444052360123961214020818,19798008888871312018718887296773332,297431763849446150641560789,268413411711419864377470166,302264220284761723036839127,302264220104600132871072984,33060546916242464484569,23319477062019666848987,4017696893364415708,2864630251074170077,2864630235773349087,3405097392878202080,32911783980348633689314,2900667821904899300,2864621438606453990,2864621430015536360,2864621438605470954,4053730089504812267,4053593750060936428,4053593750059625709,4053730089503501550,2864621454982065391,35420937519715295997170,24647768764706844880117,35422054412444897750264,35420937519720664706299,35422054412439528910077,25238064575066624404736,24647768764706845338883,4269801719767379204,4269858894374055173,3080695257157217542,3080820601482784008,3080809606366506249,3080809619251866891,3080820628326788365,3080829409655303439,3080820614368144657,4305887691393019154,2436495720376169349639012363540,302259497341483809823370517,302259497341747719458073878,302259497161586142177209623,4629977527157009689,4629977526081432858,543192570932507,4630230415368400157,4630230415368269087,4630230415366434081,4630195230994345251,543192569818405,4630195230996180263,4053730080645262633,551988664085803,4630195230996311341,551988663495983,551988662971697,4053730080645131571,37783435950801519586613,309521907741557948292214070,420047266590008,543192570342714,543192568769851,420047266458941,420047266786623,309521317301597208548683072,302267762383909433500446017,199496669594856058086796612,3675247393647799621,2540320472987249991,19797553283410211893474991456005448,246650385541165439238974793,246650385541165439238450506,3675383749735198027,3675383749734673740,3621327334833532238,4269845698623712591,3621327360335424848,3549265342749093202,3621327360334900563,3549129003307248981,4269924872050847062,20852743715534617953216578630987098,295012731618479604097101148,4630230413755821406,4630230414831398240,4341991236141722977,4341982445419244899,4341982440048569701,4341982445417278823,4341991242584173928,4341991237752335722,4341991237754170732,4341991242586008942,4341991242586205552,4341982445419310450,4341982440587406708,295012731510465797989477749,295012731618552189046369654,285340734657738405886176631,3008628865952394618,3008752011254705533,3008763006370983295,3333031001673379200,3008752024140066179,3008752024139607429,3008763034288729479,3008763019256343945,4197792503169232266,4197744124655578507,3188915817355160972,3603181003516718477,285334240503047353600978318,285334240394947768404553103,290177175409486957806529938,290177175409486956194082197,290177175409447373775482264,229723652944902799149247897,309513052187373504032681370,309513052259448694551621019,280497946928765282983095708,280496766157000580476972445,3909313615106944415,1125515575128841728958130602754943214031549902330047904,290176585041610207894220195,19473351565021291510603353076968870,3603317359604116903,4341995649760177577,4305940475467214250,4305788717898083756,4341995641169456558,4341995649759391152,4341995641169587634,4305962466773642675,4305718349153906102,4305878894226124215,4305788723266923962,4305788723266792893,4630226043360193982,297423793991231611942415807,297422908439403290253012416,162181556497696453617683797966828350914,37044485240390422310339,37044485240386127343044,297423793991231607647448517,28042366006442390662598,222468326815498380091076039,551988126100937,551978998246859,229723652836627264711306701,3981632903651864015,3981632894524861905,464018068876755,3801484528832032212,4053725682061880790,4053725672934878680,4053730070981455322,3693398124621802972,4017560536474136029,2545494895878692849612030160355,4017487968706702822,3603181003517242855,4053593724558257641,3332927624226024940,4630116081994837485,4341859285082582511,3332804472480738801,2535604668584400202544489115123,3332804476238835190,3404862071351160313,538792911580667,538793985322493,3332927621542063614,2756530662119452159]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 248207204650433199905886750483342434452315519839646358072640191124566980675490095452337197806597731607333590408113968872539804353427195225126486609647218703670055694510680101207358044230392329162696741287886109810972577524926798851164869761910050345250601084715618781355641316975398405740156977555055415539781071029120811674931399883712693782960816000175696582370444510421971557669530948986697339961127527215868633855916314470433888897637402135965523612285939367605551678962275005921295151654304060531960885280538801417407071622729843734293183293231121808027901084127130000680422748199252249815810885389860347490761559022851529853626108787020930888299091671429348908507560265021734622794763439242119397225804509925338767718867298091682206364280283639483388215445483324876973727518602213344324491536564410287948107635744255255335456489657341079099127991898460715432132848160797992030390953282621210123887027757278277921846214571625571570490014412679967437906069019705619433102973959627987875684513195653596069843780367707202663709553431644940156734783525504345014247664248975140743581187479024969724115659296230554041184420241290162804537843983587997850743667396592916486635068927048318617084539007144756335522754260449296744907429196937457191340387392734648516102321094752130167645080574836382997876702086749786709635111258592691467319078565350194283589745602860345857365799072134297189485202966870098230084376601419632069803793849379002116593586811197110134431625627045235528359955106167121903005349467613433058962317905905683559335287120289399951148328684416443561034837842620302789412151580320312881295584717004047562705072920186271936101338598773763760254948008803041465690927891991455751390404037203780661066959846486627670495784502474907790244786029853902006605039657882619310187419250446429015676625333121804597134966345210248401421353931906678795612943974177643233911935077091507447306460536193912278173244423409472096098504227414654045312912208406002852244030431703367761506139272787817030096095123424600954944453029783692087042050491772234832438655976321499341336748098104437489896559522494270859446971330899648689549969776874922550341167175288757666882030676530856266074637779633044437994281225777333359181897772313866375815075437230785882530016467926608233901375076262005466930444362804726783041297517116223575146022967153065159349168240205139755861422584346854669707028762615521795657514494299475150662324310726034319138361021350317833825231773431634500849490258896887991989958712624121446329590603063931360593787229465746637252094447007614552916630338949553697708249516407823830569188412792538661505851693048836708733910442004609924108667961704296163278747178170282541217159128355803495576747071125337397490272944866355396433560444325775555123599155208537343237756584818596430225957068939811444529084540724076497258187963020121530038561716227422869386203453933349253653720624969187390229386681108560130531050946524477935128211552064263079029224564975458657958398285260308454627196722800652842527940615797269309187102405749675137991564676816378529450930194522012287497812710503232559728695447241481482524856309331964550652495218570583925217750093821514815155786986558294757310211363896737885385883306585550388886054700019979635855376015468645506656934875740898900104426830472274145035584580223684036636237519430072703493738427166513972659023614486963014223057202917841037762011540906053961818643730650641383665846519323692140850806317611395196688737309304718971507061003386274478648658652978233966446713036780002113938641523457480757898505293211545195083498208552577862832658543428858373565525740005018120884725227431276092196707958929861808081197739515661309069587418130538562653144162220800432907602558116246476104121420043709426247088772787944466456244084012871342521836936607260989869005821)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2684437861965245952,538783247904258,2684330109825723909,538787542871559,3332804475701964298,3332927621004275213,3332782485469408784,2972595670350048786,3332927621004799507,3332804475702488598,3404994011135880729,3404862069740547612,3404848875601014303,28632319499235529207329,2684437870556098083,3333026603089931812,3405128177592970789,3188895993665170984,4269685154086530601,4269863279802068523,4269685152475917870,2972595670350179889,229723652836662449083395636,4269801718156766773,3188924613448314422,3188895999034011192,1862074615119720486289987219004,2972668251002515006,4269645570057317953,4269863273359617603,2972734221700181573,4341859285082713671,2972595668202565193,2972490115086298700,3188689285479149135,285332469507516692287598160,551988126625362,4269685154088365653,4269863274972065367,4269863279804100185,551983293214299,4269863274970230365,302266286428166768788057694,4630252435397291615,4630195229383732833,4630195230459309667,4630177654647828068,4630243633935429221,2720363305428069992,3332927621541670507,543190958157420,3332927624226483823,543181831351921,3332782482248183412,393639659974261,3332804476239752824,3332782485469933179,26270001170362353856127,393664624537216,2720497445846658690,2720497454437576324,393640733781638,543186126319240,3332804476239359626,420030623461004,297423793883118828311490189,3441097576556474000,3332995813542211217,3332995816763436690,2900650252535869075,2720497454436593301,4017688096197521046,180151495297745374243892889,180151495297745367801310876,538793987550878,538792913153696,4630239227298983585,36159041524852363832994,538792912629411,34977260665727725252260,166173459780838644827983340874799656616,2684437861965246122,3224940212033040043,4053716875229277869,4053716884894985903,4053716884894920369,4053716875766148787,4053716875768114869,393668919504566,393668919635639,393640733781688,3333057389415509689,464016995135162,464033369763515,464046254665404,464046254599869,1399404606646546504401513669888231539945170,464018068942548,3801475731665137365,464046254796502,4630243638230396631,4630243625345494744,543186127367897,543190959730395,543190959206108,2972734221700443870,2972734208815148768,2972734221700050658,4017674914942889699,4017648513778921188,33060582938434899652326,33059466045701002931944,3909388382434504427,3909566512447041261,3909388382436470510,3909313615106944753,3621331733416980210,3909566503320170228,4630120480041348853,310729357425085795874418424,2468265076630236922,2684437870555180796,2972668251002384126,2972668238117482240,2972668238117613314,2972668251002777348,3657351735416794886,3693384954373353223,3693384954372828936,3585294140304994057,3621331758381477642,3621331758382001931,4197796888597245709,4197618762344836880,290176585041570624938749715,4197722126369959700,4197618762881707798,4630212847609851671,4197832090420260632,4197796888599211802,4197796888599277340,4197796883767373598,3333057393710477087,3405128181887938336,2297817413343613631101566398242,297429992853889096216686371,287752387290181798286274340,297430878297604634275163941,297430878405691025332055846,3188915809838968615,3909388381897633576,3909478559299415849,3909566502781333291,3909531335857549100,3332927617783050030,3909566512445009712,3909566512446975794,3405110588628545331,3405128180814589748,4630107283754331957,3333052994590617398,4197618762883673912,3332927621541146427,3332927624225500990,3332927624226418497,4630212839019917122,273241440297825318705835845,19797929655872503819723293088952135,1238017419540891642218832244555,24499978430414692036430,200705153016839109544193873,1361292982525214571979941085162141840453459,1361291652729142953475165527324097362210647,162184964378309493100609975650167304026,11151407182622625507667116490458268369085706079,309521907308966056950574945,309513052259184775252422499,229723062036479717364346726,302259497341694917129940840,30507289400954952147174474691391338,34388766627288317177708,33501971603159334399855,22138362821424872435570,22138254743830445436790,25963376011343783764992455565389687,36896262505542622785402,26271226347392419573628,138853539311969029122829371143607828352345989623678,16949600934240587187717700550112375668002959232,2535482557924872072731292905349,24989800474418070210788005243400071,237952582909043873633280872766581813129,15416493360085563678425631231192971,15416493360085563678317877480796046,31141076592101200375697,309521021757150937992015764,2416686261008466443715965366168,20284826277819141734241495777161116,2416744297419719823870529908639,16949965714275170492105680112957785546435768226,3404862071351160740,54446333288200537830404057926992658775832802340774,19473411058685072660197194968870825,1137468463950213633782085540954064596126562461124833197,309517922199866557123801006,297429107121780425292918705,2476177507677305785915333554101,138857821055047147002413091025722924555430454243256,29074987313809031049145,309521906732505308943036348,562767652744981765716285953089681146018781604229132222,22137642267475262975938,22138362843415642255302,2476141237542020718676136308680,309521316436785116633444298,309513051142424025704902606,37782354875775055507409,37782354875779350474708,162185288837445656713812928911064575957,162185288936480853510603081779334393815,309521316436767524447399897,37782318842584285458396,19798008888867769306870518056890335,222464489172058329090502626,162184964378315537728825239904514781158,138853539311969029122829371143755402304935666036712,19797721643255554434837840154341355,23319386809697280733167,309503605688750392827588596,2535598623363961233236098166776,34978719988140865662969,20771406049994920456817099624198141,37045061771507175993342,29371276517264860672659522177019903]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 380971938552762895224332429236706236589841173195590735281529017433588191981007498744544145247823118486382588048069801006606123141579714256108612654250150644741377088745748222766634811129870197458939130380017731821440665528657916225163891213179754344746431529737068778173646676059286631788970148181794470899495897863854055211740924128672659519931140951259266048570183629116422841855997541160512038143305102294469240050968278522571286196789996254874893207444858364618241351064718571548769900556953308654681505153164116610876553045786092902848966867579680323896100067194137774406690273961484142653630296415908964337345314139966223559299733710051934703623292301929295808021364229578538128347663038096429583801820264598006265234109552001148957902789799091797079768695883607125164907228395327664499986299687207318390867326239486220131689893245983024359985939616905564621570086596047609490980392172122348241375076590699684575172111321924202690111951301640499232928989909561395161500752751895655825399463364899994002704606347619386159362629334705317325262883732501432028631862406890225119308245437596468646761683736051624849373532450691718577872393424558941740175002649713877765963153899595326989072990038917995749963482012408705534952147022106355094164606046226706185000729768624648234209064447501181927488318128794513661352971710550495067539008811292655247025886780410499754691679983137963491034015687245922566824602088924722360077357997516074858150090040407583295739829708646709188124568664364110131314849181347305469033718325263441676000504851789619733448618542441350131843603932895844235310425141117168911020906144804003744704680172527925426535690787134780396140351618841420399006213448800338224272054524562672839153865129041136396415167888601839970510768773580931078369846237483561097625159516177265792999236678207594508169157147635469111186620507147684010960774764192923800212563693246448031861884674459652837970804020572921092242160486273813002046986029898518844968052440541777645181834869040937337459669155644900695685869422281399391668755352996527368179517769580797052774945207890549464274365631448505393577722135528083576502633289326568420806206423273961364003877005191602742770657812206079954932624781223138015006075510250192094385412713516972476158273665434627359326662231303644268919604918141411662435733371797964507447180101911338696340443466548119193040127644550322357798285220293428941935829055830538256814232545966748286133278840889922950600060613607129235792184504411249754083239431194955123480084183288742065359769443336431269019487454013626371130152125486139174250255842524106111287783313290582985319044174883883565465918957147593858389205479253478625926012894075115977258327043099147409062417648490808819823197104086885479034611413378875249578635421978537885040827220648487735727129510278512165361551909027569083364927716397924844480029322939031435115614042513297086388325540765632591884562977865297894750110974013122837821064988992168981556114055349331199068566116579538893839679264480320747904059025998349852898343655612597176693518199253653434683400641694646375419940109560729786358337507447305799059018693267732024826978859899726547358628400082866141439096548061864915564780674731186439770698689358125094266172081090560715350892364454568325614483349427351674210685115375575288827032572242757319155487586745565075709494952077922002783583388485283253359946692676804617546668009862807760440723968195321719178518908060341005938099057070707889637551977001770446621055983639848573274237087545835482374376222569046672457889968783003512779274294765302155364136685036362671139102317099953959340682376262028756292004169713745415891253667838478142085371420582088445)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [29371276393953984314038998061625344,297427630301395024597430274,2079987119258970392885989289994,898444485893669041865116677460761309523981,17858592209894101430299,3801394362704539676,811315582583423391195280956347320894402590,68698784440104404431150798069743200465350355234847,229723062540843293210849314,143572851294895023707945573820360568869,309521907741384206396108838,166173459780896675629354792026816262185,163513056341202993319565113273650819116,2476175087464789762311795191854,1328608593064961979528224339439700778168368,2008726675593891334455655811553347315055167545474239305605380672630834,1393962747637560176325302601899714329522229,287758586296978642708410423,309521906732505310017302586,309521021180690185688592445,229710959819300719997759554,2416712857377254680257644802118,1763032157831928708369808109643,697451605427130075994314964514758681665473828033867852,61873392464255136472175224363738940846456133752146557286658125,309521021252756576087945294,3801394362704408655,280504145485138401050701905,163514516793612871341950770053024264275,32025709556336937316436,267202861029015902468354133,297422908439403283810562135,4365041225465627128369691087928927866280858355995899768922,302259202013696357060915292,212795444374854496457404509,309521907741423790693757023,163513299244845741739687085286634598499,401540075926433456528089284474587886608554928220125923949256028261,33501935589760580104296,19148783571140663598300402392412267,36896550735918774497390,163514516952075234504828303810550345842,255111390304446878120161397,19797810801536521937337894925250679,295010369786550493846974586,49016220647281159597406077975588240546418911844919434948817022,27156453775780901236870,37782931336518767947914,35421658194631855845516,90256111996696810719640281638054556192167408087181,50222110750450331724532404343405626034069914350008109208875329,3451284596341292926883392580647163386763749826203169437301767041626488,2416744287382799546939723788668,154208622293269348842152407516241113479,490433462776200,490433462645129,420058275623306,525617834209675,525617834340748,420060959846797,3733705746928078047307618726286,253233267966490976818634385985270755734,30830530399284500837703066202321303,126291589216062616503136240227219976601,268414002007379775994016154,20852545544773173870341644344766890,2198842667266157769249843261867,3603317360409424300,2476109800747425380368759009709,1208826540965903333747281798454090763383220,232515751622896140247180168663023308505456364846505465459990551623178585420287]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2805320439152446673721533790248695106731103642856418736916696258481981044067245731275793284575264950832429820592174130015571856959488575594020814690183797666883105509257971190142150115640967282128085334547332570419179230708251772428270857419903355955990502977574105014077046815333026025893177053149666358437752010728826762288882377925046034607564218400130803120095550298151194166313133557833543149377275979524230811241915331079886663802107300113296672421629494699931997685789465372930991408370517961882451039651768073155417888589759449608568836414929005877954991304022635975829551711835069646464655674727640139510125645759452613478333519029739298258437833416929850104248267454914706501537407610735346702264528216046874937434996930706985129976324166592518619477280267824883862480700704641072894841408769186981826052716836915919685954643170622098760048328044542051419141655058407947241917277757296314679366740702206522021036926930183168416220014761836400936485475108640582313017504913642206587868965218126104381811069726896518991172347497274371977520438168295580997913124115363116808437654239820665648683960020342864334980864514562726049914909674647037919988685495169737674326638130114160306902431952526797621354314035430319325340837780387399559190128581181771250303953485962157020350460186995661787162845300625047922323836831841376799415907790112159947893287383077893542313758146919877941217476670595284350248488250269476228695176505541442236554673047483886158521508951367933887126765741311598082028241156275144528936361719331667286293773014677033462236011134813119032221602784541177294788931701770603016165325287699902384076300415330218657652901191342450636414454492387936087554649349430330178013304231618516224773217052664924034573704408210915988876928411277071441098871514385102279026553270182705014041575226380500411117254795531351105536174997311963658210185334782823721162825205224099424812913636579520706896405443741787741745820505023002779987244075707970985580156387715386864520892331501237172597252887056531010050075163164573230305503020090896568527000613989431948255438922413232310198881247252791404050989303130221050055298728232364962623818826619770685791626122012273140471136401327928560561461018320016706812883809588458896598161388575751200587621533669242864874911029366104092552188937537458454254301613233058979383431483258791311463210866915321627513066887584656396230322544716847027347892421173522154496090466139027388620417723123030972336794520879982571526455065819366717922973861213460207096333040777095269308804438069667635394633020710674366145022451242291550776323258416867948757600923221895693195498848634454364587196694672820244495329170051783111368832392046292783140072951456182078850859939015725764404702105944360126857160545804783965160708912618691643775540978626251565928427258338135061818997867226110670846463918500646984633859182556605839653467557858893646254347493132864019565054302785188555764449319960865155069956406602294298160429780809418574404605)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1742368682610666580389324516650974104793611,2436561002960453925088301560420,2436561006207351190410150883942,163514840876295564154697851095248974440,138853628841654126432736118168084929226944191312587,15879459170005852236547834999230734155239535313,2416681425305836516741895041747,93911516345146159322298391464428887923470315205456,30830530399284500837751455720813393,281709234346018479101195091,696981374102783336587683127520878750479189,3763492480381408725489834439512,2476167837747353129880640697177,170824945994332724951062966655589430124,20284766926823070213097807129490288,295012140674153098612192113,295009779274642124650591097,420029012849583,93911516345162775402432255684928886858223251796954,10385851606818608204597589185868765,268413409549692043239633886,1339498958359005776103998986552193365783525,2436495719489068078540102841319,2436459448762604279900755604461,422944090093927703290840019282748056497175970183912288515554980863]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1070755154916073122937569203745547846069772390391219601098189262613893379764473385239778690888528674643379035361170774673615122255398775643607387080500421751227418323734114588828333539137705692478959042242636390676035037387623108446759549360895858958088503764938707714194767360181718390264108205295422653014900926943326016040619333625871636814873206104647549023716225589790132042455729281908434670107904256048825125736745829166542795826944275863820163548842681225176022587044564540375039078626384106552871067843190612259417681173824443751684019876691749995280013593336919978077421060977986678272713196480781568220008410933521367813793493409753290740230915584006787994743331839816074720500051473602450155957860960122636513960857127055881787705986752143674049124282681696865178302344854737964948376650397842787870475302171285162524567366480418494918733267445746749218197333471612002381148171815337853796203212913043081113099683662032397870352207737039177868591186609584613219055009533242780958719878267086718915432466756962423238445898174132908028659517570550428068406263211923789647556524480670723227500085699726293508090122297528579542692534528605926126823947920479192910001897040950122929285195350056158383562812911341568612582300320635855149894939497491624313622100940179861349381934392515532229426758103279003512435516144928851556848084267231319524120636384852000801896766482266911017515091286292933575965807483728075857526428731100686076856870236877513237610223550990570959802856471454798504541476620252369049945029272643298754286405478058406258773617471953815059631956281221869602896866278909995659628372175241704502626872408812970458490832427965498770131128032332666010838713152468357601741331538396055823780498468608502291491107862407267841573192249096933892520374726673802736639857656016399673210851921900963217741984252980704051772002248697134387646409735619370544846320485570700952985216116078348816368394670095530443307224357677708145762889633783630701463003656761538160862944605179956469030287371278769144553007709352941159861098475445209428947330708463492049944018550101407130075937949895271683506900813640888126686365468520221298327919063174197302964844501422403862219382352895570234953107755357959452908819887575873000400869187914976174446183858193223222476493583378312700085410998505637189056846071920481978274064705644936797141800049203900338558537706993521054735649370990694314982812209151524019276779182757347460488187828800928748074917983551640780221327197137987399702217002167261459229530995357539577644353830450382499801079144050939997101770414190034203673011184411721832087221399202342009261144513916863885848430827334603705788727409213195196686708879129281069751321273711123109409816225707496026491397169414514715531781149060126043964491047868867941462574112967598829019264038302178665333036732977943595708992048873764)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3525939765605271714498201564187,23465807840782350693405,658847813743574397842858034550433634726944,31878676196247619712033,229722176664830570510562338,16949590038554649227127371417300995540748514339,76736171647937118282405599131949974545063073475682864062674069,302259201653357782492656792,1143476699679149588081710803537599599770305832788374682,49016220542512683483790901605941216313617791542307813145195675,7846823196154703213534713909304591336350738460894821266590,2416686261895963906239368541348,11463808147600849526616320497780179870178784524,2436534410724475250495827162381,2014626477132469098090548464515938180674830,4129922732009881355036944905488,696981374102832845722641212280020828730641,227296650657646893189444888,249914254756056245860970384532396356889,4169536812676609565501639341339,3763492480381300652298286806301,5709671415983358785121025303193279352867370278,2198847496917679060544667858232,3763492480381300652289695855929,1125516303649335386193019708279028689604110037181740352,2436534410724421066549924410690,1125516306102482692245837074032940896578578032644273476,736405743778259486780535860388033360075317884466509139,2436534406887480372791766529366,18012919142322848644386268525573463,93911516345166765195879374745368038922101246047650,78433863403456934176259075675624453541,115168032166,287757699772188087848482216,5983569022977292408959065474598891323562458306596987090362,31141526850896518723003,25962752096817538851017276966024643,1208826540154210778560333081161240189547974,664559415220417171622545682384694224548114816452670942,302263924560206647998690784,6302295178441484299869408197966769680975982770467988190716,19959455952498569321912374578656767]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2055979487696535789000234028673948474479680744888942195010355423418994454362609245137427694084231461860509913336018356417424656876857742210450494855736307350180808162887150308735111708530462026168665729602391190345560992979926519263729491557306412319883617861908469048541025065435461398446863166301624018853894377088190724213271022686141716487070672554654803307179374485571685510304015415393255451664366834529599544977483229745152960173027331656660990771217065121312479620087962181531360636217408626605729814279612395679974045438551701809682279353590887440189515717313819700764830043319050524117596418660824453484501557147225705446652780894987684365214169994005697221509094774617564774110359753996373296385322868014674606989313308492044272827820910335730040940287699937800305657389589474197635792925143095698653170129769192677954389460407242452774165910700362908010535063032002716243043979348944815595702925771528168493121085893947829992690435463384816504479194903075416884778802950787082070580333730975039247130515882565967590400697450161587312862469546826327907813728437733757670358785473111695757382730016409706256201925028434417959846250245801452835554719216405302195990450619954286233973185772312990352315532651318883911157947125133973405997512246860254190308427401224583263698557302478711870391103302587094006029842800796028268055801560783262498707153318924790459300456473282594034848519980296955101644371404282005060537803421847584396178557366876204097841323247997334053009681450804179023969089095637686650033372336986007755509904696203956821683703566372536622003538658212456055647200829196014314817518076620666522893906765185939072261920237965993337984576801055167256215305414657263849446384063329067583160562410788767837112884107272863535902101984540132804902460163094000152074170168183482251006428505488193051538215160311802293149645953933915949114823244427290344541860166943564220582403776426702195620443725229838447882753942816324795738775955053491074252709426823544998183845521005073392815890811140903562883340875250184124915515730990645939436165829953082217442067051709152146399059209432116263242071144209199098845949186318213558420167846147582816294268316109955595053369562103932771207458303453620262302004258885551461043114181717363601219465506329206832192884366529438103687052282417078350386952174058286824381318188338051171264956455577383397350288453095972247210694404327267976419869693572923086194928846419950926791506630892673151542927123421279195205774851586174610542544109794243610375676670576804863546894865247566158291795142121078415332931879662909083705189229770856830259066268293971476910433381325133055668878037758651034688209097580179916815052958134268789806043446947080203433025617925781042425720184598500199914081733081324737991832538223891603072016310097499420852117813401615769404919971674856580580192676561536148931299835492121399866153196679946878162885406109227248151096436506207793104030328532114059344340)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2436457025451485512928756676096,927968051762046518825544611312100973184228161343796739,30830530399284500837703066202322437,927990700799749934873125081933705360225271003130869271,31141527145600532690468,19797810808792143773177408672904753,2198847505330727555587858118198,2426584941635658929392716559977,166168915966497547089565319849223992972,268414001088504703246743195,811318243473660703065553964796643552179871,36159041533649530730145,85080409585220290722954982036606334630,252563705030938630862823896467777959591,166168915867436953552791589935794534167,523473735339212687660431128,455773889440793453876885273,238181263110995281191941941,11151701209187929106446626628516005522747209528,82582113374351973674560231767874371920240508319593,25070326071847426437350425349240686,2436561007091750057628170205040,297413462048875367807858654,5444082702107070501002880285674287474873910203704648054764,1399390643017681826979531310720201379461111,3050483746679072898637832468472,13738587661523051016015466404740540512679311353,2535603468217977900343582734330,37782823236945384191995,748371054426830315584661814267030255526103146623318015]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1329385619493535184344093992040185670744426593138344485219485131596926836688652442498063319002751639386495325601012260405828183169338381427331253773783839061227912886695394434240142511937234287845707110632780993379219669840723015831853399354326514247652949893905210905890289056144954137185447152550391071791575760639983331504583568356249449409780476721970939805274854510905523682321753289505319285694379249952922548976885855490353253947295538256608619467358074326092343213746073936518341837281205938184924280113683448019892420653816638663165899280618320064078604380100523797460406040353563846647261871798702527696005392161659052097951426280320650897424333281157693355144850399372379596036030458422009307818875267501834671556505207526695139916582134854601485498100369971119264395121399629424461145521751265342243821733773079131810445917360367845207697502994366951544275298813982089699058101909637637885510540660578962916842257519697275963781366996805522743377637657549496187081990891619598460600358189907498067735290722916580466741623696205019909770586324343318611301350591072801935492339246495929354572552285913410291422451521104805812449054954887461613227059558987490172526188397248017277679458403405214326565476629714464381133568336342949507195090742197770904758107867695394102359818754475185089923294231819451301457760733699083502253078504800231461962443737925395593032569802859794769370271908207168606233675749256983134899412356765484022071964491699322963080444334550780107013266788947136676233103143964972148797975814791409952633938959177382815602173132345442318644207422515959058640518473619699993514606517684749687537429063007604297237021100263978888425816987791101755361581082396313643526793589100208632156124166109527010870442452872453725112937211214428697308612359251857275292012636881004396487351269456997938072113901209983501045523389601150110277656091157100273749213701739856081352569591975706377101820339229895190488195139698703093833747495175768925287259104014552389252824240451201652090250536398519833283004547464812115041238324238748058305700091991554909779881077071836146335520899575677858387052557062715549275530738181108304844459119034701226478601975404028640897096851178120256911660387504133435152101828699899689646042644597281967286861953162958524526671423788150429995129135372591627878059859555711338895443808883716571361883374987582369564260742640685727927029941861061075915887669425731286462177298829116127964367842999092026665940919482927905986855334745080173941264245006162497544953885605595528219816650605161422285353593458142424547699396749361403389709885281223931625267310719852489824987610765823262042256594789565670516078817203783830506229750128242499588998205142338871391703019363307507411829216155117054876870285782015018036195855850820384206740117382391137039756607497467891905107729094298117150760051780369925459193124635382608110821522702389494941012)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [5442024358654124405543910168389030275242571782,3675370541366032391,28883389355890008650011861385885704,2476148492572659843178085300237,30992779772592809460152083490486287,37782823377703542732821,2535603459658580587915314542619,37783453952021460957259,252563461612305571216774341843488749644,2476149697218546655119665870925,111412492496,1361242464558835671666606374814843142977754,2535530924108971320620139034843,84414659633743161154322140174488385756,16949595447847491206862208153594855487972489438,19797969284462345914264404980545795,297428516934113640839854356,1257207467468382559425685451526806167920741963698977164,2198847501493588624271323511181,153467708066400394417552000806013438373761351858574,35420937537307482044815,3535696996449567440354935978384,10299043562174352232056199732094029303566209371469146667454,64283039308094915040729862051049745619766535862067106514123211,64283039200332187759821653036003204754813308494611546444315092,245926083634334606700182138581025044949,49017127998405736805689672285415105049234437228382450636208604,25962128096456232308585561372670430,28272923431335252917073361628861683399574739891594173444562456575000492516,5871916459838784860632768353430969204800801103212366676526609377418617918269783118246038908550919256499894769,1303830354781501144792374822938038852509968101970163815767454549132907821940213885711671933439]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 35468483174454901832958307811373960607125774254428120201727493462766652203028617370172379997917752669457219464940205120302110639846752624805252733488680820754055934786554671047519645855643249450976460504161628798428480707454234320104695364847202385614294656151767914910653228133370075591870191620859533718934690751908807076272105714190782738789025802814845007614358321133232519907681716763420285333345490329158506618400088557761346796864159987545808929907070465574174049705455457933270276865191545721876922460837603032722451181437133917328903304499268204638380658397144221784099900301421381897884449546940458201466204992541745604947255210930985359544930988434517469156433634378617280805768224800696215285335254333006576803948571810879509534017291087045352055052543357812351857086734213408089854474018542308961644432420395451427614083126762576705555775948287531705249279094788372104239100756134648733317143555557459498845496226130201745405654955108680462511883968162956901300319038435564123164863046139906693961536656810720347061794860224679958912150814271793713876073867736643334177468919588184465657539656185061468870111983220758316150515609903612237848021323985674682698618727316440670077327044246730399816988282977893631839195621809941199134989490171328333596075621569001995765774559426397439076998767889861105939515757454220618652997743454780037562943088927523166977711664586863212702318928772462764189931745417770165737778730742664610791226358906773481295374746239154237137185483243437722959017924712990885446887195362564914391278728301603603508755618229188620051099506263847363618579196681392476486312003423055392950439521187864133064901890254687955018481705160256343544159891474157263221053445973536559124217653832490795202212058324327048941199243749559550408466615548374059940031372845342884689841397247809924130351934702815366121938285136245627368634984345561571932287536119990619518880189706324118977941321499174104571173052172800470000001008397041507730476797795223238589098969528559453352196950857968798327483443734431241265590796512686613635773391169694614043440842194467144096367992551296293558318102854611655044055602628136637369634111584461964307172940104379036445259422670571789113341311151079088137497106206343672372963817943824445882764781224176540278907563074362415950672574603718299077063506376837070090589218723282766196475334917239954476443897314433405981848602256316255314060151058948000360357609952878151153783143847388585521652766348259672947615052651439080332299219458594789912763319186151551471183373057687985217223473621695659484748698103897323560664040787824088459545351625854706187137602077248236581828724905318542170791805213421544297755103933984755860820797166945145285395927093994564198329805388002329518166977545650320592684762899402861235550278044616675974404159188121633437895434607679747155004551414434890628020608387069387559719754019793157098135272853183139745316398957550759757807409279842605208982)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1328608593064961985578462058365788917217846,401540879542614068965632473384550197977290609212320013562239957559,10036146654923392167200912867269406358294674151,82219324840556622267809214569198267142602813783018,89527011830639147532524164178012533603576969083886,36157852286441914809327,2198835402051006174304541555696,664557222923326993834857921394124634873419673367100410,3060342529211794655077980978171,691534193151132528084475960167923903511551]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 22417654975294762773627908939445424839095745259506502424144865333704988819357921954017845058388441014571474129479879998051593697305138580712291543177831642347509489583399459073078611147532037860545445222358091770809179295772342756662525010313991997581548794245741852554054260460198666111721386549792192179641624124569237888693205827063328680977484253407943023267578911561263005605268758825620874353388395796918373608803818085043164826853873572218022121858046319455070338211940259615006586672463413089676791061743793544639081087418218803794541301412577799608960610974685482950843081364367043049904188316645523582633078200580703598649119420469206793322790945092592021181775695691561524483478236352057582055033954342001975991201739816261288151837739796731805834276021489111364310378116223103715821034432405648555042373767146224247887147849113054476892663084440180507800832825005462884060316315743510299919560873660281128780855281465232658373347693422179461962496228457824051884736134352333893904616627684068472934368663883590966162944529928741212737663683124617110177617365826854991346961644470630242507678519909676901442915804998636644394473337149235301457926919911135756991593055212344410880442417042686377021584278024367349907114896312638217535347871825321116256804219519329951012607120862484907210792566262180225273136833575722279456706257304085956371089956817296277402562038002664520894691095750372486689942659183932542064392399515106489949484855879056089627255852702852194131181629682651574684522020141802424965164793578888762155131606683467760991486318309449795315974130054518147702127139029299929644116425319819874641118071898286175203526630153339630843867071369236732775379292889541819511063877168796967291854559641817752174505103832826048735027371605551671803550723144768306985809536435133349680920632980347342833190903072092968288789046340978466387758095839685793980336856916749098062575654790000453419323919831888725969057042493962671354975116541648701814437760115821983632963889945229836968045939600247698667921048663781617448126715912606629779953547832469796745684828893861534353239276289789104032786587911203448788007692500020874885903607161268069563676084104110317086786979807581413692689582943912562405595121433309792538490718290580657007825950327088154341561445324340222220030083326856571019202324444693549072056024565791166299652695200704358591619752335838063701227723517436732113407989469076067661344344902395666723236436218898244676936125518627928543896356099186439782332704802973540130712989422039382955363951993193877106688025731661453910955353197560971721710141150915457458055870320430190245985557082751625548570453456217363837821471032364202267466832450327928629493359993931768540069000286258280825169185708989998738794131115266414747936484405785)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [19960129436613147661811965916101641,5517648507995304710573610093093541651988795072732315171872,272041074794264021135146064,25962752096817538851017276966026406,229722176736945350964362408,3545662186444177354273383464107,91354825508645648797527482381847883878072331451752,33205760817673542581695,9817587571283557922953987577658818,1225115558462080546517946124652120273501635,2535569613867810075644411985349,1677034467512700348155120205381142634741190,24989077562165678022353925388418503,2416739445923920648079997681100,80427705803212490794168719457880063438,10201218300473376920909326763647431034658673347777375387089,748371056255616649763451801209442737800997019273051606,673538884045595885625796977347393948306018084863262168,91353888703078204316758276925660088373081560497627,1225115558624339823347159488043698283789789,4659349211885359484967337527875132352230372819108577066472,3060342538067312797524101578217,5517552701080651379234120249709684258203622962263938219515,69792412853967264750898116684232960105275244592639]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 43009540939135184534092246591725661046164009565726124325402534215566410920167347674036448240648214117388160263266796828256762253615578392721646426442068381384810589778868707875335918187823790804249896815633818979211111301475103171374141453860285618130803198559340670204061069663782414279896148797524184592602796827566213467251643528038012065033918082407879844535540316411681641256195937893932821083651779166364404441353406818395445676227738229479039630145143514143493465967915863935217848486298488381779416449819995955862078346255725409603333854028425617817099275185042599399957668928512218458390266466278777550599292041445078967725600011885869035796885578059890076680545300351435782020765272128824061900988013848628073634523993690708772795680295907345517116538730136973911584693588208260096594222478176291713145887398061877267689902612918488810126374170265942292756433143641125908549048001630352868744597669185455461836576086074383628334900958130827112731169879045090604651456402228191703668448850816343331995633018528811992617607708478556905650932036689383739474565292045373426851072037553703964268857564936587135601412870124772596099804019338048780727847109971894060434707917138840696442133396157923898529586951701033202041201211824746039073927762895832961873085623101936201908407012198003416158485969323891174709048921497205270582920487739272883208718199696047317791808706582800368511772390700609520980868851279830325712542016509649432379843274023667911321684687562150710031365881645362092470260751668781405430547072852225158762410533862713645358055255039357128099077192336423157681781742420925751771513386645906747469697840119338113147156961687268532369389714972727184981983515675519079127646762235342352036253301643417530129631447486922134398674211079589135172400370034160575166611737497497374306145538668169555149039139745365017362449238807717134705855052889904281846133725328768841680458252518050975731604733471487508160633872679518959205918802393244872541316610996094260724565920465973272747848169714729486150500931810802839949455305352716315745793641627841578573440164155366119268689799894195468744128114655035851202483908251406901522323431961306823462728445436697975560450982943328491878867501848289000099585729681680232625082384712933153461460421949295771044407679189855604712834806638542663418441703426617790977094111814816978655263335038509863117923963167694848859936654688732643785031924468965211423978369331586813823885536059747800935614036836262345532893877938273023813898181642661855420216085783241980824389993919547921370609132597936286005122306202136359373110449283452189018972854073205521366787788625385151743922947683008135771676090355262122574035631219744830213043586792315556918177709710662108322510644340913610500799444563127265368812031681882787680855724794675250662042093766295997149211477482046819459557868583761656647407004777556146587910598632)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [84416120086063570990229068343508221474,3525804365470518820070296272568,297429992853818712708562631,17039108837282380971061574783131665621480357577,9367540713824520818099693546549743730491072566711944953546,1225115556109231866961305692965251633299242,23319477073014783131435,13793682705884182329864727951228720,11151597714823935910591206295812224451273998130,2377073388531291331207519059764,82216113408004848619584405518054654576734669553467,1225115558624339823347159488043698283790142,30506398122813768730704140727697216,3585227905355520340315737505602,736398433013766541601820479107205388985055068252192616,33207003811178750885738,309521316905196859664514923,91351301642396645926135422827269756965287808941938,766337662820151774489261148919652102375428699626192771,1043086765628294033322635775886083593616331085041647461035421871838881879722514176322250260415,50423198619491170908759226136749696380787818802240012885475327]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 34972187473043598555977474586837021593786407603426590326685201191963514261250085503392821146080192521328175240950635377703061473121399477075984627622692138951935277161588401970077903385591702232510608946082560902985861158451938151472463684777511378407679277351260267281927328950008002546876280299650245925587984119458267444579472426329155160023231097835642104091700764378798587553405779102097931017346872229289964555112833762704818191855791500331574558966070148285881506773054399615892552154332769471139459688913754650956748485006517416232734148063776251780509975439938920608787629689737138985036939005447389595445978676596794517424418139272362078723889976790226669598099302122671072485787030569779612199841022370737726947503920413221625159512820629227180654143834900780680980099390126034124265978388796118929951166756477216277765849128550263157109993608485366858304375672230945685718392438771920722750972201671109081228005086960699825986660761423167222959134261613559455147976197544314824260514446668496021157673927436153442035805757414100071985698498699271109538522096157612835460909098702119437323423734168458099111850363048426939011538870394480482912154141891040477747013544083442051890727151249243549823507146129519441866432681645515170556091707463448857808413564145048170286250036162295824470599729254851983890525114608001599342411263342469868131695588297566850631295440679759021211553611382168670237036802696077572373438021432600286378362700080402557539861855001179330205778336447133394125718846215097735086243959620870551465763907784573921014414083147879579954647936085350372925891906266140845622418874365075942176961626202088915316087684275832264296727799237864634248598008524194324013005219866866646647874907785042425260009358790252130158110932112492085931465623357220438777147407501569400563553084934033140466481887805283293285981209140623698536988639355407461798367957014836616304806768308277333167995397090699091067981439290266942812732663313259136368876709829768940015257754178013662985834539284708057240102848556680935342891379954340825201712873067145416575840772531399050289622847120799709674241189897907973604014823312394860440832970059345905285901607268069932047639349470302288066924090386710179034049668009521467981221235202718063980407899186309920949880898261308065626133216113502406896132613243545248248037737874888822811841463724197221919151387271362938903340108582329883078343733285141623569128689389265943856802662467169803054199310315013207562100653243027500964508002958647772958868002382736921612707672457753902602470638514177203728441858352752203843205666470064226186846761311778393690550797960855157079104376321334179160420559342030491384921883522595013777823451109101700120000985700610848953199069018588295754158812058177974998375915111559608095971726234310519259060329053152258451001517481021893481323678300044925928)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [459410555597603895490003000,2535528505667360333466458341433,37780084912019614613564,30506398122813768730704140727697470,309516889110017669915689128,14273761946274778563286338187558809059298656426,27303433163058736709808,10304702164986902995967419068760243,33502890555191722131638,2377073388531435446395594916181,149550238782865218134924960770493956453,2476169040031660489190756139367,4139851638437093706482266489192,44196093150345709499121433168188525853360416764888432225370476,309521316905056104458371437,24990355139255811107475573187592561,309513051052341033745334644,3773396000105323967916474646902,288955556824775949546176887,37782246776193080770936,3070244840600149985260215157113,363686439503454004561859978235776541161195285107498713500032483727,50219952808150139804999263729712057922800231385044834094727580,5419458020688468223853301930536780207601366036372251394471,37782354875779351003560,29932188300009394863797999374616801734341926651822917318263217,160190797806619864639910665812220527029,44396200105482125101950011375596119483707640285460774664323538,34124727978805151938699509109403821390223113241290378068199610407210238443,363693671264112561990527746878059891957070395560337849760036471284,127329927444858299366236349006543368856228321540664580853439701775246160874514327821664767]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 823354043182867433094028033445043674345119557864117332153064290970316431862891422033490005846933712359266657664769193197597835490318689639540329177455491014496103134856343246981270897129514995578072097210526450421665171737408378424718943526311483500281589698552678390452736149504544078579891575047021056918535313001011562152238464478325207029880364876846464817993356719641720676941487512346447603373541041990607454978756607547627855412088947281397351923811352172154759724123312435539463334276881383333434320825994442992461616715689577720168670816281843597158933606889523928989587320651491137941345530390507183489822671225737561276752111691565312133944482777082854357128370972230658860525690823259050891684730777599527404658575261186689393793478487793766749001975386390793266901220524652123945042322015653786165577343764580911672235151660412505925009867898450343841546214125666009604731695903455769058502479564063687942465362912173487116864259688946975840143683438953131748263182389546664089608611676773363139340576045999529935922869478183777411802564901600714430148202189939092308306393295244580548198725519383778170581902674800317289403108416042309062286815070900812468166576751258361618546805314051703929568329993756632170079603826374671374138239989239100204811261005821404569882307285505576739626122090761013371385358044530332107791970061867724126266673319942431320069185125123550245881854279034758155298591328412938156576726977479517033734907333721348150372774291513219572416001636104519914028297349039385125558189680595007959978667543344642308406291647409588633744135821497729505478816613182206926435672961166106993804817831645744249689620915929003066362121451445756542628300602359479082525124516129825000822764837839649616748832714287401487600848468011957223099282621681344517024063209034361016399449859620381569869083793807445798937178701945835596488658813225998261441193657347532411693719204025424019975891203425391906319520462883528443300488350471870430297518725212882568876789454579507722086323084202398246395780702747800433655938393963992476422832320124498431782144848191258207106456219832475267071937227266293808305468022730614930346675878081378910237123724325822747774399492382453340169449066617364052088013438538984165011126556398358595532363274242847832378268634217618833914197448831877703541265623018008985710747153377484618657629541795464080056396160003486820505201097391353513307626630892415385181681098058502388567274204670014076112034020896462968805195165779451131842670502411624788971971594774905254070881700677619902933831164940525373039461953059471708489684195674039600636939243087207501450864998501714219234988080087784135000226811559034549584675106397482492106211390572373749425476868289625765823818977013968922141117165700020128190493000755417554516359304045610506004267110347476585735057627876966918898531892139885014280832089438488688116920865691385954806832490904672410074280)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [421279098985161321606663409445667850668496662205179250061794394629,2535592586410618467304263205382,5634874059327500543537383490596586039393774980187041385750590894260756,2494040272202716433536570119408947302122326648146493454296772797841969,5885489336131610768094205011852390332175763872421835096633,245205692247665599996003741950201785384509042346031567931505033797,10249776201673361623506531749902918631506626321668968989258,20284618318405408234871946981851726,9318339190681593613241310831550755203064410873693610099290,5665069925588488108393745817936991183887647332,163513056143124121159614657041533780581,661554934166072781232092520817478052685669646753251987,2476167837745191388865363329684,16455488933047980147712772029000935094406199457108900963799359533806961307,85080734143412217483360249268320092874,37782354875778276868821,31141076592100663509719,2047249720319806019946820199630506823402200,7181662175160535492300721953536205077718287066,309512165698576534438822688,49016122462798068066903966672218276336195782909270106263438137,12692512962977993605953,54446556448105006828108405701821764481582516585306,85080734143412213646149181190763692892,295012730969963458391589725,19959772941321579456357981559210887,1881891328335020603547405009801,322074358466095715990050994045688012513971276215976374842971340896666225755028,769332280611831998551412647743728927135714664342373271,2786742907777162628670729945211043959135306925014757508488770586024485825448526755,20852614950425801941496534542271397,3653843553673592976612553960598796188027598375458916189119,295012731510395413407613888,661541779402353508540163808633440439977692925562635204,24647570445781389558747,229723060883421873315267551,5419350259057492085722984181773551913084961512278708896749,394967700379768125261411650285198751101795590474016674775277945844,421295772389705979606185876372325359346431992219362927612303000568,61871626816867797082103367392833486653427650162350666709648381,222457404901621744800646143]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1822913058042932720610623036966240333801224840223998313580883326277190234210032072362817549361490029069561457218357365369827884980457903145330393776635557860504973742246868723747151284041437419466521254691481977714693724317159606140289641828911863558737911387072703795368570831972601165131793667381571261784984241972153380449821089812638395366977467386604292033718974386021870722870511501908047914236909189779845635246157918896822317522047892655517610050363336380908025407580891445751258920076731163251678058542101169446457707730750699396228997942016195194423431850549452647206980389076499366910962457987204672605755933753853315678698853094708378477127303415608825241922570186049742636039289314604177956976100061063513350268989429915158382877317376872191428411492986754462544519006097166798214274034802123460012932895319692369424394242402533926594236876947223645180401171458306672547279152774879713808594521561104536924157746466732823050738830024855155866870184146666257914580140082304592772095316840215473186918636068490614626704290868253772837339568424360712251927521216830556096050354851833556383834709007704504873808682734067883114148152864428175461137582465186107339940504486224754823582954190379008019466986429157552475594779064067652067073115897520461945100677632516358347366853626482706828248059364470596920587376008169100836382414979288880969139154591641203087595224496777714064674003559105057802088515160697597717044757003396121442568464210701132730915127357680819280657029375437200888435531617373456942326177628666675343044188618849267344015298331881036055740369734533570547445294356915955843090074190145696290690377062198947543356673778917835773425663796364645910324569413809172595255668467934764558383452968653848964876762868518013371770810326862825692280133638454581756249149217449899926426934386199170994813524439249802430977150051542673572268981321232578142057846510252019044442160221916413835291531590307913297991092048233145945134323429989444818078424889017346836564888048448587585985361570205146296214569094499071525550087933829952329173275187739856287469888102888549663976258469847448321409835839342249791733248361806095038720823551949900812702024959682229014062010875743082742783864740112891809641879719994064723803185252805053410419129316318163010444676164034955852171953438642566418654159753328495823700043156377174879056236498514972424871642591328114170140708475330200857180055743967833166766221619523046217096097042944782761706962209602880964702144405295445682828099170847196474404314988468494432935939812109418559573188620824297507654871130648476982841903486547701722741772853046212540558644421461032361169101944794161178514886411827345406916166992497845562064385994412088931443025493522179426652254552506495633651327549406053103068976231212018671258902594969135516497639786051269892341136251078139919318448813769128657761993568350867376613706551912703190195353292342477653045876491192539433058129)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2535603468218860605868668306490,3464764556416722072447038925912160063559584410933252039757823226823798,2535530923518062862379751589109,3451261559075666828399777537641254469571830628069055425851290551239940,3525804365470518820072444052741,2416695930350087028162329756935,297428516826027249514530061,3773421386808621145112125719845,80754611743451356022969214921074272414233734858132,2426592200061886076538619446678,421297580194924937872312954168353504202710749337409048023172662680,28883785507585421141353158126355866,166173459562975708271173596099074934172,285327154935450905557091743,166168915926854448217300275784241005986,167372209451255052308490391587098052792728445154426425806609433476957236807097,1531972414794947100674875171965869994910793568688303809888804529396758550546203668528866575819,2561440139071460312501950393826753229386889898575016873823747305293273,2786619876252030015775584663057646958856082080633953395628016361698296131700573661,189991717154941864625528049592289086819636379233350635595606632977717871429116,18599856078931853300191343702288284047211677183]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 55216926384213550093084181491111836012450072007058716023526564058896814832800428012235942968173221017121534456778684393065393290174751399202877041954693702478044844838010294176792758619534819761596125749979297084576897946481008927639965231928459277347873269257092725684067669953928143939876183960315878739657890271129313630879654348271687099906844031459523892164857036294442452180471246720630796292040424478057583779176915885005605960806983622830575483218039623085143709577564802612585490593367922252007795459117898917295692210243889531057944927905797604479685146635407910243262832519859401658093172763459550876615726513156660267108454728251040976236639589189718970924875044603826557699498425272604816272550671893345248962328244755959765734527929584096928103710965809504078914086396439660462926738222701475659770429005571210138408154179153229632107228180865521594532724221519407684644146418911311345053085063433344548512845307185462486631604962368568212467347574105202440051554132507678878844996911203244023360884889067296910269837817193148972150766078215765051285949936138077232688007784363337999569395035703686155180552522123551118650788127964611771312991979349154314046828015765225492741787223278629976611946909179885171226185729080302427931948121114626502567963800971643422087239562040526504094528195657922708969195220143565006081752701658944193565776762220557643786033101621174020355108438923093256354615441697699123635957509262743120233786214861438817462133676042330409348476748352463446160962871707672309760664836523940334746664316729737004130323803640632281606884380721242882596425700892806936612883047400065927105588049605201809780135860776405474711056550264547083533569856023298323766941048076935132117547599307606254870106121810370896165409511136109794939610802387118800437052891995764227752458466665480829397634820212458432761503369265021122271589140583357898802605585101415580366109283581075780228878412356675170630553337395364197977879991259826195707765715113912374451757566923382702068336788817625729827315511814455043991842849242907068153087647167452924985296114060772177184413869136924582464296823836315668758688446449270652578832589030154371924229313532438246692612378656164246996144499070404980047932102582039421068332157552918877084728378959407773770011321761214560268522004562547113296283853491626528937946658762344638822748213034041605595224643082601251543857363273365636253788188283750160228423239752513606122696965617614358025510380866560125848471899017942980462786188053371603713768380590630289058991735802141754325822597604258667207082813603565867129446982667450443376495485113149721862959183981714665077373175625640721179037519268531464748823849305279016216774052345052432055211741407904567669116953494603040096459875194628539296887477389076300046175062341706219090390953788147394718101380666313522350480)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1475776866535537318108103067248,446024362296938805906832321650811464481058106528155439,2416681425305836529936034580273,28383216518834250276429095288417521665569626051642556828080697584512845628,2535530924109403459470811219775,309513050025372972871337793,114094819138,3733752895034952956850417583940,1361292982038387187615575230744192051005254,166172323431078098971824816510219339594,1361292980740095095535101652621376889767756,84416120135572709342965149794418214857,446026555709082567867471137673848271528742824405026776,3653831575936522806881786411934410736264980949339489486833,24738689946503324448108197473436082427644902839770539422478303707366443007]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 20726739311514767492088896734835116349970570080295690409858110010899645620655052328181359416309627039897711350920152913974545602217691475447009207363211458916016215207432990757518567040303329029265969284619916497729969673360169340981585537310092345986084964417031994904669583562283647773750647018046497061874682126145432644025573581758666381508362472194972019455334485638814197162379999795838896120670229248838965872407293270028009238119537066800670465652889626784495755062269034036376238128474313843287329633950441157004223030049109548073375028003953036206915151579954034915348969231328846689769119718708419214552059508454577521375591313125685094703559872889570333822023501752320345951673919190947276989625453591412079412132996530662615649112878225170140825872591318005357176304811487642208633236843594597381365675723012363663523927384513696500345856755396800491614675780759417336057495871334083758595621656740162843619819491281036585809192411302725606774631954371885585446054842637487147944181846408348787585443098934002492645892623648898359444704642763158414672105721786717696206320600950363959866682430673294187641680648777438272882177380690062964675870756088067021140112768979791974369227194258298295049893946623354740107350696782656437513428644925319422138630604795294185521308496492707064338846119366037642899724583264698728346016280671546410597924289169931180614544803977607556470108410411998828103263515797315796163032515938849609588042401614603502141204422051696407381032571302793464407126596274268791264724720103472193519149397787237796373474799710070633419792361718383386956672806862670121349649765179213672337890538200262427649580956200257378800882449745879248573937590949917894144862928654229932431989134860443113502932093573349224398474541256344339244128000212074882374840436084778453113040572014771836447034962425055749196684451396882527809365444038959434686551160143951516918669696456309480717555435608314042426544964699117606196490480970118670468041079674255379021208275103478813070532509651197063665139745858577550839521376298114218869563387812783446208718943943472821119401373555735622051525316842150004076572894152236312835728819971843398075087175884477729548742600079997417889202544157049510343823247983726698467485528534932019303797875279340500699487351270270318484485411612149032216644610604720769569905838186461251686897521333388728308742065699583177434737593522583488418581079639486381351516788387795241141313785285711403760365970795321337901260336782454433163462497950479484262760861656232565482148317945099488643769481865118972485673068489361260740567105423415662625271776658535828105304512647291211026111328676801892791376639441433868508432711537914369038151036740771508615919777105795636455544922671419909856987097745310815657051097186690137687825176205591183741)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [99037871517773590297284867405674104835,91354780874484156827269689073189273003585742587911,2535598631481681683525235722416,437658513033452,2436527156284744351122767694061,35568889702121206860017,37782354875778008729843,2535562356475411121396685490441,1339498958034229636611594033229339988609290,54446333288200537830423867389015071303804679801124,2535530923518801615474279860517,766302215606544864110580147860467737606664958268721454,696978715322273223973710376501420252350801,309512757039222006694496605,1328608592577986060498491697774425881201017,285340733216375397418682776,19148892462711585267278837415954869,16949600934236530676082781609807455463519734209,446026555709082567869093770058639809099976237491603937,296214868171344270060177890,246650828317073000866433507,75530183354284657689993652436491856730279845170961444615670245,2476177510334213595597859080678,29932188285041060068239908510693847258735691713807001955650045,33994586297454161423852029663431167]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 65084400802870103194995527458331737804920031688676769030065297170330592713685301931845774089952889435102632380267037095794114960888810152989220603022845951773528432997551455902030038848400370080890845013658120003366377388879395726101803675137820720804490704679160005958186514663430954737895193890045071608940730311606998362133470855244713036311578731545834727849563220203999320335871134944253191945728296406360059533356939129605185720697019404143898940609805601744722523817755884948303317856911209010618307723252642673098672031952680608153681868322878150044148594512671663280206935568076279693440810910684792273378620127890962458071517756909687134739385982422102135119488286352537824766101965610704706419352721540840169635596065912209203913741602679981561156933894798979141199963614482815918055542127707449072932978692553753377219850806907908672744995699937064439274543046891112045285095165977022785047017818616377186031979411717606491951786635096694427894086309668760279630980082003471466607133657068188733595297891037480075234334072491106015277785984375866512919461921806512401254897502261402848113132432533707155223229050530358595257421300171706988551310248041653120848520608831307073537134314236921628507014118151502314396464661938991253604317127492260929124607517160803206409196442607961375517839972511871298392415898067733800069426740394227455337033690823815604845613491873204819067793156655009931546949903175479234152076363733530355813558043147666994639560885833418790254939067350083897183938215983077850695619459710923380542419298115125033952215465447593179631284907035566575848077721058713755649822910189686027599346195920805311806270604742470752794955855019523220751380016914107987561412312546005607597603411032847685597633126628900326279732688176322475291817314679516965204472833840337916820776693307239407606613290126849706120863925418673785794525572119514486429663841728000573177722321770992523487464205492120894011544025671474408300468861606711955983804630613277887777309995068017707830798027058489244762950507020686619690971997716879190769758858581928403849108724009233908984885216454824704725126448874515243724727968433826161402696102143088579570589062177854388174643625605497319137728703302466883787326262456291350503527571948940945215919123006543595953863698820342468132524128099846551230544486763066651731775849126173077339546986152795607318713680888290149234447182324494195310664860284293432998188299575872585741962326662358432444352617346953995252698626864064110891250502194237621089472199687058367722544004540659361066858540922859465354461897480884368283723687853760906757730225830585467791939636889419933671567407702524451096129531653838694567863962479493927660504041747683645003891255093927298418927001583514800350215140950628317028219353196783541979362793108270249105993074650424742544263888601407826950505065706270272870618296134720629563970294980548)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3773381491076774974134491957822,85080734143406171230948717427214666305,11151712090245868227358754838207489259605379754,696978715322273232443127900230069263682349,87698885795242416144920290967228761931728605334357,811313588741429713821471600636730473892765,166173459780838647189238670690522647460,80757064977889633922416642621289497525548416420773,769328622530751578546913828325887597030065493473414057,86602893121250993141985682173259771987116895947692,87698885544762028005212851419298907588970333260717,10705468509875217886635658949217243331302443950,41524195530750712330421550518252769470679341706316441456213191367622183855,85141569889865727327080353029734483265719488138160,49016514826561898649215857293634881856884041022961265077570482,81488574054574895979302370894195898337510774721460,80754611765229427911775376325823373062923539631029,80757064977889633922466161431786732351173556095926,81485764127998149792234767477936694018803252513719,80757064977869695177961315224769213636488190675899,48212751625151664325743513452302160149296876812635336833158079,5542090594148505262725240006042684336718481598567825722308,7181700286785630637408629851492237435757972421,49017495719494505868277061932989413391381932599778730056797126,3525804363552057436403429166023,3525804364732721121328054291400,401540075926433456528089333475248723223693666946069394123878484937,3451278005685256768599262446899258199199017942514970694889223213730768,51426676735568019172229304674930458161247487451878503243107290,6646324495054017876910047953086076562703305691,6646324496383245872694963825989883622983650268,11463394348956551713925470346001412195248688093,8252087019764377662247698659870907502561086430,8252087019764377662247698660231197672311016415,8252087019764377662247698660015024890197232608,11463895259886781286870220971817332951279913953,8252087019764377662247698660267226469329980386,93912185367522056500575728358979766469416285293543,93912185367523385728571513274852670276476565638124,27746155157168282291181,37782931336526284278766,28041753415712228658159,27156814204506832849904,22138362966560944573425,24500140608380863204338,17710423676590830144499,553788186685220698186355715838736436853733897811053556,553788186685220698186355715838738207903296760073604085,553788186685220698186355715836318585214504639461641206,93544490680668742326436926206812016374618048613367,37782246789375407639544,37782246776188785282041,29961115688649226374138,37782823236932497722363,36159041238945516768252,27155156642330121096189,430393384069454642135092222,454574999821000794426854399]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 57611935694116691349396962351197978816560787188570282485373696420126590277625799695407504360235347935666450197059880081166674724839255176937117101027299255264955472712196478595189177575749247353591044325085090323420542851052139915587783533630088436878574773442604169331651165492688326834335169800911558398845969933390459338832508618895714126630001996354736449052917936118443248042083288257142690869369612191244985690017190561280060736622947453876301134544288987361454051684599597867129069570545477327422683610868484943845250788051748848046048394153263252437897211014340610525825598645444137661019621223687786518485222996333731231109942314844652094552536313925728688792722432066015277527492764055807424516186252114056477926180991529079183181563560178746293198889006645008357697233194073681096240869109940474515477941421510149136516807836357163766790643446626695854157021813347969481382128870566841310988194822165058082209636535834655732391061504305000998667797666725008004218348693345707605115206134226472136718573800867668681502219668860448187593703845942619954211584351404080371937113916792736974151222217998246021831904566657959583302456479495157942027722251235823143382608025774240155025458655446349715527593972786428044527175606296249580845546818578026660507526191486116251040723145846630099410597016460078968567463092271963715279171065014608170360498049278851648422805075091731802477213039504945209617164431583696294968321247892352748574188479699235122879551178410605500542828462210418446061993123469784887297044683907417549396650858221725230665344664300846549382935823767103555016027763211928267275941624613604503729282123982922374363020137131596087626546285332359216362114496154714027847716893762634452936676276682014404442045869592812604796009349351071349270473322398760183874097022586469729855704843511332767060136770616584280816776857664318443486964987103862393573880398907776381981620127158381644404940773771260836773584635036348586603841043056969115564767059955059984926388778664856579799443443965134144961878093402274081020675338016430155869934482246448208883813711387272942473401441419255305444571566588141536058527356756725343649703219644126256154264855637609928554316228816335567524291128207287067881987596993961527736907458268066975217843886998292822634943484411988784477026208307417471375549964235842399755084785496567109178763792048565808291809144912471918510597610380496368056655478922577175800611709800234542930656764554010696831761079608191868236925638000304181547681642404301525291443447099138156092012179075908189868825718798192588807678963772971232610637848257815466229399324085651608719419608328248240350352291314330294452084667991580403367200191985146055357707702821428045780003016679707277983025590338362717750441943109566662492307768866129667253244916933146877342218596135695892008101017727121482750006877640262970545716414350243350600144816899552809013445903186361378103173519489143613699004279987225205346203560068803663052188948784295087610195730726719740991360078352524730992816350879204225729241516536345181049104435281)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [5885441450033184567866650728687838265249592734585489116161,5885369595302464366998839373857496115802324172907391929350,3723878398533656423386828164103,432814187241785500032519176,1881896164038821640171857726473,229718634817915230876290060,411053227052551430178753549,430395450176852902573919246,461828554846783757162073103,2089870091524101065322899196944,459410703171490512589704209,268413410792685548447943698,297419070489683290152422419,5885489346362122229410525439278184161189745010013362899989,297428516465756881175825430,302267466461288337593027608,295012730969827117337168924,437649890538265012311772190,309512165698624911875787807,295006827435313357928188960,430396040454651061793344545,921946295269228938084720478786094714764039891421121570,2297882708473485950775833807907,3763492480381300652287548378148,2535598632220398332131711667238,3585227903141820966268334066727,3783298312083885018863823178792,3050435385071423718998961736745,10385792165138046732327299279277098,2357323171399789150555843480619,1267804149599607110458292784172,2476095289357008547439649115181,3545613821884706816270802406446,3050406367162404153156858858543,3050580461334937879327292574768,2545485223440379283344898870321,19148892549756606345514295965273138,20284846142890571671777046179761203,394967700502367773281633766515927463020090513338291490356546423863,20284846084862131555655709886139448,84416120105892372283584253660419345465,166173459711564787401826440767565614138,245205893016832445961328948057747209134203051176958148273136127035,84414659633743162039783881108589169724,170824621624359677418255067632196340797,85080409585209414523171599816181042238,10883972486082852280463296035518638619420838975,85080409585228760140478706284349246528,957864159686837066792788208151580866903613521550822465,1938410543051345732513676664639452020657218,1361269052039596652557357858184139780705348,138851130853297562717539738885108193160889191287877,13738544102721141316718670392890527277299354694,811296308047070168921956520191716028763208,811296308047070168921956376076527952907338,6646139355521598823808667813644727087652588620,17039108837282381347396556389648739557519084621,29932359987406304081859536187737855321223869108247726457277528,111410465881,116242304090,37781165914486098054243,31878135707108065430631,28041825482103433350248,27155408843908717104233,26270433493932590255210,532836098275813575613188315771154454038242495329913964,280504144097781209816550512,1125480859335222871217788846145909623442987050960079986,459410703171490503998753907,459410555597559907776646261,3653843558058097915829183487400761751307543878324062178423,769327526404507230200763023227537997111733727464967294,2476109798533888076549882563712,76335859274761109732188329923704900039292100454611780501425284,10385831767129455318485248510676102,29932286430614594444658253222531313284555309752155813165452423,85080409565415668241176032075117284488,2008716801963675939369309674876563767816456731269819309967155741215882,625340747904521094452598325954432509392296742116567213104320924812,811318243473601251719489758502988584602765,236622380763379509920416237573817912463,625340747046260733112762058525445792032534588395270766972474674321,3653816610160024158263334106594019716408128859277110168722,422942884547028692868077127324944619035613079752485943283767233684,2476177510334213595613159967900,430396040382586855653428382,20284846151353052409079450402704550,166173459780877334734936629973856963792,1002343058397701581851785438898508964246400438627415126187804051538368544072063033523747573042,163514841411156997637947267737940413748,54446600897142920197881756358563571744149668285755,295006827435302360934665556,6646139355521842212723911485881672484808084838,2816385673455196611443610922323049406877509397394873053034204439590469134723468696,25075090257750753704640801227964547672313586771738439579999852935084654528555481976223,124239058483287623425694902891930217694114993556900,29932335389643918003907485755552280485673531498831896675929555,16455731575859595876618892112086630731618542322701221455462718254124682719,3653753752801211874070675290215933062243673635867870252513,122350562650108132365184313428742264277921077579852797030165735059525769506296468895059455]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 68556035622209189592333145857553693849809748251241849765305328089894146596125544044547595092993468085752989583223676481168399610243016337376301924066354438513526867406356019151286693529779880120589071731925603105357192034069614044127283820749147606334681292296989543040114657400762126271603186411332247286850170119519530863571327958417090012487537364123238103548329212819256005158354344033835691330497996266876672538970389237107983621641040040001677836803451986136246017144220804607123408604583431129634330764880572445166792352061583273876443408162902939615486231228683425539525298792500977212837307037611775986659610685804669104190385157474468044284403194171907685057074069505949925556547860779563697898712353531275571592944999779434564421146056331889149637941844521976214481408058323595836996684265265285351882115645813235967098744441660177285908735647671865665245053091233810290600580082668220551791775450440574190871333439428891727355951898384157589208443895459613469184303508260416609309362822037309796743428088406978435208895181968546058308300597642823051357048113959210236674609315592822573253449915927096648376783697712499451879925967335709855105209871829515133552055295321909945422401073705251197432912382209295499077415214083821112370068008297434769201113861448390564558934656197155446402943142187226054284945544546518396454966883492241333629100552402160672140487932457502790291307046420037154082248331614981899481527955064048216029434530337250835858318751584661484405107579877585125397723924605368867708309760256841731592800287628383692338691236010654848582820977811311448978556266618486323351968348790970169626595095536499851934249225699531742766183358654076965692005857147054687380343479202179089594088275872496560100793107401080358481202906995731704186730182742350102550301713946167889666394480628282772997795474705506695345793725332176897546616929397155408750949459744060955232824202158547499443585879696301834502649407405130789806480866065454598938730275318798800812260241069773891456600752118809024759279848452437855562886463956564179588697230142422895366282397045359305551478973022477804957942869244991159614374792139320694465481564619403227695821970800492323198401418122939622559503013444439493043526721789289793150248931600555652312947363162840662727967919696354477574736406271470283341033561332822971157674721291887919101297923184503010361952556136509294960132392264392729467657873604198378340902603394663931764819939385137207166040022314836662756322987833001659631863237089899716373510260503046916425778168660701076192869423907600742194556575315751227567401213276757166674599774325632943977576731909206896755168267048957277920908408567560546474353117154163520589012577892925101324558949240330141467798779947882123016067499078098462757094567805634038530234267269449797822068939494046072625572746820086450603318441070112076460414213068945801152861069944151045852790860586805639785485186324859866852642433808958825435809781173662570902160155423584693738047447364232782668844850024315928574370871820258809110269171669336471781724146489953628975250956042464973958062734130333794922598051334475542555474091767590794804427042463897462924318096527939253074)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [19960268175372817058301346541948594,3316468407760031182256326758840685822280862405041428953674392028499636,48212163042095496023142393475450403762440726944576530799316668,3585227905798224174874593939134,49017495839245568960829907255485247082113452748021556455591644,309384788989194698794409927096720330820883346815808396481297796937,295012140457883555179679586,921946294912417014908230508523943582798089390174031716,7552584047922520186128224325808335164794564890269160755046,2535598631481681683530337079144,3060960298033173809816444600664173850968704349948784256032845894993024645138632574,921946293975736697299753491452401283453993644922130398,811296308047099879482898991013745348366330,297423793991198609413722108,20284747107695989085381571698708479]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 270962174206452394010223428972218187799683592689343908377127910264046548382061563923724175795218015728232857749594254275692705200931386128468295026640274725806318575708252363471232419532316877673232590655645036016440579382855563531211052045846943065153564887736599952695088402313244372718389181429644507942778282897816048140014726044420155350636806976959449891331924456637760664092574154462615623249276234016373242079717981196432999278041613294542949625841192780676158374939262344006707411329999125918131922436535638320642178072452989604063904391509136785901799636577269470477623670061673710017511283987243008200566805258609622421505492085936051764057659722594963884861465773652921566272204114118470029147106173255416079677061725554145661202671762242458685958789492092286745394479659854117044642951325550260399022928283991292988053905478454343595455798564866208034529728854881544504124931492209343224200974047372451550593497153060574900764318714571485375565883945988357589489942895163760045948483542079358268780357509479055729114541602478244039092449583814614284642375123860608885318917804905677171348625278751678513773136791164238402971892448755218003035955204379844815008677405556677676047417398499350558613314807760861362165251272641769122487652462053359309353470738236489404369530553678270876336057299518231067794574241540425047733376388295975283563407784710177686792934104329447519326457962897853645444089122861415521030143486538042851265327811093978912271803649430325876891971297846981970622513278997293064389244424122562207389952724033047524587590923604011932235208526546525741738051317534659680730325763925737101941239581240656168598284621134027783098132929824352897526070140448218974427629993823265887317187425745036260761421387886103549459631784076941072972324731140405096236178371546664966773242189860444984318386077934971553388143037624184676987701570329547917035751519764272844984524104677206448904595873508227420699273107184935823858092690232848405435336896125730205200429434261565723252037578242671907990888096880697246104113330740785503570706287695103440351769012372677398799923497046233991787394066029079142432080903605000909792397606488811703155451597149510095431214452498130911763337509726792800587135465986988054099525112767725897959284246162512220902785167827858041777672678671214745580797651386152402266492308851897828814624846166471114908105271018923733005480443923414645897362916938522931157726720807575429933290223628784055821599079860054922434149003354893281289527792717138158272545349847327529527765724886261304282975264353617095643567801914231352139719437215301424659581230244443465260797786762688000315090736650843981017208430615320113950195320087127870975862514594038705648298475675315490352547530619351830052722032266786330067370321427319941915136921305069209071904)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2436562212181799795644039450633,2337504041660600870256363589704,295009779274642124652564807,375994821654145085757935948,696982703574168054883624878086969122574676,89893234744567835771048044759817388200389831348568,10385851593519833838892952197583194,10385831804613682916967308915265883,696981374102783328121069743014836098224478,811317576425417068569090312057911314928108,6646139355521842212723911928945806025077740018,811296308047297957143035149798447397130745,134803144483645955067685534928220758253559073962566573613430160337759581655551]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 41629660622611890707658973798320960862966562673694367739536321021348866884734566593154503634064155243308777466688230395072798245429491093359119239114841557923307585365420123843785798122196354068080416525408092537404207975202442484653301133264925113142355855085357254059848878317749332193042170652479386980289169636487320080820267702413824857471947910755481637522239678064263095258677409490684910174242074915018424939963039893287534449696018969102963502060314699688642542128979732361351137393984761129996153667992892238227279113999257032460622101313954666272355980032821475198510728630150826008016245145391664022359132092921111150109725057699371990076924270568181708534144615063114333300045925376231669494919121232075779721580310049368282460754377501053013074861052738083188795817039458223858552442738833800665636842683097572704522638765935563664113185496139118721574503354045676613510618993713550647282343606356957434201298843770268701980593340065167308465547210473588304479008969845336016296019780209860711093467672095995809564988585958014403369341417966583066957421373993662378256354496335907219709846841880600486764395245211022159257798011253405367808884390746565238279371645347337160061648162730657910585159325434156450386948997327929739888199902426980026727558092170568180712333239943041612879590937610506711526672654849494396233376831057683520532355377608470303044041228752272184624970222082439808130851592544294764508219325798660176872880904402658003347056718188750471128089246417281078035585279205523493017106780950786448558456464605969222250564889050602365776705188226764660984952038193133388640219218404568900497897084127444686620462617662307222008957817403493152139696870324410889159626499146315904139174579154391427076592772249741835388802551105838835033046747163080413470638811481968601066041528005249534299539002571787974365836240216601115414249621453534695804354553015076371971493402569803749812837310850445869844484384557878524363728813068789189157057129583029633395345239606085545412284548845755631214058892368871462472458646968587145920834822997911331619428269670207391288336456061352537136533285113471737113276385331947032410282328003418860432076206963064893338923564587022154849414890474072941172311461396015113126245436397744087254408985359374159742687094027344347827072829634235509460380609942048599456401019535735785520070390555627295938089792504590143967009409440165174586234394005070872229289078695769765477142369637648583560693239211131423186912159074916208277534311131419943271619748371713998507407085874235417343391806409550971570704819614089772970427884749111176772343477480626912225576541026811245814148467836157243916132361645625235431734678075037435430375022196521672508484296896657677341845934925817036910328963751049220790433711785619415788012747752600392718265639816181950159997940573)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [99035193853405747007189818238982607387,649569158257111052352119955270670506474448971455451704,3653849545830306033297238469492223651060961824361654702687,2831225161894993672813264513833721990693565554699303069165970494943882715614433893,2535454752336935972953032118887,4089547767405499023,309521022117447692461953709,121361441449813239111600552129119110939426612950188218684605005629199494623331311674118844,4536632827517803472010235898513196334169724493231039632172,7552584051210898870122755891786436705812226612780919083833,4536632827518918536498735580976066178746179297225202389867,421299389324549340594265677377210490093050924784447988820987532143,43391863827820256179763513640547381201992480830245739707683750,43391863827820255243104986729109903464434831148249355004072942,13114386135663495896641234768245416532855477498347896651089101931735134144051243045887]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 8295191383968353497382577262439381886246824619399551077116589396365858539962963773703451763366997999831833658458778837916428364394794066390924118558843839790626993111312293130202042733031524816671516087097694411996332057109830048791174528497844633693759769962401224694700531665437043413182684294149151435520493219037690301111561300265985994442674734978224727032396755002634585384589437822465679322352532787000865194040499066207319637618833331323232175626248011255802126672814266222597378629961026927611660147165863178820529563672154150062965469281083404781385585867365269402430215321443571042401956102179237297406656858984908420397998276508323571268603797610833388851571277767847599147753133617572493658550164971098717266863150590379241273024111725709419128915718253146319359575262017818687817421707066595271308929939501872669391950559559091283925215789757584985059306495485261402723444900499311525322635587139713737671026108386831338007013921026105137751117698876182569908812707280952082211870702700185523230088050098142358784197438081663935900106397744352442447356399157324413367709259102459248465574187881196854670380152545013729244593773948449220256181438928049777780795870321046962583805900303549200890622169756376669798261144505451691092100968177399375624405015054354136298681349974579381079150369366955611033491045373586573383638053894079498340113641894721118083168421410230018051004669894372846395192557963817914589878136379672365406781150928923657527420113638007572026106802584375965686842368119414971649318153943254528308552913980591226364616022280910721774008778613513387903092667569300411399058417379741564450764492103764245678337555434762489783405690091825238121002643948005164113045553717124279638708844616160570523046127974553058780281832543616361703193429642083057834036063299032587384699399298297802525255136920789179986727526180205622190052527609258710007681418838622005291279167476431034614206317443432664309185402904803115523121770181591416974335436034580518059573193172904916989742906300426021513045035679232271960139665478869076832957393978216775921945542824909442765866318908729750245368141085029703228091019439331039232763413358379494771191646951291798455927843086333246043646780240487182385153898267342917730162812611544664088398952635175414990738280910139360483951828839210471155134837779338273419279171846668051362338962101880798252502043812176965368065761622134587008312952597936593812837370552177733103422203699714681500495882390211453600187325326246031120601735825434542808041791841298313079950824623695063863259198747455275003801445595668752595383483146312115198880994182697961916336227576427361946592441940807898521800950382798022438366748333055788356507191567371698830064568111471241837234912021186499220033293164027705459494993711680499131450594925261546901913738944)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [4512112897768715079314839533657482249645672908339754751304,54446600924371492862389910678851344649988038645235,4021714325787756883530705215525686774637131092745740277240,45610056314834561988186268753633631416249887447766103508683905744172406270,4080449859364509287353903830527]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 555666137770216610203012473289561969060152144294394147187149040230979408207547623452936028160228193808379097037575964007476180588104821978943110593938877334336724476982879910431699375883070427575344505227838031471600815867766658533370776990832375918855429413815089040283010265138584445129367998676226137978227906049147245095991083542022564741067317756078562300724675005353963931138570904064648486477751245303390133055965394353226411600065747299817376062099741771778798077208008839927657021145342705019240575985356203931930119384811525962778111839188406646954226955636972673750831921923142898103104225021786048057753377339099024420662590222335254062976116563044030158013959766828505002943860139219030921521052751436006471604352920788697935931906884011060724075756051829587755561802725513073752631138220685683297363045436429473293675170611100938266227662624291774231853429777931181770614321731631093987677256187269190033787273464364292441337034937535966580436513438814224669821516359892226473010143096775244288711091020181885028188359336023405950783906908837425451522928556673128733551028120552051790136417740790889166269221230201459462179142701454974684946897491719809259328543474265883908543707906725781968432092828410014872092133159516307650100421415900004292204747825445456900067565373715181002267777642975624540436344521684660550189796337582921630228031767447294538291682479875342536785852067390784827510343397099821640360953210986535893694611830864498097353228886929085631518829664133487293873013569131213347661714058542535723851075132694263270640047134027547536805416770547604735120880036622641394461587334322159902541852400367071253857546982806734872566910302632430715224982933387171242664788637739257595904422122557359889162326195793062374252027263935159252740246616864488385947644495399043377555230047884317573734205602782147244415879428997662812536751068233403179126384279655764963036702846166671302984555392775568792369286012067892359419533590986331712134331882119787185048805984793683926066827989836615304767800672797893621354386254866819159124148938765678501235887145318543889979183162266218352968434873004156480641367978076478064559977944360953218803058564853390829828718895604164401690397638664643143182069318892277943274126521057338664228296154757008736125105267954266975741913338873636364264836805556417756501093849421234662831555505906672953332782115881482599242083581840885607856153305917616845292615581341467560162622156249860649778474522441397842857638375453543606376530827069719040476116903623146680151911237995660416281965405918558898873605183872248846217595796438829474719687458691590559715775320281597608995185348781020312811073718179855456680955148101104289730318610321206738168583078115894639978477703541466184525041844874022964119142731672480780109992787153331182221809799220252601)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1749128177703472388424150137989743501056646576492819727461374040563611137962071557,287759176592580082392258054,287759174430843465161397767,33502782352260217525831,446026555887488529455229305357937752480730360287516276,86602893121250992736248324567179502840800774903420,182566099571367946927134341,268411197021341888339990167,2436561009454392650077930542744,5468605631589161566970506692212842927196560524808595363724,446026554861654250322820640847294711938905731012417462,295012731132145826366576568,2535598632219443346883050493881,149922445516137997934712771,226183371243851256952071508761058500240125757792241883619060659244514665224184,2008725030089334037200337559888354413107725527310595340401112335177727]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1984467867133954350649497170852268673521117175598003917774455492535072086264987878169062467482119308328434322946722513403259209526361893609793808472998711618606669607033378235476615095903366746215863574807892679187917363782174164867738303577835580623542274352399628996971553233209529865914201435815697796587951234748855884813741156194559398724513744844691414812682973787607983956446812370057638879267023447732461537148896338386680591828132676815951799025402752742701730864239277715842327265829309683155288203984993585538199665546259402113759630053930832371547921729657792127156649168662141991488295409447424666703354456766668672481230451361253367365669493077418385397700827210773452307032247412314827865781502739818427257244704182880631986787500043583671525928493409130613368118363336072101358767432505758472773937751569096419032285914746798319733554486264479061657034500882667673395158110566044651798637580832322511833988558717944410964174257239415333636007693025514685913076578411701883268084651893243245254949273384126799684839006337443168633734808996208793267833512451253998856239212033430925112704085697140281250066912682428338941706845949975485715020190244192955486662264616451662191039052360739909947995210401678660868469028797067794783955398872131901961213931613257493737428082798465736280489130161878811081626934109013117094650172431518366674561397972342196064573696994595902029246086691590383715154010289580777082901575525544237650858994262728310387996352900206462312669677524006113386590431086702731670797438932661236096765520998851258962518451856523670402802787771712818019515022895993729476133947855013176256296434538585731314442532678391963330024172372684850717981798374822327927263127236559542739340629599977239268212324253067960761346012178185867721803170873020426271391460096958256160363608647690919275763323409253578486365892083344151762026436351562076198522143297817759524516173047397920494115744016043034547731523602293429490687625850979680011465484218972125086872477904549645018701811765864220349844251057556346431056987978373566580897710387293299657932389344837163417331138461057349175859668948853526398133089314383661673182032697508391713236058811587380741650676171402979815815728651284346402616678730661802049990441154562278062135768301828624374839106270190313363414715499324948959356673222330875637425213724811307455962486786470233927731548527447796068076571818013051470425957787938256531817119776191302322418389905108775293065782326376023492845718045669449971830833497391782254984202752574868059384205804249258596885636854043626206702176985526070603297662538550624911166154752916724588737672039147947573861170783242792735428580968550510789354331455447538674825982775692975596472714069097578675785242689626191469277691144887179653607877933813463270960551337000078866775996882572974260601257428608281788067900561)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3451278016533682485429317929707726448012835717838856554310007507572752,33507749037381269130146993613133841,6646313586077016566294447951629106234681907251,696981374102832885623539588053488385710132,302263924812412622494980161,51427829085404842557025326884441825453980949427364606380005452,6277850114115240157097630831379906866631866856188138149970,170161468306607294717747093108501076052,20771663611648464424212892707149912,1361287665045284356579710550381028131133562,35422054438827807987839,2436561009454086264556117317760,4110115682525761090597178857642,2535603468217941781359764330717,6646139355521355415085174291567930509362125151,170161142599512709235038012847466797415,163505510452893620888760570232463219048,446026190467613832575056931753214752900967538250144114,2476177510334501896353759451507,166173459780896679909233674676799887733,45399653593874533872652548337984149236894932580068944149141936,446025824958291130988676524176293130388798841725835707,446025824110862813444512844797935836028161104498579963,309521316022363785593575935]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 44146043906751595175271964551206440873316820063937403403640432948064907385197016848597976668196513631573896544781762130550047639697496793975414546425046980368470649418570029699470408465654514561365514556973790779658151976559569622395031774622972904553020813990739694809012672058941024007282290168821719432083016437243836296171518781038113784497638389056480288954532788925776188686678196460712644661555900231346918435891658785293634401164294582320012396005728940189214711291947028251068940219241400327137965080664310234296590428995333277931217909942548016376059433321114812337296011968060480017615868889795809001258778138166941192953123567123617592090805386588121749184600394711001269133250685405953707557669776919054745426535207693667555028501443136280390225239115277724342050604328260296305546442892030271261364998248615822737380574483550064724729058868405949120875278437037591206581290641113948733172750413351715433115038982432850619136103144792561248305206799903634504765632636796738866315067137370894258754515018159288200122662177341612173905622834592787820346804411179825496386636590270067213164479597914676275370352143431377201140351817775859002906423188276288569861494446995636767844558794615945720031152071914493840348713491537398960103763754748848525531629113395515169693981307288091827059544492857701075115584805158720499532353933819847808304855340076188836161222054929246523730908939089281463896290975600847588830638439801838013353794873312460631971409288062327759124786676419071300390466738494157883792143944748125953377347091887855684495574229359136972360748136352129281163463051848249696456902739155943871402977954574100735240751239250399384265492144538354622763050861996845792416760806895923421131242651670575866838807308136518845313616153282631720077330344439374295857530289513837655623515789585518878835426770062216206272281292743782488034871680423024893762338784449877428195713454857559154089500863063466563971646413381069165444115850805169975587834754327890676062130225722294340654888050113350306462569682944891951777208120135584106484941683886737726061768199969503592177624899135358868365261656203188548314174569927064268141738302024350214042607108837548600313465963680412052065950874131142498885642119790712069159750440724434057161906503291451337430582857111096505247680974066941952195009268538267583708996232210886301652379672028881601012132582301982152313055534176446349234036592906784327256166922896246346391287909948694220526175018517631733949458563592316843479826564536650379003442455178903117444410203724799709082985518343504925650730298637253063145855203026637588633624347291958117767895706598071472285076251818253018002320311416167036341649183367309988274143791515988305512217401175251627640916558186701105419337083871730496623873015454441935684420883648755754480062531965155330609771309364118036465801173974181218787707760790036827067479431251564133060194615896)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3653816613448536646729056856310960801657161235619573062324,6646302697041275096263617123641668418099141426,61872534221854921275581989436468215166093224717007043116849973,33507709420880832193175630598724539,6646166584094506720878231773798695710814559191,37967565136181721528729522452762102666753094079475461494070232,446024362876823535888220648780700911029483970055035879,214412745690439722691873144362723389623329071481262685491118320497242691001328,3195135467046960291994629875128164582250623190931546924803532453239807]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 57915842825089756614347206462661757377070554843984905107729937999337709388021399086759744728187935036468524536419215890201181453489576648315687139171267912789886628809999513753631794389344733826521053653052438725848807396528036533317903034163395888957021223400180139773047900144103113452844374316151783606956157569484579285969819631815644520186383925834291744515685015929984327172582242189618158501715879659646721219758655765682655868331409675854381694729515149939566433017143528770880400659771569164233823350146584515014536785844510052218769983290031419524011905690996229774385454086057767206188139594758083813365603203676532106308256974560383187090484945980744808252168555576880906154066425739788994785934463317726057135634047156495454283664949904321970470716500506073195450324818498312037013923541985159349205835406330167170600662497823689784741957403056115896922562113714410186840927460166830564737235486236693047522972652911719456373442466719393200039335252020323429970314653255954820668086670109817391510290154968490674462745990833002468268166324966587188058001783299390820829341384688500865833045573218816327476947945151177952626133378140463247133501854402513222808980597550289038356484720252361824741375147862325781916104995610485076707575053957266335212487375202065792388666952582274191930176512419380743940696350546070837132883583023548325831635005704162414593147996359029516722709835281569736690565731292259317985934234925205651037722007048273279252905696974867190274085037168715429284724496258480513653939685284929985190333525845934578225831051746216810236244557549711428167544784169875411481397849501934554534010324259329482774353989062476549281258339052380788728265552272008813179099853149734242386225159812087363336398196601413790510750430128697614035761709332359138022645608053527208039651620117199989486286414464806509741214547554891603104631508465046000956165241099756702936955353127992229858635858138864373189000217925642516123169087337012687581538764843506583945328303591791764332745067565394991068290862373263955825396902369575826898959379397287920049102843000564010645462083162898509340019741350902984831224283202119622266023115633395095959248045682798386442646157105958023598177403091169693316358537254328977258879991849635794542905901276464942722036495870569836551199951552931813060785617641993686371151645492592163489451911413480576415538696070221397257228645412958315467076920697713151681637858505757042020722857027952117283583307433308932148920798637422266391722908510700001005480501226162372883428657032049310794622778744331051042685301327942244421654819320142077468252009389562578460958698027261560596596844616771159929295099853671850986002147457163632116049256397290521027481991219673854210519574295059676591040525831189634754207995030043868768480196744077963295829974957635992777438856912876726129329224622)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [811296308047040455943014241710488310176947,269615104894183317574474934,309521315283769035771763933,80756752767436915749237333724713396559427106954552,9318018915385867271029766065414954899936384141366882393441,5689069472057011675160711065654476149452509388840127880629,390014512396085354704372740702795577693619121114745237018092953020,47611228630646106050702099107343826840618826328411160219409887,297422907880780989902577120,3181655493713262306601685786336936118520599316297782974760925761822189,1137453480882063879844836082967979570972689345553554926,5068851760413954280650546511494558653869521217023927664154230274317822,372371142041228717694541311]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 4173925017553239048926617640417093901929769287065866192996505504629544369332368783502135836602804157636620788419448764862162069418637507484309333609021611860477059506400918174825573608266103379632674598441924120598266951863904226432766246707496634885195599874057264517394769669608919123838381784244535418355713530866621217534646863022127840500967689998322723958082815425542426264520948163932313116508366410963588543597569590419774797253662273459507140549447188933806993278507364251761800921675782529237853925449412071586427811248601045009184078072719213870516487230628687139426670062569661063491789921468741065959733558539033921696107699587665738490043737777810825166467737605251216115960125496370154353059061283222754535319803510890637798663035966578866111771253890319389536790666519449795855855143704780314455709058982165465010506192248249948401871302155861809650439163033234605840722683199693705315378923256068029815035180101851646680356555828683433883648321458633886721742112727886566892342757556421460998477145639201073491888882238647285418330261094878488512344586108659938696666994516617109369561141620781586231264286566030650943361913317815438506111546391940382136228116794532244479933155451913852887034123231133185756920303647808036807813484853798331788394070389336737386911294894642019668453264463698257129008163989621359946833471068530909398157605409844489164720427587700841467400936683858481535856344096415081700372485465812416838716372430585466409832697797431768061776164148771042264640815138709785001946940079719453247832570314119008986848576938470979503642085861921310800452902645969906253143475861894915998682287515369869961402228110959227064652407374834686941278095918985023834501622640861406531736386723864959875696326601183361468691933299339572046756743846147701530645307257908023710308348661603937751915855489572484716746766783807238608885362242959460914729430293651338384639364616093639968117602043244671615652507792409587626936570841064765792265507991346988378912166128976813408837600111036073454426077480679459157727217980440484088221085483414881988061019575344166996867992017081201513880076506569268150607154080770368164720956464320888678430541672260843546932197394638765678011418513856939070763114742427926411458305273739319510645152523550851845612872596278334866029905448656349832385058240491095268908814275438681700051218171770498322550342277277527191463318864600572313539258724034505522131288221752379037999218625224297841227726645938631626765948751323692273589961507362400219505251846711425710106126787273650281887791791569549619016590776372054497412301530381504381403721960150532795204943564930338916381737817156776130887957811882312271031257863405226587336795301004492423576590485354115145091785029153346286238505810799211395763441537628857750963166015344266956060405114664290589728138414105461269025432111981990004448)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [5689069473519137771472121736884740898562637595922473606751,261151443565225011031268960,4830871970267927904816863529593337518297895194371334004326,5689069474249888590137573195986583314920779105750439878280,3653852537524514510597958713230652330036367480522940538513,50222846354296257834569991226268893160034775897851719320526489,2367210971841854712218177527458,6277850082326330578180177496696954667769193554343344660139,694466488288209433003016487506649920389286349922819841,11151712107529240201722459277768788300621635336,6302211370091682415890138260727477761381143426095765184265,3370398174925292509813705374432032600337600306528910319684866815221555,2436561009452933268272908623669,54446467228793982893784878780763098266763497758686,3451261559075666831399510540292740648300369578078449060499788103868397,1823240542569537752692297782796288233644855931777233601835791598829691092085956607]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 11838883069974417152474706498916586574631244410664832145714669626366156707261373465413158041141865178247858273573527313601687205131181082032104290696500073261927896517380303983263653421865500900597356611795356457788892026142853524859593211822065237835859929850663566869269827663653389174049411233984293415775286743537646921582249323247854473681609385688487876984794130881373330519941284250877938812669032492932987417422767867631470208206823960186984283856468764307101500860113037414068122042936146246451798596273746339126461977684847744868755160918782527818202637818379423751406486366991443028592221138938448287326447119095441945398915767425126103994180663120240577542627159412429550029868909133483617459480736387672647790273873309813258932822199454041337289154402125617533062544821166702503293474072428861004411389743099466517214163482213216517837512272591965689241123527420740551281007316080845744741357730205620217868716432240203750466212362392553459349820014757793983675606860370235315001015874409265694226756008077581808993724447879997817698540343955363832524733063652299119386681566851383964957845745707038848609024116065854477150986030950733782588816205641035612970695191375199510074891841567363221310866332451090208763370079254382235875300356181478538217561939027133134057880970789807128166112520583622626631676966658957703580896597609372216208069071798105065276907878969340209681856362364349700140417986001286264181707982589318388225788670194801486423645735362227937690205768201215292592643104654193707315718441279942911254776064186247098663583708306131907356075271319137326994570792989949935579291952267386231465536561685533466050065384674952646186282258044039763867764769559897132493340551651592722089643226115500367274362405125545413255696098429230247071068424756090329538513448019139563154727897504944643028763868498818424124639776710497394958175855472990243784851121690235039373585382080478493105209147217763467789582942104771002868695736659466935517537053623752229139908527179156850737952216797492975668938488637592894708366258484429054325682657270610722010666413575947918236373215522237778517889615885636664690686102315805875070304173597351033401872437109424543230395800905439315186875877413488103624724252890779506688425586781866090985711951412063826490078574403507574870358543166291210768236380607125031341423455664777202203031518934143148610367095974413475072844791982603909545789969909007820243083446863584131111346630928265040894848301093473473701494433408822299919056687445872704697271425740929290575607778163042814514120527986326417284894166010087678762093403624415026962213126924558123007593526589956090047202548812571351083443162336021878228118281671846560481140893179883181035325022387229214723605239676238827674201876959786868969884927384024055012305184257614877409659362548682413633327233995531507494398288101434852176)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [19960307789447874679248118713344009,295012139304887271432151059,49016220629322227165673510137272637340501170282310274777014302,150906690368001803321096753425908013015296302309553,6646297269139484752606368380201148891278532787,4634712542499666204047425307712528626282958454503535960383,5787149188865439352319107108852141175907470996378187915675,6646297269139484752606368380417321673392316840,37967565145164110190302818944299887969107638348866774213747120,60263830452377052263201828538044351978013463727596527107891633,6277811198344518559964849925054311430085556736770584797649,2476109802223597346412715401683,8344665029509364318616819875792587371137263496016183008969739724715312215039548597638742062064121,14389499738385057339172423768933439962102339277118547909715840174441532527779397820927]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 800131668199700514804390044972499209911084879852352052629918833534984715316805031440265918415303824517742084084130056117847428304540724858667927540836160251430474136504851034459270036848405579932222214456947187560146346870763508744025939703862256104250778234206326346109244073632418273302973536953839529043342770588872599038575944909001727765937538274468974134481676267712628125256509128379992292003177357275185129564549050064139466077824847210238795332777546989012489427990624925295300035776251684345746146632510978407479098095375056362167107628306652700579683337693523706679169500693191166298020226150770300644824731420645651836193035678234628878234963656695477807033420152359868907301768978702612525584269883560961753479171949914814410771455707368564190858365114322347412873341899899853594018373543945015474877575837141888952102966736307615672013958397678236987694100837804104825102844528781052467519336677140169309813184694799438493751934489230907667917940092155419586357566088181940116497510013745168583949309719144206669625924239979275653874265941802318654235859472917056145069666020426685448148973994437775282701376521568037377697936170423446713505372820937941981449767699810528395691821317209810430878159111537351141161425533048473043084710134404042583966739018043657080404284430584465035609985063159577376427941418623664317882803417825064734241825526133598158800591472093978430475856818302800029549079236567802051476120531151072848450255725277012283075283697298087737757494329768065695738300321723649212696692638058471608327615970202973967377708831989849574148243618016530441408247540357126146742379939323575170739158619010790807321148921980475158235347279912846566949110845565339537492127569049383229099995080238599898611282147004139149576537951189819729575368572506436879905821400303485353420054285517946456911756344854426775128855846011953584402326597252140341825058097785604639325124540093982580752823337585174377440115741472219747322399704429524783282566716221652930186243336277172705053157709740429743825970146050022835464216103924148765960622861269170796754257293334387564049753110343496330274079243347162568312798799888566772105753621527143853442627742798965337455748725097789933328398370315473348195020064434376567317750141701755603186592129349635294412537967771445575971147300682339129989888964579127006940404741752751560310307000691959554337990394029264076582216929958512745028884055043304048118988273617405869737397784097238148156144396061449893502589187767029147703045288005696398228327768998209101537066059336048829264674118924908058178870146512860242146030955152349827837031418692350250043667523274298695310696627781849452736332672967858085686714522780715819404945495948281339981007151248892621562919364631319175466707683571175239548691766741223316503788818945945241321095704)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2436561009452933263878620209867,170161468306544416700941511057235436377,811315584611753509839644577643680603497381,921946294912417014908230508523943582798089390173873063,5983569030650399006938486621935250602103172317731131155402,17710423676590830674891,82964208883345776777881368943043847321765793659245237317329874,6277547761942345244913261455672016026443157511302099690462,6277547761942345244913261455672016026147775418942123598816,28272869511444729114556962557112354744420297462428822789503839203677365247]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1253382343442022229416662315645426545335874220744053227923282154071567763663136563501510410882823785748103270147530657118849289647289158161658747895216014951046205422438924095748719645815196280547922210569772450930531976151638126273395850358300977546539194377088280446389384608437442027052479655856868406990383578282986681094305525749971175428520720601540478044230877624246539854984322098758279303199620648339645211416618714497239983178666635692119257724796348922017276567283871319507854606423023393714315229214408166457487853922252927198102926734019154110380713796534772078656429930678230569735137326326933907873781668149674934144720758158489388128313576753588732776509872473994224074893071309110363580315956634363499956754251981901430999733287079822948472029688283510685552593745449968015569396238469327093659259013897887411390256609132693458252505568456463778767931498508453550595269519110604652469943232818531523922575272434321254377139136233393950073371014030129246444775031055558298105214604376700202618166238285008719406436407447100359524100664111897102787231446238240946617011748255098383136094946436855389875959412371191619980076315521788577807303769085074909632878071371394649427155840708121323554125753768934515117357712169434435007633562746838581862261788352794085519940632695430861799198549294662542012415938027425366764076880459518351945368078096742740453410937325341260460895395891228963899018103124022424864452994538744038236217082123364556930210708453891275279688073888269409517240772899344497480976431148469539876502556013797216510530288969059084122057218560783068358352892133863432074696987144501420996003437290264428283970842259851039886859592105119065174508066256143950292084148499614142271757132927853264113070812070248799168119200741864222716212905358998977382783638237043133607587504632393351210610112185522216804623810268362488464515581801897356010813611963193250669102907551495870668130602849945811302260643214080642226918512903870370650118822340964471099687944501333428723760422560775058305503651784655320215568141332533617125146157733406486888663569338331527235402571923310172406234805784270351773699022604382345345848806332615568507578222178888754526022663524241159559877448161039165734959758448857432924445028219130261252875826311393715159375544716857198706314195511133352243225493969036245619092210178595154313352830267739592713010829530740305468772765992836437768263329125016991750655694845115247830840400024433247785469068763476084668727161291262487849885043691273207786784483595970375201731421861609287341173722803703424881411701953809687160502616251419155290931480003313877974043735577151670297619013505829298757531631576204404340065906697125366963368334666500531135416803842063519028074959378623977093148930012884258128960260920635161531038957)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [3653849545830573691258891027795233616931935651383001146380,11418792854571806480280397440625058141466191017,2535598632218290350599304930474,49017299649859935632102974999462688228002259180529619280258221,295012141214675230493140154,297431763290788651957249211,6646275474451921421186540053889246658756011337,93912185367523386053090066933279397059632586220874,6646324496383570391248622252716666779004233035,6646302697041275125976596065920149645817734476,811316247197421280026439949406963510469965,6646139355521355415077919703632574606579000654,11195785385970419907026893157991782387435889999,6646313586077016615814467522509700657805452624,811296308047089975962585122304911433721169,116926777305502828343635715398071667098677719000402,116926777305502828343615905939296169764653554918739,811317576425417067360164492443282140226900,957864159686679169791063780541003097160600449551623509,3653849545831331998269392927677614379263433248404797318486,811296308047070168921956520191716028769623,1137453480837462375490880880910650176461759938923783512,29932359978418433406238667770447084772567397682759095888340313,69062598666582204160220371962672938499575596901722,1137453480882063879844836082967979570972689345553556827,116926777305502828343635715398071667098677719000412,116926777305524096721972704271041056286523882661213,927932606109540787628866510712534837323006273972299102,3653849545831242713618836902146330172595709927509384422751,1881861097515036255182099539331,6646275474451921688584006538744567884992669135,34239318913358515430865,5651740593250984569447932276836382966191969289868301377153096478666058966766941679316884389242864012614231551]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 199699945328971407866651459229278713664612499148094993988582581910056085770396626250488659089417443998544946564893317160627912695089346935543088517089390693983233187358279507905519043695781458631167949580355079224160557277497717611754725929856188621403909786888486756682697442611923963311650114437014881666937144035309684230901201485722592794112442177911717149638391458954744626930562111786598630313003690876709281149748924514831102860089036986305273125406460985628600479356042807793440490954440005429793331098901906331197990598323211952556695596685429129477236835316104870046198937856211605174201137393811333316488030167729344895122188372639860415377503342489457025386191424457537046554317070958968863449370039257465286127772675136552567311937275659220887595043874773564912577362034067857231525107792208053363818879789870278587276929784581426349118155169901958394366053877024733025297468872293061117854051431185955983954412910009009130209175990508750974388039786282684498809586674869786018366469654523807603688835231823392606530539274880275382631548719941796316150595998984583445856266704884021578108011581296353133337088898664969074355292723032759473149848712098494134672232215336076882505510121092237311731727172943105110755688875326642361202842367456716228262717309622098246962249058241383509964439106985752046868955962587399271870030807494109686891241488174869654099598615558703390098704857537905009057315421934117573919344457682017467558333463299646578875157773672000298645352888113651691282493238290345467424429087758305760859278488073580630945357939414324142000575634115496635765970180427310789029226829208940809405240688729113193297435678973987741410627015988880463728596654575662814559180084577328954839831204448146404688723289385056032936813796339105772077655834274987620824562018799610680232283787466830297678997370615457146807362135491418295184467318006837097508920136260432279321715601352464658512189526668805499032292306281733289541211190251645245571851817179717710342691675290702200595045956205387214337253810299913374454567422465625969000210698538317182733438537880549437223831631174821279146683023805722239424188541014405142232979486839692179234406983915590592659645460003381229097451301276655006810647859680542550429239591233046659190321942445525765414727999898803388614198147429232184872906669123174733525031519590567221217662911759249441144524359215242683444309994870577243294391601254546240464819674250294662217486518882266868409531220455665504204281043412513763735070040233697543534481864375290965600384857098285468070883960920868821795905239551763440378187513289339845244192301324941454989183304397686753404946822884352827821334526230442580180782272692295373501860436572261111745837320747918702467590006982523440735473992475537050235042730450378063473444606189139699907502683915341841220866953715246026042356923440920003043960356921308123910231547056301843081838794120213158891831696163816)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [89893234744567838773161697232283942940420135937567,446026921262897865506300495425294302696004848207062637,2436561006207351234392226948747,1267801729386496369806012999373,297428516826132801823434639,99037222183524391370811114598691694525,446026921352100842977271868890733182371594602137184197,340164884329042533510907723744957240833956798042120487778820542066665110398936,25075357037307094138939372389192870824269417447503887675377217991721274044145629849568,91354780874484156827269692702327987146502127249377,446026919924804148943995393117714596847722613873502184,2816286172028029654411786930506156262476966683483492992440610791057713616208553963,7578561639613050090110289827146404652470960023893363247098073301075500243136391750850778583590068106463832044,347238424823656944375527984629810024656458040827739786173161072639]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 2300197197304855415823215612337633786390340982272790400871482969712887205786749030499720697649786376132324764021367382086602369746290479478776084119852015923638461408547294986734476084916403660511831801025318512942992530448853328711852309761328582425265146870906691635702123793584003740699330491586842122650040967508053996133957465757931980701629612877607929869293029972825308085989665151767612174395495886820146873876991763112214050406709109836585018621604019854679211193343925499770462464173381863663428243654226162246587801403082950640214208583860023585758149688412698073558318599705762030199548836353529628601694283034820396379460613724654671052445760483410638310161021247508261559218278886239685575462966607145278987833308418266025284390880634064723569187547221524182110794379485982228299489686460451125197495479407353166533502143823979904491258556754818003971075512746866350612163201662279893120179480153251623471419073858218992774620714097538232220427786351044485168841008582423212179640356725816219314437443798654703439654737602177086142559355678705607039466587508778518410939829063534652873417161772669130129598130661991120765846256866275849337370138698551742851928231522300707107270822256642435213887857030133463637578184268206212046249197385765195896307908774084214298174575671562109626102524926912949538242689273981726508325286956570734409336282334270389290293605479744803651738560059742124841721797309359727398953244733261609126811515139067946725667594875538123104798240875892984580805688398478293716922883310757846975148049232772512469368529116814989409756594357590049758261360382311088386022431299402674269810719915581559108731641867389264728272727147863474881618912902068810878316446307092931491897175761133720749189376837475266511988127122325199024666645174350640139685958662231840910159178533163458451806769172584207597209755731805740525009912920822046231273909314607332164528883388947620668704498608486427839125313831760155579858986865100276529017657298814691767983229879581389389564457181275361553810422456955765682030610483464233252879368975756724659846240929543727909141616070305725464462040967022134058995042839989083985134413952257821606318038759574764812353220423522197122579762723284289331137413020276940025323983377241832261823325955852366298259098816792016391218886387422207879619760316100340262350533908515975796663535444269798975335889512962224258058037182044831300126519361793128181605562159824136541396181012812648404605909875163514974165203262758367211277890740532697966230164680862461393811032409399015141963675588910958118842467172220903119204616646513388561117296072265575719611218648238162761185122420639059647824567297447805596660193928919086074646640637902095317852545128293860100384384538202904175657422619291639313202384183735813380056852689575459462519576216099071896263115021396379830590812412757605436899829)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [3451278012114063395355523015573656343942148178108517538874399984118061,6646139355523545935130618669297446391204735289,64284387796409610128578967732516739250201485029018550089181514,309503605688737197613410640,152339707436092420431505750,6130718549108429922350189381576214833979932356781546596699,6646308141559146098676499022706881334740969941,54446467092674389255253919564274552141635195431410,2282719846638831524520467516843474614011727667595464810337309578964621355815430649,220754292437869806312553877626419499902443675583750254289188513606034116241919]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 10562047455663022202061910148781074681181418824027623303672135442900689017884400161581499502574445595362142907253840194876621027520378909001825320721648103534435321696213745795580189833916080553705007941580262379668047006949119158086157187680758755489252383669951671930994841743118942964123357454507139464345178457031727095985411948289406133576475503837854261122324677683027120573100626646647271739580864825230856453842940715569376610969236705999202377213385083930818713282085100371194731023856483772619961579957195403730058964111373131565565564330394918614800538752046242325975289372097362878543832003089574444898707336414723064239513482647966744965178912101599082239399735289954439525909719638631279818651014662184108696585445245348747041732149786567409524636556336539107044556838276667514667515318297211466279827599968475918610439011403620711626721681406140031375682663048856613088950904813049591566172393602366662892440822750484229615818949502781808412441364743095168738006609955678517438410483185129926611550852023694506514932757726685450545149430359195871595932491295000121156690851843577886410794272637421890779713440915882212871809281010568816266219458534499037915509626007339914465178716381015465429200031017460664952829798248573077028751878810101081022241082886184291309308941148527727789146926529699076026270602597913253640641424144899280763947889857547396131643151726680674686643095775669969733976960962934791334956035391724199508491863372019333862282252284271306970839394192242725973305959888671534478261089210982919131763134834887278168595491875208451415394910095269301398535963726475121552887325603514983877858690612013687956821206606326692467723208930616018871665896231117643797143413259647774598839333761305247547407029585820028213803246423362792216620194978772408307968202996569926875410690191814361014330659189725601308635971078945009063522092992254041283927887793382335258886420227361203999640042638633856750286432260061157899449988090573816177884227591257648066594111564993941653085659361928302318837865835189335391711005819156640466456835980793807169572061071806651584511992188642383385361218516869906234623830080170297623193510364972071843884626020367194368055810482050963807056787326905785107506568870209838203628696033672829250939433704513159668231246856796069844020730570987961255635209399341073935384150784848547457322558363101072360612541937739487241672595029183812772263140927150186779016096233773172637655719472000416783097428812534277118944305132513023457873702672118659168101360312431372178538654106955345105971971546933228869309065862686134779131681974826399278276272449125953380082530148488289694693115915596047194267683879566268416607864522161612533382980397773108512829242857093745633184331872285236514396997721207357891253118611565845390975672241)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [6646324495716522415038193069097337395690269263,50222797404247861479869122989125546538417022398081292259224146,2476086827762147314934342314589,957877314138220676810950378686903876830677097935465177,99035193853431134449401725451651443461,69427974081379386910926776974389409051984526240518,6130658671019947226185968445666996717217351661190451751695,3653789675050625021488121084295140186956906511734814993172,2367132383989103661138165295894,54446690268929026160375805620904866935732293266221,112542272213835046219377902372360845616798000671557,5541994807695544170401574257425158676667902279033667119945,54446556453552848499217506585292397923023310482375,658548624272265168350551022226225532674747065084701671,226183592544683739737382797107822801721879988279737448439168498205510962277362,3451228632311974230752041384013253216898527091714464434880166927035391]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 809926880730524830702673027776789088388241022009669738048209063448127210859968225008863486073865803470250097543447216501742390061329191460016722733431035180345303781145451513722039902010539587860203334603514753651675281375005462208475523303120979385804690299411190549855155003012717626792533204385661337374659485167506707760267762080708591449234548528269740917102117887405951273609534397617783162638354400346126611641459139683785897941264142370291320541592998581649101799903502740709207294010388111306165270799521118577100390701365669349378482006997115451277344437596369227208886185924118321910992500611230798643766643155153222985129487744625950355949159841955823259422612168877808561148060509936072519718056427161017441126532746137221900242885357883017839537850514569885082482348028591819650097425819052817874759528507184428882342770201050189928063293181636640552202783025364217795896823728615913128873372664930814249077477779335216865959749298475943320128678029377091900253715026307478391834208887453333932932627200263396589621490934865452440075942196531969806074456172997755074894099355828756034053776020752540760198010514641403443238063295944252063264277270221134201440459581405285424425314605386999719477004540259889649099821882725849900080949786870319659018983153569533860366927172619422179946888921624368857834220473701052130393001655348194378369162193989374944980389097208734788604866921164683183135430098706680553889120313977365436488804892958569692085159837970872249894871588402540109157934275539031879168606126868872427536626844217057019282958606151995835258090598413443471524667866422203428844669250475768907826029749375828813286704307450121288219846690683820318735009249290935521588608509581838800214712966711634545240878940655863279093016617270503613968477442831631440425501456935299538565564924314644584492161747532583677633598317958496738231373418711134632761944727847630295222459236647430331843037285192580203720564303334423153683561549095319490612074358220478648904867403437574369465816109462065933008877766750496204728739498457231688124213672496682898282111153285405994892911983851838632004613598838814981656664065291222873692468631095628738669811694983622219882016063264844977579570806537957976504676330526347385805442284504145915866781537649788590859218637911130475634597953213236434035164778112396266802839837259241171643751548355088926705208551225561084158054693365730063420705905811903555052221460607632408276267734094973416883322060090957497529859905889075617188282543831108272510143385377770464593280603524625477874267102503547596246938610467369550220422677609158879082164469862571682537256618732812733939635372027735812236225659617486099404636735138530427253103811506808728988568420372749667715505002139989890546343698437844448188767039600117591409300071823511920976524626461593314551745146354208)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [112907647802842845318575582108101888794623904509148,54445619697027275385706698522513605756614244855044,811315582583423383941430836711170964909521,54446556453552848499217506585292163735842687217109,9220241527730969974437699163767297170674798801441447144920,12692404876586937249241,27609546875029797937064696351116991184143888175858794342520370367629815264,80389236361360494183416872830349832497882354085374,2248305860976737533081960672767]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 652279389312974816808530655487380241029039414151025547865394226348178454356770357417362729408404999129573713455893263433066516409978521177090671995167242692100118649647120362740584205606701178978319155868109090926081992875933959230649370207595989343236825803921464699481205361608448791424674857043855094309289879519042630623385067206605823903251592734473683774556861859342851826562382808794151614237929901382367137012238853411876832732890172963251883179919435032842829902420794557447622218093066766515504364699436892683007405879968435484039417707268021280230926024144720190350752077084635782859033103554481374329095528955090975016297991255232715317808304528768294110428803617532581838691121836392544321969925078266586818498458490812245739543018691433207376341785068300681177096733096590482316854767692077314691478173355635557653935508235434020974420335012440908876274573626417739075532382852976629465707321652343197254407334720937349503024307560267717023962022293050522003419990159731033642957801735159452152033492356164276546350470715236741285641876871515174695755574574615283754111890969374732095887982550635876812646462551263839861186352672791631327018822177375436490551626511692164103742761783199333605789862880849854277638633854680400161748478002232225945994427028979343132805780202574886557023744453853702892642328313492910643940884925823849502465212254411067254626227708101505146298704429312550055382663439345508649175515080714541560152025749522904358911832495916111732413285702435487304009979168869293905991156355478695850656179542900002710885279000991607093369687258067455182787416722963289913336763221112979278445837289372374726158739611656668757273942815318539523535795643471055048225657629854924030946791344031066295572163238949989995109483507507917455727455214164823961121979165749667967439833573554599371696406585777102664393703722200546451578225767285900419977124590529100124291118042783998591191634245625547780892639200687754882358172724362005473785782181312469101761499310751619979059478004435834969409384434816087603398865055147843948301830308515738645622173071619874953266138390787090490770357146535920993679130843906767911553228555437052091857409637586409265304390625975836595992598114253518405418192788411331202007164546903467370025632298776322628805501494693672512114075339594444702306232863369642848289888555866579113423738480768875141970536819120930335545265129208741446961473552049375634924175741886539200280641846174961860150516426920879069212183525893265570514530635505479156694765470987665769055982097393714964731618665654011195020699231498701885211618608000198442746473931131161791705571435300060815973079343446998827220514046016222681705516174699442456256458072911470339901402103619525710298301144309938439893353598210379005020807106412175922127007386876868)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [99037546702078049797537897754712272486,99036978794609147550766027231676264040,99037952350270122830946376699737992810,138849301751135485245647449131743683992505107279470,54446556355552856053983014023713432804132855410319,99035193853402120229730974351458496402,99035193853398493156835994908429840344,99035193853398493157106210886072070105,16770971706207245758961323524879102813278236642,811316911811419168857303740518231245254649,625356013963061126782136901413141020070428862265572988178614120447]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 56203910078809688961502314551750729904283484005871977058270340867057416712986829010575876129812626262784753379750437732533718092763511435340231879217628084820477236532638232507799665029384793166062905839827854924653647449357305965339362462606827179903503388661153129320260433983548133332592790576235303430181721750331442256550239292652375692950853025488174716794175911250752627727250328216248596216629632756882310654269254799876411119182894091048486902942647499922158592840244495192919166800234458478220258215610882248259600195844216258998905311055095684605379581055416108855255517247073067408963665477656037141007534036116692622585392996300616406803996777782788053335516002087169045207244768797801462207523642393398308744728878286319064935301532355377882977691284897764663221430400785563362012941480172479747233456455937287761989199878399030686820874675308289950236773638307378908420317240612263330812655000268309581785172085634612058358901021598487563620215408496093406745022826908303231394916210810942769662893104087390223335033233778464880619036161399264564646465225323146165638298839075904701330468622027023034529315934399369791069106272322357300230192720236215456923521370744704008582616566264642020660070236594544244675350400821466990318961662897650897384754501812285478751735053383479658329317373889975712679938344812351214187188988791148837566083733024585189381920352193236847476165439412486869634436949218811085745948134656362188272986718320852099408022898517055453639416148267742860012515834119429619480587573458591575419362481960189189822759213466103887197456805563874530476383265938944127379064402660897177270225659422314113290941684105034233446629881793226240582213536441519837136374928605899649351871594701645574999024943683379820523565358097131774406138865320569379247387667058306586980504910629599135233666018487636240218866362354052367799153873012179293184061864486498817143235150230203963760170118617424726492632506022927486829288318114018023528572313987034983032971404546922100576580053132778434020563276574508781940344918583650284147078649858711201540323215639455355781787447464144045712199732711633015062279152055780978029610252691418841035127545882245843130006768594623400730647280959893344110292974996582202523769406627344334963800797617741442007061205159719929676395924407359112811030489624744982883012127811588693379124444410491321502702563995174167263577306704857891679987993252986200212740053668566917021132313882167770489455986645906336601973891113106118113834271442177454476764560929029595253340847366202332438558486992232906424276639455138153678305303477556671605380301187488812810851518691187797056934751242196310882107915927492609849225817984946230563649201086801524035319164921579149512835152292250285837742774475745454718118072544796840000082256634110345939844701315613111177)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [12089257062182433246666488955203768]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 185 s48 28672 (Replay.Compact.unpack 185 28672 3224438409402403399447458709424324213196416394702440277162819598736001274768729632067276338437193285846386182813458895229091218549940104256024076662291709172908527122082374402856220935842638520311369970392386771027581497286387571487992291940790365948226007326731501341987209184442871737211725889934399185676818621299276358995847322403114182872822342932794522788404259190988390323499726795208392772554452728176077124063665706309014553005281649060692795758369734467096898937132982180158054047053764906151496496139144704955289372525656173557573404996953560718643947900676968757953547599629855650912371468714181442397199772330930283792792667934749545815568997519109978954503845943097028506822914070260780319887336065822760238311586837425494612711187212980613021622861178122951603979571341074672558410483730820225416159977962531057693177568080321722681019036787887366715552350303547202413031437608791311337960388273275743007838623937579156217646059387667991867266896669389695034632633990563080730605941367856652934848501544409423259649898202118568)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 713623846352979980220595494672540609313505280 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 28856
  rw [show get s49 28856 = 713623846352979980220595494672540609313505280 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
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
  have choices : ∀ i : Nat, (713623846352979980220595494672540609313505280 : Nat).testBit i → i=29 ∨ i=31 ∨ i=32 ∨ i=56 ∨ i=58 ∨ i=86 ∨ i=95 ∨ i=149 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (713623846352979980220595494672540609313505280 : Nat) < 2^k := lt_of_lt_of_le (show (713623846352979980220595494672540609313505280 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (713623846352979980220595494672540609313505280 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=56 ∨ i.val=58 ∨ i.val=86 ∨ i.val=95 ∨ i.val=149 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
