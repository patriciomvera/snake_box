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
def a0 : List Nat := [52349276161,43759800322,52349734915,52350259204,234555518615963271040208901,310099059052551,327691245096968,362875617185801,327692318838794,433245435105291,362878838411276,433247582588941,433251877556238,46981419023,249064399554955874580762640,59379802542097,182526178594834,332092513292307,340888606314516,393665164447765,464033908625430,340889143185431,393665701318680,68176969437209,208915531665434,138546787356699,208915531534364,208924121731101,354085430464542,354085430333471,420056665133088,490425409310753,349686310080546,420056128131107,490424872308772,420056128000037,490424872177702,490433462374439,94568470122536,367281180872745,376077273894954,393669459939371,499222576205868,376077810765869,393669996810286,499224186818607,389274098044976,389274097913905,420060960624690,525614076891187,384874977660980,420060423622709,525613539889206,420060423491639,525613539758136,525617834987577,182537454456890,437658516033595,446454609055804,499231167189053,446455145926718,464047331971135,499231704059968,499232777801793,55035859011,60404699204,64699666501,60404568134,64699535431,64700321864,213330760208458,283700041322571,283700041125964,494840100851789,494840100720718,565209381965903,494840098885712,494839563849809,565209381900370,494839562014803,565209381769300,494838488272981,565209379934294,248519427788887,283704336814168,283704336617561,530028768432218,530028768301147,565213677457500,530028766466141,530028231430238,565213677391967,530028229595232,565213677260897,530027155853410,565213675425891,31947657316,33021399141,31409672294,31408623719,33021464680,31947067497,31946543210,31945494635,33020809324,26577834093,26576785518,22281818223,3664450022650534889795930886256,66311590001,67385331826,65774129267,65773604980,65772556405,67385397366,66311000183,66310475896,66309427321,67384742010,67384217723,67383169148,60941766781,60940718206,56645750911,302267762492004626020765824,274910391472257,266113224183938,266113223659651,266113222611076,274909317206149,274909316681862,274909315633287,257312835670152,257312834621577,257308539654282,556419732115595,547622564827276,547622564302989,547622563254414,556418657849487,556418657325200,556418656276625,538822176313490,538822175264915,538817880297620,279308438048917,266113761120406,266113759547543,279307900653720,279307899080857,261711418069146,560817778692251,547623101763740,547623101239453,547623100190878,560817241297055,560817240772768,560817239724193,543220759761058,543220758712483,543216463745188,279309511921829,274910928015526,274910927491239,274910926442664,279308974526633,279308974002346,279308972953771,270508586012844,270508584964269,270504289996974,560818852565167,556420268658864,556420268134577,560818315169970,560818314645683,552017926656180,3723878398533908730531425292469,3723878398533908728332402036918,35421874411419402932410,295012731618624758158037181,19798008903380193011783305884504256,372375571151522777557373125,24989077518643758166367118157287622,19798008894916531484673210390745287,20690098151841286565428974116344008,2525695103050705262469591109839,2436495720376259463441191571664,33797930334414243958996,212695059805520153130821520931770077402,20528215268028465947680331072147682,166173459780902727638303594306700218603,20528215258356764188438848204869871,560802207338741,20852842766455126495980016861745407,268413411801764570440962305,406217524098393871046938885,3723878398533872701722326700294,664309614093530952748518178316784275427603,1339507599233503450331789311464524487627039,2436534410725430145576750649632,19797553283410212199752756032049446,162181556497696458340464649410822934826,22464747499504547002577532026141396294626932425735845528943243155074461883703175647593,3098711854958350698,3525793483072124966550763606379,2476175090564401213044498731374,3525793483219698919154666082672,25477212356275247885551916492427638,1377622547479747857947681376623301908238715,3819169040028045692,305890850151293329282339197,37339525026180752970119,3525793483072124966552911384968,37931064005943440937356,309521760167618547120083343,309522350535486500937535890,309522645683402679970107795,309521760167585557207355797,3060335283479269315645158265239,38075268793209763008921,3495149591802810779,3026753237907804573,3603213990211228063,3603249174583316897,39551188485080512336291,3098819629112496549,3675280381415920039,46712951211,26861305980577678692780,31583672463447323906477,31584104822205691007406,27451601799733551108527,32174472685761461817776,33059466045735098388913,33060024498686499099058,26861594246142497984947,33945143970446965805492,33945288098829181194677,27451890065298370400694,34535655966782998516151,35420937552734740287928,35421207775309989286329,35421207775309989155258,120960507810235,129756600832444,129757137703357,129756063437246,129756062912959,402469848453568,398071264547265,398071264022978,402469311058371,402469310534084,411265404080581,3855521139105272263,4143751515256984009,160547758838218,442057099481547,477242008506828,512426380595661,442057097515470,477242008441295,512426380530128,512430675628497,477242006475218,512426378564051,3927587530309964245,4215817906461675991,4215848693055984089,204529834562010,450854266245595,486039175401948,521223547490781,450854264410590,486039175205343,521223547294176,450852653797857,521227842523618,486039173370339,49586865893890972717541,4323948278252311015,200133935993320,186939257491945,472847183614442,481643276636651,468448599708140,468448598135277,481643813507566,472846646219247,472846644646384,481642739241457,481642737668594,33060583070399651058163,37487819673484642947572,37487819673483569205749,226526510551542,235322603573751,222127925072376,235323140444665,235322065654266,508035851194875,516831944217084,503637266764285,503637265715710,516832481087999]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1387961354404153472367870980118642828729172754687509111284956392242611863491730822231876277172421660409045968807630263157725900018753730211731479871655311914548144798937598835981295758029617629992942125874401467436194497300084656522585851106684612445406465750045509985612802886008298955951637492639367177267833653137431859828435916323310561250167828235369010987771630893225086260530096649926980096253413589671329716655549207350679680418037945013910512816449032649759212968768559306337734833949796344001909198972794075688527042119108571920084678968026375506633782795531630007540594528037436925135595715787484470085898855646297761522122110336213133915101021326973067607024478746198810961863974466222407699733091469674772147955718478263591056921266667605332084374469331705498540473041086790432573645852088237393072893525151257090208305428854150256425632930498041868558054880854006236295589088915428510180934147564023797889963059975129221231533255845695868437870737548602155256717421970152496475943317650693351100470782803318857003991177751854655025636464907509190457029282691690359653767188656390588130211906552966432600042077320131579231963267959276319265033978779087124107028474210721345500621034003391330502554566440184059957262090210472683435736377120594096931424913177754825276693034075365272523264390807596798888739947482840902494390213802327756908228497099780961247540416558944982349662588772269142661191488704586057688273373441185876053373096428703833401118201206781562111874225904756859703337486407845708911171653065386473811841818296362475725235238292302442066656410858239759701946095886823309831831446425820313646238094168313106231467568104119945596862174874311959478176630822514187089545423269983316370512163816134530950124001230168322001296809294598016027801174575939341175292436062990164730065417763348562784741952825164221764206790069365579262495174206469185025686344979268736294223424451573672069150595991202607393513555178141843394384631875473426166951984891056190646959135785019715881731644663063700887881957307560912755068167736911903180436980255399170462388098183846389237177309980076211579907588008086457183777692982108361247104251504696340528088511724607690033553018273730039914487920399889102142826052565245361111129457319956378424831247936511886301390046978514461536967457638352786084265893161200358192996268042929593404684114960896576196958947007355459651249717739414967812359674429256591539268527384825096702547715472308577980963900150865184924878040322426065727156108178157850441503662074283183713054842203064498054940092426459980501422161066826109761050801088855795385354994107130508559789640709762001105640063958848051681088353847245200881303521317852434072714406060005005608351100054506244950481950814364011298098857267843051447077194488220019653850290367798489459739226542933396316852312830883516137414667251092641139772017634422779622641174453233975554357834963711619476328273102227441021491359346567952478582644903917795391444507886314479324189109591608121151473697016873395562947818451806511055921171107676222290941186905429592968597475712402556159113507157043208755293685697824870065263993719008126102082415956609377106503720184719128402850495143378714251960995418323509119435243392254391059271656308372491303530194094703059248736122566509021716509732839005212249537030896407265492697197518366011330670646841113345087676286773611581132249621728769962952165144894027803388670718571753042063749035754609940318141108119292560779401133515501536432224417401516269796746811678346630750330784641527808579313622333173054361733289572706208223023453254606502930539788641921713970236810466632201754991064266575085517964222730912585618726858789517291356703247716014551783932892773459097287757979570687689977562469607999686937316012616242380913422640995046531212311945914090731165750984007284756874600987491232447281546740823680068236808098830710615889739822601257432548796785740091593000944466465290074662925876959358606690709033829795452187388058333382114552442771842620722653049976014876066632781791234)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [508035313275392,508035312226817,516831406297602,516831405249027,37488107939049464074756,35422054577399292957189,37488107939049462239750,37488107939048388497927,110337102344,4630248007552471562,37930991539330003735052,102284038670,10385831804612796554405292660101652,37783417923231691837974,424462765625880,37783417958417406104090,20852733812014747527075602329408031,252568005337581484426898824344882745893,424462765494823,35421730280835748467240,20771653708129330985201923576828458,20771653708129330931158728048382508,20771693327047029373729149726495279,766340221563206798700276598905369363137731407322452539,19959802656719111316161719268184642,110875611716,769333376916460487876757745442772753141397205640581762,3296984612469412483,227304030166014491901694598,4558164018255499912,204721639496670498505683745761158369933,101211345551,3733767407458171298338078069392,696978715322273213097510593123601095463569,4268572015819476077876124324499,19798008903380192885403207074452153,137392037979602913309452565247773716846504810681023,24989701502079217574279316853363395,1377627865365445133047878256378329244537546,33059466041336783442635,376077810602722,297428516934245598341305059,305890847827435921559163620,302266581756268718383764197,2436547708761781862111352918759,2139403411345411222045949891304,2476177510334501907366596383465,51629088962147487491163940665389902057564268698064888578085708,111413072717,696978715322273232442685178464663237694288,696978715322273232442242402471338898133842,95841588052,658863766345693713197981289656494737462104,29370137468563741377268976310457177,305895130336658291125097306,389271950136155,3188915816285049692,2535598624693243963167122985825,416362875799690340673511153846458553899232319017276070873453728658,297430878387738208871060372,91546620822,27586236284704917776204965656269722,3410844678551382029869903477192746288317369923862909332767565396481005,51428221706613652918707710853909241254027629493107490485605375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3656542906574799350399911109380493760068524393782461340696235190647746641803969852430581514960039916837509287826878125736552129433788428789795365043479441425103933620956607695298626469700257768017685715264477244544763502432713238898432133482898381679450921204697424806377296265337884765005454980340601581419834691540845853825347735131218731526903621361682466970347069123726631995373975251574292204771062879838118701008987270584358979128682827609328141943183836112585853442634650286687296005247193111184465815336996569041121213077144093499720481925013707347422500595131268577645371221366146998519065952019606765956764207527382428125128845529262852001025699324104097384338504559910164068578529144177174906012824054250963119699105426872053922730849392356876587310583692792254547961802736105253641981719499460109121487708967702236832300491538138746426245398698395297877747899741715934785627005225881138787496455249211755830045488125461151328844694909509911858964419851439590581953908493696762296460849012761080536112026164153182491038272447170925627422253916868308744755228542278845092566136140217013664646673701786276434543390780295862112577902542304634689383740070642567908979578009562779602052137168656977521795393917242114513571641507135491104760091123907360213546983058997243811830032117302840958926356611357655150713660164701115768315184486283146929878726200066919294255912537081166935101113295423267104858528639259062089782065618299535129343520104508664175638921979516852270781198262656588320579700990528052692641193988299303883296583601810095613399544875831511300357180705255577134196445356842268935626435057857867995430745163760763099961531656843895383837757470475853979388191035417615493926505428632728198541236856806095500518643368912916110616015672607977175601555967889528967418560286273842232609502489302652783516488907310638183397945047036296422877125932522069058557245452651918716888638559410412650720280699176668178480760129248548351561994155157709849955180932259371716604934999983418262762916555932961452979438494311191888280963342041212101749132548089987036762900827128869735997773567314747551261629389884419999344799882195995903960399809879903178008398976948622976805063015744305776053513186847807491288146477934531572259133260803656111884396266910396964815406643776787238763590041182443694516341243835872265772541374628050293910540265677228222809168334594497397413661303398977651288110982983911493971178561283945868789944768242360021061994629849207576760988401822465575338384331172144812037532140117759401254405641233883538281735521089464956191296188147090595349355552463680135377368598009448601488480129145281537019126666461098992896594609009195269650383749863907989264867648065926416350367840453629259303596390555323053530101737196746414287719785117702300823457602300064212203358559395859584692411465643577405325938008490158581654285416471894975622772330566624990302258905072406287383032111377386948838091054861012046756789555504486134)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [164844231745512195350458477219698381861,225989287270827243716491022666669102123,50825546362264693787922013634997875003371706717542351851394222,33060546916242468639919,112483800260,631625222361400860412625312357990850499783,77102688583550947931347103852014474442,37044485240394988852440,3367337155682124784374502790368,11285489327549098226122876163164715047743034711,275159607235239617199951386381386388827,80427949320897683857131535528916292957,19959802650673595657284596691277155,309521168916921917546141045,20771693320994135089341700620686755,6277859095043515391716502863893148397219614640294786405813,2535604669322342036312996517307,90473403837,6277859074216894025073236196211247794758206563331047593456,37340479534194119316978,2773248033166826051060082415091,295012141214655439283820020,19797929663123106681803965648311797,20771099043283620068159208385943038,25475914801685945668672159140976127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 19444021772881662756859756601408214275522362937099804021227126394471822788976601058523487818049254424404438353737428329999029484441124721451386620322275192651709883079172782244493374970343594634071562067124453108310854843442754124334046825745417387176184345470062728397041699888823743420721298130503814596238902953824681534402629951710685038876399860967581110617189293642076527880658958585658040762005763380798287912358390070478946552516042956000800094053141817970996884214253260052563185226722703199610176290375552471363285321259058011131333194535601089036488943063070340985831212894150851275627122572053544956583811615032314830615497522697426803203277295588188766018306617657696463440497570045998337787745281526322153406466410533019096220810706271966514561999517296773472223188634928154926522925168018277223931053409696430526592443440982700299802186452551517253710172163813641553488668411368114955726593740449945500315888486321345540016248160798817579391464316844799259734810032079435421787944260393816577871781934519998184257431316205088332635927864273264174033094292763727693264451608191760813336311353818819125050788165299160314457418449933422100232849049617564854509967096717870904285523775213828397816427627612090314611969962595704687094599830113848205554350853490590999834281578481349715792656442126013398036450243205454080622266989372233571395607843275481388113074304582899824369202380231865168201479471498936027376727677598612967198443958740669992008156000621864771551283550175928140024497408486898065490425513876108000098199958887109683810060707689202013555397912730450905408256770870207180272754041148010674790807383315802059742805414544894595062274020983375381296966942618953601627467933624934864150731673772574248409007157590485417407714693014238359270888385209431143948325410916531186973808840764582278193215258203174929365568042082564251980950288519933999181085672632436725322066579892868123053184712524797158509969071537801527180090604133365753464262522480904722097281481598161064892545369555095212319293614934713807600497010216518208590821818889672049216822504476308027638770620128487725981104581377987875228241649145087061280212781168092446750386958632150352874521347690279141687922938468919267880915887466078039539125523054577943762122246725177466468277166797441689015048093419117883881092918691033315951021173240798840253225072868462152356613131361110712199627105301483590615702898448652671782218314088562352642606042108139869699773662048568231227909155093443845378703021208190618798917400574446190360247385266526122673520880675906217154571186718882285271109099346659154724103433943054978149474726914504946608443726736622028433351637403737856681514930701860929523984541003638420410548232798949313220937815189624738096045630500449801913225555038002201334900558816884666929453)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11419359132954730785157075440725232116275517049,3297006606999295611,28042366043830084114046,116242683519,113023030983,95841326792,11285505692343544169766191274552645283064911565,29370187000672422627866527957063375,240600571909508486167482597028780218064,4558164019866113746,110875743970,1125515575128868954213404265464267478295057048871409474,2297893583935381533662893152078,37044485240394989377403,295010370147111172987033481,757357464582171884358333213209000582699430634085849063,1911606725719954966449004124146,4060590835221856577763650639859,1328590646215131496686773005198407332730879]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 936919845328631406931712640010333995750668495416550528888333096449406330179903744308422904995847388325255344879918348292398645466374431045639110639214457474868335027932935979135666509046873036285374242708459664608200867945793411555371325548598321162816107928974032532343950803354018402755603189863806832817176744584822794233838863663237082667520774328631985545125745853018804435803342408460393047180371984355981147260171513669796067316386292790421156796836843493899869583505939509863330241820475601044907284342027642459095373845268734434056617665863229884195207411576298698842951100622872984693635512632424621262210275683973451109248587456095652585636346114027315437598437167076189815292206300851258125731911450253594338240463831709397899580371526021167193493688284524269237734388199433562823359394074549758478935470929241982079861441857573423227698591241145082254547822209302205909083523614607732645300248685261841358879389853278432604683383394824452514654863732889876628522409546978486418231540692826016873076134470724018845449861827100801145662171903060629982822945304422162120073137167789852570162210182233786847093062129004333303960367903624673748099275062013424547674383110196115417705655248626547540381599469545185595602791473084652148142154891508171819749290807594629615641419672008865630036659720925641242727177389981013308929486845747754766718936667460610907645703382673378447559061447683691428837328802987317229171637086314692771450228877275454110857207761166914910691678587636576697065172719479644510375944298499335403761677257704315299779903905365077880223587854661680813424428103674836707552395325876253174683602793251891081606437462102938309850280806520405787161732496690394936962939618225697431865682463435453211951410457980429821619044517056288581827261733805509939447450258004255615927645014586245456723163450499759418789129604353981584848688681041505522517264773553421947045891716953211298046743426387654859701107876887068163001112921956956540685857071329065730495013982663356938012650234455497660215629425445324756632230111156392024327993266330093273741605786237828583088822992482132330014423534821811811190339652711218524154904934901728679267153744617859808991253419987477385489918333868146521043300233156595162664751764319547122513420985880432229581182255117684735610557694638239108266825947425976660870608417980082073073437457062294381351691562671668382820830169199346164785137877457015149188441900158506611481292256493976570819788054098569245487220463013768606885461997556850794022519811898784061326393581751240608161324451791253678043378556099218668047787202172707387138803663197936729688195810103891648400302180330886711906190201729791915877383510342959668388992332874267398991291712928453332484306794229057667719452994539371086947731926887170536)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [110339332116,36159041524856930900054,3545613823508074340164679440474,3585227905355520340315736447095,4161768112786184335,114096838800,34535655966782998681876,285334240503047360043424021,2337458098200963729383291525399,1377591307051736690787685129271025213544805,372367600248352166950607208,3724005351684450394136693709166,3525793483219680904740856797552,3723878398533872699523302988146,2436545287220325404174139562355,34093060229596624230774,3909592909584472439,33798524879930579917179,245917078204851666774735741612851566972,37340479921271341324670,111947716991,101210298752,28485087901599113353603,25475914821028758782506226741483927,208698694213905068794435156147077814680,3109834747177866667601219721627,664309614093431890942956027648264696371612,309522350427382521453517214,4090301396164705704361229621664,110874171809,84567300514,309521907308831910357997992,37783526084392492177834,302264220284744117965887915,97452399021,111410911662,3080142315842685162934636976560,19797929666749884663212764908788151,420059349457336,35422054577399292467641,631635194086427659470177095390065867758012,20284727293401215450129747753408959,560817235499456,3837530919917459906,1393964740830467256583176512441707455584709,4125668937894861254,51428221643750080806589859822932962092404044637259875727579610,1377629854744080485779866969126009618176492,93547390213189066072900413582760599402673953446389,1361292982525214582860863865667549520271863,2505867516882050368063757490683,34388856743289251207677,110876400126,102821304831]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 283269875017654891915633501533011490331473908415994726147024542002275565554885018586555899000701021642142667634410585267910456012369152727521027848317795684448051785569330420592256934124325161468200015925966793245519107780843252607111884398253694065049845638373129074526556141106810472804335829710452973705302156449126172132935383039655105395797483076937947693672999077933265293771160627269146880753652794294435455331829459049940519298743503615832647014593988564063037435569288326195643816739491010567603471260965774868338951068506338504462916844620048314977807200199006922275541168276463525304058714797829225873331270756511239823231497408347625961066764255251787142422424121764018164571948715910917031107447148953245266670642575650469716873559660061140333689999277511784014577733323860081236512621782640942566700752942740390174193100156834085298614740629416263367090641293517309979232474950432586475204652856795048804645812395736699068220412017348189299658099998246352895410401181107196031764046007311240435063591247950389647160004283484017353434358464110802046537190101347839549480119979061734973263680893376030052706384764582660152379441253655391177482533339426410916561705313275258981868977225401719197944423453026030887408717507367527663577149351036038021156609989679820763548453966659048801513192417124475032078874349680784814177586930834034294502785126878050182556657606143606298834702455542873294635045569221183912571409182281940532063818254184897133460445512989283630881201594199943632220801281530773639287670029141566866650491793401053722722950656497429528184336495157834471236679758517584054662340996667867507578909969746122840045667412520034425174127170526166710720036190204099728653810503834097000560646698142936942648202617363343008532614182615935965810828921253219652141180503257654029241553442563702468325594673905936859326764087477327865943405480849857567485613745594962266920200224990608469348767303702827448467244880708461666778154831100982613082239132356093456331297387227152246086310987216270460072970642397618938180067683968501798759662677127024866123025489094319115986207266908930641684768717467015694237223759905103786206733824040904703240262164786822386536781338134632146927301136934572537478662674141277258275563112551522584088870442832283784497706507280272177370354973766540261811724724149223576605657973890652929569718901092219224470417250307713089953074310763176774120199035483501705647794633519043665244120067846631261463388683685336197168595079705873847677003551913057755853711915630152575702702122493273623442344489600947351861476339264392848322872466173848919146702923056003489743875048129952547921718369434381616858611472466247337071178910794792573654521611049368322936623597641704362519325303414052940142076401498789506547701772109298249448281194393355390537928742278700286599434357636389074945649405657183431034313653194668866383399302839004314726853061672080359849266653919689447596940474193473823652409508906669)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [33798524879938096110095,111411239447,86178110001,696979375635865440794415236072799187311155,691534862308419887157918266444672762976821,4215499005671873078,111413271181,25151445798270825302425736919587501,25151683493646522053589219925367470,278086737036176476679150263,93547390213184412152599732925630866552350181333702,233349397187904783784352457,28485069856414278294218,309522350535468912777796299,305894539031988820267145937,2416692307115412004495775013587,86177913556,111947913941,10304078169458791172989369095232217,111950076634,102284434139,86177651421,4486062474623851230,3909597298772548319,1377591306646068691674023154707681801837286,3763491271455589190032745700072,27009294301716199447273,32322497081878637583082,20284737199339529108391023922518765,691536856232068149970167837660586129234671,3060342538362460707106332809969,113023687410,101210692339,3179184781248341435960600042228,115168156405,30507289554499599320766981722610425,3873533337514744570,3873559716936424188,560802744474373,4486097646648498950,20771623995149945858724748496476935,514598557031176,37339470982985224526602,543216461683467,3525793483219680904748104555276,168167626342667077481096016652961880846,30507289556917450959996240072022800,2535609513438380739713577196308,2535609513438380739717872163605,102286269206,4017560546137807641,302266581756145547311455004,4269924863460907805,170161387176995478397756489813611289374,4630256836665088799,37339470982993548122922,168167706877939507701879634460953680685,25962742190879372928752422935862063,30505982130228837687531035611110192,103895571249,538817878301490,2476175090564401294441648298803,116241898292,115169991477,309521907741522755330186038,3110011273959380845404286163771,3260977809441561404,37635663859645491682109,301050571450086498612484926,525612465724223,86177127232,525617834433345,4060590826956706340654742838082,372358007887384040822152004,114096773957,25477212356275985773338061624384328,116242881353,3377247925271176428908278782795,309513495017344054816709456,3477168186423909201,170156843362579415745483772752447839062,2535534551182082530048612277081,302264220284761710151932762,4060585991253355815747913456475,112484326236,34978215694965711051613,249904681062567996982391918669844487006,3260942620773981023,25475914801686240834611530360068960,479409889450849,25475914766627096899847910121708386,556420263910243,279293744178296237845060453,261159709220032413099563878,400254717107047,3477185772706831210,166171350162690550646343718591082863467,93547389886470800717925731983638896709090556156781,309522350535433719812594542,297423793991242611088366447,2416744297419774144188359220080,398071260978033,114094938994,3981525156077116275,2981114366697530317484437543800,170824946321165830320366159333484272505,15879981803174877145328848730622668100157971324,290176290326257328072137597,3109815400085126236027799640958,25151356648453666738968737533434751,309521760131561170316041089,19473411068359431344913098601667460,110874041221,86177979270,112484981639,3733781910583041524623105072008,696978715322273208258412699375977610353545,295012731618629172310711178,20528215248681076870153557364743056,84567038865,276875449492844469414927250,4060590826956706340654743362451,279289906678977981116521365,20690494341015613506645104844217248,4486097662754626465,308312833230977064569084834,308312833230972658197928867,308312391139695820265954213,302266581756268709793831846,302266286428096384206183335,1377625206584855772932120388746023237393320,30830530399284500837718459096669097,252574171982416469157416236519990926253,547623098325934,420058275716015,10385792149421420763507960182348725,37340479868448875387836,2505823989353105002217188563910,309517922289964944664271816,20771099040865178006999031496317899,199404727513667443779312955407941639118,162184964378319173952458463128876817361,20528175640647991043404181798165469,2297850062753719676750562335711,170826325673629719019530603120256785379,23041728543638316726492927288286180,297428516916231213524130790,1350403945161003216425340221478259783310312,19797761285142696344666353101872109,2535609513881102505116381748213,309522350427380325113797623,96378526712,691532202716999668798188919050690333285371,3060334074553449714211733904380,20609364713484143971376884237933567]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4532031377538370090795408908897035134802517274764413884983393624437028699815215866532000444713810808092652018040190099235463065815442237305886633065003493215785708120646214917764604914490477842566369736167759074960366058458400482862340780363056772602695044442134476937429927595242540718854872000040508150973280756093098888865088506278336718201880915152155003770942947869156387741110905554184332660406245620009257847820924517925067054170708721658620922466857989833822806210290152086985708623897794203163885210315075884387265471963844343267672127231310723035058810730980827983981029895835509956406531453387720888304350505564311756312995958861344017892141226746152527351057878916224748259602087797556259874738543658623135184892856806288192140101452246349516083894785968671609609069049800188116703067007355675392218220278731756087803857438782993852802024369334201911419920728063170760883230265256909091265693726180978135961717231358312681029554364086581859977777392462970554638212010210293050461031127449426067088876931760200988137343401256488941382628482849227762515332817851422042474595503507752395809313984962026094429801272603238527232840200426638359508688574205329158631322456608320533553563684163427456966067828677167298616481689057440418569848345735287394085593036067527243682682477240513161572408986438176018641843012103721066551491938108019825147575154643974288681773280424056192006954118540002098731549310322519785324072797016672159890907080889875574627243404804926474433264354211131982891274814566431697949182744800716885207202561747291881636791446526315284654451964069761761815805903315819611086425580630037744275562866071011697030206045363701839866112311385521332964830401380227762948913315425446748733528858520372365666020033058920430144832599371188694589339308311941932233213253389854320086191129857746447875264241995028284884016852466948195336720057885955094741824716138950684748487724835042666283056348610550832328755607837326838381205763240267516747644885822268774703090665992524681314640876486595501430377677511120878050816200796164526535974585575871153514336320037517430416861359299943550599536402112125941044174049364997673205240118564336304946530347793772363844657272636469942463436633677434337048237687534257773399083593579716369906674119382326384391702428558971526901497046290413799346293409961930206975949880138124274041205043870417030680250912251761759650986111597148127357402761749481196602253113383299378333459248929737701125616952757651786194649590287457398814964167004192933377944010506580329776718544502177299893960721961269694077946176542718335738820880576286935778542866864635164546233610750495859937423014988388722863576952482369726144435261510580455257707203627207810129692027608824359852775006080041356828586515140410713678763301543740286197876674589153880440776177729801441107560908152752190600506778230497914001740862344009321984020057069889659450809277715011605734677583819397647472255993193528532299556680597905244473560741359232485004052909641700120304375892742450157092049541796520900119290785152521983813741479343381771854170243306748518078349032922821064954640195019185375738903659137397145800255322549686706482296776393742545924613463801475829459720695862934221162628301132378858858891608801789676275162042465264442724586478837805821121032136335664248743901412629910094692994890194004980154164421416194221)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1383075706306169596243650524668088471034890,33798308702757936339980,3927587530310130701,35421784280022890716179,93547434945363846906447504788401336618920149457952,116242750497,309522645737406291200908325,309522350427345136446741543,472846642584616,28883300214535773545715035251448873,19798008897335121065679019956116629,83086161675905019919774934559399484566,309522645683363095672462487,24339961233939865276169993921371288,538822172089497,3367348039703904180576147086491,30830530399284500837716260073413788,295012731618618168333966493,1137492215671359142329040891407169522296062704140328122,162185288837445663945639202531988315326,37783526016220892437697,2812750898414128418766790991043,37783526051405264526533,3525793483219752968948070620369,11419370059875660704585999731650038484687953113,643597830484987070364160520149445268010527231704702189,30830530399284500837716260341849338,30830530399284500837716258462801147,3545613823950796195718042426621,3723869935315031414004725882117,742358071315272845600058303927003078237717780049993080,420060960071041,29371434983276348355459085185129866,1399409259918265692885807814021342661614988,84415795478391527476176748752240156046,2505892902848324621792047930772,24989077511390203248679343109053849,14006229260377033055490433442288382719963340189,37931063907024174620063,101210365344,696978715322273226391857163640258417696163,149813552919054237663275061709567453638979065519529,20771406056040140319321290149993900,3723878398533908723922275442093,543216461094318,6228804236150287772908269227719771988789422811645154663894,83493166552,20284826341901952054494927677726169,20771703199131434919508350338866650,20771406056040140319319091126738398,1393964742534258987936692394651049270189542,3119739471842978618173023198695,658865096222746400382963514737704817696233,110875221482,1393964740424858685848497631381590712786411,37045061771524626390509,44581063546094586318978779299292859477747399695865,2416732202847744537838707056123,92448052258607228477151421265954794275829864701439]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10814355378306300982386983792447390410056623025088022008634824061288323955989788681040892580878082041574569202858724283580133117774049136050347540835333069846635019200217367279350363636285273058112055778299460330893710462458058363761160202892964737055734584642231999642046458825819246090163342968889467131759788769381755513808370293683365052925478281979048461602046922486604986464638326989132895803885895493539831382676900179732714465547969179630551248455227247444952605844270186038193224928985886005836128670251080814466749606421065662689953160717288957471787171808745314014422943560432331608987123829937605587029542917703504302796349849057998101601059685291847545362025986409894447722102478560213640558291262901412333082989789404697132039650037687032873042474844263956748765745284609383865343435849668746757541855633887976654444882797345391040897898215175965417034769850307691376907917179612135225430592829139115526316099249639519391029599678535318080888297902522567169597602524464598024824319571445720953916631181401491207166897194878606494706699394879388620472931198367608122989364525428117799893449739198019368693581208482256576365938781579194607145617469230492195143866538065057527320872670236883075165201219839337046221148834353219415877534663689606461367095005394313119521650158562344937556958102674270951259195415856775217532800841905063621880730956420446987173177838631147178325512645389097952448490594621250111174094351844488177416476665916336629082612773625535607635927841202973805684630327040814141625694224543822961921241158868088896227980978793556874631986092964677177665722900601019416335369835667420656796621747974145621476053720895333920168093396009651606616966975248113374086912777304749185185287744399094865788898661390532307896566149760260139357744333726921333483900089925855719647232634103579949105287175957946152139642551352844859998165026461234138373544515853052074603253702324920939720501549968493888186599755429945477801452145070702362637992213471530090972303815735222285307047319133811483425919462723527363631293526184728738110103019628673649568484048223847591669557919233286017264656866499576655804985485390707221151358891005698489863713152105971535688365412623659277652285748606470681153203388794523610756155711293136346548919199520613367776748489727970140818821495780920875062490744321176209421900090255681334803517162721311283352962845483127913575076777475294987007310850263799517106149213879634126205159713483017659013717305634931676861019797844741230265288142756477756384647327233178010527471082722648999684239401743903486492038975260817758524121223348745647294485626456690966199671637040391158308725063483604775470955240335253349313753563992321848517884709206114678340873875186116583104953880047992000746507665071055867244954815877287153015416199748049827894358386887216838113704633388152456006377958529709707818296179787739861154129688681132089138284385215562349846153244161626772282994053195830480812164124890969989067498653326531384802540657848)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [664308280484059270060495355668404334894593,168167706877979410665696264634315480578,3060335275214119078536250465795,4090355797825615492788354883085,81092319840687598359182690191932005905,84415389671689935792714816596187160094,82956426783,295012731618618159744032371,111409929844,4161697735454432885,9087470332275108326302838331416184,9087519874057114649233279112322683,309522350535418326652198546,742358071315430742601620501972524749786941083764891347,112486948564,3763604910925408868345191472853,31731876988162606309080,30830530399284500837716256315317977,696981374102783335374034364892250561453804,2416744297419774144177620950765,4017683700298620665,18986573848185814365757392111640314,3733781919438559667069225148155,696981374102832885620882680437318565535487,3050435381234500951661737713408,760352079608189403468496383867527285803807801554476806,37634835091749662826249,115708174090,696981374102783335374624768749417905397518,11374550707673559914449931590974179558279487253,3763488852275532119908618772276,3763488852275514107709133070135,742358071315272845600058303927006029734788371745316670,308312391085650408263982911,4288364540335078647493603499871,75531973569517812292227938687337557046475387899985164933832562,3109852876490368350158043455410,297430878405752606573141955,4341991255739342788,525614076338117,658865096222726593342039800743729032372168,742371224964107304865836449370618855812980863478243294,112486359007,31436801094388406165472,28485069869609223135201,3477185776999669730,766340950752695627181807352043718391739658840694300654,102284238831,11419370036612141893654733466631428335756812281,3733767402735228284338795847674,658863765939916729421681056273052638420988,309522645611279106643566590,51226373483303707818851977341149620407005145158535129802186751]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11373934026252751449682723390709340165129523262804103831584541801315324632654886084343806748847445981124225384412758166542602661237040079872611439151130441612625090515215108925710621081408370147149152460808193544697220145707686993744550411874132210552595693844960798903399812269159342490761665677606488634055239410483925197818572732915977979536618374782630530688471083129678274695627058120677571389676548067854419062185349635409116406346064666978157587168462913725935055762614846432732018206536201714648653979359609465133989687854801051667023063248444564796780620853536616288417835196118356943567540778567304325547240603414550582625962838348560810814224506793215031718799294626467826186566109164438770039412893065330528034455046205097497700191182928403035922144147961678102394376378796696506698295927895156959866253509714153672624430593763470850332087295722311964609326664527753295400990666873078556645924493874582389766908405297976513262096007879782005181209209054954808433221254484433440024434975540600440585392038222786569947461566884506843997586572412837425079400923539364233178434542050353805819597844323968371551013570179949105616411700164634340650527023402693699658512262810864848873014968321072700160860162717715312517905221454999666116458613617293515900825526239219762324526013071663281993426336658418423740826203485517541664377403723256457595169808511522542045514070371440430031830693544054758412649649331894814343438447399632467186623647663792574323627311548249227145996966381919910356028232657859051691567113409778919711290286418201214628417057462784205780178941219948241744635448353641889998631672520899581571861094662848877194610453679516271225320298162075840735251014569635395279986352989449602775304113574162297466639264331449143792388590753702774063163117106798156041563484770491764071781834796569167160171882648706301737136038332762341955892893748162455620177887083697999063340539282532973550113215390846061122398334294256526216054581698220489663406838655089949738967570981376202511817280356037909660322090721031263457947752971526152673059392100067242705293958764610190762611543270658630924006950918350230828507782387561646294194894668924564868350926941345552085089819415064022698690763994658210667273427600608651353685040250519648227975611335533296321487910205621899911769221231431420529024108864935317035448872175572916722495085671421374116315460859348713974360244775216954094239415495478751218264803061377234337195261885750065059507416190389472275474854398822817570863993963237146287112171646120540922367921423399318043206274623244655500065358277262762882947776242291914054232857635107294304601506958273045585283276248905110257793660506278953528466261215447123012812511053269672929607716956371893664143369481836601346158854618119748406434334196437698991094416584241298208666219631868353926365486542081366241572368117302479350742388784422142250084133307448885807324937943770189025227723902922959586394516741235080148854027495747620202)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [90619881752352642285163367178589242948940158705714,10142403234178928956058096462995513,525611391983674,309522645611279106643828797,143572851294920413806687008161421500479,309522645737445866371555394,8311326904691163743700556498789552967184017375738497686660602106584115442633470833689439037726802,295005647204097173703237715,1109316390876112628080234274904,2535607095734369457853596115120,1377628525435628571958787047456592628719912,309513052259448690256650537,280497946928769688545796394,11285489324225703678492853143374791124622156138,93547389989936579168813639299416916116450177229181,297428516934245611226210686,28272963877840888022568434540554651105985935599673920981546252944423166416,163514516882745764719829533313758601687,32765291012639431533017,35126762484450406375899,1897367392932773614250829776397109047685087887953694247048437031161473135929106937,163514516793612871341950880017071940092,268412526105779274668253695]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 7273446657890785592657790118998073716576429373474698012146449184677577005560884397853533983752727137628455533551315887636488179740905976266249544348668740362504950288385787680793804140208547460659947579148280185032756066177132333679818027806732201297036884790317285765938799895601204696938778532747767264648591695794575666889460852163320820667833162160204038554990720073555046869022042740832761336230272462148961803793241323798183692564890952535181175870932711633309602592313359496566545412946798336226195660067350931976761484428294360050035485353380107621103037045594364228446305558121124466296400404349626919120377480148301158371090256748670125678583353166176144669919009687275661847134066620964574874396290525675841885743722947990683101522294335388461545857090863805368011274901561052028890881420855617536070424176225141598204950570795077201415036729408203481715544564961991988064965309278105119918432124172796559786691905315596026404453797384440335630694706163961377746033930947882178768818576172723966962341730241581870597251077439384465349553279028596286215540847408103906521936909163938028337649338985792913172261388448083086258979897864597298294565719203736823176640074978742607823958187591938613829213166366186678215375656769020017521750208943453127855068677659754810779709143004063149645971561084513617111044260774620262573691102856869203662808409456596025638673392570476072114370694945123274238185340897831650767185672427526277470292243348526567601424622281587470178639573062186917513973143866550070563120410267244822684886101064288846825777278430555850264045926414913260419334307189370618211429255230656104283350114685670219148561395790624930311871568414054587137153342064526415700875628349209506095517654746779345599707569445005055524879691284658014435715273646088646619960619544234708688372480173177190951069546805466639114228185882255420625446918228666798456243258171023120118186925716786664078420943399407992547361411041148017643994388102937221751016845625171191060314873885247351001730949246495629651618428719666915786805223803911826850056296084480309009308017050798137092064286602326340981664321907033310108364523750202830571813389457215651119636897052072633271637136717908148595355180447839815431786498898463011856901740955561812802581614437084357233710790858461138079772890104868817089929772243313883843471855440812203379046438677624733577394990585721322989422138031987406183052849080747072446551112253671595921632319779419944652871526473761486066311332151586278133398282436923444545428475115579128863173706257741200678911568971886802917074690377538613851068805222065819171641852891168391793707145685592891388465129491356059373246376756106882167753547743779906095054967311747561707107957577553834236762382486888632924721692813409051188216183563894915133570833937747045441)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [113023492655,280497946928769681029603896,302266581576071948140880477,26861684331329453531760,393668919435889,309522645683396065987633779,92448364643284523301143662263758523189592071250574,208709323365309940006852125174650544784,305890849899091750149595793,2436546502197433750092363539090,297428516934113639766008467,2756530658900353686,3050464403865959064571037164183,208709323365309940006834097582001529496,32765309057829366866586,2198841458487731985228906570397,112484786847,309513494981306463583969953,37044953564172255961764,37044953682928104088230,642511599809138600658772494793726065517225,4090360634119189770460926124715,416351424992880260224280970155017176306318027200374163151430525788,416361670399880950523444482546998601580394035193602910327059129206,19064313624891502487953534567086888735740066346011412654308613408955792474056275436423,20284766925617393038301310037074826,1393964742047174118093802532233617602356121,421299992073303808246286921318537948534650729923121203120697910187,370931213622675587800268975326715242275291196702322667606577395648534150030302,61932609842173432436904115571602367559387561405346852704364742415178778707715847266503356411619881529201631306751]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 923524407265949450784044062656216869791595331726935551810709134337337507473401570459271621173478772095900428179628349921262400990629865918173798812147046460504500220664414635922534380164211302704264464152665142815643128695386002017213722674409501957897612164981003730011324563525020126738028444511650346285536552937033990922458823170676324513716917274726619178014276455864228999388330831194133915767316925326823892504268157550416334184509982391322044826582831988642432631538446278678776964606909153730345906413931108201100808467591423624532799554854169223779180286277186691313063258896557435357597008040758449629481735469163561059967226935788724092523682055326749801817126533653920419992755636672039443841777125640329452777329644730045637346021874340047825390330153317753365106062277489673303898839461044072283900642207082848597410108574948733646946685585133356971122996914717207784220932748532913644071261186895833647506958586153808319535817833913724340000019250124603600100723709960963939815949870681772847625812274093784053893920416265852846206447876742665374384007376350495384367779962057373614414415918678223595293788440103244588276323235150134983963933330375917810808808724220660247119323711786373999726652151528793685655539730970816164352080101879926454067366729543300220545640552743066280668445709504410182138961781815975356294303453591292429676125388545207885613614418352345910208951583322598662288545915343400512736960680136276381666669251276779640794895564607795275531089327541427405468342401052459741985487020417486372667807607966150283663341630377792968728990984149545310333708685423532401173390161468312622940925896125111251180956390097098149589072069999111257116617693363524547175256936402589257157639096189578229455772114349734942814540325992826166836234991212946538105661461168079801345628937060557821467662118050851578260977591695629446471509303478882943972627042589032273084053046919038769874628924835693403492218111607081114194381684912530580737543810282246716089694903840064432705418541065124155328224746934000627234230452483936049972912483234525134485507500211523925399642958401734059827091315436910563462824939394684906743642210718189939048738745842337531368371691209849993719913149805967184278741596955692163100932726375679393947192951504569968719702575097827201426670197147732027141881308123855202553596604155005685294382379911973215979099662780510038355151608259075483845567096017669672340418664082720553574706545972934814093188500392285324095967355755641174085914847611443942180779159153298526027172864539038735143114089880363066926495184294247311005138256334460790960254262105693485773730092386007974954116209132430980435519548213935418371249444034769172759461398055721553641971828204012575348881532409425766207084081474081948074473375340204363364029064625425238729854121705426731671687668384312498001959593885476008296325836095767036)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [163513056390783463904783859103946286231,3724005335744968292979558851736,757338830213266662689215296080113533472694251570504946,309522645683396070820259060,4558172851124184311,297430878405752597983208696,2436553755013400604274502837498,114096973051,92448364643264583258277389658528781385579010893072,642530211922093228260602117121942337004821,25475914801686683592498096408274199,3332778084201669914,309513495017344050518041883,5397422868256738511929983410149545717218878749,3050387024349290319090062861599,83493561632,3080135061992547499192058258721,642530209001119204771914347996292895089954,4485992062123255076,24339961183164980600140794237691173,170159115022168004117679893565305267497,3525793483219680904741930706218,24989127028991774663890339074188590,3451289536271155042064673248816200017505175079530713251321713412449615,757359659243108339553896169351856152653106639480464755,4485992089235236212,20771693319791703262242343965009271,112487015802,102820980091,3114384168278190254402885721478867292465077780599874037121,30992779768966032055338205408339330,696978715322273208257969869420820796482948,272501638120482277302895320938495059336,272501638150191628877184956336213763467,677977809951804361536863899958338255140079057301962521455954240955,3783299521305050705862248572349,3763492480381408776064148612543,25962752021863695313052502594987456,30019174585550968207919423057208770,208709323008734861253301937428802119113,696976717179873870962226688604103273817547,309521907741557939702277580,3109834742898240070094595466701,2476133982805592539511124600273,279289906697023172663092690,19960188889175517412317796097074645,29370187000672274981851935727330775,20528264794089861336606986535085533,110339466718,3693398148512556511,102285616608,547623097017825,2436545286334863663240039081444,166173459780891847896168860593630815718,240610632945336339685649941583673861608,93181881091957907836548401858182792016517165884914,102284109299,168167706154968024143446753446892545531,551983294260733,2535602259293131164395967817215]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 331004711035362564190322396445258529597140034349372007084501266029836849960617680440223724518649550259686663763584217084500356917335722946657726931490827045002577434223239216498306823407424348328228697319467846386432612916594829328614575546054441364875219061983006506449003509342931747896202153388630471030565221289231266612142569957228977143202903671533813309285806324244804402773673891384265831129524973603112638635091375531961938240454199679412283604662992268689723251378087337677310297924145236983338528914524225414503923610297189494885643434138843235912003973957886931334095918553313364133897388072299477617863612823626323794431647493965871124760115764716136797795745655373848697282123219590895947110770351677530279883142139603397976725313083439716170720047286069027671542316740768435158759616872110111663510122455025554942510231490766532145802270567368206361760969825776138189014263946308619641375478170731603663391338941896513720634156071548059381650785490682094042939814963125016443045326562851087447659249943413024854673627377389233770110820792046474865065104656857511449636251876073305806831894099488905478692359132646993751625249676095261351038343690685609113725263781311331948685121803270401708773862923105200697325488978728566238557493301220185513716753750393337787791203271153561248159545905020378506182599079646656228828896028388839475774788497793848503120167077290583052939656943167329195129984662718709022018662858159811216390570199644850763295639711430814917921397556268610852010256446514502982781262117603945587692329017221695677529348078795658046669601097518893090357666116312980010582868096139968649064239108559245325299315393586696084833215476624306979481182412527315032562660647760227980556651612443213696185029913807926386013958442465790321734696399617072153670319018196608465730986916023414014276328377069858786945003832345101800986700249338984587523137170635537563450270961272259852282194364417265393813923547428053776044097541162545040579485648979236005779402408318444456228101346683274068797862889299230926782613520347127261806372528552723798443160642494739521710018792213524236279743038533857978634862311270912843236489450973167054662761850759892716404803496796641458962659110794786662090820120753467359388185971941081723446163896936105821455404386086868611533314097477603233013397998501188108068263931154310056607640805695330890074008411938695711275437558494955902176281959826412159034388827266824597452401508792098078518717201627700346036298031338624135104742225677830792617340613755118417306473977776112611367398459923522834499762435652812783750003594875842572893273945385885087814301587484391020400669029677253556445295282133081994904450196002184136273940650116205203217566606392706779035669961660981460184932119303779251460033289326474093358345526827617683064214427272250068653335561350352381455224756745940720005842127148281372157168285918902643081401132687688831792181291818222488054234536257249374215205666947132)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [302263924956694953518245390,1355805258659180526392035389601483741636206,308312390509119294735066735,30830500685095894941917244101142128,2466271570397493978259209201294,499230627407509,27451854034301254444694,3945617310974355104,20203577804419337457391968167667459,6106004060973001540987367153693160668485424748943870175033,477228047836988,547623097018173,170161711725262117242627418276472039230,1393964742534506615845005250788481444783936,631625224633317973171051116414002421966662,631625224633317973171051116414002422130503,2466199026878494892778963314509,37635916100797646776145,170161711735169264629589194559416739668,113560758101,102822684517,18418359261338250560414974807025517,50021317033762429701132545483968972285221539605016659276769251,125837896886387595477510263670934870165128027943864011476984857946461563677984052405512191]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 102014004145462009302374722311051093962360905327698538531580633337144479756959448450871892997015059391594085623538979890531330710187211337875133097900723954275328451711771600477246919882449259299247986245997822237196323014786758327012967330228105604681225694297818758030866955610040406274952979298412781614693282617765282270795536489197349381103754497991771623729788688157064972039949964834914054149630837365899439315770223868546983930032182501669303884655253816967124594193015250907793275004977673006168713512421857414208404437612128468677471679402665441267800625463366875079234714504307388993165824683216380891965505407411455537393449549778256379812507271464852723646316759112801294151071041378163496362329241907396037332695675893471362941501964377455799913885297661093922081077093289663324810283486928018046767360482356925925501930691009177644346648595657505041897059763221042992611684571847340794490274450443818100004276354612384570506980508177303464727515123111700471853202085173627314352152075840083383129299581905153348758453599849427083361351193565939283419554829402794986012889298471575781049310477216353785835453368167261312684647316511014896209995316111371670717760784227303990579987949955581668095461248141978868913273429819286725283305785752513140611806248032824536448762295619053608398605280039162584249293150603056014631256472816471158683537284588535592065629159992313885780728471484616426155547143781083368067107517979147961623097375538146487654637525229636501458637209757488052229417486389200316636137810585669207414642967936060730401756795491962521334790035680429289044353262678457283240594759397726338196748645449578331134343284562478059088249910469987922771297196515372646670760798112404475181393078110627600240956663267788682341273235881583512318769089825444538602387211875450669862374658719482814498033270345983311046405446056454278109631079458970319188261330232018377306526173267095580595925772698749182584365754182873957977654606262023519550077067983518270990869194452895470221845661065292532124551596949009776338194765340098246100648407490801901840922253736972737843473520062552242193171012248360789899348293744531843686400003927335859024522087761273358668533464278158394915737635601642277988700774512309989251141042978508588702372538040998770028087998021599617107888944901504031592692552697356544624042328024933363868452991173863785048234166357708355981826873928726309413579480117580617671737225279318958222573043315655693094116380780136276840409242479376968133435032875106688964848789574621702301499751704165787407082949848445041279181941001065442332346715497343723984003491959720635032776674889472500994823747533598628582446279554036626732665028571946251861216880008182778082293613100398766486258106325928677070739356160818585536506980958360944714759414285002605300324946858868737570717583414700)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6106004060973001540987366423318430126108418305880407058527,550806724594092528212825552315786748233460015642355838,2476175090564203125058901190784,30830530399284500837753645079898241,2476175091154787176792901363842,268413411801764535808567428,3525799529029460675010841684149,3289467313836215772134971793980715824552724743416634617383077075134715,3801394362704341244,401540076000032160818447470615045533637623206788148504473734392061,25962752021863695295038100595452158,18287972338495643736959500963883978350512384259,33264409611925756971076787517761798,102821112071,5709682287737026711562158594838956714828474634,5709682287737026711562158594838963311898241295,3119763651097492908273138936082,3723878398533872666537954617619,19148783571141401576415857472317718,37783490022612003596567,309522645683371896060455192,3585207351550533532157883099418,93547390213184410529729623748309070144670396229916,664308284378747433824690901242211894176033,37635915977627376757030,36750238127716932397352,3119749143249679667988830235036,28272963879487194945505986936163945855790506251800061737814253823807367651,421299992195918419850710536097577785438501304850335546065954974207]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5442460134030915719892960944112939676052625206661968248648837711325680735884590801304280941926281399792201732402625688918812926289397294578143492963977712574715214478078079544485761567494696038352774111761951995027572603549052119979242067699163081046925530690647972010613177417198198018797339152568267921077247526381358917597751936667741240164310252816411274444970283550033968956559983268238718719171737340092716181636904447958297695395689147009563918023412910672259676231881175067127555445663796264608737624852176830440400315381039575262107209204629472156155970948684176741315289164181093021729213727657005389262173802016901406705992898361260583776864343700699156039961549350155236442301969598119832167542142163899310865700198330723375383205042473515054688725095731647960209729219565570727678996026614269688793500713178095344560580868564437248644354565033905005050494671925049594646666279195936270295375078799215044941042903662047331927552306353233981721444872659548435261232297963454412958581849623714610662674053772830985835561011644846941278749150253914409782052614233615539503417462100585806805341850634536498913985603776145403861970165939408766766007040109996434546936519078738806237327961687645183751796717513540576731943485598076746698131262840580303865287561674945564538085160958681459888533536108405353201927398239130747029148585464575856424039424552044192277419159012935343049825579461711917311270969664106729188353128329252984958022147148020550767307646441104679467180570989193359995413728194703817679157472071669930589936900449040227789421565516448731476037864001427164709848909048021405694680334071228179903535139166094766368106817125416176137017597787070688893885137202700226546960434720599320909302557040262151943048126799018635894812605631056525074977212427541339785079776393364354365678341742537754219608806550802704565998523117442002840256479557789801541357918492420582368912425647477948566040537377752898539799867549916333516405109012953948568817365428970325860300854467285933274599434862231579104812445181728021148175894366135127590437026233116736862787298092325064445755724639395171113003818516331447724083579855974768908762879673029006498339640393122915634309304949960718625965639342943218043527333023039995278626359182675308325092172252048257939257784292705132671500576187635256205613632316502900300719998958943757741384444423098494238572230620836424362666284543347219766542043570736504687973021353369916101868686519196458195197935355057141986004215614211072941608620495668916203818960901993649910814653205716126909328429285631261145366460052293988567190677736615148778730101218379019998786837074368127177909096225907817000800952138398149577169189987648709238391537843595529219013146614743922940491835404936812625846327798342677061591242692418415354271364789930143665116943360213623615201936541998235197748226245078457681967861536019369909268520957)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3793177644583769981838912039431,4486062439456844300,36749823435862002281057,309521760131561170314996472,25151445780136052564490762046450427,29371434983276348355417291932216063,547623095970560,93547390322061475664214591369688547337461948132273,11285227987365068028436523570876209298307722181,28272963881132699993240746084353335358247740744274888981387377968275172338,51428221706615113840683579547978566510283123191937297862568957,4110115690790947374100928801791]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1205611770780588175427640471037622215235562431660470382924995897783553353871430162637827087453859453579209913337990695954655463735429527505580174577812610270622734858820502021247042439254883860561812359200821779184613508592664091627953388326780540034857059305859517145343609377541373200771494895489945016401894986523848176347443283270777635626765308920061414863721453671613595335173034931884775932362238849422315977721956609665512757324163867218181130637402208150040594149464983445166545093153542020010509341503394854176839680510493200779115092149597653598117929689086452085837146377160850557526089179459009321832324527393554514334978137546390499289543080892060058772738090621219029387482153123756677090514327844559252321593891002490404964959274528603531853255002037117761678117705967036629960292505607042180104962382685916988131437601947653385614849511717010480202868327458798203089670064170549117502867806091445649897021323045798893648400272381065569825038637509820122979176895699252713395124226396972307992338280064765498463164814066497015142556321510605593303160336270770009498681569781680071642913802473423309248852716078299241541297608355043677698704742012065978296586045086689745827916312633763904275287599014439430740223825120912679961618562362349639979922400306248195172484955174929388500881406721812458034267640026166138758191503272087713145223787588180835504577852242036568186056706492884113484113763043314851684047298142684904199872723900285025233514218289208099119085667332944829941687094514993456726917819486013907544073008799136661033518390441958066505935004168298791671577861061397563637330564333648132642542613844092986407495288771077484628445207608200606990472074746626660175046014739186214383575857011336631197765014923506767027049049255434687897711843036094233610474815688578095998420686499669785455049381201393902271263331430848826428610950244177532939934359455085590855300879023292600043258009151096080401091498518674621548196884330758490210029658454255769718275394774888286463277884390171989702471953510546348907758489131764353431209823350406428276181121550834647700160285001001654099954476944828860628653423907878969405850373672695392251944931695239079594209664323469152875913744204635194450296656396404050236304180047311427079082401958391644194506833563734119461558962746736679473606938629890522549205157871413478681461303154153105559867335029491414299483062183042425861888571014443067677322305285348003864688936223010759707237159578418931808995109412987935743484193541454513930810954721321495013271406542479418437325586576311419082292396798261117028084896988417687243694221093165252627714221489991718593205119747216531747236128746505734024388952179221537613802259677576886190508502891042079929657726130167867309491337871989163871308896860000474886431736840236721556)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3343283533351752136275550832470077261062293246629306227252887697665065,272502043798427224125561296271243717676,2436534410725430145565474991149,2436527157022848391426761075758,276489727785781971301550859683860819140,51428221706615112457852239035563751663146355817343368351886544,272502043768674350336303799883520781521,11285527439174273629283244699708242714399059202,1328608593064991703392811674775628544552213,25151445798269939858710198861114843,3109858921119466423303917186541,2416744297272200191594118557166,4305958076245028335,170159926625591503810865530467783683575,272512266846034571093358655375808572926,278652987691173227937470497897511693555818174941318476804431294648376454196735]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 618733534246407640097774722169179689149222336911254264494978283649415958743087367589655854233801553325968492478003347314464859201944207734533127101458735289254973097063168546522330238769599988707151030989229041616795292050391900155725527752929598513790277819222181432476749039794781841542722095031515463775494535931082607938214730064236383929527778261998587392837282566137930000439958855055435408847106164743433752647686724811218195422313223046285693261990969330578060036142930872432724842029030993691402192518224662594027888955199713305439373714270653484247698835942780608376947506888806026126176319907616310428790123933155250808796923217662956627128978725458607360559870799612222060710723701344106251761049334225421816921322895770958837296533691332701805723657985781114244183123227391851026403179628036215533576460511497202659038770432737608422621922615115928093771576659307703626241700019790209680889199071358274450214133750225018446028430896305618729839188918045616319442768053134955587854740585037302548313777757577661291552081225959396080226688505095054800064359640790165629125421594317109016903920985688064799427727768337222093993116787976369069261997719655589373057346973820953884136504247382036454764343635018017052666848683218990119459611058680415508185299903972129564321572650189844210232783370745381854929652516368416550611615348420950129787282638942103551808731112307080893127976300088930443486897158444799025087323021456934429363036485707342292314302532174357282371456153480957298354909990940268542963608494995738192176260538061650946513139414183072252305218237723333705630449545089237861890905986569058049101320859099107057756721240263553250393348187376948048756872654139672516593585061283180624724184128998126715636961253382264230555211233980404920721864949342095598863490219283732698589289996177945908749889945491691160613747051996820267997653253502424584986451617568500436591594138059245763964242514914738934720980614376163393014233751023526230473691582227648249976249311543027873286872046205493571181911357053215535615008202376022732957890214478159608031033894527179405669933789907137089577912348982532163962609187919765830208558112017316452799415251665869517047082242327599602661749029878354864845834676818962320551151083454669091551614528145936611140451089974621773701830293566080895094546315512369419161971846563282166246149405304661993719212381115934272626433282281987176672736928075992047824072277840792321453465473611502297567784866614199567381863857286527820224175721896089718258169828886480983622903891083893963220121223562820928600639735239780798310065716774914681197081623685980880473022519124026316513281902993792265475047224910102842095848679295819774051299503652158269566747406539278150794404828122469694997971621206853087364439771817956940798970951242941)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3477185772704247471,37783490024808610934539,5397422847650377945174928785119995416990658317,11419359132951565857672951812044845284466798432,6204119697105653253048705763654469509133836952756215000942,757338830213076082628719163058723313620763746220552060,92448587481936513598167666162597522233568976088959,302266581756215933235703683,569407655355664777896943728614898282566074623961048688822208868266,166173459780900311410013872328320659372,416362875431789631525897242880707633444445815533550771200804696025,62274930720110779144466722565587698049170099893030229937926109,63078522527487311324391471325251923035935832105234316240269307,11463960661239333656430697357968287347333017599]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 11344577809831740299704802431551477990824542828925321863650743058248970748806778750084925287054777764740559659075589684739069976664342885415491954616699685512596359194816751808839051228413477578411234791787841208742053750702759513596590096668083757503742880005976527284204152290389750305133503562192693868769457624037049440827175055357619042035627093032343780937759857700432311637530390983137717990012667118165853993688504796393401466985974389390747976659906824356372228709670104407327417687712577814918979316400903408868020634793908039851033499906235126879821380509019881628429341377544321087779167987447381500436500039359346428295647984121238236028735785209259484029327922053846735023455229365597216295055211188746851587858314855608692917624827527686916623378920625883349975634887667747662005832895466915971550684103862334281428461758506538730634606480906042251990694400232978147200013385782726863243020081063139557556732118511653314527755715033630138731300219577788595453644966954661555095360232862084267523055272584407250850155207492159231216959023540609158019190963247661035701689463775057307774708817298177664299952882563355506165145112173453699412995902582201722465959918571699679594840545844666493143279386586507432411073627677050874773898851568566138259255437428989401099461828883772441902891812679525339708834177063772459539823402202966472678419140762454450357891945544851022981108985600636445603531604499600768174563828622140184230407801551450106089349504668715705069609260015986857790071188428520802743984094220056506106596125443950597458017891783206610973422740490603097358439303098883654980415189729291661510041247777912102477262085099920243910465718026764245906250258661201057447488708634540859665354550755763378809173395193914702338264000250042143506403748544595616526543733562305453578740902881369058739755856989635922518066975383287938871841292180681403238121347001285710284332638782685801094197596202046079356721993566349315932705349710749684127990482977751593195779495873564136117059026282033617836913431616928601675442776171610977088704988253976364803512361362757184322991798851117053129960167060034651837293971481027033795354520198697204263860667707846690952086034986320281121833660082874082931429709210855793925426792498423418216283207198405714247653680244518683869644717450062176094200195089424826023559017442034291399133124351254209147202911436852796997557746470416110993797237588757516249323659582030104442265244787342381269953591015053171033637263503377025552191325749012614689684621616567301148548050744953254167407987387664201042366454881467584484023006407543320318347409469617058944130169547221136250313095709014721673229489697840000190716412565986074949951157907236358370830739880774227269497878091317322632349351823469619195314463852401269480)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [280504883805369090887069699,287758586387105641174183986,24989077562165530448401335712133270,6204290308789271430005174402610550577744369407643779772609,757338830302491428867197298293247497143017942404739361,6204119697106411538298418253922486351845647396594158317928,5665031810635617127974494827954246337673802091,305893359197098208205812096,50824148558695723321778756624065234510772216879298742986912237,149815203054404914183906131876399535817700332712430,33798524811766496735727,1047162329186451467572747826167321043074279407202321250107673785653597704324430139606218748415]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2228007100213764074828929755728779249794529698677572272138510672194060868052724685522496952696585693857465618945911516765617825020209608571129010765127864038640104215951591528959776427794853076539362823165167713490531837185875457933209954062837254593751417398974328167227104651791244464769054559364469246521773345830309713429205418484196482011001193663558813899274171068664050635417382415973129883038529207450129216227719478578719971720860780465064640510426767990317378315551054034570243524534921589405527755161529573119503140746395660685102206058189755412554455506038130857375438093591258213861154119205720821817449473244547662663259595927526296811073913295154554383938559748531873968763180286016709773853157227939456769616640713368201412445376571543995539318111063804051509528297856887081181517515085752073428364706999645323367160135109485583536255823220830470335989829386436869091330275857967053639526491567232248404027931447379663518459165273431859452948830535852249021386211897338441989010845103281300871535560111302022595574385702438373938049534888721535611086303594896293592130598581520377059488332877889012052503405307255488979675208231270175216573674737193503915140716968896486293885656765218301238285023222158913921315348850589386073616610310196291501058615524677278217109734564808497347979406929686290781112635680377809139282021200538857445101902929505333003842913628663947759649155705160567072542459202824046265188624259559965446910965001012553656199936910092614151315570548072177653432943662973626695913429693003669867033271264778511117339274636418174043113478722132467303425354803347340953617834735323455386172397357992228685326536855388873761094270057318358684525647779373584812763002951771808730815197902082916888859787100208657842375734400188655085127417552210965139602425209963998994556112172665840340726382112950015401895581149451710159799550671518996369599108960109640973265868383403938036603322707463392918246240650068873286483229578050768775606390085434676468087659553276234688672416710437552846671575630959473113027960589310693378847422316638595988703029847435035684830222398057443089838248997316797939757581966846711452140427985675842325521513164130723186116526540357677416365917199668343955144505795996855655045864121249468063004480241297824535838091115071283573904868265362814981554337790068862177859192088803743766557606233040244012597940826667653391535040123321660282203485433306297659812592170353665164555237728449109054628003227578336786754203903129817246024179869221451232936470695524556022846633849840194057100964230306929201950928223899956115013846140645067298067056578539893046570044178606993858761082247405538981407313362275558688429912216744450109026508999114110785414234129808532963844546417881731834274266091136050448702482694319659256933123436)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2198824531017067825437763908328,92448587672501952424018452006802087599438881010552,20528175640647991043404181793944495,92450193353397445174500708477808340174852693341182,18421776809686827475808715273519868519548269567]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 42312169354321744902239149139539920210529556797476315177179370641233809517031676255467778682607451510347802022405565829368820051400148335195975278440104598345286336598974799076486845225914461946719744362328397748124466424111334167931110138417103948781918960381526995256267725168125442260078503448996648694701681341550251291546488980727367096038791630923896159060065616472851268668533307567168012286354085232336777000695862242151281269192170904641659166597198993590255232947755016633931116979268473673355733091560534846861439014547301854291504352245554926141843565264311932445541659953102321505845481383006401774313412263340258572339183144961733569728439674596897599838569917451594747725160967983131252463967336084864463244538971621618032717983246900678257824153649367049888060840343728982503844642043709263489242251172011242410487287205997404299978657602001403193371698791760625985359725316021079916406058588290155650373683936091519262819839252997149225205659723054100599979955441988971621268727218616192927885656260762200801250677292373503284733129633989707120728301047876169079687374382876187438931765754751856265681396313855042114447012339205060525736598023048588879833769339961750247495070290286876016247250770729492992452007573335737829168053770723931377011877183551210346230347113193101022583571587454748641985028251790530743128091173898744917468975609166226373084479917397356819424047009661421535948561843667879800706685714740839341305390328974361074357205536718165626941778987833687928681369228732857866528789055535773893671407590536884307805878395887627241770448798634080560820314444889031753385669990672229536837537941002333179202283194700829214911330342152236922339079118287562956860604566632865271469143110441832038344830126746710992619322895386325331612095307805920244022810606424551927425045820508279385245814682051998984224288800157282134384221956960224381298770597004736794279301617851935438362540644263655173572016370177297427894372373923700459110734035281921651688031983988481294675296054423394085635590516447878776775109956767417031851712516800056900978212171408911329703520385594309650711935873941885163274439429832825753978976253269371531581984413386102260584919421050385996533651592508495903089435141400438201678559229440161320736756591641517294944720508841720028549704518392099670942665035809836874045876208351336671162874582175731248952832222861166039719239070214262831076853051388443073087023924194822062915065774115212251880984136686443795256541762948823699836868924244950692389823037797208447986245381665044895515372464607701961398714432682937916890199215233106396666283570580355204243320131006160061186142715583288430503678576069033968022389105786748215011741931552495560514714981870925903621826133465319406573932)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [18287972338494912748182892922052079125076554916,255111390304730586752529578,1377591303886809206664056448884193404826854,2129499888817248675023968482536,295010370129103371549586666,2476146073245245059220046984427,285334240503034159461446892,3367464096582533135183515366637,24989077512599129068293972283929838,3070215825937757376390993589487,4485992062660523249,92450996152976081354748152534940928767869882119410,20771653705707346338470061759673588,24989166711986083212767897655882998,33264360122129184241076088981140727,102285096184,303459124867285945358857469,270832001112411450280686848,267202713473161289217783044,270831999689199201240921352,3981659311526524169,3981615318176511242,3981454773641164045,4269898481625085198,4630221644776748303,4053725682061686033,3981632903651669267,3981659298641622292,538793986897174,270832001112411451891299609,180151495297674999057134876,223669134248026608568677665,223669134248022210522166566,310729355677684741332579626,228505427822304283287532847,223669134248026611790427444,228496573277049315358848313,4630186451814724922,4630221636186813755,4630252422512391484,228505427714204695943624001,290177175409486957804696900,290177173986309891526407496,309521907705524744099870025,309521907705456574378947914,309521907705489559727781195,309521168826841096689235277,309521317409670403855234382,37782823437078512809295,309521317409705596817257808,309521317193497621741450577,309521317409637418506401106,37783111678449780798803,309521317409705588227323220,309521316328595364502582615,309521907309106805178381657,24647768764693959980380,223660869926533203548222817,23319405004415965115747,230928150518874904297452903,261155133526670053709985128,2436547708023749857408210187626,297428516826132819005355371,297427631382417280946877804,32765309020433084527981,297428516934219210062247278,393664624473455,2684468656881677681,2684468648290825587,2684468656880760181,2684468648290825591,464033369896312,20284588632025342583100157478122874,538793986372988,538787543922045,93542751086447591269434551625706494875442304955776,309521022117447701052929411,309521907705524752689804676,37783183744840985621893,302267467199971058545210758,499230627214727,499206736459145,499205662717323,499222037280140,499222037345677,499230627280270,499206736524688,499222037476753,4197854075283453330,19798008888871312018718887296775572,297431763849446150641563029,268413411711419864377472406,302264220284761723036841367,302264220104600132871075224,268414002007485336626476441,22876592953709183284636,2900667821904901534,2864621438606456224,2864621430015538594,2864621438605473188,4053730089504814501,4053593750060938662,4053593750059627943,4053730089503503784,4017560546137945514,35420937519715295999405,24647768764706844882352,35422054412444897752499,230928298092827493973865912,35420937519720664708539,35422054412439528912317,35422054412444897621440,25238064575053739505091,25238064575066624865734,4269858894374057415,3080809619251410378,3080820614367688140,2436495720376169349639012365774,309521907597407567254336975,4629977527157011921,4629977526081435090,543192570934739,4630230415368402389,4630230415368271319,4630230415366436313,4630195230994347483,543192569820637,4630195230996182495,4053730080645264865,551988664088035,4630195230996313573,2436418337020992345457514788342,551988663498232,551988662973946,4053730080645133820,37783435950801519588862,309521907741557948292216319]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 169500369372890789571106351842562571506586114932574666753737787282810987913779471063098066484459462991124608710254908298256856800649690653916401106898689330244854360670417522676218063694090341692595012674213347849288794333918797945391394240074319798700934284585452132224371514066846014168542739578988355267696805154504017322800378571388722905165709997496088398296810484954680623588155922526564813951850596429602307385127056618579927163536007076087791226322870092611618011200046362581571024469007000230326600883770678990466639876555803456806180861479287414756918998981158014563235391501810361702917724659567259300160003259900110804441847091328471990571209426097988754125923779240602054091330034415388887652406449154642407693200502744089752959181027776354196263398873263533676012060727922926718915350203633696741496755194494151324667698163495882207815710803854755947781869319825135192003428870555897181253494716813419977345454127649566028138419394092285599830215931684369601094894189034372427670710378806841883679189778410704293671831277031104840988498109839511476253976026758871220844674781396430098808610536136616729866013548971189913725484292465910607795544448767769800966707537551528852612383913652616017994925793707636597510424515809178644826713379002411661035024913794486551510207695513754474548366265837737526892757373554271121660711024284148197050298160571962239063250984153491511449823546564264617676082837570739452945498369659974644712957526778338817151749722760704564776121336804580910489471180993154434926648307410250258289051245378301906009119195058956559538297562765625889210418748387748536396953111127539884027499638196062130212953746382374615647688211008350708185915016111525095503410938483751992103363562649176789802188527743327293551841088133820609951621235068727567195308091673539085879227271693801379728228469346275859524337869230248971964928767034223632533760905739652693141598444482381262343135700535270796227256972595607432167759257518152385362757839816640309967369504502570020018034835817362540724290459153473718647839098995781434414366812143998050592322254793762631623888627893200215467756820277582115396372716508739882704740950156591472243850803925489074273339436724826182457140543891357107613913538764243427531574617793311420015863176840005097424898475416633337177350714749684088492202209949535606062128599594116525638751740597270849245370356869998441565661343841666437203908487243202924000387961264443168093358008112475098144226588746886928888873912151802235579897394597782244008551076086490967414462866585526436949711337071308535776498861305032616653849438138112637546265189756455625893687755290710456792535354041803691692291250928935726795128343266073571802704309337164518709317823210146488850853798070573789809445521219928531540638966846866207244717188345216093476216258163532052600327805584763092313628599080211863304760445190268691700298203438533430950258617136753270282381737829201920365664326550594470606877148460953913939534324895317095865721797222081515504476616321381506800032422495987843147674280839396951299663975696100175457225756552571842786981615133592957113618529593979646665780651741939064208682840122503813553403226952927979034616198200862463776196874316951684698555292711712471510269624254104514877924290361157592829599324232231204401789290412)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [543192570344961,543192568772098,420047266461188,420047266788870,309521317301597208548685319,302267762383909433500448264,199496669594856058086798859,3675247393647801868,2540320472987252238,19797553283410211893474991456007695,246650385541165439238977040,246650385541165439238452753,3675383749735200274,3675383749734675987,3621327360335427092,3549265342749095446,3621327360334902807,3549129003307251225,3693384928871462427,3909557724138583580,20852743715534617953216578630989344,295012731618479604097103394,4630230413755823652,4630230414831400486,4341991236141725223,4341982445419247145,4341982440048571947,4341982445417281069,4341991242584176174,4341991237752337968,4341991237754172978,4341991242586011188,4341991242586207798,4341982445419312696,4341982440587408954,295012731510465797989479995,295012731618552189046371900,285340734657738405886178877,3008628865952396864,3008752011254707779,3008763006370985541,3008763034288272967,3008752024140068426,3008752024139609676,3008763034288731726,3008763019256346192,3008763019255887442,4197792503169234515,4305953661016815188,4197744124655580757,3603181003516720726,285334240394947768404555351,290177175409486957806532186,290177175409486956194084445,229723652944902799149250142,309513052187373504032683615,309513052259448694551623264,280497946928765282983097953,3909313615106946659,290176585041610207894222438,3603317359604119143,4341995649760179817,4305940475467216490,4305788717898085996,4341995635800749678,4341995641169458800,4341995641169589874,4305962466773644915,4305718349153908342,4305953669606749815,4305878894226126456,4305788723266926203,4305788723266795134,4630226043360196223,4522139652303304320,212689866983696452170703740038838630018,297423793991231611942418051,297422908439403290253014660,162181556497696453617683797966828353158,37044485240390422312583,2436488465935591700976024434314,37044485240386127345291,297423793991231607647450764,28042366006442390664845,222468326815498380091078286,551988126103184,267190906926366589356521105,3981632903651866259,3981632894524864149,464018068878999,4053725682061883033,4053725672934880923,4053730070981457565,3693398124621805215,4017560536474138272,4017487968706705059,3603181003517245092,2468262877875451558,4053593724558259880,3332927624226027179,4630116081994839724,4630116075552388781,4630116079847356078,4341859285082584752,3332804472480741042,3332804476238837429,19797929626854150348697509834274489,3188895999033882300,538792911582910,538793985324736,3332927621542065857,2684437861965248195,538783247906501,2684330109825726152,538787542873802,3332804475701966541,3332927621004277456,3332782485469411027,2972595670350051029,3332927621004801750,3332804475702490841,3404994011135882972,3404862069740549855,3405084197127861984,28632319499235529209570,2684437870556100324,3333026603089934053,3405128177592973030,23319477062011076916968,3405110591312246505,4269685154086532842,4269863279802070764,4269685152475920111,2972595670350182130,2972734208815281908,4269801718156769013,3188895999034013431,4269645570057320186,4269863273359619836,2972734221700183806,3188911412866332415,4341859285082715905,2972595668202567427,2972490115086300934,3188689285479151369,285332469507516692287600394,551988126627596,4269685154088367887,4269863274972067601,4269863279804102419,4269863274970232597,302266286428166768788059926,287759176592791218691585815,4522135245129922328,4630252435397293849,4630195229383735067,4630195230459311901,4630177654647830302,2720363305428072225,3332927621541672740,543190958159653,3332927624226486056,543181831354154,3332782482248185645,393639659976494,3332804476239755057,3332782485469935412,26270001170362353858360,393664624539449,2720497454437578555,543186126321469,3332804476239361855,420030623463233,297423793883118828311492418,2900650252535871299,2720497454436595525,4017688096197523270,3909562122722031431,180151495297745374243895114,180151495297745367801313101,538793987553103,4413943294511953744,538792913155922,36159041524852363835219,538792912631636,34977260665727725254485,166173459780838644827983340874799658841,2684437861965248347,3224940212033042268,3405114983453439837,4053716875229280095,4053716884894988129,4053716884894922595,4053716884892956517,4053716875766151015,4053716875768117097,393668919506794,3405114987748407147,3405128185646036844,464016995137389,464033369765742,464046254667631,1399404606646546504401513669888231539947396,464018068944774,464046254798727,4630243638230398856,4630243625345496969,543186127370122,543190959732620,543190959208333,2972734221700446095,2972734208815150993,4017688109082425234,4017648513778923411,33060582938434899654549,33059466045701002934167,4341859310316304281,3909388382434506652,3909566503318206366,3909566512447043488,3909388382436472737,3909313615106946980,3621331733416982437,3909566503320172455,310729357425085795874420650,2468265076630239148,2684437870555183022,2972668251002386352,2972668238117484466,2972668251002779572,3657351735416797110,3693398148513085367,3693384954373355448,3693384954372831161,3585294140304996282,4197796888597247932,4197618762344839103,4197854084410324928,290176585041570624938751939,4197722126369961924,3724005347551064644141987936197,4197744116602517446,4197618762881710024,4630212847609853897,4197832090420262858,4197796888599214028,4197796888599279566,4197796883767375824,4197761716304754641,4197579179926239188,3333057393710479317,3405128181887940566,2297817413343613631101566400472,297429992853889096216688601,297430878405691025332058074,2900645851268134875,3909478556078192604,3909388381897635805,3909478559299418078,3909531335857551327,3332927617783052257,3909566512445011939,3909566512446978021,4630089687273322470,4630107283754334183,2476175089825666591841894119400,4197618762883676138,3332927621541148653,3332927624225503216,3332927624226420723,4630212839019919348,166833448200844065786312945534809815029,3332925425202247671,24499978430414692038650,200701757266616504622004222,309513052259380494765144063]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 77892245633651579432688965180136308767692986561069265623915238272356541227271915100609954268505097638984320051421642304508232758182532981721071760830731309935847641530851193371841323225554875265361708954352230723346404811387732605617381761401079622980652019712788448597535921513879996017980069916100403590430153420329672402332567686585922907815665845901321569006669868963055427943697331556602531928465475154536915330240061502276045913584241750141380772023637923770929314609653089790892172607305070655715842585744805711669864955374478005436014330095575121896628248844895429895206966594300633631323005679828389093111029005502604557607596774986116900088022695900642962332314431763884884018808804435216251918058042204241281651963285440715126517354271788782068290562137001109250051334109001505712150434979461816104905599209062554776917927180718206756309662436078672220783688063114873978029701227212532340200883827978511957934550149400271046103411793703404533939145449116079228611696194508208606881949619346297967528543330229537618677196644292577951107341470588971325956140373071284516376909576024798492401146438535789280129272358528190676734312759243726314513264758446229643427897328780595596472608240012606063896359129569097121395523913139421195380590492850835708901953114091199298892973767763787986574291751613706256832756044700452995482004552223375460390319759967979412436472003703483313769101006333907852560707349535289818284177724308147148212770467942184011175400434421511497349648027243131151080124304479338423863740148586054795755702290638841833366809426962941771590821381520251079680474692542129793239466953143543968913731479472152604372195773060723587847527726703912757015448678673047771833584481063757356632339281455071117856984872828101162264161175510803334914412456887581564172833395796366334063276655841205768444602289070715531632368895159667868089125240804637029531967175183522021255543366284748877517948378972607138838101141326153402065010824022282647668340375162529356018155443833697891900383222609062573062297600396231092720115330015926220300533259318112222428422556284124530679435494179414754066399987249384325925740164631413578429760819937156046106048643157705638478479319729108223722901888451130687584456536265196163435042510801227059063410677075054415496889694571808483544837428505055415757299862042495178873610199027883403434528259248876831751339367283122467045043977500447300509095789805249025555648218619718539919831628023282129959453563004148421732519780000508416244431263220063409961136726322173866878854839997719971518561491015372690186962190390791710529664028114119499966564111591508442634781720497805156593269048108451841634167757379181836654400320054457042031640179129355387492775235493472681455451108662837718183304781508876206232542510007323173502661374657417335850944867691699558984816738734928713501081183194225135326538432072712328734704908794442076803033404428731309324015729571343007501396516814999876443638432639215269104703056180613168707030406887068955271507439567315221426829044625721571099971206849135903771500597092375533042695132492966002146885826903758095136828241293098760339924034271577474824355547398175190583092277248278429891526337513379630524025421640081946149336884285592968445740266659821381449932293020806699987846725229022172276822641272132099575089227916032122564744710381365452376631506181179242955600288439302632777702106999034356016238748961355440856636704421056308487125127521163847543404046726411884636004961515927009179344218661528704120011761313408650276609258625930506619191788846911340085975845199725044169010191134148763211408476375439238004808242521166634976536678971280442765698905139932887937110983773135169664785246820967566698839221696500888147343440053670078818470420124273181000918852311102098177228994194702535341956571903890697066051941454674615823869311524137893342688045608348086300652838207486)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309513052259184775252424704,229723062036479717364348931,25477192395701778116195758050719748,3110008837365849637257032316933,34388766627288317179911,33501971603159334402058,22138362821424872437773,309521907561374354469697551,3405114983453440016,149813552891791768873350216041335670065137022449681,31141076592101200377876,309521021757150937992017943,2416686261008466443715965368347,20284826277819141734241495777163295,2297839175335685470042541275171,2416744297419719823870529910822,252574170754291697272889155446339713064,2535530919975171037148501784622,54446333288200537830413961447306941818031995336752,19473411058685072660197194968873011,20771406049994920781076272794875958,2476177507677305785915333556282,29074987313809031051323,309521906732505308943038526,22137642267475262978114,22138362843415642257478,2476141237542020718676136310856,309521316436785116633446474,309513051142424025704904782,37782354875775055509585,37782354875779350476884,75531973569515985236720811792326989608534372482089246387910742,162185288837445656713812928911064578135,309521316436767524447402073,37782318842584285460572,19798008888867769306870518056892511,222464489172058329090504802,11419016083794624789559075175374240161029077092,19797721643255554434837840154343527,23319386809697280735339,19959713479089426750903495922759791,199403428320199063127691767111513946225,34978719988140865665138,20771406049994920456817099624200310,166833448448441753461715264958628804727,37045061771507175995512,297427630301395024597432442,17858592209894101432459,3801394362704541836,18287972338494912748182897054158782634474944653,20284608451149031329361088131971215,170159114992455022814199949761973106834,811315582583423391195428530299910570817684,27747218013295130458263,68698784440104404431150798069890774417940031649944,229723062540843293210851483,208704130097789157430266672238529427613,143572851294895023707945573820360571040,309521907741384206396111009,2436488465935465547409900452004,166173459780896675629354792026816264359,2476175087464789762311795194025,2476175087464483359207459600556,1328608593064961979528224339439700778170542,2436527156284636284518354663600,33502295992079172221107,287758586296978642708412597,309521906732505310017304760,309521021180690185688594619,208707051695702983958129855255788042428,25238154653643356682430,20771604179639160962177895318796480,37044953630142953633985,2198824531017067818823512242370,3801394362704410819,280504145485138401050704069,32025709556336937318598,267202861029015902468356295,297422908439403283810564297,4365041225465627128369691087938831386595141398195092764876,309521907741423790693759182,401540075926433456528089284474587886618458448534408966148449024208,29371276393953983971758818305947858,19148783571140663598300402392414421,163514516952075234504828303810550347993,255111390304446878120163548,1990830049136235337057324251359,295010369786550493846976738,75731590048247416401260574475321751195203998339744579984341235,35421658194631855847669,516738853216630149479214065303379885845805511660516281786156529919,90256111996696810719640281638202130144757084502272,20771604154251719831275347082098946,2416744287382799546939723790598,2436495720376169354037059401995,154208622293269348842152407516241115414,490433462778135,490433462647064,525617834211609,525617834342682,3070244848421623517908958918941,460619480228125276593928481,3603242577510578466,126291589216062616503136240227219978532,268414002007379775994018085,3603317360409426297,769323141899578900614596031081508394610325381901629869,2436561006207351190410150885807,138853628841654126432736118168084929226944191314372,5709682307677880567197686463136536507366422986,1904751848412074272613324957528507699362739322818441395688539864031058292497856993,401538869496790080920015091472956908121797520178776197349600311782,127825732793336674583759944133893301023783239920838123442339715374159167985729209927252479]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 544416337779318053364279294573391793248490889745110167824433972845643123511699288641973138067303875717602048412342952578317472140175057911398063472588455101468065016039687531766522452367480643976805497834301565135610964304160683739464503728475265908563897771832060931419031304684211576650647457119413537053181114598934396804806852119955774607097494470819207735834977638481285051915149314022885787117711449361659988888249500031363031263349948463575738619903684564308606943482103899773692707482431358285819627335024313066460182138656794687865295830407267946974894364537932954601360819775121839759619561152244042591064791613033096014716154865459423235096107634898123360775175626292704756520969823162422828837947149480599535495846952898924941499509165009752837963158504442966438816624525182706250764223537345041858990669991832075063088871328535575396244089008831056833177936419521200009897217618242192758872035692101150048001234802351998449790864923559173060879597502278918061634370240902772356148218397569492658475433119935197325349069205149156569739862195363789257544733327632917301692255173975353886670210886220385378858944817531018286022668865941429425695287980848346481689406005955547191885168375832607205122567904382318945645872520098802264138078965163920242948609800777383923925699219870039265946771674601754019805521796880716299461097593765679590434166220588836210474984582126449900601888189966502749231442413598277365517992083969353491210512747019685163123613127391824215501983053059761924961031172802969493359105009277163979503554216043182597754975757111913805709476193149632907964850897056149327705020620714029123063153830764432363386865692757634494312595499602079093270121516391750072032603093217691971916407003569503233790673948715605766824785161925236876194564640558052652324027957692895015914496770079567402532338884544338906982618577691640931386723604108439335051895949172603297303426261726406745628103778256529993587486515995497937646079702807656381682978985927387728139873003346722826725756427643449578120696061141790458673179592604075563886905695014047615119480032366603929160148367348675066049974731744176737318502469168751161863859967225730969790846325389221774865521011915370946034604305742697700278999649552603249975085693645151269420522280551919205604436940677652351227888703593437428999958274872494351448823568269495214009142353157315987264724058012592242908671537515250554746204425864507975241508114650095676198299049751884049297384448976974648256099570727025590042390157192216481923596731460308350360162925429359563936495269912656278689048337501754145815809213524876870879285752083091638886777729272148156795569718572913999868336264399381390436888707881423318263024605962523861406873688621596317631651407754387487488610351250114167816654378305055653905820903471413427596011801495294236796159408385326060578585972929927564650494262235407349246193371117935644769156694602337671488679734192494215496061565357312140461813949345897763311006089290734760118860786719570056874469967611454182466203355743780906472311553042053737807501891072775044616084461634227097916029895404315787267476457032921837188445555117053891579916638869188019194032431331977395239569812053334691581)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [30830530399284500837751455720815136,411420737256042635244915143425039516925657148664113324435850213926,748369230270485459867223516515892434164279215033072171,37045061771489994062398,281709234346018479101196873,113022515786,3763492480381408725489834441295,2416744280889203348413743512146,295012140674153098612193875,295009779274642124650592852,1339506269275241865133924959069085042948703,10385851606818608204597589185870434,297422908439403292668934756,268413409549692043239635566,215212115278336835681139314,1339498958359005776103998986552193365785254,2436495720376169189110314711719,2436495719489068078540102843048,3525939765605271714498201565909,46773449817457148660468579454327747244654714469127,24498825486919315241739,6646139360175925317420959313691376857033653024,297430878225529437313383201,23465807840782350695202,658847813743574397842858034550433634728741,365345403956967427824544131470440940092158086247271715104952564532,31878676196247619713845,116243086162,11463808147600849526617529423599794499353492323,25962752021863695295038100595456868,302264220284638547669629797,15416453761714586006331533580057448,3109852876785534289533557619561,2436534410724475250495827164010,3169355006441117672391949957995,696981374102476294813105832418841096797037,4100212171067032228439365925742,2047243738793874511476020296772103154842489,3733781919438559598892255460220,31878243771517479140226,769323143772993964397422536384212482242253771995265947,3763492480381300652298286807965,91714937419377320236682081964052944846032863214503,5709671415983358785121025303193279352867371952,25070326071839013749163142216170425,3763492480381300652289695857605,769323141899606140484643837915263901083801401963756487,2436534410725339961403142519752,2436534410724421066549924412361,2436534406887480372791766531045,4100204916478988746560422624230,18012919142322848644386268525575143,769323141899606140484643837945487489314039298870131709,5709671416650001083422779866367996533484076031]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 323469503758289790109740454459183442879186011167336617827877928533893893658443686209870947741081716359800190812633990178205657027751032067351413933823139384187954785405501620591723235688926951607391765155027892683262764830342766352116836750348001761996095651804169382426093115866841799331642585754403105707618204207103304078553879621137672696015420643360028405674207754635618967472598599132351395425363738312723910402739020328986822563314412109651032173005692632238490694939569422972347693859252927503874575736731775215419674728262764214262001840598383918493542282866507744984542912320520771871262621955742054464582595592606518701686307107527118748443415127691244520598926211355801070979220511106753843513607088432044863612483415104454371361513829571738431665995905617675099564653531048075320104205510707263751993485421473848752236437871370791474328592405232648222136271911613863636328667864377055923443918838076475248178232252190706145536678906929602110978459469269630029567697274632017413999049385634600004674684327633744552321411478307286234516905670023887482808513764228389868037100480409431474932626186098921450404311345888110750724852585852364993241284907007074322873228219404384440226420254093636842884332907395442426016035433411941233759302996994451348337454002762860016349952947017634148900945442624907371480008932806257338305947391669001649260474235913604635761066855500129238757832824976157570222825682720867854870671241168803753426463958815782706194381941797623882145264957198596378920532529272586474228802256172324362632444423571820720640798111520664695250635435742529137064007971873135544404666612647724100620016589359177441520554019114318194411823521552695935434626080750200680872319979584400753459389902034320341908685303084202256618648539801589818176418874558648929894781418229064314125310844593573581483272465907656368861635225286205102256040747332291875407879371907551708032013236791531434066671908569673145708631515592286831157876443670753377004539525346354410280122917973060282655248172973116899124090785584712189444649136265767186804492326305299986202546953274886662379024392602144692163375562088803526977529273016139496955302863590829304590070027275678546338420798304269561099686332877972520783931274276516323452326493168972726057938246767463074382094832901044431237452979258512914009837047793275545298522559064355958959179290838011646412645020946376577159070621521509357815961103476081473474857146961021048856054613917172596636069085454146682545507398137724476881711092089157880502526352967310761212097335059486112412639036145764355980712454402517480353653972956158144644122340880432184009498209161333425336126053992260896018180358805345388331296288920644139175272687052786965771291495741590059824887641970195019717643649267311335153096207696804944042805239425956435968356182197907613962208436298408610775667709396155985572318840212643807568772669342746484424042408663700374760885922280918566515998949289103226995184449767123924006831856477876)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [696982701139773766083240795614906877459507,78433863403456934176259075675624455222,287757699772188087848483896,31141526850896518724665,241814534634651770685176890,302263924560206647998692412,2436457025451485512928756677703,927968051762046518825544611312100973184228161343798346,927990700799749934873125081933705360225271003130870861,2198847505330727555587858119788,2436495720376169389249349237955,3675383750540508356,2198847504445356001016184388807,811318243473660703065553964796643552181453,85080409585220290722954982036606336210,455773889440793453876886778,3060342538067312797528396545283,2436561007091750057628170206468,302266286427966640489872672,153468823522890191405473844596498964266445067336999,13738587661523051016015466404740540512679312681,1399390643017681826979678884672791055875389,6032575989194845413005499698693158628554762609486801583430,2535603468217977900343582735687,37782823236945384193352,84369764954120109480470243073291096805626754832291413500018160,748371054426830315584661814267030403100055736299732468,73116221669571376234639780162105458169,5442024358654124405543910168389030275242573307,2535598631334738375626248109564,1548274671577351993527868432763976543407010584393351817065006583269619593012125614142185717247]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 55409963361451766685262808957300709955298847076503107941963389430826851765280599241172659680872390335149831614839537438778497309480290611154529385917316662652220587092589336452359592649045559695689177965138149626201874052710143319278133829284448605283499794991618700641938181765526909174331300935049830538413293650744329854620185137008255500862102470436613372593753934793262475524066671456328612773040611385494263849707785570232516419771602408965146400707905915023200744717390375501046943489019569608536072563408162814898372297108629756374310394275931703020536848741759051185451255616463676537006791425428791891160074885088445456675500268536040137601292075915768073197256251800147059002772205696681499402392476901714559450708705167782027410068455198567921282442746811400171240581677923175621893613129682009746476474048020111072733502160329194470687696808713240594015877111354715821796631021669798811966031455115515144269582996622949699527301592672254564655791956155772803192224822503557503276632675077302015126678710599369680383453000219141518501708750853966489595408212793899499734291623025027788905920966693999652062284837113779122394673604493442828373794235872395963537849882929742920202774001310701052348074219824700286954895342865002377787346571658751542349101849168692973858021984183853763452244754597778793847915036278349835034939602744276937157819385643366958553891675251816296699833074658253150806293638484717713774689083517773667361417840630599291726448715728075164855458867781066598413444209562317933548494972016696211968425431691713072919070907571153780238696143664461054979512069761845140118581933184949492350384717856271054205149163954680671511041929360989104282550400240994840573241604683378060820739965816376370234237915206419992295093034630602225206823136243051596278461555454598666803668315280094869047399090639567695291947167005077627342424104364626133611257524639393673626950470770397598676050836348499059892470852371055014185347537527402458272594720958630175673843025799942276911692905376322324729468475699800919802954217305867963961397739987898275333285614668046045867133758142362895001567940332281370454462362102687540251990997349116548127577332038694852198601744861239218238249432002554346822565218557235247816404895470981397107295492264142856056393700867432024474863656562920926608330907008434899917825075912808764498729368478009970964547706503077892984722299593782947576836209541707801018272041762223973964802875073250345464075843797466543980462841487373342211271757703746445654895464704552544897980422296998522147277351447050350194546942321200042689971711138911457300296822196353733854091356918240951201940615822660210574927473781727585360235691525431402685940381820078216188643768395558926708923497350845540332411661770445673891783056108613141895291743420095990981472686229657071910113346660024444701895548098881486957217481058989130391762152074891118496)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3675370541366033969,37783021606457233391169,3585221858955534836093209099924,2476148492572659843178085301911,2416744296533735676379334590172,30992779772592809460152083490488029,1257207467468382559425685451526806315494694553375391609,37782823377703542734715,37783453952021460959101,252563461612305571216774341843488751486,84414659633743161154322140174488387455,298640689741153552856924032,19797969284462345914264404980547457,35420937537307482046338,11195785405244956240440917075580162757398282116,3535696996449567440354935979909,25962128096456232308585561372671911,2228558052694719202378707222464,939942498401487954614139609845834053807153289536389066,162184071833438651110977222429020667881,153467708066399729803554108348224560422820888100846,401540879542614068965632473384550197987194129526603055761432952815,28188912916191250202608,24015403058947364315243420790767602,82217674585411933030026866824407406048950686236662,921946295269261611175742529500508138472341461789491195,3050406367900327965898644439039]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 182826210581214460105008467941629682470368401700596583469677825340661825528708889673410912270237798749747641461679603518827594545749763157392968629961763151464989020523931209540760014778292601332976679104057343816784033511440340349479150713824609811723587154755945033912921060207671618447712803498814915313213788769680336545426204973494317820686464894335076894085594646991469552769739618566395854715342941126105705049934161076309849892390254708209614009328204761169326541740374465145148050966593148022476150211698981889269494258114781007747219091401365119689615373428519958277871295598705618021426730639923212196520116534138341978126064916676166535430147747370240042624067465873300570619660897602459852986212308021452446922152367704657468718821634205534288583216831675875038253286278686030752513006826416072514431217140142251423464216447835491455337256936132974428873266687978063654341715417214847225520384487898692720023931064259029284743647470065513953939297055949715328264661656898346300623834256479237650038205854153183694604563386532481103337829424689369032139357272013701644619291150296153175601739014569574560738081907635939352351639100301959200632269860502312334738110826241836235017976612280489853908096474768560321445130063345615145863839173574994820007119672084657323673552746757521134393235643051763153631099043520357396291059464709169597801832928206869980654695109637559828907515907432755509527499261340664189022740478860162922797048510371188102406163720813806161122121982827152449796372640138086940055694685357525757087732301770904224901345597507919183817360216462380791344254459463391200376696642989437709039275725363726550910248633990115125336195876492782966917927747249430201250674555385388923919410649372880792215140498213209086573656460908764271217760836225976029185077299156776434774189408019259490786447894700640824411035103138567495296702500695013970165060793889285928558000645962594003719333051495200867595760992345095636620498301205300063957049693768632112765479931305036346795236263643118477382147228102462635624035246181029419191532231329738126876549854631486954327101827267583731563038260115221852030141591054445395058309866328493716648168930914297552370818199746799180264983928593964542594872750782858586668341083435679967807192579543698185425361652572837831260060804034377166335657413038679539054838409425556800219104978944549236007701415427283508768452478855771693094181328156787471957388019569699736357901519752347095452885868968820231238357898377799836079557143150803670838248951240342564103280592564077995510548562137586240726216022033744448927519356447511838978848833895304946728505038536877992208101179257625458168019557824624692964840906053557122906209231598071561670591841408027752678687251444602533246640592068413308784320944405867748544226220523731989928569897902683513864409261759137241659184882630767852731780694596672509591576123572432556709528)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [24989760928043004819142583093248001,19960258273060838623463327134334979,24989077512599129068293972283932705,280458814902513877818093726277423509121650003188515670196902893094591634784308,730412122307275500126270567094916432245978293605417016,10036146654923392167200913014843358947971088492,2198835402051006174304541556905,2436553755899925141927996178613,691534196558607056895488270817692226699453,691534195585051395920208090474817745043691,272041074794264021135147265,3545662186444177354273383465220,10036146654921363837076223579348088477830791429,691534194773755014191992912700005749145865,33205760817673542582539,9817587571283557922953987577659764,5665053592030575735405916436074568229120197063,91353888479836353751567378268346658512405355315675,91353888479837685332411841532082162677660055945718,156175039436704992784820715864739942974483489813722463286698279722551581007914307609739775]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 58495089384416229878050912613469614991286378931859564037369201768237811747875041010490760885641049052450855211227086864048544135122059555401393070461453406951386263218869062411174974152668991628483750339335965602127247774791503472428329063951529728399332609068472533188012838876429704373059721181579735279499752500476586539132727015074986627466158565703030404236030122350551750817669956199968990373813441482272732568820519948945235572438362854182195591142249614447286637645590719287342189061055447284539567981534560118712348550960921529374549791537400425528595088880435946978630052797027631297606182976012082583050536688071188195906186984144775579057195925036304776639556845063493713611932000288786102463415686860832731027356172457402706635852667047359050391541673182498439257310785195137091349667234397894034446523968322975651807255604331816362926128873963549953986431753335649446785553161134394359498599878718743558391540527201194272038094957229539145098914473001363998657228243038716965488872200256251269063204246428595911759987190898145581209343751104101900205387031635936583997402560040673685004828029509571786595421194355318337116682768833187243120774928540593372700755663987200658069916985141909610874010579203299357208182592511144760954686675636178605848449711516543814293752249639606408687113011511573466630276561125475717300436512262757739665803288881488183043861498058168580762813516654075282457288081717629688066704401524509765966676864763196430146637529540245524305575935660959764730884537349811259593918386909864526534253168827508128996168195708572744689089133662926478866915288657484150263762891939571430115646555494631799396154031810532611276754779376053281180956429371116393280248045436112920484732628491488003668663259855749797374230575488071781399074110399754816930915698371503781075717677899647830195053893245423167320594685950774403325392700403384773373483240848089798986944043268990312303798149077073710533076507221019180658352922323513210542917971431874327741524711627524187181725299650572054160348182341684161822978601310245722638098431294291361150423332628419342582171923864342971301056438600252644528298356223237692425521246216328656171065377899600208490823689538074145334311302268757127727070258116926310128229128252312333867716074519792955485156437646055372326669639537332451704332896757216703077505237260794796645766790352737604341331820137964020519713309206238034149812012157155143076669433105502788965571699599476194337391535512650088275779732413323242317446210704171058491720501280757659636452413102982046358382590777890310152188410839993727219055183085378181093623273113471083250399042560838987289791284991785167491233267127424345928232649912379381951313745772506239492572506001090467598015679667853571639655914601943202810872420957532009388244303594692297950402046984496632225448153657277610427471459987129721443685529405449895029715213243281234693)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [25557093993970636277845957253546508,25475914821029496706332161861304925,1225115558462080546518093698604709949915753,4288371794185216311237523882669,20771623968550035493775637798929112,2535569613867810075644411986649,7601824450659364223161681288755792346418548498794980229969,24989077562165678022353925388419922,15879459189946868638652610821632872143796192114,204716446090554824335734508443698774913,2416739445923920648079997682566,37782931477288739357576,80427705803212490794168719457880064906,151636192295949433284882741298903378505458158027664,238182738796581351285212049,673538884045595885625796977347394095879970674539676563,91353888703078204316758276925807662325671236912022,1225115556109231868170231512579880808006551,3060342538067312797524101579672,3525804365470518820070296273820,297429992853818712708563869,17039108837282380971061574783131665621480358815,11151597714823935910591206443386177040950412193,153463247770352723202382241422094245039581254468520,2377073388531291331207519060911,82216113408004848619584406726980474191363844260790,82216113408004848295046046027924785004842668835808,6032575976403717492476268821066682601121156546636211340271,30506398122813768730704140727698417,25963376019805378986512925156361203,736398433013766541601820479108414314804669697426899958,33207003811178750886904,3050435381234500951661737722873,309521316905196859664516090,664560880647437606951474832821231365890037113433277439]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1747834652122980549017184009154687543227587584680456938316383261672332952949225518122927688168536893942219770256930938935833342477434867761004390502377478911937981115099548745216339453049709865824107362386206880562450699761356295768603156686277923365373512978121908219095201813191789500748328554577211117296198005199556887523423796204323398101400033518317888991668426856797572717494262359916547895943450848123215399136085448727060986394146733734819340400513200832999390933140676719455080794962180622755130601568267469130350344565496414404437984895821213628208016872931011451999974933379515404502429231057942745439542554907434076431390114178683571044522462442088083297505250836732228419438428312153845768252907141092640155820050626234175883481641892013373943796064416051393981954706711040775394485678072879530716922335760017358731498255344673211570288578716582213327133089992130100196132807582549604444130358882260382568035638254233493022342346149892997275301242254907631089502367592930931647025984343320438602277209925980209169559438172031577202864682964290100013448477919271260620594996516942562220327827792950926778428204791684636462089019206077570057084360926217061498078338298638916051505549418656936291871359691238430610992279383997827054292931480721833275950842077932563651760346411765739088138174415518372588591131204740185450084740891862009280140759547067529552672580663709294435270848203465334004749963840683248708761296044804562258541971418723810877586438611369881121141108052935187208915629939981025811501393867019892569653066899067889784972235176295130053073731527954664808346463828432475324460591378510874571654916124517867991617472694893740943594964478897000187071972545809348269188436912786565746604351597800845147671995009606449587350802518795991807692966888766970069236422621111739259002949037352841779841494938900237162674901155026224807228749495560882378580408309545192979277525809915882790560832484391874185756620811660876919732839932519082219125377283332250151209035080320396738106924857311261386106256820466641319028352683698956403346657680636649164247996355557109610403091728567672342066115493817778492713402940955916667833471312999346098967491399764251862067453286920795565233964925113828352048859632850983805361206534561107260398034398100337643465084079292032183030222293921123012166700214695292118696660188620679897406895698620831839294042425569214511905549384108710548299314106982399646446374181069314881837305634640053672092338106311107812972127896235211095794548498491191501134040360885023141168346254446550689801268164068415526427093107461678458027280443275122502370821477869809389191793843330798480986558188026183098015778216172521529710355245634057386924874826568504458631317499462957971523819351828772465133200746618327128240263039052599949660584778208579672572312890536530288144965948048811426891535306577605959971389355700747081437921601591583953296073927730248)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [23319477068608146687015,459410555597603895490004008,1951195414073269722978795078700,309516889110017669915690034,2436554958774456262798872364083,10304702164986902995967419068761148,2377073388531435446395594917054,149550238782865218282498913360170370262,3169280052597579701017019172055,3050435385071477768792365122776,4139851638437093706482266490074,696982701139773766083240795614906877461723,309521316905056104458372316,24990355139255811107475573187593440,696982701139773766083240795614906877461730,5709649635920062122046871318620105915516634340,288955556824775949546177767,37782246776193080771816,3070244840600149985260215157993,13417661346102913286425860727255168149855623337335690739144284507474776277207462135045,37782354875779351004422,2535592586410618467304263206235,5575845126176641799126768984643506783912674655,5634874059327500543537383490596586039474904618601648067446379899405670,1546413231888084140672594963661927530251623,568745559995622014419821529720325346562650132387251569,19798008888863045823490538482320777,16455488933047980147712772029000935094406280586747315570481055322812106128,661554934166072781232092520817478200259622236429665720,253227832181600997145790118565235377595,3451185852207056676727363601181035339545162885137952414370055230244290,44395317322198975166242673124484450963236092887783394214069723,85080734143412217483360249268320093661,363686439356256607311082164939461109423574526587299037064077428209,37782354875778276869618,2047249720319806019946820199630506823402995,7181662175160535492301930879355819706892994037,24407055690274554974407454774378537217809817548307592592269364281664783871]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 74443675591804820089098789684645223016390563605597459015584671328470753007433861787733039879535496024141149246213915392934851064504202743167828887229433422093025394592962536668914635838546304309750425878248453938820762889745400934507379933842338525686614755662994876045238811583794875923288424164418643879718877320222124073770026411121305500092300802746919855641027500290239485262283759644334571103710930648074342265290863835863850146950441597481890578878122946869592004244178445703732543324210654878698137385861559151010882225688587593713289378623146496078491894887191902470380060030507293298823815031469129395142711875983370280004919300003231683174124699879007380333052575624504394314553917873374257804680182870112366516334643296740629997716331657420375683257951173934705503141396877705064041829947898518149054180135913596173215023011646018628279160323915601982613816864437253502557014461901511281496771379776259102990653328126984726033710521535036385207493037961344254466586691135794663643462081347464286002585996603957464181259698737080716561398338896191278315743314984926886679188423491063182149549265233909610223096248744560528900741560496403837749129440369671244204184315389399242441751715823526352562659169828497806815515538588283890949518432114474101618089416841525564056042211234259028817954933362150610591032654927882653820726733473759207906579964441215191864442476777014309542323358217851683152674056391845588769291514799331487170254470637792807195473964262961092139458240904080531594434220408663169090810830614368510249603380239299683787446035382501694612567084882504783517745617201801454523565629289309684246721838773427894896312297734250356233278251314056217270229110521136667028218715097831870258077555462306828447735317678423585328027469252274049432826440681274398530761945772243385241790879988031599171613166626545170699283903974941302720131242477186642709897602785071423990868933822829727414113959828768074737103703442072280645587136913964669475628095143082169378664388549977539839623793655343413686075407119740235017319142688442320445735125785415260415841908454593481819604945626992359807180153849485638099521103375751092605305131522859580949037227756956043833192381334691801846729865980460643829768527305784476250902622670156972952539738795193254139373751435389217356484286618398247789653373488615192299030354921537042417423269186909903732831103358896822827620934918414339324249563206218567480333955326668873869292489940851994375935147755920814652193671399694313772976786485331546999038673757272262639041540373259890134859251409476058004175360964909090992061537116670739785417350272153981960658253428038763908389165864349569900841579348421704719815837309894865182002681224786150553644633586022470511960426841472677538160954009224671915733226354381581315058269278346863773799541882558707038226497965553788205423228879166336944920264721957854516355915307400106635367464053876925288612892641886219735586151931742585861)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [422928219717055435192619445089121222441934284334634787954439931430,1399395300752046166931318995082447475590724,12692512962977993606775,3451175976166139928203949436766814264920993862970753845279710272997009,811314917969425498737492078396380430648982,85080734143412213646149181190763693720,1881891328335020603547405010613,322074358466095715990050994045688012513971276297106013257578022592455230899903,769332280611831998551412647743728927135714664342374082,20852614950425801941496534542272196,5419550808504642259011277585441983978137855821649965500111,3653843553673592976612554041728434602634280071247921333973,295012731510395413407614678,24647570445781389559511,2535530923518062862379751589674,2416695930350087028162329757511,3451254960384891325143712681091625328873976091754019522572595789481802,3773421386808621145112125720437,421286129903093245281298542296793584434583296304718163176621655959,80754611743451356022969214921221846366823411271628,28041375126547333859277,229723062540966451398526927,2426592200061886076538619447249,421297580194924937872312954168353585332349163944090743812177807315,194659046629931421514090453,28883785507585421141353158126356439,162181556497696453617683622041746163672,939942135747167029781073443616701183258477543109871579,285327154935450905557092318,22828167891958691968334671667635949695453787783483068644064322214574797729809501702117,29932335467472169016596748033160475475352624302399410938890222,2786619876252030015775584663057646958856082080634034525266430968379991920705718258,41523871962010705111276944164762134143474089257908562326416331145013315583]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 70308510035459702534206335587213133694825543554194605202569606520294010713225663702702538246519111009519534688138702375359218542402148558144156947153894024629356371714217486568149505472908262269828360998531370861255948219346293553804335851514107629156240806748035849341434556695874299517111204508898732882179033319333267800247735521159488214316265705142112270272485937495224913056096265053248292272547140186220462771293158204955026021285240730435192971241389098617648752775403623241837516062082706396830901879647119638643194072291461532945844577866638281377219614421924517732064316292251101967683671732656992975816857743519118757107392925754545621192748565853734713100708017294245952139866718810267863693888292174725022792129762565577850058179238096191695511309775180616441327707898729599715476158670439014560014491391940588506327463050312300213508441826804352211685043214955163809674833046651249990750122794826263914348686388193428359923538117553635031948591697773451531719011764057690158102804888852286021454035386347309823688321364910102265411017924416080946954279742032583521643033661105926579972306074304172952625222867566607447010906822531203121431098865774126341444963402493893480904353846761504415495594225100130907107040321305566892227007640883099748056152560460855682912902500822972812538144607413831672190747172393240025152083080056700305460257799845813780939608275339760531280402114798727459246427034186042493394882972210384252677763963175143037095708072676237778108016251176846065997274373167641054128435672581911180857044002050219400516613836044646246192945327964966870730158727830237325518594400841605628236004541627120246216021723955928181602125175123935932348527961213822335853418534835994572090996107014070915231319925821328565684497377904242652861221767930585557615678179927361316295344897998487306526585914764102708449590360747132262759636817264425154891733071540510144779995974360762539875614316368495207422059948934211978012271422893183741388991774152180822816863380521132186652202233232931261055843134051995369918253221112945664515550684040460139321349702645757984095041270893536332176754798809411634760273703194539439631478130110684508455708828085775893600777377900517498703217389985130346409817245461172307472877502312553586716826922285776617803148654814153796334417374734022399150549012644596737346140305938366226144903973237494971636781051568539019357687654940251571806453451615611079355054846199855740027024940320676255044543706398482144114227454857283430214552063329709267911377804815406295433450217441865404297963128382663929213692683612204893880279391305165963955514444539952163443476996516910642356782728501837718154750190043353060700903282548349868816617338261881656826170292214687702905112711478117711026035501721669425426941017833060813958953172748609869974009532286318888685337179132546819585190850977699940238199120841389243601001284235031890185175163511280652954540406387771199076795750252)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [421279098985161321606663409445667931798137494958792197676137892004,3653831575936522806881786411944314256579624281708432378105,45677368180054351752616675209281105024202044131598,3653831575936522697988770460093085931635509704467506055472,3773388737842498116879488207153,3653849544368804395970323559834068560678104549894772410681,2416681425305836529936034580808,208709160125464915728159768217824184656,114094819742,3653831575936522697988770460093085931635671836253651650989,189495756851145759456522033731937434887623724560277468287578782933274327414449688613243334,166172323431078098971824816510219340242,769322410122947751384609276885348832140655363826108892,10973142779826787265514899544254114871731046880,1361292980740095095535101652621376889768418,35421784280048392620516,12667999395640415932526209585374682786585922023,29370167193632089209687298455030250,23131806256240286331787305029158332139908986702949196514966043705363917441639283182078,285338963392004954626836991]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 135637896027107785351133191309368087380484272891217824807010969907398640035718761751463754597846584142884621231193779355060025157602842726288815925647239510188190490277589160065736840269813164613531206755027486994514160813379214105207599308065757754182586008461146464464825811885171963523738563576960330083938376821559410509101572352485219706954177545371262230665968624562382004451291890282498904404763389909874477470235598084562956083262300521357866055534605686562958317576621138854407880407151926226576235591520375134728629557388699013236852775233146321597023446312304530467684520228929717380391921449337637335192545507400877207063345408916212067878549339738566887862132923548549572367823221528003705336030134184168186919990692399129327565921381126905896770435567024834988052869113092688610699346825335138252592483459001662562356543189992199019033831596624796165801703144831131115601972691841215338344399297712649381712249396008169573694981655378261086065853626510255441043406529801055203675835072470354765673153249834100828676851921519344669066330587346485970602368445208283105050936446555584347256665019462999338943726633619470338921226372226781732198399999249564570175392003693269238284032704464983975955378036059894873026433740980160936613224592011592426282886410025702230628683767246113319740839846184000354658066011982642811422476044229251148760583518003094845783925059408447169570424868713208558317687388251321293311109469244627861857330165075490177873853180275036811415638974050566019852269458997253579408973082596854135365796967988809932079794494873970868393461363803167830381894107529856992463407616040501209108893069005519939119251292844598725204811999803403839023071652180948480595627113187940261535723865203681324428557863403127398007352467037384908357490648955838728926974840739123467018936323044047005585328792746255436685045029202588729347431321961262416724638062244791195170899671701756578799376004705296069869866918174986064096526134040326286634089966475756761618826091475134387462299930544891852487382000941474009318265547864803018469284867692855297930344491412880528056184514121025756018948550822155489436884003684469695111170918357192218589741692489500761403096107051117352185502271948624249005420624303297901068089632189573911209193000542297192360346391859988268611415510846966738644910371554368291123967782746429767994173354685542209353240464041300967569441101266282067926069211651536037280702125346787843070585010196384246512550441853988440139581576522474642742975611652672583164444272683485842923598421056907629111062718742847807777476802195292712264439463985587889407377279442042707640195845961354716466290957028484217261743021425779024427494371022211474014328449479469208715659306122555911139934963171540283934463742947180098589879661958336947735065780805846013375013551415020320775913944189055464484836586709187078668948)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [99037871517773590297284867405674105558,91354780874484156827269689073189273003585742588634,437658513033953,35568889702121206860517,37782354875778008730349,54446333288200537830423868597940890918433854507773,50221473052707606506709027519795202450205086356430357204355842,295012731240249820347255555,2535562356475411121396685490952,3595132635038597076284818213643,766302215606544864110661277498882344288360747273866005,3585227905798224174878352132887,696978715322273223973710376501420252351284,1328608592577986060498491697774425881201494,6277547761942389846403658516977725056059029373291202530201,372373503224470152516619162,285340733216375397418683300,3653849544369027452437593157795101119614138617749069286354,2357318323447854634689336396760,28383230043236206923941480759495677758242666096236081503257352527202274303]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 338235617106717960508759540815411234663718197651438959411843715003052848048685397511303940473712818023312362801325570725978458431177764175824291379047966168122413978564954767952219049225321581596844083631303867695447937600215698900329269374823320393200863912080513891292646669693443488804989977321966286717715571202751831686998289742766628003335086614177231943722186893559138502612657038528307352993670679065936149208104406187989927775903131888891441823661095208703490919261956788866768253254162927101828340328536220364443564173476615786747883217082824500355050244245193210304566319441482228612659046291746731610730046878713591634802185422011556561450432170546221498790806752358033894607636283930449289043464854725000988168780539217148156779778669801852292590960895673236430528039451196177899976375654919266932329735223966808787625863552546528004136718395741234902551879576505273056114571062029644555929778249150467528877735960111464903905378341515296168305934717031571434074614797771568235042874968644248848448943223199579979633092247727111900518254613828846907885685338763830929596610121264928466083570583973943745418256511631991354424794504077211471010761920856644670354838495643606681384708012831181043278288821585696886155018715695229185255516006146630396188754431600694777937821857652929358246711723780483036348651874639056508331910822381129425324433118482934838568440433000310727815629039117892298556748861513548559040135897724002322633950963425480293310296213997365200820860537278547061807974925996555593564979478283761684533922321621046957617150829073148326861342090897598010496785088039478834204926981151760057237474458290756554595269546380302587013277802002835223546116783022958800098677403036389426832576454696432591269143115604872361940204095906865198246551333712452564882679782598329267873704994793023904686501622598032764068173289425847459495688451439939003038640868551896687844562263194141951835012005312023715899071670380089393492550825575378733898404746540496765243354126879559506243553369795797979146503348481065223860936302473506093690452347920468364035483624646301976183307898066255999795583347273481428027327814171306599544242869407974079703503372256464568595135931010855444851760880104940034526774173641288662623842926267622570635960080415515139381293349903220379966672211185483296197473483426735053749764616712139611057613487480815037022409149893962969966602491301782525404819611954352606925500395653860476914463007436820099715960685643163323374239053700709033632435200972175047925871751223058516394068871658775674656619410193529277570270323919564806928466831311751158983193776186755773344214020708178596666343104282413611994630712418649894108900456481697750940186123152918062715112380499535246813795097796937929431955123450589776137032321580338270222204284228878832947430025235552239362835497608786371959254191048506)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [296214868171344270060178464,246650828317073000866434081,2476177510334213595597859081252,20771623987892996181564493293898840,3773381491076774974134491958424,85080734143406171230948717427214666907,19960129446289276675319046954208473,5885441447838211154171376149167243018048181395668941425915,696982703574227486886285674729599640456473,20284826350367532187106053782129948,85080734083956028188793194526219586871,696978715322273232443127900230069263682888,2337511298315580491887725399369,87698885795242416144920290967376335884318281747788,811313588741429713821619174589320150306126,625354206648159908496588648075154533971039083297302014724993371502,309521021180690181393108336,691536853716722482499812814089187341684089,166173459780838647189238670690522647958,127329927430045962176925011157364266671427488205371789618002683602516679650928029846130084,10385831797360127242582434807991735,20284747107692889311801239791914426,80757064977889633922416642621437071478138092834235,769328622530751578546913828325887744604018083149827519,86602893121250993141985682173407345939706572361154,87698885544762028005212851419446481541560009674179,10705468509875217886635659096791195920978857412,2786637971638057039739676208017683037543658671559192362995785370187258286597524933,401551325669696851689578226654825191232786229395341562343108562374,80757064977889633922466161431934306303763232509383,81485764127998149792234767478084267971392928927176,48212751625151664325743513452302170052817191095677536026152396,6277664515830018448228692942571901739861517206032986459597,6277664515829215621401545840138806454003701865018771164622,5542090594148505262725240006042685545644301213197000429010,49017495719494505868277061932989413392590858419393359231503827,3525804363552057436403429166548,15543204001227114194748383844155583376572847151675676722239734823079961023197934833119,3525804364732721121328054291936,927972071962039393522263807264051399980068849558277603,1897363773656800519160712282065410510475335499816493545117486185940478916488383975,401540075926433456528089333475248723233597187260352436323071479272,3451278005685256768599262446899258199280147580929577376585012218875375,1366657072203190247192632777824196233416179,70000234387418630084646004525685269998596209348080630067408655579811752025113756856234913562406735359]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2408317113687199842795834516868421142316805085622740670086799123547178236199308930123539635265617086364118627247438824377118254833394155132614177251983358913397072671262173203069120833502879135007606141968565978017179872044721301474227060250370364792669458366594115880378407652738553817566276110235249079131929272173167530258945644291305990319594236009592783107752798485028914557888396244481596092067248456396266274576219560002597330178358352746946494578849936299828389111016943570738439180582795109841370582648875648032380815088711458819987538964440161421343991181263615251347312480130998388728374182379619589572132200350530434706485497232073946682347886960740055969042896339474731047182182348656792029576730311305738715652170690883754341829843365924262483970572452199156346077254064461220712228141673932897891558682537952997150994283337342728827227984350739473342154518550296371711882051769205576389990715247030374900331472856972606618590176370339444070777082884836680778517155982131557643903325846692160512891940006792006071706237209969846844078140299878401017141759112825097860853668610023028279823223486991855781334288252144867746752759039224639460591991125550757048476884328442991585235266542609665080459852371616306407247981403139406118052231926001838366722627174319747076517124685123491733538267109205139778502787491790904873539066833271791081225803438685781162634052023033785983926555973325388144096547651544813986405982410345831836582497970465316281239932920137035420950281751042661194462332262605381404877111392181684497839810074560543143903393648208685189779556724022703621563749775919743920827410867369593310418731032688379833715256705047397558099323024248535679248017064772064062019678573910403470699942894400278408180780934245511225636888851406675300245718085631895556981707524575609057645134673306155056798137142145638045414855317406108706636430669435632431968967345388298661799390707123014963409813524806750248459769047700910633534704517181996798944618105031942706740589656559235615116476869475378731389715892199230936854191605010201257340756894679106700032319277663258885738959545220487852013326043525575598080869912451820475053926720077409069128753395333821079425840731961193759478822237586020441848789239102630099789894658134106162741249450480449984135262692348108206696058990114987745370924785553450776285224367540076868511662642452130921813816601465588782069413883961106295741560560132461324546265130060764813674911719702518996250800905783440732230292508851938593894114997210198570546594491017385662392190575526240273555021826821392758614928308934297419545066006755205524517583800649872805321475905283461056167866412264686754535370930757183507993504118718560072332167517698407789784018789666966955640985339627407828157461764069511936256412866757238257216772376378939616250539638974474722889963954638671022633046666567961302676311523047324116638716887339949639898819373672891938562480147408242952732319633883406579941744)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [6646324495054017876910048100660029152379719200,6646324496383245872694963973563836212660063777,11463394348956551713925470493575364784925101602,8252087019764377662248907585690522131735793187,8252087019764377662248907586050812301485723172,11463895259886781286870221119391285540956327461,8252087019764377662248907586086841098504687142,446454606188071,93912185367522056500575728359127340422005961707052,93912185367523385728571513275000244229066242051633,3080829397844282930,28041753415712228658739,27156814204506832850484,22138362966560944574005,23319386932842583445046,37783183533708445109815,553788186685220698186436845477151043535429686816198200,553788186685220698186436845477152814584992549078748729,553788186685220698186436845474733191896200428466785850,37782246776188785282619,29961115688649226374716,37782823236932497722941,36159041238945516768830,454574999821000794426854975,5885441450033184567866650728687838265397166687175165529665,5885369595302464366998839373857496115949898125497068342854,3723878398533656423386828164679,411053227052551430178754120,461828554846783757162073673,921959449899138299056495906532835854072229233825861194,459410703171490512589704779,295012730393408147817811532,268413410792685548447944269,152339707363964456038321742,5885489346362122229410525439278184161337318962603039313488,295004169302566346658434641,295012730969827117337169493,309512165698624911875788374,374785747035486605189795416,309512165698624911875788377,295006827435313357928189530,430396040454651061793345115,1257819624170995367112986545756,3763492480381300652287548378717,2248334870768829328350443392606,3585227903141820966272092261983,3783298312083885018863823179360,3050435385071423718998961737313,10385792165138046732327299279277666,446026555709082567869174879888804565815720055795404388,2476095289357008547439649115749,3585360887933835934052590145126,3050406367162404153156858859111,3050580461334937879327292575336,3109834743340997956659300879977,9412097807730112050459514830999146,24341238808618049698204561414704747,394967700502367773281633766515927463020090513485865442946222837360,20284846164659648968971856384970354,162183665888102274018893003416199253619,20284846084862131555655709886140020,84416120105892372283584253660419346037,245205893016832445961328948057747209134204260102777762902310833782,84414659633743162039783881108589170295,170161143728649434052584973925286039164,696982701139773766083240795608309807697533,85080409585209414523171599816181042814,154873074428072942082504217645362663039,85080409585228760140478706284349247104,664309613363294855772438741512761229233793,91353665804502619612698183168443900652617800273538,13738544102721141316718670392890527277299355267,811296308047070170130882339806345203469957,811296308047070170130882195691157127614087,6646139355521598833712188127927769286845582985,17039108837282381347396556389648739557519085194,29932359987406304081859536187737865224744183391289925650271893,111410466454,116242304663,37781165914486098054816,31878135707108065431202,26270433493932590255779,532836098275813575613188325674674768321284694522908325,280504144097781209816551081,1125480859335222871217788846145909771016939640636493483,459410703171490503998754476,54446511835725574187869247284610695724827881164461,3653843558058097915829183487410665271621826920523255172783,769327526404507230200763023227538144685686317141380790,84415795359503344080913024281377492663,7700008933750359393047360921818298484200433533119084973752,25476578381077777736302817000902329,942898382875950796959709024135248597829835914101051067,446026555709147908065230781030136962971677872580644541,1267801729533547841065360969407,84415795062391690023323689557760495297,80427868042682279969279857994205810370,1137492942362854093956255807227228953237543760568438468,10385831767129455318485248510676678,85080409565415668241176032075117285063,9318018915385733466550599189182849785960436329607825641160,811318243473601251719489758502988584603337,3733781919437893022165328907978,380167636883377421312892628275657880418182471426559691,10142353739550932664294767337066226,430396040382586855653428987,20284846151353052409079450402705170,3595107238298109137855052173075,680645826161727553104714243348733505752853,84416119996945185902975598298391826199,2476148492720341994321621110579,6277547761941230158638050551685397812037111489299116511066,3653849534868642220123164489575595498849702881096280887264,4806468783807235810279154276934418304072857667766741553123,245205893041346380631414649560641984297391838208958823381758562292,163514841411156997637947267737940414454,20660480705913867864665433632919729095676634506259923879112320721187116730825770131162518551936806241718915398525777334947839]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1329411717099126606196657190184972782592194957812249478463174734167233574471380696724927247524461785579860983499008387348685466388598106879871102886357203629628084284543545821374545829546258841609054073233587825636289368687546356674248987575782894009211142916553144816216690343220498929815775640690474879660053670208238866367920250311248555060933658635305424674758465682391848235780953560428777794020553019397742931084386351056116882672137730681713305671571233893385020083729210550909635351790652053256996786206474565696653695308328778817908520777446889093356316066502373861313875234362114123353145273219090025655281464646409769523863178867978291714965813338343895033699475951823081075624684393479852550869681833174405852263647302924872626504895506156722284499529635190513491820156508133082359656750483543639961133717603278240434867114221073657475403918063303308028492986238835719909424039899217408880366622129981735699017036711242958795467499015380419999876649514877023456341587558184883229044846819237522542076570176363187941696221272571040224698139575506351314463493300488446350963740016272386201759460310518249997689891842800358553489345864455978421851444157603824224933564513906759228590199329218012974344642623636655154802605489474779972906963291413206969122505869000904341890414568689758619665697928078723775900408193632424252996565141597979128547515418352557724030152455873249470708738116741689053111070069616596658587788191376839739910666499485928181156964962950558988135380995269477551999929595154443076882258011554318543619342371033513634163068252072760282851907041916035322110792054264922004751577889151414357050574554183487733590091045219642401783005341636478387425855035180277875913877147997420089785466664697035789608037847346635602473553833127692695841828355720485283022949685291190897471644354659692636143415178422223310528978447323673507256547052724086668038682653650598811105065334955027788749808533987115038431010655108537373976043945143774962836500420475937310442969620080918608904831464269634366113090060339197507819974808115555119896143772538727183453323449188549929154166234827594115649533615264974198496680721105656697799140458159986106596672074766952553921874333651926141696663530245402920459559485435588284022555716143371849788934139956054380342760403972334864037617670843532976561205654334773624688717830245541973671829909805143392235722010337937384748579484148241891752252633377930794548914286374263421580746710794859999811760890660506064175027449941100506615283574136352024079421389886267277281218155417082970365248601382486907540513476023851526548436950266620996535677954180061498983584226228789593909431657861615800494463846410006494963830411191857237266954374443243357377922336644866767460585615396402716078210031246136929127096039422459023538794224496547757339884285217627501450009923750766483775404731155344318170572576511397632519108253683523619042988782119114609917825239428184665730941467832090994538663365907698030593632518381006281820606317055697255645456271104942882174006510243113317377047743719605349513040198099418424209756205473264926085944126407981191077565270659397088807965556855135151313337814457078466664961083220133343625004701209564138675307926540595859223938614858111834636753814028595256160072254100)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [302262449072818556007993437,718430368650307335742843789745521356922059718591959134,295006827435302360934666389,3367435082362934448275235426591,19960268175372817058301346541949218,3316468407760031182256326758840685822280862405041576527626981704913188,48212163042095496023142393475450403763649652764191159974023468,49017495839245568960829907255485247082113600321974146132005165,245441459721550810063753518,295012140457883555179680048,7552584047922520186128888939806227622731016793799300927796,208698694233731454449742397648466170169,10385831767129455318485248510841155,921946293975736697964367489344859219905897175062303045,2337504043875939576551383454135,394968504143197015302359313884705441492175824465371672833835323835,811296308047099880691824810628374523072975,5149631047153741939592152270679824708673591361961479557591,446026554772451269530807598112930420411009268070666733,22639736744149847876294933357410862093726000386065838796042341467009503737,8211194360259454769503969603706302193993828221526107562808707975021502915018967064746083759346175]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1537648173666910146694056542698984779802461690176034897039881634609154644503307740463111277290280111211305945382220598180769226369454571548245281348957322918367743662146864329096992975736416607121084848076048261711784143263122198505628041617805674076564818651500833659795813942198287582552724620481275608185137778763883081820290551005811217774796634612283093722930074163319641432891609353118292767789523304622279297341384655219616536322868745336914020005580849965105455239673645821971787824356690171656703742676642212378469275267852578510449505366895112455615658544472115924021621081026331755735516083951749585287890616602437260294654379232809698983497569384926907670451321972275700554451371996051092955876822756753538107749055243468939943787955116799909247123310307334229218191766783534843541546713163415878686306011156255562837485547844634102619597434213454505771404926165454778002456502109353199429394172626311218901865929915562456646449069061120927992469042592445978323265402806863735991280069475257088368517602196376817919568964180205861502540261599632243921194775535661491549328936264684144246422213862745792406726053806070869746729400499233614439988309290991389113529018830356804317579258613401010325511855899846358876365722141899940182453162774917003165039668817913632274869646787560348222727693786377429473663198062676721134401123672373301769898961808835897846594894072283206666830858130810167522045646344327976317087103686560173708839139796528209342535185163264504752212259929654495453292493928572604542396551776193248670175435239244463871974172367052523133671394175963343823009309213353199858153932633123051821237985061961216730670805990020308137455761206141332245727961208700326068490686374599928374749657232083665495742245046076904115079309198224216392791918766610075687652633053173195729357816404702109762267889385632465092637066039276703346420717164405816461525047195976387165625171281949253276252445183344646313158525142718232074076064352635774512990647473186838741683083914981237037545400199050232314952403853724943508649845255227715116506771980075531521501149389370669511148954072370437962350062489025744202314825700261778247801369493855456178549415467340113057954040072435011643076447334822397362731563275640984456637029474106821888223971343947416614674213675033658230423500141985907979080882016457963805106909892756812945738680506619381778036887780051636125880743286908307332366647162951847832597138750803580480559297833208108044742843580017671595847073572928953605163957619492077938139495381945830184309752257586462077790013609697518615701569668046809743862798669029367063429909389350472379457204916022102952373371058568164186485968997151760489126772219937544264394641528998023825922345015435805326306826163757371885912749505889707950774852384421907765531215717254173062272402259477988029076292388795453170926100)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [290176584987527429410312819,166173297293813483037523524167744803529,166173297402752206494636988358867735246,295009779274642124652565200,375994821654145085757936337,10385831804613682916967308915266263,3109912123005168592740819751726,85141569889879019607038203397389340950951466292036,642530211922093231887379575965829861135235,99035193853405747154763770828659020758,116933958145472042867731659288510442183884883153880,37164096123034981587628940217723235719204803263500923293324263,28272842538323781275315369952512259339208638942353113308062272082655761390,649569158257111052352119955271879432294063600630158327,5321378306073319109202269521150492615350220136837865722873,309519249212351205114008575]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 26044192786460155339056154647431551504508114868171814064371113451123079578242908215902961091308883841119563674151481216357827415487508165639380767123604846131625002419602886982072279904054833726126201638908521695344407359109162904207922371282066139521115901575475557623726941545520972034381687080522562088652872982097216634392232588143562122117241171843758235173254518150136246442362817102325968991221134016648964533782405536158652438782541810406922079184941323152922542640843973024030278461808571979063141473315567330553693095415500880168500889718955100394957734028446924938644034213891203032823789649214899031824045393161171724388634563788627664766236276696076180513767897897247781679508855891723130500127279248807901613940645081875851619764577520151385347187023617523225805548418001874734575645863754627128161210128678621553770971163372122503152845372242942543392885668333646518439980379506084931806869901465115872309560149998123504431611315544280356366010705297144202022753920860945972179244284360205943878827031892544724288391662284312782407654914566675705734794419840845505813090396879210713969538709844024658393584995085513257662115852558921482356267368575213320130572228483890558468120592470529290988922936337244921529335357269061357646594864527881066087160608451563769163541010748509692473264583139328732937951603932618466747813673258845981505714425896724856696948714058408526725247270500435759732654763198748936826682555281767890454167657679426262281631839977077210267615687314553512951011310835992848802125610832322662402214437173366820396422400368977091653110067463419056759545566779230253614261876030121785229747310253388262919899530607434879241330914961145277810183491527778198954451159310202537810397633995169654994104076777099580544721566847554451029087802416396479245238460766238909320396946844121413567770233767951582045272568776280913649166585020705599705263738243689495235134733618758597087653989146737188038524249200057650875643357241328860486259442577077033780136247729612391440966051230740585425133285713733847714369915587273488335112610126012249777246808576655937565649914292948741152341982627082653723736108296637597761894263525123457835462448596229857411252101320210130320941668950615660804934054411951540410407220117822143080470929730152938280788905016708621329797661520815795422722412234503506829086964640061827560300857549528277664491671356833800247402730202912251512539142682514941915239785322719959455733288203673702595065987927537306156037276509394750623889701525753108099382827782507121961566680552774730419501702439225133863124746084942048858790523843257058459387684740910137016621876491731892969342922831474638692971039285291198035130421803356030168872875403889819726897156794316854670615880039949705501762968362429357602262535874832150234419812036265921370783276100)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [4089547767405499484,553788186952856869141874509233744476114931909114385713,204710522983212065327464264934603609394,446026555709109796440135635922229802813350868885099949,446026555887515758028380621054515548994537760932943324,4512112897768715079314839533667385769959955950538947745257,31879288672606024259050,29932360005359755213397084093250589292889382035199190316799477,150905753736720082981456357729163370388560220345855]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 25384906781192864670112994693008870380620798853111608444415384120908768625064230306094243504725107304728885762186020358006053285616794600541618991528959399399075885935528984987146240924081386595375111010783802026417068131376018127331028054424862534789681179938778578652460280611813473987106114616976995953620891242783783666618143771443433875924593941770788945245420010518571384042039651499150186203559977312442448545998654160426470435076859412167812750706158803478307021203254329644276755021657380967961486809800345710099420935316342391033363304524557926913430968434480432595262424880275957375103975155781158658094419283234651835012126959146414941796470252621696749041405190194658381043099374826551735735381867976533626301630217271829831463617692550907770703712700705179732976854877762723707088960340499362327937794569782356223261085732211623395004019090851524385597227863344499455566611116405000070186949566958476475779386381343894947087143231715983184933586374327800695592125308752914516572610801246160699870412055310532571121370455418003690985523348948562692604591043461261743312945315301105604266373219726193721495853754193408862526938520035753043488886599460036412304405512271147976369782576701353499471724949672955306485667956773418505937772235711193559728767904008354215661466215923508368102101396222579764683883730791709170500138453749721329849960859702360926763706193443204869012239773829777341956758648232993113710617150575297887875215096565051305965459891551232143843951236271548884096714530244818860839315719137036306480232033303387193217941423880209377340121258500912526305664869434894233948957378513682622927019677238842441998287932062617734130018664795644406379665051697108935198572014856445226838299794796322518479858198444239927189084817931294999126651674563951033605155148829307698561776279128025750128461212318907246454800500316985165221920936514466026573067717745919458587762571206123777481729813234374834644221120683492922745556797653960480176762813171705362379295768188044861622266989287567384869109813854368459115898193860111583352213948637388723788828038908228459042817809316321863997862194800916047699716747638131379771780405346729546789448091853833471184012696092361854403868340759182215969351484949772090331782189143800686930115087516223574733536109357852377859838241427521132293722758502141281558129159311960344507676827640979744886352226556057296302281866072468457495086659395623981762717737976571770196684267266931316608807831222182511290432037907813032290953301553890938637257284554667656695861749076989869931242808093438926937797409480361979921558159754460244024273852724949071462570920120254735370875758341232404852183332799308501319026096863399854584903833986540604526920060065084920797438414398443129345725269417137184618489269234938453549211616615442374648406381694)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [3316463471246138374631193783185185433547707646363795111860106922219152,10618087030104005717689111415827050538953965968881645573779,33502782352260217525914,86602893121250992736248325776105322455429949609628,2436561009454392650077930542751,2436561009454392509322188576416,295012731132145826366576371,29931845009033061462269542700890154533959338125519232466605903,2535598632219443346883050493776,37781165881482762672022,3451278016533682485429317929707726448093965356253463236005796512716738,33507749037381269130146993613133763,6646313586077016576197968265912148433874900942,16455488933047980147751684144719341272484567974158038876224965861346039769,1756469212916951581234278285767158054089923986143343693335903625243977277380679679]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 5228250004675373800873601464069076994262705281689784719592072800263820938336119161604754011093972458359199719511069699964131518162849077943384553366365099930043106291162527047625390894285131668093711608682776641691835980260920195626508044309365094238743996823065592051440616677652248073159274812811767188144767851132889115909807699986714857244407323563346834438649515492243364200621532777884031449601769943316483740893697922618041008147359744343864744402427352756318614079553485561014733394418575785918314019218355384939483175844651344142014002504042472980063175043791590447911806803042363010900191421941006263765813780795090313117014686844356822985162062328269152524800208931436392585210995839839633963288458531065097783650947181211819141084539918555599098381588694376409348672203602276302701627695691762585846573953308887303077766253626712339061178184780503767085721355994484542473438710949946840973718832192744972314877090376619281033929689891901849750921941363717496385235418515169319898577388080109419105545108282466505026793041941857325434303213266194978563416061092646999563846664380910425403256540851310424196193279843913096549562525436409816650730840576043989273890974567274092118000273478654229097279772278355575152372669359057729068468935657092350901267568425768623348173138396568397331501166850490424115009878191270669599716266855865507303923883923766079339594087181627442779249353413505396504972952583434504437829721185768686057742518778446198148284492061757905823393809254022819791986848256434172691676097304076372460214519965567281566542049296365754353330525287769679133761109627697826827201416254699122580918068721540925046638318853578068387956662928843644070523232851487545314526974078761780298698888347866733102156597894903183245754850304137989771584634074580534522422256918665950114838224659088378730882511772128668799483215612125894988027194000555081595499542545125808114110081348932006015954533473815625158011158783963608545345210234792378881086726409229980071257318898129275793665007500308139249259646471701538194637814411873198950274036318354271255291441921764668587618536898035108760052287800579997689550833703183733926443866845785987472193668223520023973337230248922050726513323813985566209527627696809429893153031352453015303509767350920686030460238365841394514557224459060950966962766363520473194666965944006629970324742325948193977261626621308607871518903326919943621019461754835926311605793534613227908117733837686512281304033402864891150954545182124950286716625727584272167471694182149710657695197160443609568963108777804637362872498702177756151064583988752232177900006924599237729314106981335318300166339807959696889864450156361678062014936436508699765228956913959254843521235006130949281528189086711857776947736397181794094626462647828717043152595100051352378568646931009009241713287075618513398267923147763750749)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [85080734133486928239318026227102832655,302263924812412622494980252,3316468408965234772323080678564965534495861846139103768124362060650656,51427829085404842557025326884441825455189875246979235554711720,6277850114115240157097630831379908075557686470817312856315,170161468306607294717747093108501076263,170161468306626639892332398986271217961,20771663611648464424212892707150123,170161468306607293241917495219189537079,939905227299548095674826544210646589185232423795743080,54445173600431608174375640254903822625779657660866,127323795006795303529626132398626292780305789781846671029263514998205469889121210761927167]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1500522289945254882641784932814664487749806888146281447985102173819050214381064456380940815890404898441443684025281173314589966298518725043729388866271110404354581357186630343442811959380132382724910571608884164466521316170471145577250874044056392728173481402371480779477311465803495743344374089462989053361581247560943980627922763593003367451383904397125818629576303564556391080816760252934871373172422194339778437820139005693155170929593233237058244201963134361854490737722909964687325377005263776721588460610514995551983510088298523371127667105507995899323809520387573454257437756676721978608452811554013304558832425328823871194248783191620478802539672297711200272314433177164162098487595257804479990964417601213613191754332967894055041980947944089502577898380662029722780046281529986676950360258355670471319705749431667833923884626395252487941737750478946309281345920003783948708170151730143756670755385902621881658758670560112930667161469087990391986443084102484656802549743625963211634840543457041698119999984492475184602548747513000076478695826899872147131106790035830965276979926303107261177453993949053107651401297964762673188043578110000631295609388803811820103714186900170678350035273706830047189697892204103381794404556448316736247794134893852229838450748931457232742871977033392983433089889311879572588089263439896206173042154895522459088644106508873813911334827496338755249145265205681148718599676649285642112371874211112752055857798562987830509283236424409203062707354596683455965668937955146792481957440740114529904179572201216223096232758282424192227133639420257839946012918082445722918483275550885612516915126339072123092335885063712414698598327974488286124732371900353365699531214107350578757732452270748962852598967278382421737815138315886323042750875835683406049760740423292913034108991559893634321859798880801147714183850458345536701243803628508355124346019958125555875487379503068996874254860039417070567517202665866394601083790697181439691886599910370620007357036144191020980687299502660257075355563653569669656383061477177670743090577087920962441430718955268107024132673700250882279946290187595732359116230554422501698315251719708036323457552576939994564817615278551258652122451987657525478217568152435664162916728773863601398157463962530861300011959408725983632746380967922120854347797629605928697764199465381093609148359628153127166026867003742004566626329855386445722134685644630104268601931607384027331959035903922973532941219925665672696736523020599355813834608732750833148142945230258942135508350500216368751744103118700989633592262120892342786406470006652929599959678133366683323629778042949146107942385866203038321875727425653076474046010622934592381843405019938961059273134942941607739572924883560675825620302635154070761355473907079079640753716608176796121376180189784165482775200)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2535598632220308216141518101007,1361287665045284356579710550381028131133988,2436561009454086264556117318201,170161142599512709235038012847466797795,163505510452893620888760570232463219440,446026190467613832575056931753214900474920127926557434,6646139355521436544723588898249626298367269655,45399653593874533872652548337984159140415246863111143342136124,309521316022363785593576365,54446511721390698739907248056292537098741207718901,421295772880023726893336283428408429694890401821719256442568891390,82956311551]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 37257643718354544944733967034549797758682758010817642138493372300544658912133260671472877360301027778157128078747075574238658858957486835940333256724627142604744796092929693325875874856112764992144025493164676796685367296791412668098416359147371090453249465266493841669786858773760996980616522585798401286872843324404319358001009637954012920086552926743223475572663954019996229473120834254849707354511051767845063365149103372772870875588133385824374333810929009373805749426468181399341065716337788515827807899804843537042818209078351225665052329014271970054825979259430121319698945065473381950619587456666419367206999932119329539897670060760134890395835121254037755795096647952725579709216749221746762834511109402448168822544046740500655526936793640014558045991973151389710101399234484053151496691045273556566755711538697962326717191010581929432456951442734202262203104574039867978877265505967151574450317032334238985775135147579033951551936176351591182761899048566485640197894208305944856439730890260040129927578331723912425799521495578600332169608254764798251930155782488333702813262707395447485759211508718182029568213278170885952311797347911553596094923197277416612892373088016803077719133340886977709607546168176072477303192108183145760691622598038949770656828884819118812463171785990507963044456947093088767009838844924353328607656558290859447714069730766395406227111552282476161001637079391862048326992065494825403421512380175810465980210312070023428999856722824888978931872059100942517921384388066341846255773683393997378247223132740054687580472312492504648888528864206339308030546696128426977635319363533388424433681219531266682932784211250395396101750133629373958040623227331633746109243266448682725518556806686583516705853671366940452822945775055175608184676094353379342052617008583368519462625688100624409512604320152238063852371518371791716676222944507010261222581548491740668323070423931623525684730568363777087883882829072585139357914824109477465305130390294100618311497708861935402353542621303573020067163541705919855129929011664601703121501308137526495599973520325467681310077257430394947778518134647639949374023720902156522462465059642671031981319023783175688850037080106427836187377267338529903783464644672957053309337592755288737059148917205528666363350036059032899938206307109773669353474389070050233711728305772537508339402085579340564204475608545163894844912310178086392300606361774928198744799822712731642550943419169040335795612114960015355044541523679834929707593916648962248678939035862310299034870034179572476582456501774860023587898476209379139947486290869267723968938744313277989364097113531211283993150820726160432973431331798911768834581083772903503645247140777815354165432965170934520698910655442483128408342585136621518025853304374762059274391336522817228057005278964)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [34677744031284670594087455011216021213618495356475083643917594247312628782,6646302697041275106167137437924710617292135498,61872534221854921275581989436468225069613539000049242309844045,44396298185192720764956982894200052301833084152404553065487553,33507709420880832193175630598724849,25151208049709328626122071970471194,4288423785964453173536956702027,114734524669834725776083108399368566624900059422051,6646166584094506730781752088081737910007553428,446024362876823535888220658684221225312526169248030115,6277808174496381988022174563857717190185991651235365576177,766332544174114317268031203185112122262279873226530300,51626538518372372446813769205358076021865215328459103769910783]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 78395143682346900528546814343284909109742494569419720565960388016917614089545563430472911767404383159583052072814743470803858594985888659030877509262350000797896321886863371866247636889472091367648189002060050543145986698824329610932453630684157120381776186581916059065207105437993608852155099633975680588656947365587851298742229929084503185182176621200810015218597948733648145462633704245035739617173098298369577340130087339099297458621282960199995589218973851388156113607017957666642633394843713235244690079294558452756864443269884344085639284029588064688993618533129068101422778217111726077361603981458827334550924853130691028307488861873538001051780603744886293570222758186797489472687362958907161693432411826076882218214778907567110918464274210283244472918897923719835612162949238220479877069015598327474644143454857487961560035197663826369737381746319745281594073364324295980129193940564768823658398013240511390719116577017294205826068276393461186177723234983055726344356255370105969976267582269557178324555775167641484028336673005065859687444628320786178350652611504845333026065278849050228908582072740175144408418497559875604156161230971270873178596538349598826128558133121450846843269716347112896253634236250482762397822440067291453623252932115408253709494816530777552854304003555656924048639446935321284915493236422648225442028087522560597402635968545850510533630236458912018021198471042334504714694323398126226156984277642850742614990721912725884592277121857473657626242523414183051286826324232182001790081293941264666508038719516284331625326365625741854127109655935997115544889599151898956757543392488328532227500350279929284770010424387920381809110585315082128819019065072075600391398619397945136425438283100658924804567499210200237091056882721581796970284505907139564738335966848324983268944497767539143055946490955496503065510685194660879277987865448203799684428507851490911714963479807743563665113100271304249276673512442640366696185485562053902704708869708774237961768502505435625558163140121531453809875642079500883884143441352737259801301766627112192891575083760501726367840681789321217102607573800985701964566580832987497072092944869351328524897533873846823259575582396318507594169260492197671324216920454474076745898349115665036882426728711461965973701803732349278630309241585219149776358646576019045350668472493743408176959742189688442156489350886469228065362893600791956700657502420273832309812011237440528270126943682623059387850418661895716065101457905357816875874009923883823047775596991395739135841553895250217272049188882821340600430256494318706589666080959630229665644114772401447682009027319007515763521936844662471953405993339121250907880035458654164429300830064781359811558363544852894570291115128818087522798513986168447347859845240130171855375691822368913758897)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [34386910922140760202808,811296308047050359463328524752687503171198,269615104894183317574475391,47609193413712304616593865153278265671171785563747242335985354,9318018915385867271029766065414956108862203755996057100148,5689069472057011675160711065664379669766792431039320874981,957864159686679169790901511358234094435358137992011751,11348686060370949642907373173408145355581562696207026005105878762652710853282350121854441100337151]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 41337333316661031318924876013273206622574477195701674912973915433817596721809062592205775896215765536077902085402498663952199247045229674992986512966899907525740521867568592684114435514885448385732459594291365550049128560631393795201523324138546269027526997415142533440574663940739211304241652675753663997063961846614088484055081192990566729990999722703223749152781558422478766679931196903303844208187678355987798122292672938989011799221435687920844614688308151416624006087808705583134771389612352530334473787986229711036875731067292897651509314347923087416577688559279677327766672766208977535416168972569684562166257824489170071384166134472019057891786865670155014664502385065139041640137780809944929882869613285397300143276784489232341982477102133782147071784520432136894258645742625959659527599401029639351474491508771817951369562311856322520141409617358825860868336401386700604006944630623434519425558779200423187724214724302722063708295709765613931994475404545779595072555231119513104558396781546703364218689342957896900100733489540523240201720027225614497199798552471698374969284637751303875201277077217218644163873812890794428818123816360604973473263000725696773220827325200250131751337279538326944693088290135367148768070808390762331993118210740935669496547630805347008004015474894246301180148788673305532062318562947168248189420847948709995290935779764266987692352047480825026754262613469163654559269456461460861041292776041071027229152359052672071358769463100298440261966574580670420091871289711681220432329650745548882091929898361117219328988816713837830943242720836473932779192419958876256083064310981862007433123738591712436037769546404887733449143669632606376892944214740644107922517505702202867707444488465237652986530797610979803831403603741468315697338157874612580528960335719122328486945569863292961687491668379301941065380664295853532269679042203502661273376890650928413033961262596273704222138470890217856372980359739121958560085510746998153802767147487460257921931354268501201328330568640901692036093072182085813748129604054755515063770502829971929309062701885904836058265747132882199408894875379756867692500118656417636865233635999851001928255647698821287059416719373492241772913665637698135550010911809347783221615398841355759410432164244486618523990274022346990940944086018097982530935496339073125706100858981992186702227672426855399776223255035598740153032475967986649137285851715802413377235577406011411791243791399299653627115222606422434889516752775645249041246595148321006610703555131303728446898130095409439384973045566483046787776410883981111342543839879204322826810493909677636043636629172583464439596711266538862606136011887778335580728035210800415381451398168497889258133147625737260398671719429544310904820742913678986654397483791170708608759348582737162826059222277403277297)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [388385682027838752088561610616830181376081645874431951864347942961,3181655493713384963115637743140818568363900046085439247647331815710781,5689069473519137771472121736884742107488457210551648313448,60265988328828557429597744666392336073131654790235920358367347,6302211370091682415890138260727477761528717378685441597598,694466488288209433003016487507858846208900979097526495,446025459538312978296910570574722866069804062321074492,3370398174925292509813705374432032600337600306529057893637456491635015,2436561009452933268272908624201,11463846304426917838814874869052628059326538074,5787149187769134609468984260256443010730674842601666830692,5787149188865439352322430909018253926289734245777679507945,14814599423257256255792635966715099659493627156234170498746948090765023275757370761717,388385680384928701204155726021550597705868821713992984952874918399]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 859247097805816171955605094894176904005626546740461368501351951711718144663059076808603423937921061113058006802092149425150460997553214164814996650767911382537796382820817419314688607048466924973438565299028463880349496053138122511690569098720827888368509302621464703006792759744704724159142883856484717556672359726607446567693030382511168156489294369785735920798536045024277799840412497409956724735963264535081115544416570863155457409569260760617040820782643163023265229403109683433907299262208152925875260939052982398253707605443559291418468043757685397485964057196056404835209713723414564977069923849988308733846016176901760142422135032475635771831141685804650067769358204710150565409017654951466418218462191102203636175481542153344895125768865929158602055238207499652329353337879773543543989399972959765443296843648258477483745908408488212099177246905711250166242906018233642677567761791143166128242497430632859755989860861276133105265555533463576643554268825887249632490758916344848094975880116092718249400960739791716125945016581854347504889923753061723272016123013492757374681474761178595550246763520406850290514094331392352519739668992793113239777501711756652940722267589766409004575253885483167957218632843980806731849832621238978510455214250619277722814739367273796929015767068620553659580748614101844457893590422256752659707995616132125604012908167078481685667396054394141858748308198434955395354132308110028378039470985205429298988424083625679651128120854230239503940099825678172121114244609096576026679143654892694990314625632251732788586003351355589998795473539893515013687034017102815484158877545105629465797939959740926260456060055110056314725881499805298591483263009507065833403411140789891416810825945863391814759273517935998290992212492186996166680165163571233001304083624305381156381644648624286465959018903926964379783795407108951814376139107858434288471841605404092795728995194664825431164859562013429992256224660788359927789005767359835416406260547698970350731438304780392692759910510022715873941169398021875045110580818134445896289654874915573334533053559720790011050229059388548327407078186144858175466848139602133882864106181072301462126444378845777588312420712785583607744354883417450987120887729728727091166096081333827856712747159014805325413461936630605742630054744995374135593772677591158503777321465772399574546103865090916518356214646273251109224816164962715995085179196462815601282418356996583097472614710736634678457671167589135396330977534603419277420798577551511497740825218805388148816550398230993017372536171141524399219405520354338722144776183724270790360065346511206204160791620748158534822979071135067231188170912867035527457539998155417671338391737142454230577826304778770921667207784959602315508936448041634314761286593549446423394382987816650368655058846893808)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [54446467228793982893784879989688917881392672465478,309521022117658816412475982,51629039619937639549808119489938381369887194247006678227542667,295012139304887271432151719,49016220629322227165673510137272647244021484565352473970008772,766339125169326309967929612457602724077315084644180796,363697688609211235749614055681565509961675633861711205278713570112,166171350023967507602555646201161507653,1029098958465340392673394262027950882382663,3195091048668706618926905232560882850651405445130176731418856589812556,234555518669993259004748621,50222601283735861620351868752282291535370627131181644943811421,2416686261895963800684104803166,27720702745012892581381738093332666462896280715033905027812471733811962729,54446467228790659093361273293135848165785513944023,46604857133056184036541485246438715109552943949522939998561253,27168563096515446532889514325588661542991306141362708221710385695775712237,226183592854729709633072369966150021426822254949659106982465198276932346504175,68359462498067344845512782479026901592068879356948880217092012390109604738243024724492022562969019391]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 50824753469556301168641187171663527933839118718275797298578286667117472559820436730671146262561226693365691103498387842002708190296277288738667216330371975549670532560559172256467638648621964457461580755482610922242933907912637555921552650392895087004058624416635119817277119373232608557516991665765225860403203773368420994878607508665696878578380907696475643831563515212530983367683754833667153811573612752714717387560344108536122726026108913935761322038112134728158643399801352106741630417602840329681945859434852140298793091799021531594619482675117292347970226036501595231792471935252262582530370428360076665438217131714572511536434407807618057077795126742636922561805519118992199879149559102832182656439818483476309528147568344580470315867664711153123055156619089477933113144505663198428421746375336496693750054354534180564171964970793736244172350392380773381407079658919338753455981129250002328700302278813326940229222963680167937978415123700751357828779842492829159224786260904243309264104023444519140951526262520960104031597103361728759477663384193575921824661904195758158975078376868005774715582120388038737505255757061211361497860129481340021755233341289162162589814419673280225292536983869586107432814897006159750976952304233980256969663234792644734478886130709075109819878443511475012123509010141082289955501151072766929807596335096930857261720570753942346900387529091202616185189381392660227463534374032812568596313768186131110225134881994765001076826739934283773896118544538254684783238358638682461269987505739258585261967961373397280470615069384946176085003924347728241776666207050140970462155206535282217975687833047128851870562330014350232710074928068915848063286948129114637836909029731471878311684706609658300915581729252508010372292743849065939719875214811545605808198775703848303801652137452415812305227143294020461985510301306213125458614880129420793449204857629416770204706927364849020551490559753946215374417505649111042872911750126179396195848969280028621107009477613233341587771075545205000479866609594195720738338815500256906678800445072817280136417657012228533499986368678232790106470514728902972915479499914750666551518362263157929302310334703428585735986164543893244404516898899309463691906363396925846404672407490520646017768734620481562398801587203307794319246392292650970627893154784073549418166209466197563861258134649699055470217864729186269670830857776234994789244412157343564272288358812801298928722584582087759633248510108999699913317846945344535286623222781331523676445200827508464772533224750967072050644747253984500955759094234991157294181643677060334739853733374352313813266299345675064651498042812001160045574935474873105460384700246098441431567180285462873356448056831988566478173014067578946000003908742650501955126788241081437605268033090439804974237404908561293052)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [6646297269139484752607577306020763520453240155,60263830452377052263201829202658349870471400179500057248064860,446026555843023157988734332574907488931685642080806275,585847233659499925401653991001460335850927659902291533171656680844,3653849534868865347371823240480726478203343656253974537710,51427804565476554256695106062026055423095328713355809832723966,2416744297419720081198397154815]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 223496608015146296488096427961114835724585050201245358494050295371962782273981442936267257142869986493269252045656609908285260460398831565366835811160280786703911912661494950342365839869445518714705316618323302361210992496818044705393421321158264666788183002471380882836558959591539425103732733466392491124934505285883514303282833086123270755988777646551256510733673085388412379861250429147091705466254960782950805865293245965440163648553602008122724651361735889594126282144042081351172731349993397588460523265551781368675553350757204662044749504760275353414387616394847731807386659519066778016866751928539224685304347239941894671551263056570585202399516181210918050915863762085987293365887181787092033949522865492825487246599698931187420148141466863073509780852152727028676201645734833633635327442134172813355977866783030452152727369723447933789132320339867728087437967167714883523510766406421424527598534864585444284179044822595324024169446362104799323226834532141502142381823567174553073420162573760810764731231971322104054876601430860682257463119656525617764339721970163421453373819980675619457825870749151026066432853019427591148495637151645019129336143598021511273789946707414090579043821651087735849493338367427275354830541082034010213263869081122473476336870862047066226559082893181984877781706213995954201327218159562344826274172626655596022011864440302769912357515181001452949653787103742620808346174824059983498522157261645162384554622159067346655054361450429608003740284056519696585290022513805493577923891154858999537400939731554652558296862550409522215591529776448133981976220168955569373434030872750155375629207927356015136549245198884368161385428191911253875499172763508232354626783825775160291065222301294646488592916474219987059771893171495696934206876420533056154488253473437185773912344056816123514746243487049293780274736565783944462398862550145483575189064551294977238176188033875370834112002389159947269544145896811399214477104098132694720134757597844897672358275479437310483782078879713687518194980880928941975625849881825617360931829117839777054035339810778690955555834481349762308309916058725316419051434794229657959125490905149729016426716847109380166087065154358470703804941092520335450352441736993166233558345666080069258597403182586436320123147643328235757536493635099781104356993459398668736313874246559131403904377159079741054261751919799869825203738850467806173909235792328668725990405503762882002348552687458519445039998160909047400133108112541566023137610869090550800603071971755147007776743254135390278464146704895191661617209350203869205091531279637782238085458140761430494084437608748966340093636655741678180862151379459390381865941917696418845963277466291420346084637729249919280799932214863442240735259504810061728180042440912237803179264)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2307781378915409260107904345660,77103905656923706592079835640368359002,29931845009033061462269542700890154530331970370864986236839553,5149739844811581718196200088210673072113490137136673920532657461978964,54446601055056537840421671456897886786301400639411,29932359945495917174448166515370920079511130225712740367788011,706469437109149443372387675895737913278394624870639601,64283333687917062894314058148293063619351389263253473615341562,14936045889897889845762043399778532484636817873893164756654654588642436542218946668543]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 868345019819704765685007550429559577532134580543889838677970292935897104175730473672804866645005329527713888133974891029689937425885869898124078442008960549781939203081816762272295904232008815273636824650006013700666070259015708489655107251299072782691759768109301864750388213660517268929149636574470488561228352378135474256502007587559176117409412646734277402512990745103187469687395179079097541357968405766396255783508813616540183130167100206309336513008728758304422043750798945422642765110104891628947151781927926267798550942883154813392668868305192215433169128671679692949896846985425502123371235770535642098485822090745163672622082237480726123885949416283376329902367181630969804309312071670872258598215839390307929413461240849862217817439780077611092556165904069532113644377007672015129272302628824831878433538771667770479939280426754666494591048790088235587495618352574932427148935473364339737097716700592582149640122353178346773399596531168143537127008091812424604047825905180813523858306003194044206601899264137841073853770750341565357923552427037474503891795790375944469769499028359818186156130198581519402601068585721672616787146993234473022676235871757937558974558495193238445209510518704364584483380535034799421401565955542755814270084742436244034259334140274504590372455022931206017345502627108165314132126868642702229357704473504332780940706259430520559442673536428432957867106058741491849254396359021308122445276529086590322028300735570963138507122743492694314001286296865347274021480156654918698449933118389131269039778387131744886545118718944720079149711703655668262111514181490408971488059479505529052478472654312852942943702407011651971620720815765595741076303002749748083999071069322832602962648936347589020885164043191183174811982620114548447880615971685878614980159170299058261399980486368713579829656548634330408873112718903193163673974219775955395265736976116186734115644031192006703556799354017652181477872144512250412104088551695810095256295102044532164428237425506689705719746256231214212634209543207321243373812822670464087638042921825100922687115929918167210370664178704678355441076235413589979989245043402633556542754696662927493821914283573329926232733020511099901816919145740064372718319508675601250969059932116697613486674547763220069536401459329076755625052538124520392838477445934876850403499902966350496502720146649354247014587374358713728235523112036947369587461931214757743164569055607483527131128226196585947785366861857567255912585722745926597387891336213062323096567697929969438900569593136081279676583232303162726424475352177658693320446717007818602802226242555404767510662278093423195347583193732131961261817991686498230704425070358987466366845723718872966475115714051239675773255237070576959832082097891068048042348036373751818689959426122025976625367714707217)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [850136874935807511030280988952801505803066726989588553,811315584611753509839792151596270279911669,921946294912417014908311638162358189479785179179018487,13782671850270784496848360527412473216422045965,2535598632218290350599304931643,49017299649859935632102974999462688229211185000144248454965641,11418792854571806480281606366444672770640898530,54446601033261850277100122507445718243135173093868,297431763290788651957250542,343784712576459131475944200532511812171274374518620268185555385753794377607679]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 9700263546384540399815996672569609453851745471889293504348274319628995514219719322371748521962461335782928059681918269691916110926971790628738136287493862123444050272084327196799013719832969620570415865129804876282466768371219199473664125742541170398310141298441951600924857313792365963524332172142675944253849700219307390010554774217763660151492354232941295249932454292057276636900097295328094750960429264072255455524130607822286272587518241252459689789742054171004802847198425421143309111544503966872072376678153486602293392768309354703666145546254323932910632915766120798979891307001793280782078504612500362914818750911487464189964948570871456608832888703647364130323962601949651601571420444752643807552713113754308575144653629928446782702222366228510650159160354891805215846494217485546872931460712980089818520300041696452347696432343703457845200324896866709033193542656580070447879542527442134337631225859286660417494047189614508075527109843603676071391945161962512307893629959513728610150652599986732280294017936727215696145010493361370192648782895639641026090869416230444933590511925824785320935058170594729892450515586441890777675776355165591136888556283357907501016897086820989736563348460951157884854802928705597326308188906875528354582328054342160229387225325025630287407332726510889214103075605304526017213645894773922866412719176121989533888363269636261593390561236315976492945758353736389531994681124582583800070743049671116962055352158382121035579982221694075609194662827220498410090020473604855624766644460877055475926381525308290825949339335363990854542423514899360625784620064071485646728605627944791100776290494042052502788870649364540622062117392007868537899185896494545693231492638898746625692876770510730019059837089136193436377471449934771673785416316686791470095319429878347827483882251299415528471767639777032891655814506577973422138256469504227418055393241164311538271522732204093268842113841003807628500284933749055399956093127297456594399614347634633278985035332186531057487920355143169212082251773152001063890196424122200318360216701782737405751742779510611990541420541355041913865814101860980229192668361438050279181866608489105226514422287004367966457814451598245221192299736598669637581985667749488582450529331789470428977291751161402271372715287193623787792217765301604421522440990988758153648251487881319872266261852306553410083330631556041608660772512967348897373189907476570639093966256199546450504379866868092910234942172111018526347465475732022309873097288418439742473305689219542070021224803484812890286444496151448320076144848112994064975372967578413254817932324016248365540955929372491586489248254619385094323902204333789214394820014005166475638714219022416120381546793690592185251370797884176534218112998632535007842281594686533137366684368766728511184256246892498190513516112229488792)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [6646302697041275125977804991739764274992441940,811316247197421280026587523359553186884181,6646139355521436544716334310314270395584146006,921946294912417014908311638159939895118698151800367703,811317576425417067360312066395871816641112,99035193853404538228944156199484320345,811296308047089977171510941919540608428634,811296308047070170130882339806345203477083,811316247197421280026587523359553186884188,99035193853402120377304926941134907997,116926777305502828343635715398219241051267395414622,116926777305502828343615907148221989379282729626207,3653849545831331998269392927677614379411007200994473732704,14273288244638458205962146329410737169553615457,29932359978418433406238667770528214410982004364454884893485666,14273288245300638225541469017193636136609573475,54446645672863872433501420634019481367697089817188,1137453480882063879844836082967979718546641935229971045,116926777305502828343635715398219241051267395414630,6646313603357710955546281484688010956090829415,939905226630525736393890719466145454439854647517473384,54446645672863872433501420634019535410892618263145,115099900253411962519495728067260571324454510979691,2436561006207351234392226949804,1267801729386496369806013000393,99037222183524391518385067188368108528,116926777305502828343615907148222115480072296000497,54446645498633318962860349657497671739590633778168,679644808850306853521589347528742901609713409685255914087842245631]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 3938173568774682846568338285796409876979324735463853412083113531665470692976867249553890324817063425411969770396109223844553573779640853469101632908711482547878055437122398897532046845547644051674128459314330362927038387454959825927411864822726626850940116156158724652063516279137527267283257048013815337432779009327133204149828917722825834594700334511130233374110181578050039148556040478621115342989045099316077107120107389207503344535460862684221702427565380808092195055884478066477546463490144993029324987700449799352822590913285305569365905823712332621383881412319037784516061020179630784821907498152122649193600489950227656047103641069162542656745668299152715321245885148859156421813230429644576941737054662157945566783806166173736451974902367851858487569520201870072203779494512454094418025842292681557206844138093205393319100183515690861574550583418188584821360463131391910531831579497369021148006213207756257167541301875213423957439867448819439010150398537036819445260322569800652691989934004843333112999707875564043617817783016758060763544210040009742346788870923763470886113242769206225394500787109058845819552672390084903715000397110621743668453693225707725282096554112886219178054697120410912930857206766879570654688594318573442344541226637408477232001223398480640051193864683648402425515902531032528265418806520076032484764930050133762335101477041900506320481504907252002201072957621110521806019635750338747523583803591792064809453194613632431195484568502920593092298468545739460562738849990750102694313575684101262137369128788316483895642308657803498774874850269281098177537583621890764014779028117402140037869451861127942527555635710458555629588390957732397915815657363250136661948043988810411203312865765020858261561654097425996920682776458334747539431982952535537599527672342651611427776922880495293068908103537553385612660893013168997496657542561260501473413613955825700724007619785945798966754838557995473476936476627189459281896216434669127129234268885439330446524424289272281251851165841569673411051042700763797325860075722027857593931757484094120603649447812086198499255570980309935355685758231895098777823513609038294522128674853658000662396674533550553871990375478266412903632526637377042749689251312340859137329229545878877241333599906892465596490363617570090832067670695487540671281035019322937927086684209705602867347295636512062878029811204139038149881746859807742784735551567556165663129886724122297411260229105667558370079770479808923486201182178563255655714903142514342459529546106523390376268336202609425094791946777184655422297812395405538222357503814249669122879375949678515095134535210070833428075567886257622835610353274936802699878230593216623079245896955330200499984983680249992341652794376016023037728000399874173500241635028469772352008397796826463565375701072359841334058617469127555919884230784016464898557370058226251117377193734500471290659291725611251540378424485479400)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [50222797404247861479869122989125546538417169972033881935637621,18595867383332258737344,99035193853431134596975678041327856884,69427974081379386910926776974536983004574202653941,6130658671019947226185968445666997926143171275819626458366,112907647802842845318555773858252337176018481507612,112907647802842845318575582108249462747213580922142,811315582583423385150356656325800139615529,18595867383332259261748,8430493001958739815348915598843267135841430930,54446645667433312187146384094902562054194353597856,6646308160833682214208239879815815457596698042,9813139204267638450124130131747465549212216807,6646308160834087951564637181911357328257379823,70000367894758508279145808034421211071302126791598113664650601316215683637382931819159979931382640127]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 34026024949999123600623712612083307769621603810811441836068161936847075436048006806996466103033980206277125996631378884035042513574487653307452342831100638271774829773363909968251203361133808444318617876061060341773238958163252950538816107542046723995843590081097988747412771108692254570015457079920359559994641171310267562400366557487001486630389843028410472930857414799697584975146348774845613628824398490786950271406195986243779697425170206489010789284515747289337590966027749134793728385448940640860114971265946797114914210429966356012117712413886536671921365912328050304156981157215152879310667517582512124677694083575148543275033639727146117563203592858521871546883764979784526401379572435816839463099227764474317832425114523247181142707738699098641996832726154737612899686468617144394879963278079997313059476555079182076423392649483039398479318716726480002562146077997205892101502073261877098879153064479795114754795160395165625743348072645244823986992422920486326211210133155201588427356926205017797794519893713535302878861401369152577319398628079298336715725354164621014734592093403405868888592118182652078806052609371022685489215660051581643377745733878772300339890042460669932994076557082819612734960445404752665698598059509988057054611099049651179202422203311174051810345718158758726479371636021304931407900893992765125505804375111445688696317198422793977934603800071229641748226243170617990302041480700546887616504924967923003498803074489162488429499523259825290716819002584027588100959108998680183447602286405009358388552309325842442591976639311810246602443131351375630650046762015208062327155781558529270455485311947979630457812549920525894538341578960035549218891169540854629166761977587873242126700915762916620529913069792562884716703555754129082887648234256043081060099520176271144977518193561041895990853624845927212067011468688174767706208016608592205270272564825540186043594733461104948632039025321826245828915457361185562183344255193239765634559867503324072025197485749886585136076052895077403872630153943940870897891415354447614945168860377850720974743361745546263174214558610450718867439232979185414001045368353194740938813810443375834939385749676878608434531529816487291300599718044237958122093891358054548085585649516538502719041433668759453047026402340015022739355269742442423876297017727447243098836156623941053170146484345419815988930700791855269932583675545849386102872722706024899519570832380300625363809795703894845648808067540836440457596507735569709348196152533428235191447929876233578473738219204040989586529430214600640433784096997420896260319042075643117952252512396668468489178395611357092347496621159796230271153261586892043649744852066696519429497053676598075020848514364739022865867053885863785688791014458552025007300256895511797334643778337814084934896933861957521258344931258615037326900124106)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [12089257062182580820619078631616508]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 509 s47 28160 (Replay.Compact.unpack 509 28160 33648909349077966980211129794802986383682860382660199408485121862304469098624440130298811530267578030048628471606590884280345942478925412153670149755956121567395001162984248857727103993930726878579997668920242472289570029626022262296627740334559984929324008032315797194310756414024026543182079011353195585592099379805926114140049338273706160716291024505368922913475998763788778853948210063200334118333199161913921712074167497606893897686322565156550393785788230198136364079556144713086228805476555955382969996658669090799946670172951822802213838356609755318365219383801189383146134458465103926245214315134314501181181086328537557338798774607114384396317382774846603561143628859702956995391289202155002356460377109877774817359374553760588574191548188419802193889815307252920301778670616897163332439189283138372108066974324822234336299035876987843680351946759934441839745936887155298739571434144751414494641319965418190245013087214907476239187804534669172457060724199453706824453445863220685583282904789747185323216358479297914700026974863759213475208463949870797939500968925745422187856143200442105073715435492080232571770417338316925035117837916557130504094993911564344796538894006067163744832380237174236761495884251916409224613098029403749634946199417486319645111488519267829420417730442316231679813927531705112227711956554150494118860003436877962456044274284349233755274431605193108904012590429402743205033707002974301528929246723982182902822536162483210597431893992754243181496183743257297730672355079604483225494031896530619317930321827453743774641961378136145041311853899279600567589830508659388602132302689721570899386874160124531935960415648407377894732449960678282364258719179317676420506797676273395373283770487512268664603588033575603313166369772302114879594980844504245722193973618690396595472997522821374387111480412079106806657283678242181105355455139626160307845668644331747177558729946261713682729899655868144291328500945909996318717527918490351576307353450058911574049436313515775718270355660695283016968240244062539308244981805913109456613144604725956624155619475692177250028967659446234666397932808909061112403209510721534313846520399532212511477630012694607615265432487706472028812672925715493918613070177970559813488533128154838040398518563035408473528932633513652579231378878785473789553935757763958511185248210085686222176857784255903102396034612213089766077337388694845522766987080966603515279891392820091212562673385883979976714883619051596730232706222684982961775423334375971828282572214777738951104901508216954224183992919133240143507227189588079890482776333253548537357017296930261440269212181751149515041299815304355361555961691407237806874281615768192732040956257504098513400254062150620085344469225649032770687975438944686902480311662649533313844207157279435314215749408117160285012817582253562975728)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 713623846352979980220595494960770985465217024 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28668
  rw [show get s48 28668 = 713623846352979980220595494960770985465217024 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have choices : ∀ i : Nat, (713623846352979980220595494960770985465217024 : Nat).testBit i → i=29 ∨ i=31 ∨ i=32 ∨ i=56 ∨ i=59 ∨ i=86 ∨ i=95 ∨ i=149 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (713623846352979980220595494960770985465217024 : Nat) < 2^k := lt_of_lt_of_le (show (713623846352979980220595494960770985465217024 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (713623846352979980220595494960770985465217024 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=56 ∨ i.val=59 ∨ i.val=86 ∨ i.val=95 ∨ i.val=149 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
