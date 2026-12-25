import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
def a0 : List Nat := [5100441600,52349276162,43759800323,52349734916,52350259205,28589718409223,46181904453640,81366276542473,151735020720138,151736094461963,151742536912908,327691245096973,362878838411278,433247582588943,433251877556240,46981419026,332092513292308,340888606314517,393665164447766,340889143185431,393665701318680,354085430464537,354085430333466,420056665133083,490425409310748,349686310080541,420056128131102,490424872308767,420056128000032,490424872177697,490433462374434,85771840229411,94568470122532,367281180872741,376077273894950,376077810765863,393669996810280,499223113076777,138551619981354,138551082979371,138551082848300,244108494344237,389274098044974,389274097913903,420060960624688,525614076891185,384874977660978,420060423622707,525613539889204,420060423491637,525613539758134,525617834987575,156149175390264,164945268412473,182537454456890,164945805283387,437658516033596,446454609055805,499231167189054,446455145926719,499232777801792,55035859010,60404699203,64699666500,60404568133,64699535430,64700321863,283700041322569,283700041257034,283700041125963,283700039290956,494840100851789,494840100720718,565209381965903,494840098885712,494839563849809,565209381900370,494839562014803,565209381769300,494838488272981,565209379934294,248519427657815,283704336814168,248519425822809,248518890786906,283704336748635,248518888951900,283704336617565,283704334782558,530028768432223,530028768301152,565213677457505,530028766466146,530028231430243,565213677391972,530028229595237,565213677260902,530027155853415,565213675425896,31947657321,31409672298,31408623723,33021464684,31947067501,31946543214,31945494639,33020285040,33019236465,26577834098,26576785523,22281818228,3664450022650534889795930886261,66311590006,67385331831,65774129272,65773604985,65772556410,67385397371,66311000188,66310475901,66309427326,67384742015,67384217728,67383169153,60941766786,60940718211,56645750916,302267762492004626020765829,274910391472262,266113224183943,266113223659656,266113222611081,274909317206154,274909316681867,274909315633292,257312835670157,257312834621582,257308539654287,556419732115600,547622564302993,547622563254418,556418657849491,556418657325204,556418656276629,538817880297622,279308438048919,266113761120408,266113760596121,266113759547546,279307900653723,279307900129436,279307899080861,261711419117726,261711418069151,261707123101856,560817778692257,547623101763746,547623101239459,547623100190884,560817241297061,560817240772774,560817239724199,543220759761064,543220758712489,543216463745194,279309511921835,274910928015532,274910927491245,274910926442670,279308974526639,279308974002352,279308972953777,270508586012850,270508584964275,270504289996980,560818852565173,556420268658870,556420268134583,556420267086008,560818314645689,560818313597114,552013630640315,3723878398533908730531425292476,3723878398533908728332402036925,3724034349964639015495939133630,35421874411419402932418,372375571151522777557373127,19798008894916531484673210390745288,2525695103050705262469591109842,2436495720376259463441191571667,37635789718500081963238,560802207338732,406217524098393871046938864,3723878398533872701722058199282,30992789678531565876401089637454067,115170185460,110876004597,3535704258564855341206421967095,664309614093530952748518178316784275427576,135204780247999487831008955497707008274907452805370,19797553283410212199752756032049408,162181556497696458340464649410822934788,3525793483072124966550763606279,191337842970888,3525793483219698919154666082570,3367464101453068113964715118861,3819169040028045582,305890850151293329282339087,2476144861367694263810946142487,560802207469853,3525793483072124966552911384862,3459043806687236383,37931064005943440937250,309521760167618547120083237,309522350535486500937535784,20771713134087657903742970188534059,302259497341767517918794029,309522645683402679970107694,170161468336282792088992516221976678727,99599683912,3060335283479269315645158265161,5442024358654124405543910168334980481301483853,38075268793209763008847,3495149591802810705,38960820608330601992531,3603213990211227989,3603249174583316823,39551188485080512336217,3675280381415919963,593748628017503,46712951139,31583672463447323906404,31584104822205691007333,340930363831959589640278374,27451601799733551108455,32173968282603196322152,32174472685761461817705,348184804301455891679154538,33059466045735098388843,33060024498686499098988,355439244338615427194229101,33945143970446965805422,33945288098829181194607,360268454363168795297649008,34535439789602838221169,367529978328344006715773298,367529978598566581964640627,35420937552734740287860,35421207775309989286261,120960507810166,129756600832375,116561923903864,116561923379577,129757137703290,120959970414971,120959969890684,129756063437181,129756062912894,402469848453503,411265941475712,398071264547201,398071264022914,411266478346627,402469311058308,402469310534021,411265404080518,411265403556231,48110946171231213261193,3855521139105272203,4143782301851160973,160547758838158,160547756872079,230917039886736,160547220001169,230921334985106,230917037920659,477242008506772,512426380595605,442057097515414,477242008441239,512426380530072,442056560644505,512430675628442,477242006475163,512426378563996,48701025817604971893150,3927587530309964192,4215817906461675938,4215848693055984036,169344923767205,204529834561958,169343313154471,239718501880232,204529832726953,239714204815786,450854266245547,486039175401900,521223547490733,486039175205294,521223547294127,521227842523568,486039173370289,49586865893890972717491,4323948278252310965,191337842971062,200133935993271,186939259064760,200134472864185,191337305575866,191337304003003,200133398598076,472847183614397,481643276636606,468448599708095,468448598135232,481643813507521,472846646219202,472846644646339,481642739241412,481642737668549,423142632912737698654917062,37487819673484644782535,33060583070399651058120,37487819673484642947529,37487819673483569205706,37487801648089943445963,226526510551500,235322603573709,222127926120910,222127925072335,235323140444624,235322065654225,235322064605650,508035313275347,508035312226772,516831406297557,37488107939049464074710,35422054577399292957143,37488107939048388497880,551988661916122,4521756979304829404,4630248007552471518,37930991539330003735008,1137490387857496048809680612583738525801581997172068835,102284038629,696981374102783355926363594151307116155367,85080734143388030406759879796605981162,37783417923231691837932,424462765625838,37783417958417406104048,2069037099725467520425155169033290692563443,168832240092942513931475275213832131060,424462765494774,20771653708129330985201923576828409,170161387157183600294718227028892684798,170161387176995478988268510343195267583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 15678553711222871338837303379968035575147762227678746698136695417017821018488188198686821763359101948213844104479638573465188245455040194317465433297108937473705388133064190739306947490371601737317714352350105512744757851583002073636078093237039412200095977688182988611102302948426080716914780921888399980670118337817694923881607300258623110552362502333907251940988099383231603025839360291376412055755284380673275020559732393287014685312958054027209780807428910066634376966243346896779048331695619602623073305500545368696292897742981491787860376395741227167336790418512192229138165876210775577538418437463440680147282589538699826484920855079588133406614094770823831626973303059845641979156246418450077297951968153970241112098222712275997745754637924984377248238160352794432970732665182464705658062878704984333014792228164014560845207728470520159796550163586203489149125846951591760032808139787089247441522321609435810757844506378223570443057586611016360632594340437839222985618758643894787805190330363406157169292671722077093840513974769361192202073933390540879737717085070082108495562653126316473232370468666990332753295204826699809064400718773095482891873977634796611441348013534323901875936232705700412734548594940844492831102862670586099635596078956942926866213339087521117633670086024935057706112908593511774758099350097459234511077563797372014503111500538508132710878261867988662515067847515823803890763162662720267001356498818103367826955920532691586619137485785027659567881082450657047580967168325675293521564194551541636526022731371749210648820819177594142070999957444172198457812783210715558441488930576034892213769584450130430174323991396943506355646249614777155091449129192089962263778152301489415206198715762099273143004663480826007249896902021743896264497711893094053762468409698994897869557915246071273149287237783719661092504171559078414101304246048900304315133988544029679996381223334089527926382608683083329297466253226682911501886579579532645988883192580938559679256533649579191961015774244310850120365447165140246115585996542028274411879196901157625802372942307980821811180833808407516961772388542014162607577737247120873648581801147395116922153768211048555661632307039943472343139129947033666095109913389952412745058446438914788145519330462492635237565785945041809380166319079047988909503091290809046551129055407161824185825443574729980273103563896805610109051740348455482425564449174139305566115930780418625574937948200124811900619909965042867543824982190940158700948341440338796016409871195414893340823016974737823724627355519911883501329193066993895062546446816249549026787541650383547940853657119620810216169396819680881769959675569974160961986269071710637042442939778545315869377643099949069781104376237985523456137833063340947050622789174558778965923779592381709938821759340382638023501394912775250445164671142991145957790884311204393289125304592383486718644820826563888429920428293128751825609218209514649289192729259959540145397086126227534573288165511182112267163377324154713060529251149695649459042236839022243109952185073758102091154820184984423261409393462290178581198695982393803972294034795253200256385456413219502180625085436737546118041463350660428563872996482862135023681958639512737354029399856601344472547665218482159758635046678481816117067458055244167119329207553697904722512496782130607206606443448022255813144915007161406293756551300287528099581315626176948686637388500568561293488769365845841177329796494188258917696841821536466119104822984340355835243874406396868813531167296157759687870866844683190522036746673118842325108683113862483593130496177499560850672551763459648603052493491741662683214473383929293560356866014189822207175890857033684894859239688112001538295622934374557669598271370286614504827163713499094029266125056245406436530809750875891450965070617331604400095111287629346356432223487036659508069896401096340886215716266815551488857523338001188788018922097920043523106096758216582827479955569246436547339244426794375964053016084186169786765676666232524457860094541172247972442802010832967581043474952351665144770925756609915992404192381687424470908174633441832042283112443515397454277147915185092437898334999564604433798709678334047351461642242)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20771653708129330931158728048382464,20771693327047029373729149726495235,2505892907717904720897030984198,766340221563206798700276598905369363137731407322452495,114634297872,19959802656719111316161719268184608,92451129984692460390802051070084365399296423400059,39994558975562005877374,110875611776,101211935361,3733769827966429944173468783234,3426771580326703399563829252749,3464769509604656802176045149261819558549133095864671389769880879141661,3367337155829698741366789116702,3367453216250228667713392874271,227304030166014491901694781,3050424501049752422387882267454,50221473232315928739829695530568212814998757711131109250339648,101211345730,696978715322273213097510593123601095463748,115708040012,232516745811405607103907117979671015359105419587075423762048084955200809243498,30506011840789780536686218076001131,3050500671640547503446277362540,33059466041336783442797,232516745811405612728312884502393262296181494868185007121415025875765926204302,28072112786036354249226904232858511,50825472733622271935438285854729930698151161390945546334442402,376077810602915,3410844673930209057415198464696360483748336727115934761025964390388654,305890847827435921559163834,34805872774448708829977391659815867,18287308045498441775016850191871039664389952451,2139403411345411222045949891524,1904777181687034779470339149843605605889984806787392484771213713516757682903487473,15603934672380409769304115613560015027234669385883014805277003524512412710663778898943]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2568728746210440171044219616957782644805512619987194338414406096237036899360268003347038952105072567423106756682605710449607364754257847855622901075184327529671800911559120060538536510042309576113158460175982604230600610461318987173889867807197811702919378480603746307236092700851070331599009171195349253588165524551683759108242360836788743349574730696493189999330314048843031275671829270799543945940639845114216462333049185877895427616083290769624810750216687339985626619544422828054287990778638320040370528549155649051130785579625591679161520743677581516875602452386620593437960182482864651185548835427009707243787679750835232784599394586713139163878939675109284613704479487925531916111962929712023863301226115901692341847316675234017953410595616507851578103251152687714073823743210763212381389711716220157831782504048414459993362406302077181160545827841530307983823056795263604279009238140917409889558404979519719960355577044269418667751430544964661407069748518885974542263513302925556446669842444019538266156256424045744475663641381748553403200796685990194596671201775644646505672434371884843651266193408893969379341054379153104113893717858130774311825406531371027172107220987887561490076104678808149019486404107257308206227615724274442955407978010858347585801368834348242136166982821437682225965872669460273804217407250537327656724546508059510111214215060908363719222464265812800427059355476677031053640269310089095813952279659113718511836514506375202755172298568742209332797767464569121535948773976689226586197135544517187791062691062263513750294358119500943012587142265533973304837514468409296407146036463503224848139577924775092242847547772821037332056462397643732575358661126974312027254386999636571701043515939528380883741280694517138078178349329843990578931399052441758792869405140762039270307687582994228258907976421948613945748408732622665665763917353608265869414721190909471912031093130768601010795891507573576075622454971423752109052817092961786304760317760754386719761987089349831027162887425254384504417937479069592165231130368088068080850709314441611994758375925453369524269989502784084728591112499023162400270498898930636285386766262900832050071220632573640593724438456470369139313524551539211417175269438468155500542515258347294171321726386407440857512938826603978851448932943054659248140193948702983401403360186460446910409476120010232299547787392058741312378362429729844964538639902678493354207136174245219635613926457461345427491815245423567157234774004139069818017494935683394268909966634924505278092055208364031557679091729555936918751328093791819268523105455401534985555223152073901105956822885550148046027159953075422740301415256982444033502779973660982912556164984042031980761267074900877018674555680344176869747667854322723671788737562184685781729560165178159099243268941)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111413073000,101211870313,696978715322273232442685178464663237694571,696978715322273232442242402471338898134125,302259497341747723753034862,95841588336,658863766345693713197981289656494737462388,29370137468563741377268976310457461,305895130336658291125097590,389271950136439,3188915816285049976,2535598624693243963167122986109,382673269658750,170160413096382637824875289554914743425,297430878387738208871060611,114632070276,91546621061,3367337155829752786761340818566,658863766345753137946644446753577419543813,3367343204000643734258934486284,3367453216988530785022095529229,416362875799672371510657135697904296166013059103952244507535119742,33060546916242468640127,112483800470,82955900311,3060299007143878265346250642840,631625222361400860412625312357990850499993,631625224876459272601130316808526462850459,1875108169493966166136886076772335075712245018759696335951428061892940647885313446,305894982618590513372829101,37044485240394988852655,3367337155682124784374502790583,6204263370391092315601253151498341474203166613452624926207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2806205232535005378796887951849214025159458278757727940148849064962550744980950400611921704038056865436109695134326137202640328429035921710576434103534855847278297279326888997108936285769798669469995734762216905706535247232273821909221003472584144266129011170112618314586199388038221510733158438130286798924108916766911096867310448350326487029508403557537612538519205022043837618122415016018372994008229528367511302987408133652504432809559072127803332825388120649684267225385190784728773756751758893525970558927119796900470088258445232581082809842792976983020407433496376383409084841631481792960459489505412539864505412564014079096659200748401068482204893399317014593605377590758323518972008024603452812869305772563491127957080999919880812482343343172137858517645694794029648415282674365770090466513840916778631579730166269113100012035575803156450508013816161835049105532651946693492594992350454981014453346783561788225172457951018609515369227097665954896101122043268118185472254139908108885414794589129977227292913959526092403445660162052727656288542267544499491590330149179392173267381532800601206686000938852692174675763456062306719863713746443756158268204782031275297750735061626832027806416336723170708435577354382246524381000273932378616167621406774099832884023573681248574551512386712585209931636879169021529429760734785195197933808573222651463394903512190862438410960223832120159282188235669636069910500926164803733097182449639365421474757872840311894841316314403529346504093520032529582032687837223837371981210108202090217599445401881194937714642571969351062160572455190070250774860858441235629921248446711774533729929872771377860405099402061732262182303142015027685491144731630964254908025468597847220204776629311826451992598791638205615110911587356862309261553326185684629635261511344104093378439723482811455342700193618778682398387892625399943228409909038162817535376131232970818523737306148483493872333989569044511415778177712427546761320761667764255155113850266011164856934428409783003722516938052402338148090224133041284350919989693693123157276245084667093880575059080555189357731055033449569232842934153447396694734001475318423273617811490777721254017818327880865255281249362272245845024623791254848461056891197140742515010749742478382609516481376240938899105341111714607189670610814938650807243017352073182271659187712273868573061839371101255327031666162347841454596293177977644888105791966507114583127791039533391648886143663612898982392240958631529851936099162596422072622965121732139622117315190861355533908848600089667935244367957619981250756228982352574665886919998373485222996887885014393965823513200369197455218518009363579182050461692528754782934180617570558628798561786911787265754406843751114849759845726930255795247888105627242938333112127317355040225964049580580)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4120010748181735229525384238594,92450728571282212668398626922286222095016688260681,275159607235239617199951386381386389069,309521168916921917546141279,2535604669322342036312996517539,47963552415404532176550,93547390017165154592006787404061977920434781198166,3297006606999295831,9220600771409246614411905397070417508953457531567163447129,228896807108982195504326573376033765846757363576332631218256274930243012794224,28042366043830084114290,116242683763,3377240671420984715371491235701,30019174585553181907322048366581622,38182550826772007800870336875898454469182093941657067215528969845361576431017613108053109854475129684609242929094,69179281026354371632582179495339191655574673841613924003045396646813853057603725637526423797815187455]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7948561929353531299151576916135030594533216839733116316976884513385094631158084475410523396032237453172568163705775250693500515813418765406150782590295661222159059483765323793551321053985966861212843800438000174771845010201269081986344265963642936526649849970888043593305876005448060624371739228520949697907518830031872634520140413855169226400275824886268507371923077563180914243070946325333331364898326737942683903196029329038212287749111831316103402637894628956841231269858247243722203629616779173725628097980894125920799929572428747043027753964905712687112875515020037219933386391497534107791472820646650674593967265965393351460746438474495640683774550599880324946560099611878985364156058929202555780069161977254692937089715760575643253224933191695369278902984458970564903592749796178253797257357839930434804326029950739801011297221598604546229403205703322535612818822332358017645938743550688266813073912449642307794825835225443178355382526999960596839554149522676382239905056513973910081650532301613355798225221239099164096182756769045223857463734210776241593659767767392445391350776516724905692480316234498720908239524226900129257177471587837531514099127581886158466270912893670774105376522595895899210506054213546756487226959974256485787716074650335310881600947208445287055387464242573444751578460533745199823815582631787035381358370003363459125664389061009141938063775468763393755726566962267958568892750475946383655323977147760936994283584824430341487931664015332281747429441761415994941234746977858552110777575876942214298079616104244922729688122594689066898249029957634848509965492539352321106818418759180104542228405858930913065325022468522321972424968953543783639260331229953430953502160196813535118713026076777676973810903770491241327495431376030130500000695372830685888141958455721696335435584520752556370538778336795511253287756402675532059645781589267406890476046312964177067429224090841420608064187504829126046761788141428282026464039644872615269838799049632066629423493142680670337555753724172800827655629823907480662037150374598146230455069170315132861925509596532172395303055585299873961040290684671787681118061854689875621452932543679897122054858674724704887912342928695389162930479300858462058608229905184721503902280222264462522821877284321023282239742394417537439178319775910247043354082808410001903296505712556158535678444496355712208915842644938280471353338143810009316980998227614514338254019536611773848151092574430478943181081603198315026282235877558936035380257302190884405076113230562932428740743300145792976968467118362797248351674557185661779599633099529414382370488139615707619769858162662043479109344663108220215816461954782016714557278920745997672700022475014123853163257249002475958262584945116528561331892332733379015879430141)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [113023031378,95841327187,249905248999749882156587609855086532703,11285505692343544169766191274552645283064911986,29370187000672422627866527957063795,240600571909508486167482597028780218484,10385851610445385645422678543374460,110875744381,37044485240394989377726,4268572015819476077871829358783,3060342537476944929570284116160,295010370147111172987033793,295010370147111142921771202,4120019211105230444888230467795,1911609144309572045046792853741,3733767409819642805337719970164,4060590835221856577763650640245,92448587672517240169097562322086275999073884346818,101211412932,3387157498479257399412772248006,3410838086287696605711575620127712324507235696642305104390057991510483,416351424992880271186346240336695782812418979114456515478553532927]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8937454413497375262382086958250789091907804503254122071208321686138255784492948719749464339368835731885571402781899083514751088346890737794995538454145859089298338064809811726334114499851393080935928599739178710883754323645134186725279594315386358459963219848696003625837478197213202331941680114477150212206443673253651783367921548579346995812979281921988914918224189348558119134450364027526751141067192387762282322219365533722664299432183804879943534176361277432612434064065888110817680754888656236981641343415657371918312682394230354784317697899086463811075325312211648539529464900971610921906902701953347264564756758400210302737665363803619751863181689682298940932094038306740060665310896870339020622400881109930285338464235040649799364685583896592834054648893786755422620392366995495000183942814517347022301840484527588296423383299381375820377027087208088761348429491359413305215749928497218604496270780106753059563328789044806925505995808271370961089445845248713323459515197634562268413016920977020348424428093373850105472166517832613041544530512220335638929377355010210863349143186632429984317234639621211593457643918436295496235485950622645468757868067743429854508990230317790506122560806343096952807457341716793224876010275448656441562649044347705464589863580353609844821423596989549557497573051941712364269878921842209022675083694299833558376246022846882511550925284816836334638676653465691633553053190024368575566289361103926972702278360914428332026535928472134226218195579034159378962220149777094061935108278993603697014013863630088967182134566648824308334586241080545311891870430148698525143963861902140345612819771018588300011853229537239218844898986257782206176659041537169333006589749435258307235302517404732347957776309325706357497418630085443098762793295179000245921059266831905693433577169340814189028024538696730677526228973337768241451198348775411593898862872405980510977719542139147528789307340497963739290856533901028860109471735230514904700848245103361119473201786017955564984537133578472934957261015166621790280467869856532475243860899701903274670239345915096814443064016852968708646512708846198593869848580643205692075279088352441395139056146854808898251076030450901225154379990503950578157564359623557155567583188175435155403037059932675454224515322116344550850180140893415930306190069265775065558038237536114690172200854169213044836265967156102124623573328686890397136596226264497211305757607948197672365534231436595004295078695220900982420162037302054399601592894338312468639177686585602038180786629529370908967205715452370687669583858845778936047481005747484453121254505772087570192791615944754621899396114509665306049326415093275880698479093580939693077207050588643446590517939685578203614020625950860226695525489435373142514852105948348552620)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [36159041524856930900527,3545613823508074340164679440985,10385792185696870062278184732498543,3585227905355520340315736447600,19228992101159451618841958970333812,114096839287,4143687735260191443,11285227987367826970958110219864662455098448616,3050435381382128954050454625002,264782796933714012697697003,3773381483992360453135567821548,3525793483219680904740856797934,105504938735,3723878398533872699523302988529,2436545287220325404174139562738,34093060229596624231157,3723878398533872666546276145910,30506893365324092436534244784478969,37340479921271341325051,101210299133,208698694213905068794435156147077815040,25475766248881231423045769121143554,664309614093431890942956027648264696371971,664309614093431890942956027652663548189444,309522350427382521453517574,4090301396164705704361229622024,33507749037381269292302967672216329,110874172170,309521907308831910357998353,37783526084392492178195,37339615005799291263767,302264220284781517201021720,302264220284744117965888281,757337002488601104779951402944563245437344366126209821,18337378265199348238056383733439262,420059349457695,35422054577399292468000,20284727293401215450129747753409318,560817235499815,3837530919917460265,32912918909462147308330,92451174564360253423646162116447784243318319881012,22717497187232710561607077348383542,2505867516882050368063757491002,34388856743289251207996,11151646761348331598317585911633837668342340417,110876400450,111411239747,111413271364,37634726994360536996678,233349397187904783784352585,106578549578,28485069856414278294347,309522350535468912777796428,3327733957856800478182537337677,302259497341767517918272334,2416692307115412004495775013712,86177913681,111950076754,102283254612,302259940045597693493189462,302259054493789160862653271,234558618083362594858605400,37634654943363300268892,367532487355760606463662941,11285227984044594722218991324241753226387299171,3763491271455589190032745700197,27009294301716199447398,27009078087144321031023,3327733957856566284404843780977,37044539281387735948146,4732897037650637067846443307118374406937688189611629517688,32322497081878637583225,20284737199339529108391023922518908,1881890119409975819183727549312,113023687553,3441161381789244290,1111738859932904389488773623357561431374802695657864691491724852979708439363460057,27609263749506825276383490264212756570241182665501180726784866093124426749,691536856150938484958455146578217309707263]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1634680611542597831952991292104000473076975361375771301773068146401490420928977718822235843977460483281483185479836563119064809569533560049553514165567845646806693797385962679613954783959455604434110785192256278416146317170786678270480745647275732436049817152392778403771081314877542617349769216522594234826974659170479769686094049391921348956314638937108748987245306516568747043401180582782755500687697018560887436108759017993314444491919199733361221248075584145518924976139336790745642850583991909908610104952528149572146872413331996901356268663524274395966795767563349747716362775812758760407734467709526993464979074559258259666680693291854338189061027547924386228224706801742900066304528289791517016840099573221617083427361402276359224751639046310555579245161716820902379686775089813199610279794551263135152194501496021422592047149416100709258850382043920023187999360451608113736577541417692258014646874081604676022376970699669121391309883153719042880735186265235303527731760483758783549074084826734658052026364602772704866553247698797939502650007050085382988556814455070334700409140594651298425093170676257135610001977462132399049790258471889771935154377510985934554506577763556682840377584253970192448430577787052617108409660964951539003238439980337660055692903232123010273887235216074322811353726522959460440003497003517935956202032732555458390460456585698874593481082340054751466384543031333125976181290728961965667760176491266476994885470412873634336289652593569566574579147109531590334515603552083823561142534223076873565644756228541561940950395568286575707073833850744816880488034141207910065604596846843227177140676424916149043864130773020721525932263786619455489684336505489867244440728509290319598164694572839881415847484913054712855129274371326330733968655085771308827940592785292099728173832220789749149207649161931438018640082837705173026539555861651073767872270490652055419623575903220115469383437638409735234031088782865196048522600449266157058431567379074134613654106153059381707695783971589726059335142951475219735909868325176815216537613201467004226000269580748551469528601845475469933168889438541723713374490368829198647523743175886469557533754889197694000762176190571481017921971434382000731055054919736066766960719718769556425095387897915190202484200981627132600201221997060464045962189905789188499273344475509174937149594630318635467668309084904527415009506959121942157324503171315966057432619676774477837193144261401726693815418819621439285988447192499388542659459469124553839949410476827548044540020103268373987254135995012586481197966543276788172478769626873598769003766324639832851084144827997387464997826900835998726224350849204437746601109470422833330979398478380579903887356910489382323572128636112020489639715920988995281592287307303255094267490260918854473582495008829882584274503762282231567082386497113973639109692760346889427526638253106509213512351878392262272423571564781720427021041098398997073391542222136298052626611421255665270473636679117532114965988206689649249283901989135260961463837475734013)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3367303305168825683815955045432,36896965337597373914169,30507289554499599320766981722610752,3873559716936424642,560802744474820,4486097646648499397,3525793483219752962342142483654,3377247933536326666019334069448,20771623995149945858724748496477385,3525793483219680904748104555724,30507289556917450959996240072023246,102286269648,302259202175839138057362643,170161387176995478397756489813611289812,4630256836665089237,11285543770063507497969831533237310829042998487,30830500685095894941915053668834520,30505982130228837687531035611110617,103895571674,538817878301915,116241898721,115169991906,3369075193469050083,309521907741522755330186468,2535534551182082530048075472122,37635663859645491682555,301050571450086498612485384,525612465724728,525617834433849,4558128831200369979,302259202175839138057461052,372358007887384040822152510,36306561434251078344002,114096774467,54445708900002750730254217070809183289582840618354,3545602941552330284612256472435,36749283289817326230901,309513495017344054816710010,1399409255779554689429230941960204286827904,3477168186423909761,2535534551182082530048612277636,302264220284761710151933317,3377247929994119442909709016456,112484326793,33669998410690168264532963104169355,249904681062567996982391918669844487564,3260942620773981581,848835325664654,2297839181240643429174569278865,20771693295610087078066965257559452,556420262862237,2971262836539134603908104986014,309522350535433719812595103,20771713134087214172995318522617252,36306507316255201631654,297423793991242611088367015,398071260978600,114094939561,3981525156077116842,3367343199720872966578720349611,290176290326257328072138156,27585225975720745908779084602285485,4558058453864947119,309521760131561170316041649,19473411068359431344913098601668020,110874041781,112484982198,279289906678977981116521912,308312833230977064569085369,308312833230972658197929402,28884617533862893219297084610583999,36305462417371856412096,135413860265539705246784961,398071261109698,547623098326467,57260711428554146192836,420058275716549,10385792149421420763507960182349258,3098698659208011211,305893211082438744531443148,424462761401805,20528175640647991043404181798165977,305894539626554149828206044,20771693282308508843661393048378848,23041728543638316726492927288286689,13203435082390792851375294402663655906135383524,170161711675737259902396982686874738151,297428516916231213524131305,2535609513881102505116381748721,309522350427380325113798131,96378527220,3060334074553449714211733904885,80427868042682279378929997840485326329,28485033805616556908031]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 51595630928040013154393565762667307801280055528065820087429917295980550697015114398684179700346561410539158881676087132269782641220203850039584138137045701233037616619166287798046997016052175723558521299415993900031519857860091023147498084976791268367967358950087688519154281962395668651587889720430746910588474210809576531072823333277004425817645622865648551366245885232633684319286496891560115282864505295291517108163592457496955352086487462100290239637841868713549474240329447292696294297049417280305734781848691536802929980623437696497223505338939561941566993544758911822983189049244119209656824496966702972519355120192354386321029303423379778840866832897404449302411362464005412790741656399808367460208305288734041361187272043680270653576747936213151546329305511823564469373943868656815733083026191967049335540641453758165553139141576914826123051038000864681947060243584121225918517004964259072075770030301080869431968369825312750007653366005286752163161113963980112192976328309602241302604951470185682853027126830619565225904803737116822420539196908887088110169582490981752294962875866738592209983580933963041375707974201869256242503107217856054852604641677637443058389053050591548232116152901119820500957301101538647244867044084656726737720757108855670602577507602339023255533662499583476995769095602916897990205257550896917551685724190683962561791263869683721282461571614912846060469568108582738602364068271282869249199033554800541630139513148778443390439709709002445606392724720201425497274961102949962401222554299505057670076582687807423371050439303469826422681656821133607987783619577112691351497151506791786077881297667026707300818694334543626047476851877463482238640599492630564395636203003721978713388779624287603660912383407984148448627731797800603286832346780121232498791364906183561769036337066849881354336691931856688324348974515963390545152702341957910457159956796917963947684464929692717154293080930156949677342651176126892735013587157136247706950260021916180252899394177151486532104456492641515364406443807970960564340600465185955782909045047539500155556691601231977815188278111233013561919999698563014958049235131658507154066454442902182788766862090965719086574052323685186060175254279037814422916196869391391612798391041976283700103342453233854577284558556323188122396927575758175479896690232382325140281868183763282574792381273725723909761387351049921075317603237416562712770894957379015174734208384035456524219150902315109603895415531416139259265158933526026524955334808540692953442437933807780642073776969771163485566306062990452484244873456111191562343820369638113125445649449194426228680045443622621565200385324545151389455361595421717321801241502731463419503843360654908868309532932689116735095875698307033151982748576826800995115370266120100565076616752208429823256428997669005810749600192783229206423702944881751783545411590842794870797236638810807660426209034604986643230203120942189562480758992840815813534745837933802987498118304080167743003415097794681912500954105120116964642194325024059359656072260397610856207330928650922641567530117415676558774589378187555651679778008304281148904657822821257213)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [106577567233,39993838276458336886275,11062476457633725568531734333339169936258506248,2198811229291259181352921931275,57997752392816078757388,309522645737406291200908816,309522350427345136446742034,29045579300823467150449069700455955,4880227568588776957511090839374247264021565921641328838239166704786978,79795893108940175497633318,653698837713994273445478800936,680641836449023830330331105963424449437287,28042438110221288939114,138852424307416091686548127681707782687872734076525,3367348039703904180576147086959,30830530399284500837716260341849712,2069045076553934177708341282968848282066550,58588048203174784409208,138851130853304876067664985190708998649013546688124,37783526016220892438143,2535609512847130060672430939780,23042055359808688066885500657081989,3545602941995106187784695783046,1949307559597129923700308479763719740759694,3525793483219752968948070620815,862029465198224,30830530399284500837716260341849815,85639798504,628659075063932767359349443178804503524658025533393221533213597429,2476109802223759511187971022584,3545613823950796195718042427130,204716771243082480899962564120666578685,2535609505025602478228135157531,3723869935315031414004725882653,76338335997112201611591467083679845979102398850159824470941495,138853539361006248273053826253712499190493827964734,6081397320215250450723496949419714406755933005957805940670,282916241343917505790713791,3733767402735228284338795323328,420060960071617,3585360887933799914052468940738,264782796933714012693471171,20771693254502477122755375505088458,2505892902848324621792047931342,37931063907024174620625,170161711170597271531782439770377953234,101210365908,20771406056040140319321290149994455,3723878398533908723922275442648,170161711735139033661652505464700411869,20771406056040140319319091126738913,1393964742534258987936692394651049270190057,110875221994,81092319711976897402439021695725084654,1393964740424858685848497631381590712786927,92448052258607230181240292075427627680062658813939,11285543770066184865222389561137617309216448500,3060318349957280364977865236470,105505988599,70525616890716836489732219644941640524434829352956,309517922289964942516789245,111409930238,389273023881215]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 29645009201994672916343610396443357392763528482609453519728356320003560528850313217770896836882336987243492853421867495949862548970729462739665558824594161236803865725110882070447325709735380294281417823923832724748821840281178548860660790498305970088565453445263715436739492450889818168367799531762888898453898151409688750857402297454579620318307131407715343956061284716186320213514688103587798652738790504429649210587347566258140255078085268257931566390869047451203949991561619447537949541025038509751757653668269934758965823939470647201127181334849724034518743993394506164947967977752644882026586683414828304079556830325137399779088318045673190492278881090622985214647062917589180801493224618561498982661672933255995655476786305840004162749731940729700799900325280297899690381304314251647245542424525282464490841419894710192515060863713628360259799720304157439637100898028068521990355807775899748417642094167393680085806464441637476049539189200650492209498759982582837348301661820845061216620957365024839843880587481791347917619796907544371290367718005154576143009344246807907276557868250628767439691471092554843665833707238971410735757005890692854899262536776932429527445479299099462012328171007725465851557870685579962460481465867688374298430886247900470912596837132430309965260400332747385942823228878753577391319874709068023906728250776621868443192097963556364835376672085229655477553148243373958476571841920493666508164261819852979003167536435726484589077169331787431263106903008825544897880555719018093928366913730803808394582264034408241426500340164189501979184840875136955230908908136895607999426690313744044776484516601951685892419318819911712327322458933629330232519665057820362622992914181065517073601384309540495542764491328723640455566320733819738141550413747981652356562045369692314223801380462569210320522553651613850068056120890979804977529642129688955104049356064161101827695907115660658006797374671585412173492510091488569662263809629573379426802917716850726545518211715676127607393032244978930542278589702089049701713316195535078033860058847036327914834445793732281379327654430235322507019058049717541035219052451346152244028259966710560914605280642611278939035701235463061495896928471134614408268167426260563914989109201009717371268086868135423756139086270878669420057782438294586530594389288491491220834371210137473261918888300042061844619251747631936442825671449013054497588379058066109359745989387167171324764691369138006211486910798144856946913173924919375238180352440435055446916376923076591984726373471365037622237905790543384240225787724962651523070256806375479644637002750108252187753138473976017532645133013188980030113689692311327013027237006930996530105485393487302367385958658300191261328437333873785399943820747554302854695437960587050234299409258010054356014321890704888146647680411578862545997329067418710324343546612399932644773261078642661794456112153068664399066215983077981148982185842953094729210758031704612642325798642867651902)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535534551182082501458357329920,4161697735454433281,3410841383725323569888116907498597186884002026400636626000816349552658,9087470332275108326302838331416597,9087519874057114649233279112323096,305886717540351599906889754,3819318589715685403,309522350535418326652198944,3733774664850516185190281846818,112486948991,3763604910925408868345191473280,9087470327435567746765828206796929,5709671416650001083388925663251722262526173351,9087579295179885899371973786411177,3733781919438559667069225148586,696981374102832885620882680437318565535918,30830530399284500837738250574930129,1677039790023193112828861987516553131499732,37634835091749662826754,115708174595,3369068596664082693,30830500677841159126293611994325255,30830500685095894923902849618714888,30830500677841011570355420827918601,6081397320215250450723496949419714406756329324925648871696,2525699947904505646831986745617,297430878405752606573142291,525614076338452,658865096222726593342039800743729032372503,6081505074905967106805117718063891124972994964686918885704,112486359369,28485069869609223135562,3477185776999670091,3733767402735228284338795848012,1137534238570651316133666465082619741570524432464519507,309522645611279106643566933,742358071315338189785583123708461231293448853266342276,525611391984005,309522645611279106643829128,143572851294920413806687008161421500810,696982703249669319144240344297030652993933,85080896392779477768539481639159112079,309522645737445866371555730,421299992220605978358664739625817849536281142278567045044813603234,295005647204097173703238051,15879459168676624240752039384354393350372499879,1109316390876112628080234275240,306633840647548953882321945183695182925072279731043796795066028946431208704788346070525125643420891803318309738160625,1727590539507455030188676660944095712969815582007564511063465383261838841216067624778861978111]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5449308819502835170834916847747607556648375999079487060890703654015216472168296816038290115275478580440314341336955225548644152996968560901904407167587828259079647198083749575796850317144041313813856362219447236381993674464489840698038344714848777931584747113368022930866194437861596365829362489655277969122952011281061442861679257765865174954253674601088102714226443713581181169874733968017009011046007052437743154186451216371842563443970321669064117134882808477492958642884387373117083340742462987639905069592924974716189558605942815309610335608316142332950156733297732560040042622404289861057781527832313675658177096401952095358697199181377782944944826809758451981942882933576954636226203692682130081650249583874607148922455903947956853791420794445925639846954277701492771779570400376400260680965134839685890553598686530426743377382610548941500624582011045416470839146525671387125109579576127690144082516089338124934637993964234570711701494994083572386155731959795297433774066787705599881714302712056637260290298360030606824594610655226486282470153076007947509313108832054944448733698523231285838557941102484053937365844094126307231132488979271659574737668430451850859716939400423199053230883288636865485549112196454540015408477393043147973710406970080708926371689238740761218127019222530909631632375678473135458200456910070677257208039046587791495965910159335169356490687169061419431633625582120483678044419984191792640067632817350958663038527280865529562315219727547852654805491057705053184258760742881220824550533605006188520242535579764550179355313103111640749057047166940411291140132666301241384819889389509770079493541038935507229627607052816528138290156284753405398489236369384419558854722769284992096639459187778111998777327325705510334870040385603536142465581066630579343477940796195280173305441484784756832237424559120397390412922212788775571645704842608646878432184729551358207818226910204782822534298623413800068538591783806339410104525151955017147304682627049941523841385075974389207376318753049527562864357995257313775501357572225808324470182615233226489843783115201168583244761251523054096712096641301176192840334383298398749550087059733092677915753955643164585823874094092152435972045593478159799506947408653585190373586396095897286120039798940708804628677784734957519092396082228091952722505615594235587706572572653991011400775040010853947085969569672568772661718914459261008705136790419855496592803661426975552199733503412007930852023150477739795222057996512871226379503269053349163162756545748821284435320010543430831732684724869651971326010784887396271136881095323829476477289972085258620802120349431765294716399184513864526655549620128430292472546134284108308368919422902188771779233689634023695097028334567449826175158429572193897674360933915241215509360477533896924568893940202491650727611278296213299856777296608248149863693046009217068962129079135109849)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3595125380450553594401579934276,11419359170842677622530392099372859912532763260,6277859095046013363741508999081319415199704062854213575329,309513052259448690256651155,757359291236189295330070266528153352322530135451280283,280497946928769688545797020,6204263368564036841179353961146127831530021601350020670422,691534861903029220467111759399973951251415,163514516882745764719829533313758602202,32765291012639431533532,28042438072833595483101,416351424992865297370651889753759693335770559286782908855053362158,27451980106500565476336,35126762484450406376434,3350957415630349299,50824835122691285283626588200464978468274409206182579299853311]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 280060537079919898927210104971233029492769599496651055166819280310307233868546020467456448568813566991102164846871972562838173925280036176426785899019837859902918297793440674775957322973736426397588121578814159190299687511195584228146438401969979359005059013993313276725478601519898154313159648260877712480021406233377214905171480195988245406829933244946037308857819761347541559273256589645177192477600357411275833918446781664454010325781947370730523957036329570778243494936931424108458426641587796932945655005406223178870647886991736967830210234222990283425291156646721829459771368959729644996429598371215915250775949139052710567939922283872930476306996084826589063025452286555902171367901621656148679192891702528012749649072520963903811130631465748144149062347635579651538752186003760251087090068017073033876883241410562806592260373138625292099884639698096292771784447347093606972601284169575399924613149222022052484636965143035565440692454481547479520241395825178748667541756267991066189654055857630370405651671106843129306445885773424465479537693744074297487835866337377399100244117405368029121135190413608715435403609637631042733979895798728495760029216357097516236021277857898777401101737037536481252754219738993344726498904064810210136872770765194275716973183367096630961660564662813513661367475486481734328515872485317446073837160938702853003089977970654898885058255965760560105376553886562121725224911103250944549948503324520488905985255157206127084163441111242910248325445925500571435289130922735506812825185284763986199913013524417114892537197459889607707022957519771339163690984975336779665459937124458852890358096275646059861073041843673587087478781432450159048684990180791816053740440196765812959873431037742693657063005976774574438780893843872299263985711815063760807821230459108179094999717017388500865864296280621409317956661516982395829180529185849399877531695709849218905256178508687797658577690538310227785950415252235351297523706396222010932054209359308149319557076113146626482519131817304874381450615821452482843176358130220913367784952966313000793161466814609938565402340260570914796552995496294115876982352356512079789095123866448046895606156393201050950842604941900859735815540020298319253884813680933960849583916346704035438573566187160630983304599765042923461347143466213595132600952812058418834610994452068424569639295416457189220503895690980927955288304261487767227973428533702505268708986038115069972874641747523225151060561708369646036477235229953194050504529121728423425337610176429185376511336738993601289808274719852398274736128748706942253152675137005009426680429318655918964856463126883110078502409097839609446188994177436851564963650962979242419232626705392964991760137648312635500446072736352933103494556595863148347019238524)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [113023493150,99600933919,3436669055422024919214492034080,33507749037381269292298569625707554,280497946748621297888273562,309522645683396065987634333,757337003157786814882969000125091612856698948975240532,305890849899091750149596501,28072063234584859884795290085926230,2756530658900354393,2525703566121648261446986212744,4558128830395032970,35274444596012597585302,1393966071762383539171636448346971627824538,20771663547568311732479262788134325,309513494981306463583970755,757337003157677924525554299816783332982320783147574734,5442040693537694842475675139881341223655581136,30019174585553181871258062949000658,3367459260879326734260854466003,6204119697107080522541418227001931689280220652941739992555,20771693258129254581605860367640047,1393966072005901155444564480752176604128762,3724005335744968292979558852091,766340221562929126295027119435764368102252982579209727]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 27560876634572951669796861125222171234030031640553663751912072943097421113625910037340124541439762616518346958039087960653073274820726106949266894049377981163623196788322989595477118061792001332633425038546312051696802031246098936455642481931937372052341342364249802454741868426954193442177457649002315431704469537137647797701366875063728925153215852607777687395676408843472982749694987755785912660954709751631241201127154260960078216591725077331437134763696063654213980731497364874138551379383353791306162242425602792226151081157964254698435356923506224903168400672832510430310747736343979178198051028631182286239267754779732012290807262555517126629820895810495955876143085321520712908366226815620428202299312887320320858802973828447554172070602940007986512895728578428398082927353863476343735016717599362669935353621512291871762759125365189465682785595313321686388132383908880097286060208623958914716248207839396534080108130187286786635414540535657824394039432323239836144991780382755262695908105259965663678054480724016052549815844963394825888888250542161678922446823118006813126701205326383441232298095327459574935734874258893399974832659961723437037758449235672336258545612256547707092859545623418423603093650861806965173061884579935468048979019932410944241376758613745221053739281689174513285699073857887668600027645896900054151675462530372805714204665826124310544687707920284176294285191142797148243475026452789759842100071104550692745896201736484173564915770787496828939060445649350048126108359066102592628675189809006207074166672807967669230050364034702475611696386340047861736557628615789931487712591944281000999261856039392374541808169038950668277814522155845750906474738966400774771999883696395671712314750709023326377405258085337780257610827933616471178740520939935006518469142806803986525203658507263964585682683292573909850640200686053952860286707550761031840277315973473970767098674284501393376385047638650304783618623782375255497870771805980993623698785472554246642272367629693069413103574358881640936219747674163483557771051613946133551564656541658097373074896137786002079492560801679098014140511146804463911586326002947694591644997415003104102616196620906040629095891443718281728936177311168301677402741846312280837006303950980200495933268208001710073160871410233956743345767857853114713010851072500582399685792226207006548251414509840729067310184947347433791525591921044953197261522666602372902103770681821942880002531456035888051720109594154932967384946770049536904346680415683927840609487839942984935538382043013688317864968005849672862578126006857226492210422803506735463528560259719673958459888768349721345694949230027806110943465924851253837708817066955608277482633053815150135788417280316719114061730581694040321350606813991648312277814180793395538107562844217090639630793001070408334639317752200505502015954373495146070835464493)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [757338830213266662689215414940495324360254952395679250,309522645683396070820259348,4558172851124184604,297430878405752597983208989,2436553755013400604274502837791,114096973344,92448364643264583258396250040319668946279836067414,3332778084201670233,309513495017344050518042202,29045609021056702000208238735566427,44215688104092760496678749343361496799707040720478,5397422868256738511929983410149545717218879072,170161711735139033661652514264283620961,1393966071762383539171636484377970086585956,93547479530516037246098150981759872784423457760872,37487819673485448160987,28073360749284775701188080749586167,309513052259431098070607608,4485992062123255546,24339961183164980600140794237691643,27747594231172838625596443376527101,170159115022168004117679893565305268138,10571217535711613232226671293567623040297215915,506866227803490150495179483233256235618815085815001372983714293680,757359659243108339553896288212237943540667340305639356,4485992089235236797,27747505066844438047993996780545983,92451129984669861243243831891257913197179513513921,3763492480381408776066027923394,36896965337597374441412,34536448719079703422918,30019174585550968207919423057209288,30019174585551263409874401182164937,309521907741557939702278090,279289906697023172663093195,19960188889175517412317796097075150,29370187000672274981851935727331280,20528264794089861336606986535086038,1377628530141623046359987968086470217934841,20528264794092665385821379533711359]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 18515481030051384524070453158288590495432946361855090202878020718451127270527391778395517517414523484672689091329232832103569106137616891967883229982798353594132747561236269748625391879072271482315538831884090412419441702871576116092069471780434635652527253426312594068345517094247332519937183632192342768228561672035421440303749590072016813787326190119975822694460215379194918069737086546590968860275677520019390586885741971836880800123974712123275458044821737038163554929428602365953872064008256228035582975905979517478835735824061179325455295308447379773091030296095629990927411263390506754077467042233229855064070659001260731325464303355835057341118642945057051131318725164263829710444816787066630546889844684681919777489309564585999327206234824044662228612692008916674938849896271668737484791105410759422380477695545828997288891439759058819937920370183661080750204728097774973490322882762501536559287670628242927957931796478086699468246285453697844534637341714200076336154525973533005329933501328465509263901396917620196371692714216452114233686552756730233154601240996034744949511726061831054298405258385548513829011128835075689243029909581738347684682821606542744949490392651041474918670164314516168514608570964336812441804915838969414427838300203584492755975611223355047367337733599286919192351990295810702648300058750315957968699794242741160605686372101382655603471491184332414661750219872967032881614236246658480627158777393439237284702428509271923053620446130219868065990372403494640959401428127171086940972370936279000547596660204644248570781906809519157702767314759205714488654526338942997090052675025516360586648674448393753844707716155967811858363757808819034582839995901079224901205354959784896749402797380417396040478316551333551453761840131793842664663525579611215513125690326927020887856934189316810631924207897243806447619425645817169003170512898894088997665354992350204520181232770789429568026913976726589490721263237847993512195968085594454254737842365941215688537288937573073644150638779916185602306876516375492406532985185109452435700295269362588773797252231381665707347853427841809691219132624192519448633974683200543613680296005521005394497781629732947619320904421286586806064873492240078102688600831865406212590862035697379162985112527088904881499836867267633727995621847003930500332675416499651295174555039680270593642407809964239353660912980668999557397353175594108572308305270859760586421369860619982738580876151015444319751843439702740273921543882250072894377517669317640723133982769852166813928448811048994100653369566528788620303632586056276781787418989906172726197475867978627365282991768195723825159523227603540583265039469427005393552171739622810773945745152964611420513324207598732429964583434698114218242350769369414077341088945485439141174234669334903044321854231175997104561540315121234347144361560899129804801371345486623983278019077531842939292162158336637362894816653)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [110339467265,3693398148512557061,102285617160,2436545286334863663240039082095,166173459780891847896168860593630816369,240610632945336339685722003587032590451,93181881091957907836548401858182792016517165885652,302263924956694953518246157,409777240414903744970875568293074849054011585074165744543093139842,68086389986933726063482633126135369264307544927168188623544157933450742844543352667169393702144485872,188998373039750910174087325186869493336421723507106385612354136612380547703203768260536831]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 74670949190343589249988869308511783028785655847644340233944293041885694737280990338098872944954961099180136000652056504052310924828574633910003890155119664553166532244850324355107204245737387300464385702520803415727466063437388250803599399028259376359049394688921902126051791417321471281766920827360246611452476129364366998385205910866856168119428702191902796714117663858911852722542744100084954596637323360711594927012996105034072592489802372659594954019085867487943578685862110937329160869039052776497386495294188781316982947092039317791384820264004501249423463906931675489483456190001703422025081712007791475254340985151132811314044801380865700571936939650174790588183399529791334609876374833178398401663123774169239343738764932799392242994364179686065456609165358646805791071469655785207869804705505869379329423678990792958393845174596865054861913495741635095464564641690127326754605388970752413036303471095531860740483292255006079494527400680953739025316534775043311191320980175484760193180749174618707694367489766153214752670249930827381856316926647410726465754509823486343119429771242407309594652696897611783489604924719816875555361440086299403392662849622665701368418881748164372021105602245246143650818885009433139791914836044253835343234124896210637181807071989018933798698743245235815337352863864666415908590744979033485889371118794640825848669841769850267841052834046147084609684688352915573724651846139317129234735762543400786280894081928724964350947176685871422508537417042347009145755676745086683575823301878046075907722916806842521700269396632917064008518884102275537925750799471578784676399368808985507710104926854478954792393292172426842914029766210024047584220272587700059452423870005766686409072038969624233954455898506672818376537801124841024450531933401405314101183774888762289822370151105785775997350529343762985581134823060116711499283413104439883045003356448485045426511060276825121777942169298415764168179075175845247820397732305892789538754495407047270006857324410740008876932991592325296667426732872776157019439704107896579966013741913286223639696526358703998871100145433503077990150712466323369161261129900179263828918786289155448413946159408750303469124751186252227604847532252952081798038410374521242527506945041152115686565919559653334601852558047612385636128441988968565915076625618934412335326915597108030263071306445169149017529008333116025200938389086498770725374934651633432619837704838690338986173323332693765511256089426542532055695809828332463840905198222730093314778163800005863622444088543679232550452718965391027476170877475183535368092220690452778087278245714028189628546820687336699045938239747310289281643254136309805432706321410278958178770133035105655620086574470116389502216903528999951841519892131451893806365553356153382805477)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [50020385267490828623768505740798283840714212766147004064508455,27585552836625947547624596363455018,10466981253694809837531898367781421,308312390509119294735067697,3945494161643088524,3945617310974356194,20203577804419337457391968167668607,50020385267490828623768511723054491056614390863256649005444084,2377131424497985585094594014198,2505891698496847120299053788158,2476109802223759500195539692543]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7670831835987141007237579330096922963103159360200342931342996218652611272547489531803370915809046114855237750115567868543710391957680165691615838207763225366856841677150231390772055790323520466002705060024410620701411738054497856008882799430015745252064402472485183249994229963072859751547750703328970319188866740734215582190981619496758954531364884726356741302676935073131310290650002488067299448258322615792906079610023608037449563024499565919104007227449372747265186300945643619907742619851258864797145340609570631037237124912339702467138686017830474987766509124232016315083987553766946149962114399170245166206577629455410668437921328788606366033939386582362865267159501424797198722792056089469624880033868379045245619296132998198515051059201776012061226348402012013501511470484459933240681997345148317522697873683730524199506622478473762673044780476579636458704942802660357873639177397339754510381925155698143304362183173242009210010698352354087830290399582537786133568083349126224898795711503955309998873374701637691451461853959005442102808196521484481983286382180286768651750765668177409241599709209090983703599416872537585597357442356829746980864795625479999662563677836359710905981132067957349550799877986749099687808179684121393736885715164551491889046850047520472282786105381831282291375196197402289505352840073853948283089994575240911302848424958617668752425554177500545309681787532256776970350244809887045345376382680315270103230282360107720998032957424544947983788964332401638709630975380273597379103833074762996001576107207819489553277875050936969917355031059070177832559317178379279409400057355775388079947505012446976894304104015390023317008769401383924160414009673544436342546926299862772532996008863330355758172173237954548900004015391587746650590996789621291643113788893526211887530854619899214677306696144157343690267898906173430693496666281032329294015462567460057115331760234540841255746328455500856050618192727853303356903135481804167281983028153453104190214626009614770724731166700269743509803423129003093351042477527645050296219222822652970735970830078477453161730671770411361479477840005082001213610121415251850628335826903261461913904026394646882227216878829480577174115235406928632291817296111514398034155665915109644189138570073337849569885543296836300685580558329680858635035165331277860881825635618598211219642994790680015097374475902097104177505458645023997567396865192049803134047896905318437332250262747612481490160296837801810072990102517094752609739050906245633980790184831915079562702928819550302752616416453547518669056423903010379076021522103047271677225394064520501628972165877815694196452719666968640289358029883199560676797223339979605222134257174629427282648948834950275138288430767239537367620441770673103515950048587093232808459812806371552602110480105421)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [302259202175828147773615104,477228047838211,3387186512698982193708495612944,20609404308220521720150790431386666,631625224633317973171051116414002421967917,5174273840196140836223299506832253498824469550,2466199026878494892778963315764,37635916100797646777404,170161711735169264629589194559416740927,6106004060973001540987366423437290507899305866581232233629,2476175090564203125058901191844,29370187000672274981851931969137830,30830530401702795198825277953584296,3525799529029460675010841685162,27585315147302701476153288563502259,3801394362704342196,302809199885406475345838662064052605589153992790807438546070056156,760352814284418429838828994917528240469971541531176158,3723878398533872666537954618591,37783490022612003597536,498099428380107634907983088,2535534551182082391479542328564,377182886458144953842547213355093336465102384321703179,3585207351550533532157883100429,3060474308767771258685194939665,93182014901839714193312499712472376705432207404477,3426731681347419504913536691646,112912420842963814434476379486744423626535647227340,82361852633354608207477891631497515915151510879079251372846558,34125671748084034088946669774807454001671302305976868801739048665882734061,4594197233455541742,334751044605984371628579474334739266025322103321299542155009557404320316075519]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 676186516402112476583551177109216000386081779064759957691269750829042193689717634433659299250878192748196269358736723158969065428164956662777595371100153662198794444546405115507879899423754001295974901654406308210968421733165411472648344736833728730722599371336294131010763901628387485690242019903591468669581619802777222824893403200062909045593443573941770300317538542794889600507053830155405812530113483048794701915561894231607918105213932161834720795408662128695010899995687582024355557789125262707731025880729435825579699968093524013321292375854632256838391687103431396928560771353293047023076358485483356447916585725389846420725777631352353904203855772274381442969306866448026070981470668846619516678082039728591518766432229649355988160170496812418677244544970806033489924633329570206580389256647173209036399230917395994820500657979250283644700565082192446755079097400952024962815843851318680310383665807310391736321261734144438095718796431153113413773007575989379712921049493843955871851939897042399066326209992242991697762393575944018002483089733766494185657120332151384467649691948133213983801230476489539329839100147544124647342006249191936932657627849068044249473116349104601692065637918689675555708344288230816675692738335325186644439079826038479380168828124925106860949589600054466253127993334705637355390189394894456330643759146297931925052977628494189927973508488119598076767646540683481113437493729734180052460760562781778450746409261209486879499087820565160790987728191994681166466334489962726029921096801302047320452690663066169304540657812696454311444834963440596328873197287130784048249145454011972481002824329034561925846968921411400750766327255344181941875347131287671565754828306529195522445895981431110740624069465487758364095256080696490233599065649597456516320882392534665758290398522844542104769942740427738181343305390052393690142136230076075762065080484926147384315878977709159607049562808133228938377246257609414020161751591668288240757174444070260396580256224369982560187575397064308251333326979894051646540948802741184924787843251620465266083445475144379263508700389276098472604249929550605883724939978642894104991653312360779753967601937343134242460227025098608251718091199234677001014230215401255881968632966883126143415308582147750544493743028079281176903474461374292014754409318680707750173813773766655136741587386485282746971764989316885655622282375599750657880820566848851375496064625238726973594790771586550184101960138381742461975037501233741146209637326907696044980920966486673256113336156551117850905870536146978873700541128644138228746306517236866306813664380559977490200291100818486217568327460486052783884201959157517130565254176014370085372082280816688120292008690770973537439047775769027062718961802833597441141079548326487824769984885221083106471627542872535763066360573838952593364478975028225207189696)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [309522350535363323956407818,170160656782407118145964350968360611531,4149722516869668241446404435660,664308284378747433824690901242211894177488,1290431828089796526255826673056034999021397,11374757642554504730250262166387109262280011771,170161387157183600294718246836476063743]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 535883396634266712027822285992323165872644035882299159865997267224673123459606600494551569293927218042324179336961275872044312296375484335351658746617307721139232962237722288723153704293455458399973486809795362195512391259286992570299064158491032794942676017212664485141409841644548452529036066105255619465719070372703575714085738435339452854382209775100084943430250166117484274147498822602040824113074158382498197017143543407139443773635774115526832827725930792209183528836197914173335821650716405497021876603315799578514481696732877805373914811130235315672952781316441049729497842186429803072560190032863462699246351089084678090985019019308499297355838046910393230445958856461817970980386498278884791938043716587443694884016611739015934365235922766731223616298214454823150072004642301803702087825345709979063486265207339276820885020433274262543147999459158309096428905138331367245464713988236299516530125740870765981900783687942130124715887045053990850886292445927140423525560937333693741548057552369022917917216821765273392978506810960133612331704053268850445837083007076358252986248868852461807723112307329861522807270502473723641303238756975694345280424141896588245917718655864968439396043939705333140369229120136487587941696371293396995072953330179594128960935809977455235595889926147664721826344264130648169172929253131702809949463101496579859532427188077019727137660848498786982046141063081106772808131999996845357104524446403170995492720242268851297924527673923269152209447111410748216310397361448932653552705146039757372401571100519665327481146608847141383244443483188460973459885687155181997796238753010616735103618468530268336404203878239857505637949701679232316153728613693834039808874423384836381337075274349535124257723393292062798695820991049698884563496227838495837523669128893034552795305300731988178815580443674750380039779877822936394292825810082156270083578604188638776562719242383046613463776921319215635621780067707489670279201151634729578523749822044272867245621387134857292686214146459623277661286920173723942904860572578375708084607672931638815975008232262045081517446336899973258838143036720396280624304195225211944724977068570389175866632940597764397725631217248306724899115013514759919545043804342159438776740920192080598971811848714934058902451926789742089477525378416699014233603583617470967733263250110641011166208372381557729378795195158711005184509982419461491542627746239908201562264020883861278268717490022503202553926444781045932428412323884659609650454991429216289607834992268451113050798740565964217052374071881083224475936704368215895847470014375297054375123414492564553653337864456771108680879466487920460863147812284761236462300294247435081145678723777458206041991114992410557287135296)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [36750238127716932399111,29045668442178144994629058490052647,4486062439456846044,36749823435862002282742,547623095972116,93547390322061475664333451751479434898162773307683,10385792154261699374935314304479547,51428221706615112457852239035563870523528146704904069177061736,119644475582395914959128016358909784437,1328608593064991703392811674775628544553340,51428221706615112457830450330256964182539507499571953768772079,24989127079767249437564921353515505,279289906678977982727238130,170159277281444832740711441588470657527,18661074728735267142272000267301371,57053166941454461617187655709821385119335570395175063315427839]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 78937881854768023542695854193698480944684403417412424359325168603950580261624766029674248212511577215364575920437667440200775387082735505544701737201967929835836427853837378836606060761614797323333964113426416226818644308385195019251914689629043606770033838710170943657042000837979302170055028491444945501679618385733723081792558588366689823936465525513644641375774451978355962823180050047038821171962339060105373547603311657109412821835912253270857917789333379317505015339504909651124872586141178134626215095582180871492769614017755746338617141855102276423976997341515317688956130102196343499354350555774617451610061385556080460011397239950182768362433195233395965463388182230526950162114150001488827678533392485495721549249743837680565378586289672335403240006997121532671715786698092718634262953734306079417336049403889608895060494477596479166796345341334670232309501096246437343629719636201723743638398885187292894071066400128014706644196927603598884551631599431852855380510373378017632686280409968664084429928957548937837345711379198267062161043065787006977114709375605755759329277692755492524737737640864935295581651552260334396277123564406843220178215534494438250056310999273459320716225282695589133143124638102425928760164415240406534621467870099155463573875763385762363076845390901354272492930090723256050244468419323926820441460486275719656996747856493050431326977877500204342049093969406066125055264472375033561139165110263515883467897085473566059743462212209873042470634016324096689823351079612007861341843800857359455135916585823516831136491423553381804363356621273030657438052764466566165619537169321027141805111047558462010974203554749602628056777586573332481966827050960539559246999658905225640332075437499498177518385261098045792754766381777610584142778831767490734556256842711625479662303002348440289265878206975407192179358862715008583484295198416096327666881137790676326578412728310623415692555861021050495231244399906740377584604580499090628290495927473146899782759149527405668780798763568885693115765200064175265777567252864387085282649776602217549989246682831605031792127332133348638811170226869337862017934201438679775624518161248514249742427343676188993377273241183433464138618480976715684049693694952631445654241063970587057196374500481766613804212515727790236088823354750432712898444618556347707618594839850778052303866645772729842631140424362799507053347772829518482229930050244679598828191776035256566766670191558616193565018474740329982608440074777974553885659889062555214954096651971358983316680158038811593852036452767611981892423353954244682155669020550994814336588545093251132946792139990175744028447529957194474526218911901913060222655599285044837534808966784417129187773552436978541741177349060374301345079316081979996773755966339638832633928452540990507514897962945475893681951716934336)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3477185772704248581,37783490024808610935563,2476109802223759500195539104571,110875095943,3723869935610143290387059749835,11419359132951565976533333602932405985291973594,24989077562165678022353925388547035,3603317359603594204,8207545457616699517648825474011902729291707360,84415389671724999216816616271646438369,11285227961442526081061777835975360744440902628,92448587672494638262656243887422371232619558777832,23192937091286699701730427004666911064228339871431013469806859476649295487629218198521,1227286143421472692884299282628970688660343642032878591]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 91732965864003740880738415915487168204026663463207720794813798694767813848683072405623908165995885500837353787589040876916653787639542344884438853011454180073792967776905840273432270328831059139199772600023799568019995288943341047893674327201223257215042714537094667378947281603820118056075638258449773661141522455492696566958942848536501987123905795127063627567402280110626220443256760256900446980378802842821315004242876927069290244887352328167923615350335059893793028172200288947183257074036157442508453783801441481589573453654631925641613108100095871370093512443018100197597272175071852602665360908933802139729597161570815514322850484886283397312306243260284837335783732370072696021389175533639628827749850090487597514645765045075269697598659063738721623458775317980766614164180737040348795305454383582126220576548173914315569409710386521013935369975434596834036971906969356492090740118799108935900489952083725639239587601909276693718112718864212216977485389997079736472223507191049543985362934282379127855844776138394864593999721690907154089264852409219486234742027760220661018522343555172118662718932528532644299277283007612078777543657716272193330630880259968103902851752253066288934172284742288729095473746173815070368528166949093377489806459219329393339881597964518811352454529171316553023015888025793986213947121041691645790793800877011638168986865254635858836538814860405810567435639499052864437655712434578946835588402038828852410802419483291159528282306677021405990013686899343898286726100518624972779488421879186590803239561294595590445133972171205199523944945587584192353198311367978632143045204110092141390931298466960527657327035218575603795958567097090247706994930468526169638547612460862646583858687321011629387016554045740656934336742386654771363748829083581490421505081081148910462153312496192443770758223396695775259831033356308029522700297864730919477860960748057975096407709212893300975474865733647060393066534610931380070804166326363870357076107978628796447714242286771201889655200212721521323194460883895508219750682226618168117559720087265380303332714665733156655008709055940569154478738097406222554554447895322259750334009215248407022585696009519979623101351508990621799450283469341906680269076230746455116769747138400371521565705865600817280148817436231557124564530056537946450170666577783065550605667097623027807019773063815608989409080709114664901706644648812754820831214970184065414274677631018896663706083524000079022267481029482759375781302868920258179957389467243343687595257508243610479359239894791878713580686604462628907099668224237941747732926663281965811026559519027204596541171634182956877806764523039320643691654811472628185728681645079309676626533807773885995607270255243424622067924677342326230440405663321921798323073875662846970625702765407179381153)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [255111390304730586752529462,19797810805165366242174784928134253,11285227961441714725239581380156637304000001221,92448587569050795968188879832235479272641048524049,27941464283107603016375623464077002729389589509070252391223824332702233898,166171187616185033736987177361410176299,285334240503034159461446956,980116243991441149117552170635873271854383,10385792154261699374933114744649009,757349060947697332663756477659224485783830183849932208,757338828473438282072557089403866188849767841503557056,11151423515510082162559347392507469302351181260,112546911302440966416408971700533949137616666277336,4196660942106387303156176478764339047722705440609744577491063072010573552180569939165323449894610654151686050550849123839]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2928332003573457945585775792788629882040908779328308574332440237618805444825032299128368592827557827368883179900681695557368750141666946933902614692165826910211638087735115544989057460058701626477617432497679450240059033375770258148203544529862681703694307912509234446847884700825096227402698781363426172221606802538283494610782826120183391577690064221261064703310868523773046309613966159700477264280937319083689611275926432441696280287636785306381297919182753436657787489169625606378107132218632624969978743721679592967931777060820539858987096009845691514463438846680744176064486953598469868329163685755999405310800620862057866106338123818104826639186179982872190590547787965399408884074496732041306288950946005992508598791193926471567776093042409034730756451316804564542904572421525714902474966142369203868965269983674810945370702864989043254388632630188335233547386883630302103107066298994370461851121318754819271640573429756079631750290911640909184504268753412125992377196919029046998868134917119179086192288923496056848601822901619923469733940840135592195729224697879722591170051643333852091859694935564555691433922952881972584086525443216500048834302491532723994260485057947910430117712903201776255126955587302717052519178077998367505664159490543540351458150152868918685421924666762938804738349444351958743419481326988661545449387362320400580647693851658284369618863031151629188051665636679799412235814186703099842320101949443845001390314088905656075072578390378423146478390970155350318482102613413650881751214858413578943559942351707808474933409647519008820590843214321525549788913555299615951283679264531473890634188606210699377540651663588140372322924384936845230327287639672860108173473068582777732047968669388780636932285023284998506998151329454037355118633982495656513914193913298479688440315445943392175445821535407735104721268062856128343387274750450570822386529205708969044506784557338561961757000715284936069250435415487444635869669971423569927966690169260347522002099652322794686564313103207817387544655250088750051449329385362226809227589371402309122883503904654213697221876222829822474389832041370501638334132418006857977669231396207359889210728583372840409326792375220327909789387709534648406712877688014691170059273541451926461972491736358334825247359475302634401421049423178736544557504963993368067076623474300806118017241945730257204327548476830963981398901977801065888820728408483721790554070797217441419947305722397710173728923912068913278497999260094265765177729458153667819678003531554154126275402846377676358468983414341644987453853745689779287346882829788131766306678879398070075595015009995733929965916594923804896318212381031024648239339034647805081679854568865719306352736134783626109668286461790003801139382023783186812057495708728143076697298358245)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11285227974737402187340203978827696595408959266,92450550165294698311167776107700332869779402438450,92450906977217874801138040679192695243563498125152,757349062107423181977593179165105861189975029274556273,11285227964103578221060876995597240113166202824,3525861184246243008899265640394,15879491837113401254352266877494351030985734096,3367337155682124784364033816529,1682744907370178548505107736020209262204743950184595841048117692359912741162397495815819933695]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1042788796784325924280492837340583518456139393256400308779727965135932915165811350607995531993043342689921785966730920561885015266958550291895397609203936150421680370722973634557286704106507029127252210801079998718981135902430246879546518994276420817741588266164058377653383342054663227705627397584372574720144505546316830389994596113062022875100995944730234310445085893951367670658667249148556661246381202922529578784168058218903909903560950178678596897146186151968247782332260052583380340462905213478909222259446109999888458636184425908120440363238378594256789643366002335045318672853759530942542793715980800180773579770894308825007313290163792542157621184668227769375167502164270389165135411354386114689706832467025206089799067937011618970412236612743392888371999208788306718525886420198543200641011775621013597701064352367770344281536882991001970913004043422191816263321521684538517798247342027141451519091386184886114975045549763010726394993048077135156631005380441983584506383828812977115664692328578861707058465953815437122982673808904846629642417358468590359311469452793841747507930806199331986564249753884070952839939600323979544629818394568922303073303853155443745886880598995610489413514630549885135517461545832202442383548286250484208024897312715289719994575037501360178324167263194201760088509443009625216217697346842243586720538101808807994388791151263806767552760505640661489049922573711823995082579744936937184432785927640257047898992708700901683129745902449218749621837550481830618297168715203743503760430989239364262790200262044621562840849991439933181644582345584118286392851161455243284730565013431285399498787816551260277396601185337530027671760843890317429577895978974058354392606640554535642686786538722106804184105436099679343338519963551500919668352905198433319552382836127788681524241201446666080794329040522296735947630775815711338059148594861860891813159703763099987826300194601633825947849784495891556419247004055619999257076575410893388640294562251655017382830678524591504055732792793535256663663023438887116792119643290925916544565420902841146499487295672029453933695123391564421312013277275762908091045962652346248056303458080025842954300877015856555081135770094867285504284740052947129073492395300316889901848065989253423370957271484426424682654016269251045125880763553115206669269515053399794580170197823001568289814531728453921526676418387430822924554160648981858353329228253071250728894679606267969979401126265134207195139037801944863499026404877564271209543917434586939531996848234330069777235308638084566702449694769786606558920110895856579742971470673243883463942958972756456332636057316581328949867506443301078096202883548602077648667457225460685050105868011267117551164)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1377591303886928067045847336444894230002010,24989077512599129068293972283930971,23041718632864447039367595415976284,4485992062660524382,92450996152976081354867012916731816328570707294559,20771653705707346338470061759674721,24989077542822864908519858592725346,680623224742054143507768351926114704439653,102285097318,696981374102832883203326639481998398863721,139213740610850934896288347365232899535729847384436,85080734143412212908225375046047021430,303459124867285945358858619,270832001112411450280687998,267202713473161289217784194,270831999689199201240922502,3981454773641165193,4053725682061687179,3981632903651670413,3981659298641623438,3981659315284621711,3981646104502090128,270832001112411451891300755,180151495297674999057136022,223669134248026608568678811,223669134248022210522167712,310729355677684741332580772,228505427822291087000517033,228505427822304283287533998,223669134248026611790428595,228496573277049315358849464,3404994012746758587,393640733718972,3404862071351425471,551988125055424,302259497341730101502032322,420030623594947,3404994012746496452,302259202013680962824387013,393664624671174,4630186451814726087,4630221636186814920,228505427714204695943625165,309521907705524744099871182,309521907705456574378949071,309521907705489559727782352,309521168826841096689236434,309521317409670403855235539,37782823437078512810452,309521317409705596817258965,309521317193497621741451734,309521317409637418506402263,37783111678449780799960,309521317409705588227324377,309521907309106805178382811,223660869926533203548223968,23319405004424556034530,261155133526670053709986275,2684468656881678821,2684468648290826727,2684468656880761321,2792555049549380074,20284588632025342583100157478124012,538793986374126,309521022117447701052930545,309521907705524752689805810,37783183744840985623027,302267467199971058545211892,499222037346805,499230627281398,4197854075820390903,4305940466877282808,297431763849446150641564153,302264220284761723036842490,268414002007485336626477563,23319477062019666852349,4017696893364419070,3945502959883598335]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 462192668354685912961034436599535968826316927401117284580829955362858887283091777338555402334444383558220340046230662006462300482607975975701795785592218979518656414937513862184648802570313410845405420521780941263649307433866749399849353624450429800009728927175121871027366842129862061644818407033929226035444859374642207892997880479837135906716845583597192708910981900315288688340168612190039455246948478692672738766913678646885434443110907454099795822351650235489684492298995837197025245626766602521320703555648785394806795702378194002321162874882723385648391647086601692539566784269898998527444695432072178411213821137151574354318881625546188342804680612710886281008525689636165594535675914271346087660365226243545946483277415896341133277570764445349074317974749685630588810162550927322598330756823225476296267229371045695174960007293067059680268982718677829468260211083388704456494597616234751446035326382711930799228321571185227935144320994390650616885712159437035328268551667393599270193215497065740250533876345794886140749378867671434840684876425213006125171048833417518188306051889979380937150008923468322690224156325264474739392732445688872397410148636757629266833726884898613600217780665313172351005411278797666763466751389259169276281805446666072181235932513335391273592440811109719023625917661770137340210470757087473907164747415462836625019869355813574234960646071564478196715346766722505145945497691608740770701402003190608549092531682891706387845521310786842572276075075276088661641848979476723817365573228104627739001843864768011628882662844217413124341029796570450917088533311270888242410765188076834472915188254682953355248415946569742348090636167055365737587763923296139650365154439405497979109960652236314753435729208093812552773187965904319883184937630293542186231301158408275587753464217485949957339917608849809543736962111774515396189361650204198500314469633586746515435104884716675533879015971442618799504389602500618457114355686782706252600146946658691829382726632928252946109261924882318154160827570831556013531301378141417524611280832920401719284124086268996920163142589941599529091240374360085219668418238944784000542877978486267552491722573704976085470048342973176448539326547639005236699249406312004576889986389880564981405084545056993630431096354303797411814911320660269887109338271454780196281122268317218993011457712017915357964193897214242793800473350641667392274885358963918234974823587995509465066080714671500795533837718044438645353934444055931821953094634433457510322750921669322506509817772828500213657948833228767974708604184358630974156835197217005880140184640230057123006150226386649458497720626401729554921151631740519509929103709821833407311368993806494389110328475691318702363185568551387649402277742822349437791598459740956780003557268892137283453689883444930880900067577707774000768501320076431129283783980925290893657357126671569359686866227139939160511630491818551926718869440767612351193304499939190611920169676745232112454108205121613612214881057513085)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2864630235773352448,3405097392878205441,32911783980348633692675,2900667821904902661,2864621430015539719,4053730089504815624,4053593750060939785,4053593750059629066,4017560546137946636,35420937519715296000527,24647768764706844883474,35422054412439528913428,25238064575066624408087,4269828108046449176,4269788524017236505,3405097389119650330,3080809606366509595,3080829409655306781,270831410744534701980826144,2436495720376169349639012366882,1137490386564041931608235847858963338906681556309195300,302259497341747719458077221,302259497161586142177212966,309521907597407567254338087,4629977527157013033,4629977526081436202,543192570935851,4630230415368403501,4630230415368272431,4630230415366437425,4630195230994348595,4630195230996183605,20771663609228988823114350293957175,4053730080645265977,551988664089147,4630195230996314685,551988662975039,37783435950801519589953,309521907741557948292217410,420047266593348,543192570346054,4630243635546241607,543192568773192,420047266462282,420047266789964,309521317301597208548686413,302267762383909433500449358,199496669594856058086799953,3675247393647802962,246650385541165439238978131,3675383749735201364,3675383749734677077,3657349536662010457,3621327360334903898,3909588523349064283,3909557724138584668,4630230413755824734,4630230414831401568,4341982445417282146,4341982440585443940,4341991242584177253,4341982445419313767,3008628865952397930,3008752011254708845,3008763006370986607,3008752024140069490,3008752024139610740,3008763034288732790,3008763019256347256,4305953661016816249,4197744124655581818,3008767426697640571,290176585041610207896189566,270831410744534701982792321,3603181003516721794,290177175409447373775485573,229723652944902799149251206,309512757039468324679858823,309513052187373504032684680,309513052259448694551624329,280497946928765282983099018,30506893262559936794384230951697036,4341995649760180878,4341995641169459856,4305788723266796179,297423793991231611942419092,297422908439403290253015701,162181556497696453617683797966828354199,37044485240390422313624,2436488465935591700976024435355,37044485240386127346332,297423793991231607647451805,28042366006442390665886,222468326815498380091079327,551988126104225,551978998250147,229723652836627264711309989,3981632903651867303,3981632894524865193,464018068880043,4053725682061884077,4053725672934881967,4053730089503636144,3603181003517246129,4053593724558260915,3332927624226028214,4630116079847357111,4341859285082585785,3332804472480742075,2535604668584400202544489118397,3332804476238838464,19959753134280950566036403993197251,3188895999033883334,3404862071351163593,538792911583947,538793985325773,3332927621542066894,2684437861965249232,538783247907538,2684330109825727189,3332804475701967576,3332927621004278491,3332782485469412062,3332927621004802783,3332804475702491874,3404994011135884005,3404862069740550888,3404848875601017579,3405084197127863020,2684437870556101358,3333026603089935087,3405128177592974064,23319477062011076918002,3405110591312247539,3188895993665174262,4269863279802071800,4269801718156770041,3188924613448317690,3188895999034014460,4269828106435836669,3188911412866333438,2972490115086301953,3188689285479152388,285332469507516692287601413,4630195229383736071,4630195230459312905,27893765140755343194890,3332927621541673741,543190958160654,3332927624226487057,3332782482248186644,393639659977493,3332804476239756056,3332782485469936411,26270001170362353859359,393664624540448,2720497445846661922,393640733784868,543186126322470,3332804476239362856,420030623464234,297423793883118828311493419,3441097576556477230,3909531336394423087,3333017807532866352,3332995816763439921,2900650252535872306,2720501866173315891,3909456569066863412,23319405004424555051830,3909478559836289847,180151495297745367801314106,270831410744459934653266749,262366419826826023682227009,538793987554115,4630239240183888708,4630239227298986821,36159041524852363836230,538792912632647,3801471333081693000,2684437861965249354,3224940212033043275,4053716875229281101,4053716884894923599,4053716884892957521,393668919507794,393668919638867,464046254603092,4017674903131863893,464046254799702,543190959733592,2972734208815151962,33060582938425235848028,33060582938434899524446,32911837981762722184033,33059466045701002935139,42414357348,310729357425085795874421607,2468265076630240105,2684437870555183979,2972668235970001773,2972668238117485423,2972668238117616497,3693384954372832114,4197796888597248884,290176585041570624938752887,4197722126369962872,4197618762881710970,4630212847609854843,4197796888599280509,297429992853889096216689534,297430878297604634275167103,297430878405691025332059008,3909478556078193537,3188915809838971778,3621195377330109316,3909388381897636741,3909478559299419014,3332927617783053192,3909566512445012874,3909566512446978956,3405110588628548493,3405128180814592910,3333052994590620559,3332927621541149586,3332927624225504149,3332927624226421656,4630212839019920281,3981492168308997018,24499978430414692039581,200701757266616504622005153,309513052259184775252425635,229723062036479717364349862,302259497341694917129943976,30507289400954952147174474691394474,302257725841576379597601708,22138362821424872438703,22138254743830445439923,309521907561374354469698485,302259201671372181002206135,26271226347392419576761,138851130853298890241783402906520887787431871200187,2535482557924872072731292908480,204716445486435249313616542980981275586,2416686261008466443715965369286,1677037126373825122167263074947982405974984,2535530919975171037148501785550,446024362832238373726074821881528299922265492737997776,19473411058685072660197194968873939,20771406049994920781076272794876886,138851130853265659298470146950051468388777293954008,297429107121780425292921819,138853539007074034276226476003037218036580063919071,2069001871613389832019984014428269559331810,4610192611287425924315633932490011552625089545021013343204,22138362843415642258408,2476141237542020718676136311786,309521316436785116633447404,309521316436767524447402990,229718043657255400617294834,222464489172058329090505717,23319386809697280736249,2535598623363961233236098169853,286545674142955528822897662,20771406049994920763264217443744767]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 43667750217675150962476785496744400439996966243171739283623430066673611668417018671978756237880383915706090783374472141063486499923558418231623837408474787140654495253397259541671843003191938742521974956518308494512928202532917176732859900957375904444195769172713224913682155032768336900874814454803762205626745336689307123308643857540785941051108051396066537338981695855273397177926035053454006823143397569388501116648591880192621701160592285261053285305979448968915989056013112892755038353894918233639666017976848744669512089760160046396586714612811153797757123778843136037868452210982527302806789863474543541432245814325575119881337299117535425993449404085854007203264166279311413137505649804088764951086180669917692169398032183791671190866010778674132772813375127093336279449877689139880692792917265746199334018980698843110197880873535146492521600959160841016858325373610825501243044648920057110736016415013323611452859434101536885172772352867028469558843386869422232753530179066667205064502423751098667897354947937192804109310829832685278040624589464674220342911567079930987794886912161882494408100259820938888511301162064065968606412742451993302742314246952366542685635293664160631573124192742213668576596376187802442400135216869810918647275679942610267733323928527636077021748569288910293226000166696226539159737015474681731881857264958616742716420229405866457880300756315187933683762394130882298471487762430598138647999109805143608122523143074169500881481807253174039693010273081975994390810122724346753762811544515546144691224803268011027898045967796285238826897145098590546911493907961466000433552191027174646079879140315041657865111984931514737564741056812653528554644737113673605252566689830805012593943086099096924721784428571622129336201684180488090033398747303659949339900216612323539998429653098859442148418374634711767012361418393933147987824740189214146412982462591198556306958622350532025434111258153692686135169003224907406487260142120874777093579218507735044547688974222167271345928877296578889674894049913693126946884401433079920815265011187195273265866620175498266545338210130335534561761981002250264831930255489335190011239461149729871954106437243823152637854318449515046380873060566213641053064562506552995136521237054957189480940243473000389979775904681534109059724024480153734692802185719073977340231393710832462583521750082954302769733670665722800637506600523120759010835005540373745402273192877615575488743799107460188442037197423432647509861867995582287982603840725253618382311137876573349109929716973717351007931692916609863882523068325126877583808096846670277118468549802901587930968606088120782730760157233195984020661326422263760181838054213317507297264717954862171504915019658348501680932809354633575725116574064227900365644972396878270782738295604525761687908869938826146706010216278495009883309681230938346968190324234260390796001259161963756315771137719430168872201541116742306522915508073380193805358649306855145503360816034947269073281699727727904500198135757615197148683156500303832100504990841172427781586315736138564923877925722713547979007193820815493958157183981810442427703332237814615874653217688010355773621288672270588602401992440298200850521613302987973067385957015914042373779555612702096518769262972392511004947468159158652969356481697650774237617086728594284068178090438509706389796924182869441847674729529389079957787727117436881650588149071637264777775905489481614730469028342436214620874425050611120722756006203245958416097010623012393231126918429014360074574605219541959176115137400245423474567538727292645969404636901328253447149800323057930586742530034679429766095742435704790781284984289984794632968229686587101219411472995194352026256754553312553054872710496530166097999371536637960043594293647496635378214400064694500372879551832185412488510624762877)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [20771406049994920456817099624201218,11196003202577488645041808395317915618391276547,20284628258196744309849920029572105,170159277251727013371112424793306872845,170159114992455022814199949761973107728,811315583557127632781454803344147876854802,27747218013295130459157,68698784440104404431269658451681661978640856824854,229723062540843293210852377,26418584129381019335707,143572851294895023707945573820360571934,170160656782403490482611189653387394082,309521907741384206396111907,229719371822828707705011239,2436488465935465547409900452906,1393962747637560176325302601899714329525293,35126222004113118542894,32025709556336937319471,267202861029015902468357168,297422908439403283810565172,4365041225465627128377667673135424133394259972464921459767,302259202013696357060918329,309521907741423790693760059,302808596964820928731979327191434133039439671575934386957324303421,2535530924108268552368204528702,35274444431052833537089,3981454772835826754,36896550735918774500421,255111390304446878120164424,19797810801536521937337894925253706,27156453775780901239890,37782931336518767950934,35421658194631855848536,90256111996696810719759142019993017705457909677145,20771604154251719831275347082099803,4521897732362550368,2436495720376169354037059402853,154208622293269348842152407516241116272,2436546495260070698146782133364,420058275626101,11463927987481506097305436356695416921343540353,3060342537476908872177372413058,455773889440793453876886659,268414002007379775994018948,2476109800747425380368759012485,22876683146655525813465,2436561002960453925088301563143,3733733552221550857218802990346,186101736957821245401050001853303635340,769323141899578908591180980108007853759924201614917051,1630548037699597045632278360617557864251351211821903230433361932252141372136275416,3763492480381408773878010756570,3289468958134269851261115516570759616429001361015965371458815184092656,994192927385417083731420424982224549409955656234211011485107717200539617715616152423347699199]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 113547440845826821860948380243024997352190388022694588661957721049224018360336997931801022524778005151081066838417953759537179133364225200402715675159364607097788540595489364910713949574883861987976810305612527082120577402936203459243273321497521196637964413909445140217588933427844941800746374241398422252740055374945257131183406405769473563674781659380412985258008809923313464572166171684780779208110092864835277237059797579965671870104648997537748681451492098820677232615341189420886635549623257193980766043593272792512133648138976121774307060517416640512576087158824184990016097658184749789792566183648302897668352663023771340532799297393589603654822321824877298881580842487434351008275942835960457932523113628630248747317580498780192824782443552881835076155089729909906383459225470988272541082024875429976941579762185231798334187545472709508763578260619808621096536045544808492130600229037584517165734811121140367943961147301450155951090161941649576729403935434316151277051502015259981614148368819873717459204048078282850423751172794967456580480095440765062326521744657775447876748572770768442166865120094588298791591483149807712652768915884662150631589713981341219936115847652037630191781717100041062902867936400339203519866740661889667081264528908910413620139720509283661390565045816583560844311503491205534415317137226618675173884595998810905500710138129821705502967215334532808632100651702843172559590410814721813454266422996008176560696281655893954537011405855624177750127616304050541349008445186033305563745190844129959144571194825320006309540275956780865424462319641129821800057417815005861517522519975687210357092244420079194614645199039273045349703980299469115004585134887308790773859674358263831109036030773691672490538492557228866764170576852476266889808038552300552784613687385744132600436938477510287852096590868550573701308976364058710390869084368169026598801497964816019753905426693635287437838575389234371247595650750806718588154293274426710563917119710208777152985055561745738701126066388452534148342374821301975609608255382520608005208240324070757216338283279793707283964425872972822477549663711359942109521594746870561324626868296579309713566540385692896872489679562263140319663006553253177028546193966829296134675940605914634202763194127152416711395192577716639865317522440288158956733229939240812641172421054956844292734922551796548065197138603141911542543870553656392060401633103082607970466954362238282139408012071971520301604586705974654291481812749318945251337316393957416119838567786901901516327432550393430112724776804972381253600776280334272286885859418490636575131070760606505606052667468664162809326367807609923470054236893212984029854768334845615187213105555419978124735561612988922935701337812383292748107158361276476397046864965954558081175193207842297686760460256542188545550492844860809934561207274270729686813644365479973751617804130583460653489829927113147961832457947602940181027548406636312772357902509925156570982753758517136096)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [30830530399284500837751455720816160,102286081573,696981374102803172645335557707953472093737,113022516778,3773381488715303467134850055723,696981374102783336587683127520878750481964,3763492480381408725488492265006,295009779274642124650593841,420029012852276,3367337155829680722554127007316,85080734143377154059456550792464055895,215212115278336835681140315,2436459448762604279900755607140,658847813743574403891619203296090447822573,85080409565402373894641550811883781918,229722176664830570510565175,10304563498779165430738455140188018,302259201653357782492659573,11463808147601823230865160374136813868209323897,2476177507087226326479492038522,4129922732009881355036944908156,696981374102832845722641212280020828733309,2270080311458840447,3763492480381300652298286808961,252580580025443056772960608871075692421,2198847496917679060544667860871,3763492480381300652291574906760,4100204916478988746560422625234,3367348040441701879324831825876,93911516345166765195998235127306500435391747637240,24989166718027023016069490436358137,769323141899600695967746807147482684254076427595333629,115168034814,30506011840789780536655439535554559]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 7551696130506756352483789368720480722194873008693904144018637943765884458544550791566928863097400655764720714167223175794269699401663396531113217463233606211470375810556073956654208735033677963368148274332521113688591061439007443018552760057081415838258686069601112215907610029510307867307612460339460388353879512216800720798712828873564401285682049020161304313138096016606383174728495183970598920669068250927864062789285048569504639206461038468970458954166141105006094929142366930819140255265188837280055735121039198604413632137769039182084519098379054009852854526638552682463745390112904072504033476987885162659231100384575352643095474010951138249596999282362777849097226876753808936092947841936083532722374685712277954121833242058058818647173256031580593518007342744131800240581992883082466920831802821885574905381161075065331522457316666154714897288908860102230063226140949285821608790133073916859155415542003539545590976890392571592747933408015916926499894575932359804591418634173427817441299715920234756966640706964789118629123322604731722360799687009456508000199136393793924001011130877043838355253190820724438886126566167728092518784445835950913775591557158416938238027722874232923508460969784080111358327898304444959390198076915626303766959425591824158980984597136298832797892018314602247809963991977705912709280353409185951003614572306419128126163939833106385681156192421726638492247319080923388622422967586092684150556213096067297674473939680968218809961719475647567283385319439914803996826302394941291717319765379460373613104420058788103996806978621170192781019385282119939593198268852472740699891816045836765930984080450067315285872583699062197014209723336714574671654727319992718246837183254523671744499676315617411674143050742764679157552513490509285052384929805146502799314589737260756405064888855093963584680125349553811441020363272199807984044422665750342770652104261275907807026372697918399524160167185014572760553805143259901781985492498627288343484973168565433479975588402753004952929863399733411309222625583343927514643277578812623600796459198942109917829840737968738747508346269462097368694084754687640454689956484671687847228838206556782013655290969868749805773366453245986823170160658122064290244131309769750711106862934829906943558968707714417504140591709959971509065561050795894589552142615309046589916920521367191195063038788786122057579853709684804922534326314378043637404184091937179575126723520072692542353934268627410550763046175477125012267964444551170628060601576697846733658913532619911652611097802254403180243933692328984462233297433170450423631323438612569720887125780506620450790673869205452299076912476303125644060333470208463832852028293684751797977452953902199150449911240923791985211634613476287959398700070557852456190939106753278027702198660892202741879590595859545219641909160145186719471062990308747154087981303696769933945524869111559700372898683426352687855607600922908)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [31141526850896518725632,30830530399284500837703066202325108,31141527145600532693112,93911516345163440990134396985988376413512018083963,85080896392779477768539481631105958012,238180377613236547605020797,245205893163972971799339389612174370318480117455052303707973402774,2436495720376169389249349238953,383170293469302620862257116530797125418914051953148094,85080896432393559025671659233097990341,3675383750540509382,18012958756416356360324586952016071,1148878351621520646210787996495328345768136,2436495720376169358435105390847,166168915966497547089565319849223995651,268414001088504703246745942,6646319050536228479513018669963964136284930394,696982703574168035538302628756504833769821,36159041533649530732895,10385792185695836269889766020137317,93911516345166100582000342669370048531861607465352,769323144620422278617380470788437321973179397195088282,523473735339212687660433819,455773889440793453876887964,93911516345163440990134396982741695347372642288089,6646313605352526653471286244562741910020473306,11151701209187929106446626628516005522747212254,14814480851258442603794934808948746046358569143147793837625868409595327408582645563886,226180942260596721781545064799639830373722188420665985579230173454849874379263]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1408009813758859430191553367225397307271698600844131805092754342479639245222336310677515871767520343931825073105176125011180687530982051453708579889740298523040478339426018396271135172998325703699460731919846206783076924637408822723574964164383808642021361919853583161060005526224987302683520966065887840937296261030583155995586499306063181414743473530103385872336395820635655584153528642102553532849756411799659507885137833107379638404210408556225336738765523158528275870093190564327101562154618556672303385751457059580194935516374992909755026282986748189071250471681876337168717485989681160648171316229905120384681583547306034525485566540932682481789724750365138305497641631057381909710397093063618022065010412096019343729272728639888296150437703263729976980412244735143226110732853138788172397011277672650855383893450662097895185675511228230512522413897504562442939361542145119064525843134101808288499870270999833837438599426440373183253046701412602629237864451548320495188522894891283433555242283930159523461874051865053277513055127368042044598692040677901158654715136349167296010261716877835583204861222038729058242038161755125260333532550746661785538299182554524758974676848225194184979207535706356634882837027243439819808606208615369137135024866101000566014093521620252153816873575612917150451500504047293219314643987844150874713574391911246603976125856143811345787860053072717347083135374461266033905762780443186121847277596130219481380345991777541908655845221190659697237803938202785778578141867267602934052221818198312566244912515258759947460163856780819719843063246118221021036009958864067721110605087221187483494478752538951145761025033066617672655739140289732793203212304012146895214643093935372420477100136882250836167360129506349386957486114475421433077334170655055367026962997556852863070436921111165887893674636654677478402674736554436339126464298485471223532317543160180632300415589565962706897474897388726686603030438682049412025874621417738189704512434138911405191756565010415324270889344184005738982949233584775070029234122539129844749322768900100786894376765599545573627716199431208907867450351482370093898743363198544694492065326842412280011341747562880265573383083603755027426532805103270067077947639778790874245681471939048364838444283563331322538509788119322724275324394658660725946124592212055651386897291184392181848800968920963681908298177557999272311560726459513519574891925878545476947213980592012999795571690953978843668698319801648256463669062160214076430361068044902933033862794939078974021587956641511864474713544967941189024805557322695522026474462980262186965522659902853520075887673135730992977995446801968381752859232219780266037767298788278969844345418542754480054900551325952444254089038137221538728488986249397546856655216011858460748783888238361606300419766690943928920272463930469202273679978046458869582015257702690)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3060342538067312797528396546611,8194935362524659477645683945783968,1399390643017800687361469772233491881050871,309521907741522747545567994,2014630467737182861723515551408671772197633,2535603468217977900343582737154,411421338116642846220183665561101911391730449139189394912270271272,73116221669571376234639780162105459501,5442024358653637598002861585449728943632728878,5442024358654124405543910168389030275242574639,3060328028448395935792596403004,1393960088856733132930042154643655560020798,2476148492572659843178085303116,10299043573500989926815216192611844967483435106182844302182,11151581428465219758204042371769728154790052714,37782823377703542735724,2535603459658580587915314545522,37783453952021460960145,252563461612305571216774341843488752530,10299043573502551109650866358606322167656493073745413325796,84369764954120109569700463073821290727584414989186875997996012,11419321036615513628221223759643998558383490038,1883916177877529545514623675055744482198523,111412495356,279148021528003888674850483042383741951]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 5360393325383748827552796773772570693657927881249717378718957216261780935708076982386938562006707348418457832919227074722518182367774202551354957432571426544717206544914734389934877271477500301448825517041595163516129544070057048361538738281350037279460504153921847396816822839837099516537459628221775421278525152066716168797293441946427035103388745451553411517945339069505628060528209372576610984875618102929037831566743118559383722763226689937289132304179781115287454355223239084461257051514774483141900037965404077429796415839376628719967392753269869092185766842088319748959883658229484279094760570499699186961747031787862080920518683139795812861188554857421712070667210858310778565538064870931829478233071382946839614960604856809480811633830951317976141313982949060174237260671501351239681631008413358943412340246544211596358052748221150487370524382101916891674835821896414889093041352955853698056453800576062870330255854740249685215791345732303255480448040751837172033319350089541986326226410492448450451727647179234019661190244806448738877330416337713768004596282098499454884636624487449785748487702085459384681502500151702338527990887953240411754652681372188603755079540487066462708741769453029766410507219737840806294453044072636001638164285074397469779872639935103468980253724133271269509542033288379335223597643135819703593629216618048935114982872611782398653025545628756193936862622083405697998264321877525430540938308661978364816505545815776377129852756615582081734278830910210365368773561613114683376742075033338596686009837634557156253760824665266533871814815056487101409097332849241716725110221029303475965600680566797350928106152837509757560106404419910039125713491539916237580144530130855019634632582530917214874146803815755251479161586971084331094106756353098773731396265947947565138501565695099937081935851668396957820281168882841225356967833365216477749982103369808245442215934269632583666643279420966077707934390072123394084763833986354552645071252904165822674238639388682005083714960616040749165706246452755611325155097193628748622849662589949344068730352756143996238522518396991313596678679611544339098652306419064530430718485817658014374325275980921712472453260512372368368626099360120432739123677494185979012129646765965428187080417653567562998586692665807604276063385218573973997600038045958397368819415399002224440510317860127360684986496347204262699011863515199324159375962733983626776253721801445451206791567224102522073810832903897637919311334713705490626068337853016402947356794969414877248777787635382005135286468962356174837955597288087933065569497753594577076563978803402082712491780263453831515150897457848989112457300435776718580269791444986255967522366126741893530389173965610562576992496549406437149864836993257641187722742003787918216837574051983886406424413804348033317945305121428597340427359032300780081713250736662575312)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1361242464558835671666606374814843142980633,36159041533645235766314,1257207467468382559425685570387188106382255254200566947,2198847501493588624271323514020,83083808856971083366127157694685824170,111411971243,1257207464479952031069559694851701963874790356225541354,1257207464479952031069559694851702259076743129153324282,153467708066400394417670861187951899887051853448450,30830500685093681044382633667511556,1366673023101309807700648422857026351056135,3535696996449567440354935981320,631625224633337783837866845523132459664724,162184071833438651110977222429020669272,401540879542614068965632473392526783183786876325721630031261648217,10036146654923392286061294805730919648796263895,82219324840556623241513463409074605764401358095859,89527011830639147532643024559950995116867470673399,36157852286441914811896,696978715321986002542520996264121696142847]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 29760626861824073293259878882857617779512393304348552734353345805637430966991452663401130588726584585591632942090680268260315742722760883044265034472295725141153281981468765867142519942490381858214142525907762858142501402366293355450966484279846087359958519537007464678398648046867545848281591300007897894907309204218536875411526803426863139803475076649116244476036380761210893357100963585139633811102765816493444748346758759878047179891799588371427716314332321734766859296645838620508005518894009944893795176161046322377617029830793185340442980799885454128161293173221294405397946618664559179186671317879318280106092314630524864117215069195897616324348381727028136449648489606858675074919488066445194367851953666238327297534229816611997339741186294861780660895299381787291950374371984186714518649603823187078713421571973925333696979471544896831358786089816740478912420830279517556983882608476929228360351585015286734139421760584155177398032728329829679150282119034998474967338794439090016300937832770119985171580415960863559133581406069484837032965720003657056882994597209697447277507172717849319130065914549684020805115832031340987985560074328249520230428492850123640655521905865988627790839858167970552641383646752045597954407633993479027128560574775843398477665846263101476381956716427534821396676839850505865897754834661085631787406597590976403435329145158797717757764607116830794305809960733183796953502558774400235176994780441743984063771505494940824759468184689298717845210487499314467471998463653122416221713914372497874190042528689119961306932453357822967616417374731083809344403795378033680454155327992923454915873509254624394707922972296562943173607896838345814394649010042216905418797032641580689440608890289114257016256683817857566297380996837250262091671409578499736182688587890722193035389761634906017076608166112172586329571613391837785934612339529034633993020237245428006887664204234842067077299214658416910664825207381884447354057360334724770592081280205372448553981492016699290965289510532003842017069578179553213707854504850909201899692114601746985052974847736589001200274396414121833353475110110148864033189428519400107357515988519153685364472409299679496195801763173120522208705721462161931428025930207255569602539665793713058385236048794229121129876307470343303876982582581829607887247937132934933126663568171761281015219740280802526203780609536076135501080866858813131843667574923701904376283798988430274451260120818833913355262917756010319249966039636928382514463765449333433248331673621525477065973627882949776198026885046488709378473410482457896587974542800970575382803593492206540887060371618358608475403370781086759683096239997733587472973744323927524642785868465248474417926886060032455253432297128587011706718245407580593076742711327612174098692329879476035318568380966652472945453180926038716302790626198946269652613714781850462864052)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [16771499890906812670781910516977536929015547406,297429106329105121245644349,1107561027960061335764775688185915369264844852772292161,3603317360408905337,2535573241531253212169670248085,696978715322273215515362268381656463918766,229722176736945350964365013,3545662186444177354273383466712,170161468217475607461584790270959765386,32911783980340043761571,9817587571284296297120094225221542,1225115558462199406899884586165410775091159,45200429245399524300649259224626170102413407103714500392437730,1677034467512700348155120205381142634743779,24989077562165678022353925388421092,82219146434592376540536761291582616912810946119659,3083152562936849905572629654713831933431879132608184069781959331392952529851140085,45200453888055950782070507518011584522030753452842566076516347,3070293205454354057680053291004,113748252842988698392177321804250008552770244492049325119460643635819868435728503550152772262180341759]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 52280794992120320539989861062104413184763414319692798342456343623287370217388124646320896025140541436479034367059119871082772891565707611536345770371665581755180425564961798272034564905104802061206579482027518461045375828326348005857277052940453953140510348937044724522395122927751280751124342049535631018331023696013297605485056237135302531638663164133375205474801048926912524454399962626020653690936705538330927641062808282475020221490125148184320925454803424438736730253014264217713086032735318433007892680062954199795585645332141483867862534991443707589538857612066024121562674598399170922789470188234358264831770025375410304619623095203673965591509565262108291317281995413958361582958230336268647323632475165410917487483422586167089340126066509712922648747134300993791317446912490261729245290416461951727415793966040351860529669941686320867082895948047509410565261451486935140863330289521985960285133096478188428505611926241098759382229789530117965084974761565993230585610518458302929166166335000325705351488078779910251077564325380587362982381043987094766992454948366523430888481370722076681709030889079918372422474499391307965517430839445437451659922410171040667619769060557391762689801108469655240472119799162331784756238498122126278017991768596742439982084440382560126823408932887905233155726829377628487312043978534583569857783257838296364606042091005411661487908435628817360591201604386037435024019495384883913058303406011022187272717083632036913913810990773463625268115020796618248700872445512801052898794572396558525416854677825814029439282320523009035039129047161525870399537214128384140527213260764023185382646027768324288623638751604455150024246278449042518424082946266680270645052592302649147966376328656650015998670843283768974485468816130311677995202126852236840997269998637466412590266737278468743558786957037654771318992614243069409906081551428921956871276722701955271454255495146231343525784962384456366826817812995722040024390337033500910239093351880346018971677486469651414691931392805791449204148461808462809885815219679889410402090914385880352978904400755599089915232485554548499744325507509447654397953174145148409590192856461649952009219604431071744377274883000276349994758984995225891772553243387967082604379160552136286958565398181113209259579252532533902389649721359593147431264627795274658790118969261263988892673447183815859835927116576809400216903052283786174300818498076553746653337759876927342867993207904818951944139428709846610655888050733803189125671236580336168260336049597288531481624961885090979141833494873656019925950783847204908970023903772874303585913134222719647442438700451990381915106840421397382301602719094583381008086139321707255718839029465386607528572599495939054010717571476290898696454438126679110627959341444463115425936952168114442644156683659998156362687732413008295054118302418990928580513907292)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [658865096222746407640355913678749275211821,3327718240492745707725420480559,37782931477288739358769,2593943646804119699401650640640406396886927280142694915849103755677862339906521147,3733769819996553682239638685857,80427705803212490794168719457880066211,151636192295949433284882741298903378505458158028972,82219146434583736071647650551706278833104509389012,227085898284363329050427603630445787559445987566786386129968180331894700460260,748371056255616649763857518744296138255778258835392760,370268457585604295415762337486980950762559853379619065847098558732,673514400770881123684208603587755305672407251818563933,673514400592426157446307171313617778443461360656239057,5517630538101476768326240198001430317160777125359910832600,13660494954916700067739005704264009063300812104610489782053222718578955492047106918911]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 234084161846948793990422093014744281599868155135292254080562786275520175317924690035948258278230825984162286732923980259802832594181031234566923230355584607831438222776803103368858217888120879516776708115154251837607503740025526680066810253635220623841119240148874593144979302197787766345786939209270108188777886145167369592567268882532219174602985089155293704722880716365043797113586080034770101627285174941300121613515553855621069947742612420771476652655621649571897055726971225232487175308448659842139188307019451230135839570238527232001679224856579113514411007742604945597741571207508075858676463751728028053690899563023409844773928888073916526855070912926757621608740054065482632370583575037941607729564957979184442217349127818221641964048447050480709791223593538032000049892825043986089964751378834334813709520887413463768293536515387802078391801046500141102788045573857668875704153785772118087174365198193068522788789850435291434493520431494872481065655528975420073922882145268974417680493057851101944206592818894560811104928995131894918023222938793768291217544082938143701944755725208414794497357563108507627500975275387396901122999573270226788291042865808259305620444738905774377713783710489497533280076293769008666255900043739670759261694302811950858566347193296473892556441011470618751221765484440512272189495421099445773329159897255938907475770576688382626483492569159521872692555347499255132715068966098567861679537806632807773382720363020194351763153608857125390978641961284095708926070406731025390815874792959015961374236018245994144048925645655036604642106893022772754295767048713244274373994053763944712029154844759545545483473233483866222295925598458993239723526412280625306083434375574759416979059428402264729773863825810293096072379162795862307384567622279804681924330940164744655961086781395304474844429431178799557318928863738472154911333991491191158101705856073025980235735188289082621250432678867102902725233318407385012921146406412468172283728895756546281113272626095491000605977537288482565676202617692946892710157890960389107674629171976060690956179445363157274135803775365625743051077731982168049702987636839510123434262772222682449173494319529842121124827808003210487262969317043733617467985316565415859096292594413978060602354536489472906783816978984072532700256143516021921665262826310199560683413953827977287353868389245745836455677490892346855295781820574424949168350631336568665683707812613397352917140530168992486615003895120957504335385690571484508489490941841260529248689948470893242231599914090046723922523286868227438906033380621882544186558798856237412908018766223181918119507165348081359903744549740900968715002436964414453092579129794103461808938510549700244596969820817295603966449234105339154804563701564167749229146139797487104595282913543501)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [370270868679243655274506474801969201119635057169498730525623142940,10036146643623412660643282907721351242399533683,10142403232972954633507459765815928,696981374102832849353108091998450303814298,3060342538067312797524101581467,10036146643623412660669879718492745251781790441,10036146652263881549754022784059485924686220071,3525804365470518820070296275769,28272047076726351989829158325813999465990235190402967566083019459091417983,10036146643623412660643282907649287051291839407,39847255166376565754814,33207003819974844042176,27260796579135541762663286320319425,370268457757276727279321842839623452566877243933276787028526025727]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 7709721039105523760238181102714074611398408523917391069933151758747797291633058015482339879123906750476525389976388781149075083177399449505470985991078827230159384217454926471167829310966730792826118763055331355562969882936774564674075801781276062299207104826609557797204129600087249488461428571911009566683732339132090646125104657130070942320811763661109034457556660271875059495683637110764001254328782621930010460935287610949003747755858344552716807901970949522899564222594452028573590021178692816553874777504620626567780836884448059980677881981301414869397136834135486480058096544227989817432760036415199724089488489939890149103031459035794128150095230921633933002436894003516403057104236491158147169468335482018448717413469161465366551660417987035657843901550768159267469585730891082672972917687095558891150447570681882444647188037833479821224922453701380894038479134269693924389743714831650237999830888285251976065963082718877093461721501528861354103349707477805426538376953073368034919812440401232692263305346617835977985132625342182949435230902405076776140314563872555386408498780352827891533179849786172969789139294327522995442921111872303676948659548748512482228394139888486868647785012434319842346804209726795756929024670183341359843301955425831976675627181874727267683321934580100795352651867116441224075590743972048881550277927244072219676265835842009867144098643493507196477139194351112820909711313022512855615153609043614755028742814158633635786526779228822353837577278230821418746478633427029996182182366411925134747757155723709982948417795950889399878050511488011776008079759585197707851916049875277143717748534168782000122414838408268995324351950705460097174245685044036153760744796334222748502847329597669774151805345406927787538791593989457241900204987743557903976217104155409826590837394571539998568281671665114734575268033437523912035712049278480489712230235367442627764102163611501628435951555104637815415062542182536534817413903871881091308716015851544977543100456585327824963743273423244078599671813170593773801307320243308187300682573476728855343556366997892665117786703884178745892807863605908705027491543326790125972947922721281740693427139570343705465225324868069907764506781837393695409480083493307563378638688637422487435224537728852169335533161370216901207977326449822456625778492201278617379967596053557400523044811988472219343883901280082258512945618266768492509099362441162012725974274476037347013607484054521073130907785259486879655296040513589427868152489327532489126448467137601092239270836186336732196554369002487255803537020664352180610091980896349998706629626552544738286033140188334764076289265043626873508266424817368832994705834270386372036763676345672900150752025234515416029728615872317540782977782546044051487207732264111720786699335218661692056)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [152334099139443677098626054,1225115557082936115801181995562651205159984,23319477073014783134769,91353888479837683953267410815170459631203264678988,153463247770352723202382241422094245039581254470764,2377073388531291331207519063213,680645826567474810608463695609443868527843,6032575963248909378617488451020062850247891754577745071335,82216113408012824880024786715104602868715281632490,82216113408012824879995072527384294845453351832891,5517537735303260722593109443445365846123545012993595854156,736398433013766549578405428134913773918244118167735636,24989166718027023016069491510267221,309521316905196859664518486,7449309215213538405120782502068241189533699416,23319477068608146689369,46408252830406272670359743219829514229271407250778,49418862317884059695788319019329240991066343297035897244798414,673518055818439450527763224810149116535245431322365401,3316443708517114272098867695668974024957205992216466460934998414118399]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1710384244053709210074010697952357627699960239105533758599706367989971359686504869838040605076755202444330811387138809016423549451832950612007015616667819625301906107447079978043714993112901667651099692961509088670194227515875978378842757683521975729048206478816789715987449722054566087087491348932093369313390729449846459116488351332478155708682406138300175389101020728568575298214260879526059400042751349616399949494885456998117970610703692351337850893123989692970214218602897042568051642981120560334182690327783046576146867451245294785235751583360194368988346768632387942181741445729604075889101883494453409810552322077763543483873433154709903858695039916313196618590211845943592702165708054351129830835379008339089636191073155695140671384588920419770788728165020427452547985497725946953152477675647790833560792280954942838320881779047420224658271605233127409987505085153094846591117432556347409677139655144644304728856587786170931190990192866923608306939472654477530008856804684599843510747047122475351991406177030523251181228717633665790651661926771152005597530917998954510930674658921748714089484705840509204676639171737837457586323497179319520769537611960494032492705675867769006787284116452419434136500317557227340763947106349467121276442637560008197530061607984427719861149273248177576637132302461075546036708388434976993871971575359159797500339744299012009800184115149254528311041612348702775364825234516160849613741005430600119667793971338005031672096059409472051023890545818281453069315146981593996111801148739459560573041979748910029533110468901036765044857936505304971163697765809421455644329189764697853901216188811546643878549299362163005333287192403904163681310818731629364860896016458021366283275236730274506472164852771345634175079971741434469875978712229736543174552471467333480765510331652535226125693260602156753923304707739180812471541595265152827303346859838765672247969714180123445675871332497969834278452255250062927819660619952307517148565602552123456849626284464304955228163304386725783396208799312248587225997710002540194673754808664274911757651324142065553242579424679443417313074963802982869982747626882933784674114941163518997181040788104480191817097067738775207964726647417848336657998961854344177919369238816385166692411476861327920555594262962090151610827850799392457770832034947329287767449872740781780319231183563132929931724317624151044611715795742646322032688958351615381096666111257147011228458767706707406299865742628517875709193126995011259330166301168931903835308580963342625771131199101718113318042804214442376950433838701047947724639780344376849335825883790334091357676045678311446971531993376388290974664650972755651905394495343484406228514895104492516580254529562077760527791880643331388285793744854809383515484803387603015961049000046113838426010090549328282921949335211168173066498847851986274134965641576787645)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [459410555597603895490006561,2535603459068176440475290062407,2535528505667360333466458345046,37780084912019614617177,30506398122813768730704140727701167,309516889110017669915692857,1225115557082936115804281102621225054556072,10036342674181033949193888164226329227643768767,122963732023241211512518700529424814019,3033349466202924474447237902335128294137853179969514051227222545321983]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 275952213006058073604769978211726190138863680926127844557154700576364181228435138970300499939538051175467733577781900886242572887827964731335196656846615605707769666215691376637543496096375854474708041228494851803684562063850284409213695766257243435176964288641975333172656510081917001023543489119199274307811195859706521069349045113619070366542344477969953372775066152984220729412511009266660213117229634844468415993968754994021283452830234799282643916867750428822158992219885835542047279846352313225403538039154831147903771922692001313252932856177105098323534739900038498015043451616206700012089409083946670164404305711545261331511158462487543581701761819349369830511540795427986607811739325872437078105412034982933360627898203956053795480915320248388576336200295577595794967026632886986893941980673896339153113711693539638402797178653217803196797444383148515573603755547604008900013197958279643604641920247303593364820694396513653472912912930266302270131166709874007120421484095953379968864045187553115219628162202194506213731989081849359261932322941064775885690719479727577116582631540988959728673711694833028331923777594287696281809357611226180544661328129790560338753890564579049073779097366412539663058557608316587339533419335023899017440818442261068592321109698448215170003146233824409429232700624860182984370575786799005554370977512444371058979748648302464832616360415262107272489142829280319604339698984742641347576220063220593177437892810976348954846690603889961363886755399925678304359963182649129905098643462981283806144657757042611283650059469661133764401328437556329635824245852940982198578557853511032253193817745636447572234052438947371824322567321278275763875552180875077577931932276324146324660692944163156500650015656028835958886407243321445131536140674603524731411698025894758647350830042642128440036252919031849528780037966943899359907801253033214970364237590238208960675048315776998883055623963858233458149939118439042667094440231568914035285598883215766757343235750296492218464707763553555998215037998034072658510741659275391047019564705380424395426833628791913288847298421701923637532553939383259328235686348667075893121309621079134402390780224135200145632365551753289208728345907550773576213809668328924180762492677741955066291347062825405687272621499291359391786257155240484761650443476798666009432808925669885225598934764728984487387134707026178006528307919872050366800617562342864388401330253569267593837561927662395367647154163228573455552320361149506054760786749374727026683414601936086857899040746204384568199309735911216039423817455862003232984316586217554118855491962871002603950157903093143219356700453706128988690765588827801080463986368452582740202773366226988939782868300541998068170478221303891777248300277641543995886050239379306036095299100874645134442351534092584533889860)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [164171747033647218849211720666698403884,163505185884777625321891858855469142076,19960258221071419885235932112900157,2377073388531435446395594920063,149550238901725600073386474060995547360,5397422868256738620907394854782036657358721251,24989166674505693509949444733063396,3060328026086924428792954507494,6646319047877447969404041657869062778446762216,309521316905056104458375401,204720989300833171141393975295592943852,1203323530166581819021466422221275619709224,4139817786301039611179030597930,30506011840789780536686218076016953,245205491282288451023886189388505216126575503708623571010081050967,152732541553180992604643271181354560912524445438301,2275893550376801856893143763396902750146956,2494040272604450980522470573756871426803396466244508063099084731994521,5575845153428087382212070769787861850865324467,83966166644112563593825083329766599461621759405262927586841025,138849301800140134253087226869496826784677484220868,80756217549569432276449910630980964363304942096847,309521316436694950237524434,625366061151266905750074011070638323914282685490040041042162405844,680645159600410357515767403246133671776726,41523386582591302620868116770301632134178563502854733472304058473259127263,5419350259057492151067168083951042637992316548355141325289,85080734143412217483360249268320096747,3773381491076774974134493008365,363686439356292530656086153673649933327814737367830456491597287927,24406583803990513502038880190422949841313211134224434262947448645743333887]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 13841081165426930295629374875723832569800090411037739479985261829612179794362041145692192867828980521765274527289321043576111636276336457812537988507055496552273471316399490619115010366988615388869436983684054694935377922692807493633386284451000875708687010770750835340158347968586207297299151654274696806572799369466135487203260275211270083771095883937645672323865729449949863975980591702726353665893865140582556002450225667367864974706822225939528682911878627739930432514513857874737195886560235644476442058345573570701042796884395029439933286634292889012145554194874661163854280317385270192577832167776992839326746700466541901792414961686241297562184671785470658378846582612762463861392228041487081939843999900302875046780520980151429989073095253634825101705344801655234719931331005476621426182414350356563680809650802220080496595161114149930832763477651765132147240694895685852517410708601468254844442890834535097395126103722836568926522444282129981099173741130199366701413097072054692564386181888934188228433118198878620511682090399546748139636042243962738154545283726101062768513372061259198082590015534922136760071434343256227840377502374933062564772779253091616163370777622546070794360538079000980501479624767619913398564983578810848513608316810530743730164825953717559847275464321501143226201754187985536484759669080209241192516430506861739863456376311586142862315053263057473950636186508093754488979198054352871247304513401627773466586702164310403437455735333658920122699609566053412200690368094079454836916614953827337636772371105787706117366608954906378791738596412215157206405671648117081576321869516517063101624072916880401084959963112243082244010531911883774777810267833495850769136813567595241025052596043264575685759431887846920583875573015220823366158851380061095332123069840911512393071831570996497013651615602544184856363274423960877950043736442894183743368945359758004546251371310270138883965088119749164118391024789257286226446270011208178461742841328871761040388840700086530528362581314984777995701187113579422750621252995748967168606080828856798534204209563032003994968894198444935902569168830639997504552807135599826802536304793487474961060843650641570054712101778076940034758857983431296443408298240826614730090973383127007499010384583285172937056590014895533765796458510630749962488720870304197193625631778866232310648504822890672879098051658818696898301727516577377397873841077055563700984870777814884873805883644374820617955426661463176068246357626568684066345883682142181622345107836267740677778250213974429039220210853066280151946507092106028946625045474085160151357202807677132689004798427960511385295364462387860867444389277107498044787455599441751073992954212442586220273950752506739034459929596711880852150005760171574735159027428121305518510759009408976717929985548703886157245395257353979971338471136619299629361178833296903680113589921)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [37782354875778276872706,41523386582591302620895056995357951096073596995386225981901673113089659397,7181662175161509196549561830253080866718536199,170161143708827887200401932223318315529,421293562849814299896920041481812728131786717651529414598133207631,232507247646760932594835634794923805282391566835546757559811546667967583146593,309512165698576534438826621,2979319312412295241294102837862138496338518300393204871312486475518649,1897307680016005822317819685465284954742554875071337788483207297618960108523147988,11419321040603603778798250189558584885095191254,811314918943129740323518351440617736688343,85080734143412213646149181190763696857,19959772941321579456357981559214928,1881891328335020603547405013842,1881891320659878027793502327635,661541779402418852725688618508956884958029799865897850,154208622293269334970020689312284955521,661541779670104022347066416497930009520546450703831966,2535603468218860605868668310438,5419350256864615241528841162825374801575981962117656662980,5709671415985549354707040990286425612628939720,11463263677204340705106874959490401371073172426,5419350256864615241528841162825374801576234187886313788369,231600633936593972422691003312421946962013804998425285687789344427753941685206,2535530923518062800807100437467,9318680482376395413119150783523278119721942176245369197533,17931472489700003783896905542292460,658863765777657485234055172336614991254509,1043084772934944091772976478839344962020078125683231659154031715042401679030510752105472381951]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2143756401622186392363248872954761489338831228012468449046309886557836485081872119320964086227765798827603401318506041418512711520175005768355023919920464783242131492073116897834860512112633030183727146060836971119315492871184881288818374671717185088003270347850377085185488402748670431359544645404535513971279500520643698048556241227673644405105142355223682479460732392478476164640396270520530785966176113342607001881589018977345909714858319878513019226488842377715296490033398591248654962227915922219381923210701088907759869059900252778631151080340185265510550626826116543689385967793398379534486489188815550634836686820914902858916582143653786864693594511844438241630688254488979762018538410223639606677317411669211337847937162976817966662159432493166452683228346254337289094885886087002511637682303485366223662869917696573446067736140312437630432599321354266322431648945429438416851905810290439903430202880470453500347803462911051709666004808267040043183576547011964840644781806861806079816450647048467453048807179371376424306139987578220652017432065436308756711956778327193030145163109269549326331587436943408180142245550624316176367399677485210546938084598329682806738521194789627667624713041055315087864983736207492708649330996169015199635749460639230565860071882450662967919924863887478564517583340663112965476427971206319098782040074157895330433874911766079120879594082057473919255784934488406321969377164493946349533816637380202072634011357673010354534626390621755775823971183795120825953824166360579035242964082454904643293207217064693515675739945553132119347597067799910486379660692926622969330403683836603308076051660266095549965125152841648512927325982816977702712577346014833689882555450164496133935159552100376301577603993108826383040327882587361498899695662830515562933339251605516731252817770638218596527508115533869181176675281288471892689679697985919949236550354084168732865510067994150108778059649213543813506047053566720572812574634457049278044478904982098575922866303441476489118261712001710125630282047347988697720527414475407195392370244679530349976181616408485423770330839173773642763465915294030456341969995812110776562544820544976980351321690199152138107159444635838370278831875939325835973360503278033958517479394632195120157416961795817747542515954544125202404203831233354320810545985448699740188675019534583378318067896610787375871586329860925543646436764164365742209528284716959960124770099594970057308117282449061961112396579343660285131819761377936824102920559424233971407547437198630580259567112899918610383757454244481991934346470849079077684134687627589622347276920850729825013910155597784849763982756782532889177787518248732431568197017982566571664887687190131933369705828354412822891063317201763691966845475362179998528265509800455004518465409323448245032681780328831613728350336912932628083661623514610905532289429225682550452297)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [3525804365470518820072444056629,1881891328040485209912439624764,421286129903093249666472601872692922601602824186967918888700662877,20770663211000237664692967649858657,93547077964624722723832677872781006816750867862696,229723062540966451398530254,2426592200061886076538619450577,194659046629931421514093779,17525824359296354383299051371910360,3525852723093923479182240044299,6277838121032358253820262913272820921504800637059702117648,45677368190949369993752153367073519962155180807490,285327154935450905557095749,1017727266439607864727350932459544872616316540545848677,1393922861709602211814303167871899021366630,30911660032862813945169569738184048,2367171069615529478855508907397,231604499224600726851439168726310959376851566066141828736773833513206266221974,9857740691340250562514195121958209343099688378,3653849544369339695538142802324395757052085081459418518983,134803144443204387754768638637818451219563225548938829986152413750226485827071]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1292600990394986487260847217810880385485472123884286626917293222609746205031354779324579806984086149285946796188388816262059235874730465186975624798023554548939328844103633435106547821635120099340480556690103245968028585141905784134069067578164258693852699201152326546492593398358213061876010341401674884319854944996843837453567067929732026780044473302176048610818723769061803991949898768161501702123370654586952851101888002814425262598146806068557538034245685290819381287572757338624659327277060551165514071969886741079806103038812625989197965699802595701681409257685194231912895392159786845016963590490323134958792793481402434256124554771035180969346682816623543455857180962889486746089527704645099766671864667999425384611774782890193691422090909309635491806273015352127386271751549335001096434107865428418190674770604479795071566374058094397727716090527873576677701998566509545393961742369002332233822976429187352622264923442495859269982737007266020792037480361360091905297615320530759885875949042709281883999170364369863407072171486434451619605187269128199980173399882952680233707614282565000061735109042687730351715044341831536649947277491652970803900943057725628527936549233260332920143114302832394193230198521834893310898837616989451614466801734470694492819163841461205028187980074790637680515638036810740043305386539562903213510381394515220245836985701804058128514747406937501674725708122027376614054245037746422805151288706298791484041741888333109615268174700114960192166493860041029548007662940644987068256400897887978083108871142696651011404922099586244081467787279999053972492172601520361331364187153169136867591796858567262983844301440441733335437211448100976950736942372615189677788620075459203084097006189248628160090481520035113423914368161751737422893798610050599695838778694695466151160215771197963546724997000498525639200409689951344876984246544134592804063274364266149417077873675554389622817212279065274597151083957341635867321249718054438340589988724055313755141325273857370089808356163531237205961059973197382902338793900266448817986334975667641810214091349261871501323866788119758723680815865524158249079754592716663910522088365203021536385520621581851826524531923002997394886838244764657479367360926625027881379851258966101997619880626515056832933827210974274572095837847967907413812458499785570339924739325520603051528808360806486817763591382634823281383097946449968009314446951459519919743912652613827483446848164749952229708285642509923077990927188967100365602830105778308574476533693985838728586441633438972793363671269935009921249808209158966132775185052066024609286363337190104146524471577808172826469314866072051834855072443060683349529275622764092061643669375792607073683134217857903954072475162749202869823395373731975604891256891535536219126249138960110422121620149472309825978623172126211672483959171256218525647384)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [130809660126839788064889988264372361251703032338071,1709745439747808646464746079221162452113210,2535530924109403459470811223869,309513050025372972871341887,114094823232,3733752895034952956850417588034,29370167193632089209687298455033672,54446333353544723355233742905459979583084945135469,54446601038714344733031731878584560111935269296108,446024362832238373726074821881528595520532834924943343,811318243473601251715947983647439057770480,54446645640204741794278014950021105408658281256957,15879459189946867707707193136065737963343075327]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 112949869223761274301759461378364400043869567664251088547880396510072786388373406484848230784220695788973607302004824947884409225035071227659503670057930075354424304617685965509747289184745557067494907589330818984847747649065273607921287735605093745468602356006689709783463759358251009759111705532973354706369318375223805494597249396378710480959537383954682160782858697066462915327757818142707465138001788256354300899691532093460868349442380440115208753838584013490333573773119571973444638927228065745580716704704411277998564069783314544478689370042851174398402022217913337247284988143870106637447788434566376576523402056163087416236148524363360171454909714921268832613807979376216414367502360324453200732647141687268620199668448281894134745099163350811753993995714362054820403970926376601774314468379063335384948418788147560452916536119224694090854442089318857011173052117981462070374321687383610422480278519309312776593397693789615672836017043137496399348135967265940102148987262654272299080467089429482498435336752858298951337162487437867831794735315671829104441550926648151173792007532836564144820800019006490153759106071573682340600632721595183366364754986846750445067762439953896288089075857170808749425768001191321767817531026609824879341439654453694114050607992215871709264188392341173900710577309400417821753973347682899507146702570008638284271203339482406287154505863717831971409391881445793718810549295463192587637869067857591387555653073877239619340679782101843864341296261299855243325973212552032575155632073497189652264949514042207453525893437556534041648300402043440903586851066302329362765821447493547984804142108806544114706269599774115537173206324087572984609991477522161127571296788309556117680155707330811495982215117530499152940746213219751949127950096233019525771953210529329313585243966842190521155961670556157740927322483082533318838660526498251240338407331106106959111410985761198632110376331973625367944427057488360346969089706601236701042019726412325649923422851329424117825933373844878829618921798691681018274992709496253273334911260477478398665083453468922006570064005694511638173012996027538824915590555014856235488566346044381430715407695972271948526857577667737585165677027964053480068480227098392758235528550300623226270378358465415305742954944408221409617397198408714706104255907893319594931405216397173593305440861342655510717452339873830999133636869938851913307410113712054115878187060027007829561667036315709432594506403600248299179274195976409180184939698296863329434446938345928928463045144766953188380543271242469223950056981427489196305740219031728902538735031931671555645976482248131196023106924534474848545834859359267540178540055834615251608008898895659800589238669965318874640534447199148936690803922904148367432946393223347745807269684745563091297402445450076)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [16771554312156819898857082886539733448978618449,811318243473650788666383116819468339828863,696981374021564577366447735866307398916372,49017005099412220117898102602114214356354035881981236835834140,696981373615856914605422396938591485221151,6646280926946377362699431507014157658045208866,3595132635038597076284818217253,3426771580769407234130739910952,3585227905798224174878352136490,696978715322273223973710376501420252354916,309512757039222006694500734,811318243149102535327345917434779437160831,311037324562575443112966336169605894505990846768428574025557399947,766302217033983143523906545331211840389780860176357812,2357318323447854634689336400314,446026555709147912052996145620980370729362100501404125,446026555709147912052996145620980370729419275374615022,446026555709147912052996145620980370729410479281592815,2297839181239886549533491747313,296214868171344270060182002,303468423089032045108419061,246650828317073000866437622,5689273029642761483627140739398422334796853445836143876607]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 126874956676646080973626591720736877681538348454614871409446258628440279946754210002551295809982254779381729198873795392363229727016185194361094420135933932742897156371926374543588824595558535698553337616239368504224893369187058734764731532224398564907562144062617879599432173487751473312747747436070609646377826324277913324556125066458613852931538113763628468140820084165705216912722585478443318211262313044177089419514211643523918426134728606364746766812123071469504605509936120874664693589914370665295883803793082075983555428072984983268449045976643465976996746832594290991779267845359510380465015518308550311414572124515538722484131734701223603953190104961882721676175756410667574818085012692110508562655757015325716199691470975451682334222224794343543996566287809857083765655117006200285034391685146013145283195521751666404300543329563546490389254633070959298388596767074570669900041226903424461650620926762207273585481227614495575640868497972154675181776174816629010926941236706923231784859982637841217804588092482200125846877111641373586297597601047475236674558845584274773149498534292200520694218125275679593240406160139260992191754223878138588526947458897496846877700072203787186106196029502095523683705023661471544250281248372024851443298912829075888308684551618640577277531946603972237076603064833070808315979387611154576796793151673090230276396597564910463833180813891003282308209446237593339819990480555404920708272427774667348000587597308561671448611733995816915546506295528402284433285942627441503193272059761616533009104843704864225132927688266431716337237197089937453435908589837176931616197753854640708771877608466757518850535284894868934853973350527151595278204248069183394641271222607796102282007407264469178354718488647389352023769396612330607619974777809395714219935182697443781154749135980816531820899269914703310324772915887377827207824387113178335710456483471542714320788747193968794504624710482765015012276552037324997867211012924111865507296663786869482417005802173667427393215892243890197685518546495579799859461193959181881046505875539590611668369538451353833844351871833209271392304057591626685775445375880681506427958760702427645278491019813707410020043334592290556745569676384381677197942053624762013136563696380603639256336412674758448213022766256439185474837782955882541046744618895933960211294189114580548980273809248026495762502970440622230066771020246584299462116799243990663364622397831604606677776575081305694725721894800547647606970207707966080469634975142068387620691910731750955335354620489380947222939945910538880844900674626234765702452121825888178009536671575438095427238737220640349967317725206866125220792160423550774173611723761613449126630738149077822690460814544223697685843500650502332162750452012770118534212330298221360650335515887462220613360944012134168685678330811755272566121527046062549)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [309513052187263525489170988,51425671262833787280368796842263789445143592325154122895252032,85080734143406171230948717427214670408,130944373988995464714593727855463258820,51426676753537549587320379518001804853126142558478304304454484,85080734083956028188793194526219590492,811313589715133955407645447633557456346009,696978715322273232443127900230069263686555,87698885795242417118624508377837695687765621922718,5885372587727066921821896539976195216488564508356793785247,3773388746107648353987053837216,769328622530751578547887532566264992631400280957574052,79295384934594485276940471869665232732738017876901,10705468509875218005496040887678756621804034982,79295384934585180194053495268663214088534973275047,9946992691406024263414241316653255153935113128,6277664515830018448236669527718974467090295598044035210153,6277664515829215621409522425285879181232480257029819915178,9946992691404401611212738039124939886927207339,7181700286786604341657469728209113224758221740,6130640734379117517302400937403413316175119943874225560493,3525804363552057436403429170094,3525804364732721121328054295471,36963940059182242276852939231785214402382844877523935839574960,245205490938991485821525992597372178900227669392633673035954314193,6130532961784515094962061639647446277707981446739431054295,3451278005685256768599262982198826018603797261938237256147391445130206,3451185855019198257167174822371554241240101815063650291440365649845225,6155208556076385538656585983871670404449198148682602142703,1361292982524630194153811987910175198174195,6646280926946377362698222138418611277987240948,6646280926946377362698222138418642064312818677,6646280926946377362698222138418637666266307574,6646280926946377362698222138418587088462863351,6646324495054017995770429891547589853204896760,6646324496383245991555345764451396913485241337,6646324492394912967093281292286409420603055098,6646324492394426129836836063219522974715403259,11463394348957525418167056519848409022231141372,6646308158840813924778497021213308013262068733,8252087027740962809321634814468914142784543742,8252087027740962809321634814468962521564765183]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 3588483192186882079918106419450357553918130006090072765915775281653641712176209421652318571401494491991356502544479126671314594535780688677867835575185047391271694993185068968918817060302333256148462040056648628229998833935582490789820604874337472023433058341751099704809359431904858611005642569901697078397239264365579633747866471239610693383772492899299101182249099261057446745899113845813171866058564834852645576828923695083592010457242349298601220231815905434926481448989246514226327098510462005509278807956845561575684782418784515553315116101339971168239533667068987143287245975393174814867257357611052008748342513049776100180084820730534474626245580367132963088530055981023678765021975953239423089192993706579375404696191263995401737106152625930105497989567389994640630908800341794379913640911319335617214630069832127265481974818166629600986706888278236264153739205028694407152390519267766659679011260519756995303526058879020885368442612672492021604272397337342121807731586434159844749871042779963992996375122358614497437309835966134124635153768448146343219381997128479871492235577389391875252890894744578796708941315031060920269565012789684937989847880006692829425496186510172155413494950807313052727434111578907128735067324049714979386697919197535697246521503615712842790520759801902230171035000673661102833278135860190765921955753755128516760887555771588467678424786845302945258994846467857915205182476617836329728312342697439903569069208113865350198000247649127714972781955526146789161411139583668774957420369365165292494460806069991326570481957777171333125841841106133275587806980068528176607667889601797960439557089055610912420649997869688962942422858665795106941080455709903840143326059923844352222206266510686038250950682994200450271069159951934318451706066514453132824306877486973469813124790564849237421488670407295998563889691908971416495407701917647591516076702660750191302494000336876622244720974227194034494010742234511288340157071117733213933636836194056577948376100709691576196949213964470028161853115929289850595544024673253284969405174082563595082563281995272159578222356491651634166482856273901848732515853590132139212978616442743934109500962954656681994964496068209536491782681599949569841601955091612755399816698901739221493577733399116175387643699995658049099241864331721250080823661015191161313498687774617202538738927212197975745751671647565409715703303844993572676081699787912607688820531410786448679409728443590543861728772846268678596812438287718315265247304830113172088842603302673352750612280260568540325366835686214086576919537611954858841573307182620032351327155056538834489910115318100312505134731442840717116707097043732933606867953857976096213156565971299389744324799250414551576071585575185418016431855405667261752812848488820881722825310637333819339633057629430131460469854299094280346041544563664453326884543739735798986985298773876606537841087139367848047081058834917138000536325)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [8252087027740962809321634814468936133285698560,11463895259887754991111807145664329778262367233,8252087027740962809321634814468966919611276290,446454606191619,93912185367522056500694588740918227982706786884616,93912185367523385728690373656791131789767067229197,28041753415712228662286,27156814204506832854031,22138362966560944577552,37782318842579989978132,37783183533708445113365,553788186685286042372367333255302940602923813815770134,553788186685286042372367333255302940819120785453931543,553788186685286042372367333255302645455018634462944280,766316467656103681323696129171179258870750129289092121,37782246789375407643674,29961115688649226378267,37782823236932497726492,36159041238945516772381,37044484954483575249950,430393384069454642135096351,454574999821000794426858528,413471373839685868417932321,454574999821002981101984802,411053227052551430178757668,9219939198212421056348859391795303029681343785621760433189,9219939200770271978133244097489875414589316668716210904102,411052636774753270959332391,1125480859156800568765664456982037638161334299062623272,430395450176852902573923369,297429992097044644074675247,459410703171490512589708336,309508622806799680625990705,6277652541015148612018977545272298913548145941959458708531,766337660232949508879156382116192906650021277203356726,430396040454651061793348663,3050500671640547503446545816632,3367377055251668440787756964921,3426885220092193398406937140283,3585227903141820966268334070844,3050387024349290319090063170621,1267796895158452968055236779070,6032465227098019305988519581519032643752998911743586229311,3050406367162404153156858862656,24990355139261861711595941028224065,446024362832238376386397013015970281390465389161143362,9411969097029155306791018624080963,1148878351621520611151496073465548388621380,85080896432363335289399092184634809413,20284846164659648968971856384973895,85080409585209414523171599816181046344,10883972486082852280463296035518638619420843081,85080409565404791746280773473163500618,1938410543051345732513676664639452020661324,664309613363294855772438741512761229237325,16949600934236530676075526726183762425562455118,5575850609245694561698136528190170769770601551,15967943419271584768132881035902206019940342864,446026189709290491179055263680931378307652545864817782,3653852537525183603746607334317313467934064106121003457656,870825558236281,60212190480347674467450,4139818997736120915357194607739,4199240119621819168552352570492,4238854200878951337349124545661,4278468282136083506145896520830,4209150892753042071183292914816,111410470017,4149729768505872310988493053059,116242308228,104432131205,855432395447430,890616767536264,899412860558474,28041825482103433354381,26270433493932590259342,18595290918178687573135,418307077136165380696136848,9219939199674145761024102650307142620880091843989867519122,3763492480380850224157237894291,3050406367162458202950262512789,3763491271455210764510153858199,413466503827186209398774937,20040496464063246469207341910645914,3653849544369741141628130364659455613013412801790608104604,736370663412243270964972587392248269248186788675738781,10385831768338971542009828029914270,3653831584341093945405573206771983708424074281508792097952,85080733836329334115085561462459620514,9412127572699358420772087777090724,85080896432363335289399078984052726950,29932286430614594444723597406758286658940253443281098248084648,85080733935364537700691891021654973609,3653852537525183603746607334317313467933847922343773396138,664309613363294855772438687462967288159403,9318018915385733466558575368503488834867938402636873522348,921946295135489811079548357355865203400589237971508397,6646319050535741454086060692060425415499209902,2476177510334213595613159972022,430396040382586855653432504,1823251401943164786374446410079163196223701790632685631087582418036573689050979624,446026555084694370080452127408777669891041113796435247,4512160797389064718213509253080974053803419475430253452592,6646204699707367042408887001651317571484179947,35758025334301787447088355618418600612791206814386723855588858,585825537396718153072548452056096575792484116915295617040240500223]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 11113335828178066988648261220679013785767917479950306886140949676776577248550972295597667843868775743254173273113254998735191537489497380721201704161286685080480657023414897223822290305327911507148803688378785282029103591542089412705252254059047083233630382763860828215566217844716734771640569219048353432946278919031194097119061915267691251232963465925248912049311396233776125322723087986538638054573311088271187582571206282584535596140892184870765782890985448933548034644738975044604363253491744667723575031871917191354396147479256554940829136458902156777515532897820118681116461179638084569088835104075373209575145456324567680533688759202234856901942339311145359760770800285699836565402642787075269745818725486084711135987248476923906691521973693171861295254611541881965526251977631733124673384649974987286966288791683235073906436227991253891658497362142864975542052444055051503304121496653257733840266794796856369338898616909684992765517318306935623172080820493273866305825497682592891917201704080903822554993238295440286947668130685793808193634452714482805011565727766340748135574616183348063928252466606800604337306051703146391949794812747579220195575487266733385095022684550923194963070521572508344324263586696275689655454955563255283663773877514787870308117953456170544713639928052254955442586374603927017330810443685393329142750909401966450366513383661324877471243145931893383271504522870747294823082589633546617237175107373678528001941824863461489090157849266633566523719354033221011823377627782814268819723860763171733303809563851314464096964224068631892039783860298042099966312709167932126137905889807696405994177130878319299148170364469347119001626228051204216879890181129558919224035261454092837488562159175853777467717289264343576679246639016686151913103996812542038571946474715536624318358878484624021710578219070387500471970489131817631012781114040460277831034741042596816460844064447621060751958741244993127286345486270197116634202520675180539798332720110495082594411964216358359729925106319699623958979781319080408481085417197531779205417550802425618190211877255378737124521699368177533661768723895381661258366244093203323826536573463692331222234114236334350248320791101504164400619227732442386160926817502087948229105123442642675363299908988370056012508312014155254869955154748895174485069773221259897544898612426090002119838675091856969465154919909102484664024633086076211902463336357757687428993619347875177618174904592106578915414055259989785628125078182991067334711484766259443771124900178551009631190350139273939495535320738790595345682169994375370037073269295010243501012104232504244173611247199098745771192794076566698198635226016502532960195024246986634279343873309805558140341050036180260953294526777327709446824998688984703765237573280426847153914728215097664575865110664130289459015226830776216449794885601119802030620878105454282666196055767355400133673239969977209050222162009036412998357127414168425078279644638520881058166969703740614658001160310323055479630492934464459035596763865222371280358292282367036182743263384078763796942311285623210648691265198026018742548300082610035395133836161454765735975196615573893652805675285141914536054712266495342466918248857899296589579919687784566337718905562)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3525804364732721114722126159435,36454189438824588598884,3050424501049680358190332305037,24989077512599129068293976579432078,6646204699707367042408887001705360767012626164,51428000778794639952509846238157859636251249617380396437004037,297422907124182857357778736,3050356800613450082211859160935,3653834573477050038491058682518288515031559145216361160559,6646204699707367042408887001759403962541072259,54446600962487105722909512949733543703418847944685,45611862812289660714068455014209529164982904190005391537372578079570550783]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 21962433176763035926201378667726770669274189694359621443543504182177193957740492874831730725196521600088160423456723612099628285113269203099098982062778486111441368126515471952900734872635639897257638033230589762481763108601964747150670426921700669520282369045635364163658069602469465727599226784021282645602670958524228090241124059448332164458392528876129935628994189266148534180599634246388991494820512957190533753868773474627978142653242804998058943496791247580610290387797037262153869540877134644704139960649031910199953748962583390717654503048504977439303413872232949738852744459846067235100048944690579283934498640675867784743508249032258986363493343443799009475045059274701824080022745829118093463845478001985498585252353493717994912223928101385548463111190447652583320240728834779874712771959475079208518243919033104795393791490061984322639666526163982468401625002511721061311763077820817607353224528266024804339203446066472789772202675363191161333683733183125518437170999405079617427413799329769125417943611450769410481327002462649452178059319981359744331351564483196822182062472570508671850700554838961789708524089183189379688050516016134522722082826505565597096579224344135874824584509300064728738932595206385702053532030779889018095784949059720236677658488061679544553229582340404969279930914415176076756827510179078460321815359266870610171489661511949312424806335336848715119869278561891561810559101615852507164126862494698544004601655076287395090402093430198541813130679692046077609079679468521588004837092726002594113808487578164244306459498500167772917945925601903989798383629278603489874262317274415437636569499378154092107883033817247207090652706628543825298631322154991035750407991585431281128318941065082079722249683732028055100664303203070951117725925620397835909077579842095532959701887227186068704483379921469943580806002493061888883541916751088173861383615130828942891083281139408650281284085409571062835958610874121055942282299876533486069896208151309695147735638674695083840808199920791527783905656730471965692014082192055111049446568301458914628414267447528474426619033211124543260252937396203832291099634868065729480731317518221886164233967948660079777862884518280311867615794706354871016366509034490472747314285656741596126950507059309573210990937947174553410171030244048930070871456740839043977714739431785872333213419531811790850998464690196955314746225009871091147144309303518330543458790484727163891045666925244619798653300304716975176980043041689645150250286679062225568131825938846174910161001410632461655603584415251457947171804345400794282099213770199465938596004313222723406643031902943142793006256389185083111631099891398096665303358230902557423364996409068649496817010326325202385884548278050203797274489170753507126026337043514167360534891717630178740085212082950825983949)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [163510459935291870470231136093296451694,811304284632246953419053589020385571823764,93542750993877494132078238180843872692728817967265,27585315141253940271372237661692066,6646422484411016473100232270850847074597920944,7270854239005615391094063210472439013348139194,10385831804613682916967308915269912,696981374102783328121069743014836098228507,5321270540422321307930278305333148972486469168739954647332,33507749037381269220240975587795237,6646313594053601772791923990976440321467933136,54446600962487105722711441334079251363423016903122,1304416896534496119187052373966542383848620803901647966594268924118422692932903423]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 8485364881318277624129148583797185929634967903840819581219548838978925601997286492015441464513618301467951533575614645417455680433220076429596423340078481999875749993684076816560289495812709504712150214586903899719333531839962235879526953419491978827490355426914598457780143331743605997430106367440056207397966767605474787759732298742342671417879343029921819595206191603648070952131443710293998879913845563357585382867315486794643837655898650719938917900324670118930212769452435691584846941586086127340600559899872048095726199737027240539018629132990547645962985877983887988642990590021303411149844663450410661097645607014297105560405449414399166199708581294631665204301810722130896567608741409479453789331658052372196469104686062922432647191132748127833976142172818705234421264720745179270710057350669083955593938905680960888866001627090621433775754091815944566580685784479082772821457144405648745663392789766272240910577347099702217032520894823451482180010582408689215284223652072862536457752827381438950357267981088534494092010774721720174831899719492502989492128116020326716720899360140847654549225508846734298179983753355493680104125870925271508290421771301931122038135301897727352998759496553525742755756893538010067548447749927316276436735381112737511318919705455614071826597911684064620643154263200341866647805335929510017859227783674570400887339998145052464954986898325151700196627603392231988998730990516280961193833230845517649541527540462925680657716772602128627569270745933627182819798659471224237040480836774923675080650807500048663135790003590004787713535776405298307583946321500285248544967022577487851223668066425191655906942677962157917772032832036889057394377282799498326287564704600128111680615185305388735580478614266889169294274264289341194122152329049391056203850477872179446336147092626522526387753078185792399757569739351653382828068004019038972592234102728295279532547908153241891081292681247144638361706181069177014894728605349586054975582300305313260085322849049566534437370358265905609012648016735658801163141298460151354704551288776509897487939226319056803926046801664076233043247034653788219975946586472744998330154234830698218599418000689642826927385851091743649166373850035212323101405128897224251007531288140885674056764094126761043889031173521433574538385103636643021142460195852631325713537478759733958902709434987069512592828103226934119543521023248514412131034581964389852740567598833704908612369861659305275284627454383547395195701458222454938924883380111502192250432877150745204347610512455349525798006842198382170263891100578413269923171661412165076080379698959904936152045952139882018574731326671194834391976689142375704820836221846337828124956262924146441793424669267902138927648928691384098451912197719846129726315413926495879006592695233978347748255376327418332888)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [28042438037623453114903,2436495720376169118737812447889,309521316328595360207102683,33507749037381269130138197520114402,513811922008060474848076534,99036167557647333181036815065965060982,86602893121250993709952573407056003572394695254905,182566099571367946927137662,33588878675793662202545141379064704,295012731132145826366579586,3451278016533682485429317929773070634024453134403589470134032887899014,811317577399121310155116531047957976245127,23041728512206244876067418248209288,47609193413704996082464014561058414725425796274037408293381042,29932359999374906053084955611261063981587024573315583870690256,29932359945496282817471886805952671702293071982944716690744319]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1781474010987156542448012521210003748747328425884841511380747492189909949487592635019919071593195499548109976079392843013884046571907414090897550904400392886955612229135648575644686097507484817965321639642487020083341312173054955279562178974048791473539455136596955701809987288006733895188601423526717439034029314413089809952833461886264130169503136077364402886487174872147880776841337636688642919365322119373410464453083524339284490941766138081335395100162096618445735432781446400292809175477152499925461471141153265962553480188759812539731779669868523950456492890994958772760160927734377944466463351857943255156066889197453331388452793851566156830170223945332067182910351598751108946299954842457082472617666486106269083910925767653825281228377421592074748637282608691105173256011609254950506704329978709320588118804822239374340951310219757295228481194717567630394502759736335443293217064019429086773662285812439044298449770332604002867680627374550042788363161627147118714007880701765063701670370710542198540712098379969216361936640471572699698111945350546758134020361372910026105162469157359038590191948830313839846466058140554263472972123638621179191031608894299810357881102474371545618864353496986577128092920281922603977282648104296643820825149597076645247271466620631845050291618450102378114364576383642989674052977520919191196804731800032620167391099659328551169676966477336020385774231592333759174022629878621563473395019983753423903985377631294290191552148512874656431886692418192267141240020078354799081700763771335469310112721465680595350087977964804884805677429802353291486438787862690519899292263922625191492511257065172950614442332398285916671571763652955494374290823680987455787670105191540875796234337402395358354445368415836964885496308579648906842401248937227940149705275840209024598144233486705848843759843344733946196376694601442122473042573164180678282120339588460598077269536188414049902526083454865235934522625763022413640090120587657619687853415513198794183604937098535390461246006230440722338586187466640910032329738137771622267570608357326829564523687358042775134283985621290836505116152279847588622664325465822749916209071135627451274994122463783540924901356844477974546925064623046208220391376344690935029713259149893222386500169611554747857152509901081028690915614914732682070075790515567051745243233973009589550182246369337506200140804158255483347176344697274594582313296813815907670354676658025481146120981966993025917775057373432199993194592182496069460129181146273733580259933045785978626423516636952450808287159143417180168263031381559023806693322573983013145098913494136726484308532090786931826893011031877630513654516396098633625728384960578270198883467040270919484581274638542784555761108082750960761825972625033348351080546900961781175945459683768795307397911369114505425541002839474736)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2436553755899456908317124453424,2535598632220308216141518103622,2436561009454086264556117320815,4110115682525761090597178860656,3545749223199817133236352673123,811304284632246952209684957500184344847747,9219939199674145761024102650297210085903344078152541201796,3585221858660368881321847907718,309521315283769035771766152,766302216989305425887834968826269257275743062012487051,3763492480381300687475947529612,152333951475410298781787534,411425557334394944180975817653297546429505373375948471923446310294,51428147874417300096473797442553607626463880731743125041505695,1871972089624493958834545321376,49016220629322227165673518113857843836768283683926743798703521,54446467228798635678557866039492298925481841845734,1002315705619513769005687865989188976114053880166321063983980094830512286423303431277196830207]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 41970655151301534296258299955735583481501983566631554811007347664783394220658984804843272812648880640807469651337519683521191467546909489075744481764484840315464169577666380578587291667189371004119911855372219065795976510912905183360429468929848054941570408789593216159388392974786322896360104143442321317504123956729703632055905332207024226060273989810797542979347850854290542745198396967027425972692531576544786548572485819044805190450816087862806279809433159802065191777084918279471864593887958330699287321996965008493602799966866293400678975657850218770142383486862433701908631739615864745281512004585869432616151493307250263464329907869625209518997019454185785751302816285165263948025379320738632471983560520674199513175164557215058431236975442161644189087080847293865038391213653757509087320973524466298928648759124138797927000082156106337267012505879522895931206979598196663944277963425144052002292769801660140305595292801438365627363128140289040134484341024460318019226248642121765820610220009969917636981450235649936039569228776167745550531292059126124660657689781042152496869823562568492690682571972548292373947874558791898281866695592035662665744566670121675452252540321998234717405801368707990347005874001526279497846344964975366669016495354598093197162568703929360875552334464879958723399695953333471539859904121692386929402700671760880582554291894182800014171533543375236475874377014963124513314545406297098538531536173719719651409270368630487244903374743912323990792996626010118882832488614937314171285054668283773139174477418284874327543952143950773508178430857145640511369323023287695590054952932835894567674236567953823916679640099695918529976999439486667194368743090899225012524539283972059395595767573777011984274611061969621204608002762508222185981993001661039484868934475452627704697489137320392684765123306810069681164613395748006310810349610496505663572692125562103876959822100552073375743413897310594470530716112733584891235634519414740238779867980369425022744153743556925544528456772363408252531978174131348965006902820706528676879796662541735527908186358592754868889986719236625696388073180307508657262781823983570129779700320869553483138314078506661064352391754551279348616506655641127200899056418279758426778697151753188929865063634790187329766419632380750949276657250953360978933808658481801094763254387401302500992827587531741581093064542114109020805065083439242055263679150414936848706272538823746228987121796685234110477211158596690688961371869234840636290164321236947960971342514434019310482410555160520469868134757126120640873359001078464400368144850026401956574232728275350101796555929283924954546609772307352728010902140130203925369149228972346487164802849380443979645073263567114889121301934897899260812646160933076615465201467356517970978027045138107562157908312554620947818341207137594601686997741625792265298080066)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [6646297269140458456855208256773929283143788102,311030293693704323717989006769774025359178843206490718693365540604,47408326155185679174263469619538055765229230334434195006220129,54446467228798635678557866039492352995065649358702,46407672874897559124588115189997858835401592334192,170990712239926121134646765723627798431249741658333997066652492364225534650240,7356424615769218437168357239822022791839288033790682654593,51427829336838296043232058562629858360657877653713873217185693,2476109802223597346412715403167,5689069474250022465392149484053646785152359477232937134077,20284846099372636997235422577518591]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 346535585371271410052939014683374850672010389589238490707265065062770993270195205173958219223368315606452666652827908590676938628183805105052301413809508525040307366139103186879809155825751464806601204863616651798408081048811326002509931799758209432294179392964230704506796712350561404009306570640775638051681394364055400715645796768208672357391349043045929350645937280850595961328605794116604521011172811147323311744936901392243682874966830240976818224065449305070704641597126099888812750267284827615624147117538160859412201771299939510262430507098976920358791498494721664290970225384901240045295400100079757180747277185981599170297773581163032367640961400402981968257845805239859317341411996835291904630529719844716550033275533600285825856957420448981277157280828604290028291035793308970257070898511627714309326272466378050864434498201241185339911516101769744027199602331568849020018029674574499351547439002307843936286346209834508520016057581533217847516623326754127780345402599157169839880884587965635116019953235673486253411321623956990250521085081566306455583707707132295517963429896521674288945462257120933351247639216089323511439352822171338139071575609627597454342293224149506110536741633082529695817612453371802488314526237247307673599389092353837886813616259947815053788234566425501128715633217847222233364115496996822809327339351675220975829401995346813842871392216252134130515664956840122966971319665657653654118387335895365920512705582888727832085280166220338702129676061808954551818235971477299796605414295758683185309148991066109589306686376366046674505102890272214772696598869428450054836326660032333773253071357596112618375020764016714610747941218684931855188918233314030256657133596668760018720562742625738211217360063197948333272521429780488556856491474095309916192908612948909180198762394811790082538703663059263207428017334631500603963879928211514269278659981201356527653601180969569029994358114266281107611165013116465706874233244414777707818162816537198752730681071445044586668646086588046355103720669456695337389092455837740016153214600325281206400685625699259498327042354124551466539917887219460136639811757365600752543464709846349772348577209121568487156182484985104781682926099893793624270794487403190434348063834516807423248956658086223143104680021869817772807025526325138014235968221991819007585444821561482980339799991905867102425828037188005822360069341178538535295704930603068259837290325958427885169208890472339023831271145886449016460605324133713401749079933511597790611010479762027227171586247461578802700457060428424269223750469527821825676771463637354990632100536052878180962131561797565267423455914177215727184314406265467168253173955855826479083045309605716622713539497723586512155421700365801242083451096376692704275496738756776)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [77103905656923706592079835640368359442,2436561009452933263878620211330,309512165590534122772392070,188768306279685759624440308749726017742,170161468306544416700959525455744788774,811315584611872370221583039156971105085876,921946294912482359094242125940508315876021012175415735,6277832119739475697264677685259534585935452045668550371787,421298586002398326280531958141010063013782019348560195983753800146,811317577399121310155116531047957976246739,421279099009693227267104705524634169536937535432766585429073783270,3451175976165992781695820429319588378052463842956727084196829533759987,3050406367162404153154442258932,379073507828675984641070806716712557033511357055152467940715749876084417128959]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 16542500603007047649187471646418437067865618625254262423135948072361111542280852149545104738312919118060429687498675960920944176629017271093523627324707110583551457069846164684048598218675565471979787808497181467085252950705349394225392025108391425171622875871781625892480656818588245215524374991673488084936516659969492071637646010574304585882344768603557195440679644752586758104700215895737081630348104512390258311660176271956430004015176018277009809012558931038439777394651577478107174302993213510564740758872027880594282243779718215737675193659110206845914718215641579166240954645123562829409965943393832501172085014554320145546920778174388082486265719809307416513875552382713323170825541150068547550053855955273504549425549440018513052566477664440743999319112912534378325520132289403587166027657229984038612559052176942370559709348023572565425341011047156043409150474102694803748063068912965789395939398573815285162849686394499688841024309477157447732859166014239824631880914535612786588770069286423285531313853915433466137944436896052759641005299914926910269354947488399786535183161940271643889552397065893040326183260806890563021558275397110768602128886642119639315402890711583653723929208738248603988321168382825828976020969377128541619053272204212050165869692959586782778969742066636464938912929288717336125754329372676502138007565665743251912642205578222727443233112181009427604308045434112941787612516817932237252618027189027645060368812653968969847080163536075979022561338219616490571130395797735020445611954921871913629136422565328135352718351271753059473752971892312214724609984681639989904130237100247283061624431035030537652846377659818608257629431699956864520635997271210907141054446152972207365756664111006632635512526084567374746956383724862223002521149041381186039703478655252564918692749780359394797795657728492702888232500408741157874106956281125484409671873026748111334605399261299156226241864266304080283265618338992362059066266095190111870859856109133180265365739667327973574775115855972493207801911094149453101677242613401415362734004042007453510995489381566003825391610808276822675038138830325577625559364315562956545629770825339616663292891558135218012629797925879529432670200715281086139281871417569788395839778986452121219073576700562147014194471434009149016261301525089578009313827365446296737720833918922323351933660923371673578922476808019174785854544217276228845232963955446573947517701958135985330707549283206123997925969549108017414118125613920204701563545563987601026018440827412766323211899116535952430958455139653096082748775527092563272565726955559872438346260247713404882539685689487724146182424193961510405641764506059922711680875786503041610423909885804289157071718461927055552800973904054771307586574781279264947711877235511076655766702349513602783879635260813141792)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [245205692247623698013578260686979669104178278177470269557981375021,49216131454975581152758794494939718825398086138904895581776452,811317577399121310155116531056754069269069,20771623891165499527020923795073885,20771623922597570891108249540291456,309513051142386641504398229,11418792854572780184529237316963679940010503160,112907647770192355148221477704761649788474652290047]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 47672937661533634598425669231094892383507737305612052285821809020138653895116838930463873065285696485816274560482066819309539242359283188680419113002518642778204830331433092373396157342767996203428527178526829871192400182466393812534888651195494588273422766203758670565892275029299364498852124122123149788868258626929258638055675513044306355454331231177143845805652265104598388204393047654217882512664718885340026615732148959760866712895882136596284117010308562971793766559361108208558619201514301738701481574644100981689650903125820148871236658175986394926980633729962402031461719160440381000518924839901006918155010981120207765238046449596944655699168997781574401127101519658953592781898844232910523389885706274611505308495138760206447432402912865858385953045493187107518589852991666513998396670872961985024628431559039488729345720310656799939576018429715946804279804450365668417266839207281637613931201326166080543614678048429855743226464698212753849051153542678977528446158659499890948023504616934524347533464967455655382734660496541374571545853009924801294645583469139143509048081706053562285017356426966823776957356857391271842253156641512633531406267484898289588256154586986881628078879061367696447409696162931079854363857565723274199311938232282226237280371966812261621458805095666709385789109216622145551395632320353070624284007695705602707252222374808753131182951991045804050586938445882204149479086816158386040436709075770276665318155745517268896163594363331484705176143077896483570122472352992152880525688747290744933197951349701870666393466472092209692963627864173671698115477625635883236030946799248483630695878956695006557730922207053484392856627622271149312024311460309603704279891157312297619512203838705386331712121372773018869336184488138869598368372037879549216695238604015240003793926598598553185628388600929469267719147442966214947165609080222050030521320574672547777970516055527227120853855091426365286413781679296708406178280256984240194064472335481222743502091022795563758780751928013966216181195663267200279352864744738493902247660606214245198670461333250438067540885333627845528236070432029221235584624607784505226266611140914918964017366420205549488837882877441526872125045171678827621520752116762489498676952188348593153806428551546660313623349657576722588837758142175310753873531728054623514989985091422360715891552860311940748764699012361376479373070949675626032437037577238221311904633436754259579539814391437581058028183236224919896147617964056738661272469194782161897296976554538355291279079082322340565429487298231591911211927954746708038562043568685213245816976461548974747947790287766299881433156114012449108589912693268328354685024922936770548777158579329547702411411181062050358263076249649859052739120499789145308701041493920093451684237832190784728332)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [33507749034961499083568468100475960,93912185367523386053208927315217858572923087809600,6646204699707367032501739467241616911266278466,6646324496383570510109004191178180069505821765,6646204699707367032501738286469876398284532806,811304284632246952209684561159227611868231,6646237370803411482574898826324753619673345096,6646237370803411482574898826324744823580322889,811317577399121310155116531056754069269578,811304284632246952209685029570972522310731,811304284632246952209685029588564708355148,811317577399121310155116531047957976247373,811304284632246952209684957513378484382798,6646204699708178566574000296635972471294323791,957864159686744513976750839786201073394530881939369040,811317577399121310155116531030365790202961,138849301860041794370001422852227901481967426661459,69062598666590180745426868229638802220839263464532,811317577399121310155116531056754069269589,811304284632246952209685029588564708355158,152333951475410299587095777,2008726676598399287541446851237637719523117304157675030309111547620656,811312925101136062949561367718848948530667,48213830600786560390552699226759091311887407233422399766457843,3653852537890648210611620576953157865681496933716072525304,49419033930437835441543654103517327532590502347989487587356159]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 4623685311723539416899216634278012380560020491250122843453479988357554987135627541639375396446998435191067252712945709401316225681668400573015641194172337068768083269016155665708839383254956265113034946506325173015979173152192403050707629443771481012686101150710992689602395433974142203234259606804353204638362805844105366608832730087744713694526990002863574092280308602329962461444254666905618346427058652463084151534215577950826607563569988625624347054143452557543060908436171493048416219169734384337160646604134745359922295308705775233555076584273270914962117348533133369456898972219281826085906434176124580604324641855614794050367549407453384848234129392408536597725835467152515490476841949824046086893215311985264698494146985824108325870122281263638255114869002607947230746931290055609945656659082874500651094555386451810687461274793656538246753277450853307912302234372413728879872274091608256645795500013273016855611446984514629624579670289276475612351636575586487994432659165158317593394291561798812421555128410027008723454481303714990016665503294391836303562332105766871516132497092511200641993905721793886740678763577839694585814463481498338400421209178237535473270475723765387066433818305272502615791145196909965065541790039537024695651554884762528241257762682794768782636869803719913054004789102820576364082348114805656264267935991598348036694341268503897359799281569138805614114757162366375793564176282491993194407286322660618935574258339224263876551673733358047627396875901634086900791421711845660373282231887886753937898165329940000634190693999543252781133627835443776750414835937689212825951918548002812206982294903039152455384315119423562190843648225995244873554060769748552928500001332801963557220258534673845076565475962330206345754657313985067920819675484728380370679965848876080186410333774861707836502217378924029356375993100938903181412224813903250001376949428587009276238413399784752397865508574393482936788670924553561692429805629689088917202334541480337241961603257225652354198424106550458637275158242558962662915409929067563168425552894814374837331017880163019751819259322096198879460038461043710243271230506134747363920627460277894637806550412380157472661962206116427587591993768617855419067917085537976947104030305534198134507859511023764548263165411459463160489987927412153612591868217640616296080204116952665773728364861754492094408338104751391025280583745143840056918684667443024014455480317002452575208206488680948815624991424592350108125514048011093157069623765265410747587759815725145326941618025777790907702460867656064644842259193393156441506734071366436383745672902065370416815712819623731300799125097199243239529018162718612806676433590785145991517591247329829586289243133154686484140637437878594734638720086728904438070203324685934289936879402277435618234902804928971230051258826778934575614013351165619033657974158780054745332201071842253951843950318686039914201438077581813410673983196644016)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [811312925101136062949561367668271145053986,6646302713658329191870623670767626200934051839]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1909109811093892266459126344164179487352172784001113125853145129668294918119079250606009280643044906010280257083271329988162944198884043378582224517328272162897270595824147508331389776526541144581495761766864664155568010890652735036219083395851083101483910919516794685272267466972944927009735908976613595009517350914772227147930117132059067600962204876596795094700132001443904312696437845037248522145895388286272778158740217414575253792591654623944329327210180117847570566639511584471946939364709496667352004884424858244272465470208327835930198409282006122113541976424834326838353740165592382754996867629378534439084450172746141488351883602598413405216864758380568550681725660079026610930610259485932508991617074778059560642504906038733504998413095828598376109532300668623274614422548607137630068592370953405552272519258081338335604540324237452904985270822727842994074663880291748769068423096749767223303323211077773248179569242383267508227812541712141964801935723877982114749888186521757738705390324464910250533482245139873411133949269777392659751667177671375130888386017532044457892703562737695785912572672519525170587122346811999923647123126090645157846944668270612330964078826857972346166050007177394504561016829876091476854231515931004304409888272875575079901585620612014239562601921567103998719956807393071337274321465698515005675383132137536847604864852351596825478196302726549031692973436113232353013358128666984819797639900337294711851024886586360541553165397022006116847836656038773583640368875465681555207446297129543414470472252283845924684250052777672513723215787517513227070609303306098355986011515607725462801210214577249199625767744821241095562427696222279769256607419210098483944046438108239387461773506352804241361555305519622328685827387749004449484394630391094218711624262796438409245718065903310787103349489393517603488844566747145605164994718819064418965880042679404649615132146120303288236842459525163394388739741966099377938767247621324523280924870511447541611054721505470178822699981563691375472815863146932269502478133534713357343354723021729737541086203853860799173232706033712532445880429438562891766751626405884452686027898856385141272444128775806245459141240601898990173294959435683903027048806294570405376652417517157005628016965453504305099532971475163485117447357943552155336289280891951154488341585235807490478833484082689700411191117502982187855873064205506342901611932756166544149801706523897900994044587907943517326014446073476175459206121771628523784990080632361898658656891985732751180300910368466550838939304551302666891345725985880780033014343781844626006633427348471154472041458049252986939530606550233184131304735629858481707510966900891505765212718325171722823422102187976304655778269658956786384569472524)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [99037222302384773309272627889193283585,125625920423923577723664406496713338917,64281175622898962591674374641496570288695761254357232671191080,54446690268917728209199373889159041792130457465003,2436447354487362119921257050512,99036167557647336280089819449169736085,1128474014286986912271441237021311701949640151688442266,4165624435872975815992862793324059526125466390890452968180906013421990,137757681030514551113789514374402315880849424478634,2534480192203516021865875276196278536413815398497413543038310975205818,84167033920597024851098116616848468903389696878175643883073980,274503512661497167424969625784716784064,51425671262839998930012636094135009263599343284805502149521870,51425671262839998930034421476371926142298300230619966856950249,9244459121750350476059839471358328815558982630684729733615,127326284221763044255710513070525726963536018427823982650453329076205365097986069950820863]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 223654825841127431424909353031136490415359304167178890429081964398104690066599348312426097474202953178664412994153700551555754291320406480286583446103740019889121253596800052690223063917551488484713887369460453500959195459975016775255346489233612061258385802476257489035247425040559259751791494232457168987603520896904383620933886386885283312091519203385779806732865935136997093030830646568689675669787996638232825676834959991766728815425833740434907600273428730731946175062247494438788670263754539123453099506303863007127629662433140990298324867859648808944449179483590755619382660863766687245424099038064920481813046495544134312999216550503085117181347476193053444675856613491823534563884695016574244604084899773335965266667812415302153412542788452932440184705414297317054234644576719009413825241918425135612196300964034167794487808554636732634328965899766065804450840633149174357931650606194832477023098847621035136277902631230008091692484492914901970049413590663506272684479645862715148184828785462303121155027190873032885747173937597362880779704925416859851157994203225571603204274806200911422413878016342343006847392634317420118647843867315269167140085310699339603597612675680706284301487320214507352812643519825238090590873685685573503608050996707362560659092600876764672029595618485106994326419071584959682005611436225467399550110550131444907834340676576219847795383999455052545464058196866251595869359203053360696593987440528133100254419152491989217842564380992638806144786896019224405382128630546599033885594165918491832960700916924383824974550427282459201855468199459244526968846475815048369079461754838415036281564529080561829091557598065558000684843552627490554366592831111594817557177693833923305332462351759594473863000689269042827192711701860517186930334401285975934322873592182525977692301047629618499447708479465508586206174316075819340920361056264542638892027832675309239229471960725748047883637874855770162756965293671972394874623941279424162701925987255950676389344660574021117389530140668829818510379749954664959239427182114454579475503770257631290130655384702318475350753648731974081136261079960277269530038683517947440940485000548884508667778191839162706435917251888931084893141318180852930943824530669647354379243436157859029337327577420581440302636429677157706967429524531510872261180458285092462581506027395977239393518725121991335713033917677788978128257445353954014640052740158431255629531517592015758942057031056795222419433061120898428227348334043619200692832054379781449870299622970795635917900029237577330981346117642951872980786105670427178757534746673253037315482220287441365320466592820097421921565910353158035313776491384746791599305638715608165581409990729882843772005439456959754343950368178328241721820798018168752011813216995880736690100368555145)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [54446645563977502783947817257686148933935130538681,33507709420880832247218826127176386,54445708921790128756305841927133450137102835282697,811315583557127632781307175332969509221286,811315583557127632781307175282391705744296,50221473115563868880358775279074201816514177239688253365220351]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 777908079219043327535712464993106342912317004764419642777406787341344258012447052124416044899165196524801263018466282014823951034991865955955417358661520120813254107838531568810297692628943265058191511162181459920675141597313035001224785307623326665142589766087441710020826820756754414066415884565348326314117603597125581944910434274761023493094633398582679593078928947127095562027650032878686054555018312031030671660837069020610790436441599870182845253163538465772623088393526415028781321115829282043697865823856529651855021967739552878191652639022828109629490864044346489032833453116219067180580293988313982282920551334946120813132663026377149140429833583066730780310889784665207851153199752700505937995975643071509286275542073525165810310215002000597832469586570008723778344635766903248682123339158284365731729154263808157857776541538748230461506646407152311854109036110158733262158286130201798532470435551737204035783047293694671535371766988643920500481782193318539313030870882555418042749703604598077026011965291798008593032303257025331061800651478013455193756229332762211879868106707685067930531773294615177247922014390926299302967166236141628640401079081644940921774438793976798569930008607497573922134729793825886292727910991129689945324898294804368079066845913135937926694599629005846544627807314970047343856078648090576950463820490106776746810500496063957738153833978259675086552129265123903693025678978791874477487613453742527158009448079075960294246969816526958472551120104843951146441644654650826805935961552524345683140527553714062038272502575116714473903598979381668134488901427710755330631238841744202258590071253524034382492286266282881330420604284840040105500686730845777729739264647380922830844222897877639574784158861825126856595810955568845626187508515825402860580353762286761130802082794323648483443846561312672409451785870019751040417076586616458609759213508268331820111774622221706291975213187043990822517231483463627949543058958355673484474162323391910114576506358229528541624552982308895848175978591515236373842485266603284522162158225850720760744436762533946944480952536382852325511449019067866219784736139575857167425264900626204541797199683187186044588029795770701572806386017537595231024489860120864894754543510290243350705101973348905111357675953851022403129208315941479834898102434645811532753329063786660683576243746173628243195765993452671105315590100970083328093758258641994746418549970841592865818355586408179319630466568927031615160880461316527554668791677392359354875592258348180863126645717728179349864941782898394456710423007783830555548333225046607123163465687964019144464462207369500093861044883943821866219039213647835255032541668532657391450014348576434013536453228063968254512309257927511893920420054143502633672227841772674343023121342141868)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [12089375922564371708179779456791966]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 415 s50 29696 (Replay.Compact.unpack 415 29696 2757640791271388700745775013062654172557844718087602851567917456682735885822072144429466118657871027040423188228845212288424187725424435334680705621988524345202691666000255066144134410578263081745568637309629859398579478173969135430606934920699047275258569186613277204940253910245450101817123741754224439290322092824819110626665939220445245455417418721890608723343366778420118609255845890084936647112659995154183669569941019855236781926526268631839574176892334278458067990823579234479870070696901939285345244436865559868906213599469143721227994171185563137717636959084316042760246684358693679482126390944668293829029056594440814145610097103762237235467684145206280815053775613387323704445255330393349909118250213192054385857493719699334248644992658975473854504267724977430098433080780381952210054505567490620557591549463397237590531054920756031231930637199006514925297552356321975984733718814710942108252058325410493708466902841834149855000272486306142400956031701810672338748242314582007726815197069721958442458173715066365641719087733404579483972655847019165067345292521643676338416770010033047172892443614950029084359083619401971992344748109041465467416088984391005243014099518913108635551530993016596354909438267377232811371974650866959931566755899938509232566190016772812065701567082900108215451294374576179445528082930044477319773341036999507734270323533298865596499946204458627213910088268783878379951028169161933208740167940296576460898528010689995687053291036361959797651108484353099256250124850159210424502348759386471240818588601849426408786268753389403667120311898415533995799444031610115610182372177616931467312711459491030326315124024531006452783796726266425835721263373533945646435684512635499517928095596822312791984684594342772251800963484165635573798862735264623738933720091855376331460427535071010211631727803144054415177980760010461290216413026833272592251953567392547282034541974018967224538413524772720414477540824729439647230211551666396909527805115653399945534626702476343733165658700464460936558381816210326278217206029135549297802782631255610978082212689965360365001206634649826568417087844274458685125442330643008833418469685134478744788168822653093836397503814931024009932549083536369926981264646489068894260144031395311556665550636812694188387458552831614807572222704840072036668614790747147178054052112)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 713623846353144735261915169833908217042698240 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 30110
  rw [show get s51 30110 = 713623846353144735261915169833908217042698240 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have choices : ∀ i : Nat, (713623846353144735261915169833908217042698240 : Nat).testBit i → i=29 ∨ i=30 ∨ i=60 ∨ i=63 ∨ i=87 ∨ i=101 ∨ i=107 ∨ i=149 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (713623846353144735261915169833908217042698240 : Nat) < 2^k := lt_of_lt_of_le (show (713623846353144735261915169833908217042698240 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (713623846353144735261915169833908217042698240 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=60 ∨ i.val=63 ∨ i.val=87 ∨ i.val=101 ∨ i.val=107 ∨ i.val=149 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
