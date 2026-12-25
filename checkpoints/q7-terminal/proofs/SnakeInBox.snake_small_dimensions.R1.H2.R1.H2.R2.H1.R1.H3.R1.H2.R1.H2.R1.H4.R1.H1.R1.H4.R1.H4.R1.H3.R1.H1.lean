import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
def a0 : List Nat := [52349276161,43759800322,52349734915,52350259204,310099059052551,327691245096968,362875617185801,327692318838794,362876690927627,433245435105292,362878838411277,433247582588942,433251877556239,46981419024,332092513292306,340888606314515,393665164447764,340889143185429,464035519238166,138546787487767,138546787356696,208915531534361,208924121731098,354085430464539,354085430333468,420056665133085,490425409310750,349686310080543,420056128131104,490424872308769,420056128000034,490424872177699,490433462374436,367281180872741,376077273894950,393669459939367,376077810765864,499223113076777,103365637017642,389274098044971,389274097913900,420060960624685,525614076891182,384874977660975,420060423622704,525613539889201,420060423491634,525613539758131,525617834987572,164945268412469,182537454456886,437658516033591,446454609055800,464046795100217,499231167189050,446455145926715,464047331971132,464048405712957,499232777801790,55035859008,60404699201,64699666498,60404568131,64699535428,64700321861,283700041322567,494840100851784,494840100720713,565209381965898,494840098885707,494839563849804,565209381900365,494839562014798,565209381769295,494838488272976,565209379934289,248519425822802,283704336617555,530028768432212,565213677457493,530028766466134,530028231430231,565213677391960,530028229595225,565213677260890,530027155853403,565213675425884,31947657309,33021399134,31410196575,31408623712,33021464673,31947067490,31946543203,31945494628,33020809317,33020285030,33019236455,26576785512,22281818217,3664450022650534889795930886250,66311589995,67385331820,65774129261,65773604974,65772556399,67385397360,66311000177,66310475890,66309427315,67384742004,67384217717,67383169142,60941766775,60940718200,56645750905,302267762492004626020765818,274910391472251,266113224183932,266113223659645,266113222611070,274909317206143,274909316681856,274909315633281,257312835670146,257312834621571,257308539654276,556419732115589,547622564827270,547622564302983,547622563254408,556418657849481,556418657325194,556418656276619,538822176313484,538822175264909,538817880297614,279308438048911,266113761120400,266113760596113,266113759547538,279307900653715,279307900129428,279307899080853,261711419117718,261711418069143,261707123101848,560817778692249,547623101763738,547623101239451,547623100190876,560817241297053,560817240772766,560817239724191,543220759761056,543220758712481,543216463745186,279309511921827,274910928015524,274910927491237,279308974526630,279308974002343,270508586012840,560818852565161,556420268658858,556420268134571,556420267085996,560818315169965,560818314645678,560818313597103,552017926656176,552017925607601,552013630640306,3723878398533908730531425292467,3723878398533908728332402036916,19797899945310675616858589046214840,9220262507225836201680484721893644080099473214212092465356,35421874411419402932432,295012731618624758158037203,19798008903380193011783305884504278,372375571151522777557373147,24989077518643758166367118157287644,19798008894916531484673210390745309,33798524809561835737318,2525695103050705262469591109870,2436495720376259463441191571695,33797930334414243959027,20528215268028465947680331072147707,20528215258356764188438848204869887,560802207338757,3723878398533872701722326700294,135204780247999487831008955497707008274907452805385,1339507599233503450331789311464524487627027,19797553283410212199752756032049433,162181556497696458340464649410822934813,3525793483072124966550763606304,191337842970913,3525793483219698919154666082595,3367464101453068113964715118886,1377622547479747857947681376623301908238635,3819169040028045612,305890850151293329282339117,2476144861367694263810946142517,560802207469883,37339525026180752970053,3525793483072124966552911384902,3459043806687236423,37931064005943440937290,309521760167618547120083277,309522350535486500937535824,20771713134087657903742970188534099,302259497341767517918794069,309522645683402679970107734,20771663547568311678429439316529510,309521760167585557207355752,99599683945,3060335283479269315645158265194,5442024358654124405543910168334980481301483886,38075268793209763008880,3495149591802810738,38960820573146229903732,3603213990211228022,3603249174583316856,3098819629112496506,3675280381415919996,3675315565788008830,46712951170,26861305980577678692739,31583672463447323906436,31584104822205691007365,27451601799733551108486,32173968282603196322183,33059466045735098388872,26861594246142497984905,33945143970446965805450,33945288098829181194635,360275538129070279925764492,27451890065298370400653,34535439789602838221198,35420937552734740287887,35421207775309989286288,35421207775309989155217,120960507810194,116561923903891,116561923379604,120959970414997,120959969890710,402469848453527,411265941475736,398071264547225,398071264022938,411266478346651,402469311058332,402469310534045,411265404080542,411265403556255,3855521139105272225,4143782301851160995,442057099481508,477242008506789,512426380595622,477242008441255,512426380530088,442056560644521,512430675628458,477242006475179,512426378564012,3927587530309964206,4215817906461675952,4215848693055984050,169344925602227,450854266245556,486039175401909,521223547490742,450854264410551,486039175205304,521223547294137,450852653797818,521227842523579,486039173370300,521223545459133,49586865893890972717503,4323948278252310977,191337842971074,200133935993283,186939257491908,200134472864197,200133398598086,472847183614407,481643276636616,468448599708105,468448598135242,481643813507531,472846646219212,472846644646349,481642739241422,481642737668559,33060583070399651058128,37487819673484642947537,37487819673483569205714,226526510551507,235322603573716,222127925072341,235323140444630,226525972632023,226525971583448,235322065654233,508035851194842,516831944217051,503637266764252,503637265715677,516832481087966,508035313275359,508035312226784,516831406297569,516831405248994,37488107939049464074723,35422054577399292957156,37488107939049462239717,37488107939048388497894,110337102311,551988661916137,37042233174465932136938,4630248007552471532,138853807111510748145712965403288394262888424837622,102284038648,3773381483992306403339210985977,10385831804612796554405292660101630,2337458099824385562577063776767]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 19487385227835244301611358158165391338355206627004081286998593631390354113579539199211770340779141234743452187429377500921698074517452089393787127818776838559261937614501695871333554909390453920754992369124034482347651293732747417303045571910879291250982518587046546858732606882034142856271428897755363599676198309492364483909123590297522740807300273575005715256980661115032692578423100923314719743637350091755611269786644871145455038133906886752372889495139894261587296011453389777752544234319738213859794111589566766288346469169769381873475072481309166730073192522422112512291584178865837531807780115131042428325673474192312558743335504712464322577032200751114940007476442434166327602335589735696381605134820406820031400802014916900218779584059296895619217303272767731367219642905943119944281745033574094658509231057047576448972552318348272346009571639345860104434445657948390650934166111370984659154580223182955674553639278745213341979647643949927927566050289490122407142383038539049588913138441159411855663468371680754197327288655363831737147026317133470610002815488281668869364185374275291752151521634147800728021849887970053635197356611557065470151723944877974277486298158140211666190407518626436852455183969922074504264892210739108579220237225088677723037796318886214757492974593948020660825044531263834710191421658807366319798219388844286638483958200625162094727553626996434665385664924053180953977244557429370322369521503824151447303540488903312431858896011509590585037599079626385077988573198338652354445347508039727155730306424581327771984940284538661097304507795694229407642013810100057944173404456025110550666762553923343827635053547231364455033896517349140188940973187172018562564576690153696059462530178966398176069095026074477642552432750324100843348815154332534773165954701268251048596391208423121972657825116313840064288908546239100108016969547518499612791187161913751179501465219184605054568254811940457479865083710041278864324797378803399626487928095751667022080119352791053925981237311050363110996653102344049701219078195298860018000399712279778431650486353682503343471054709195513777127469416666401381967978390126269777789095106557634802729602279630417818334524109779489657879343047495077517484782242195024684557102139889942011142439872464054903636465303735067223589260083726290769798177251304994330383372439086733930925661959034883109013877932877137170894606650842141253432640249314393349772373481516995639302442183879798707776226839072298902943089136242945822636769393133701669821539822916846141337656454069057419949240891455327382212710603672413456067878348817957936086916973965059209148380304861666708701721582892757488130683195304059835689775136418332776887670854170709883337571056890916625697099301843166398181468657442096459169768510104761773247454925118752677614141476118169433415487206919152975856247574153632907249071950918149360815900379560733663404401126102825926441699120382025450920219991431084663101536109474102614498928406731099381121217493565172570119805973000095786084076533012395300376694354178836682610760476945559274334886093072648974718104803818172655321359973819133101111815031932420596387805001610786051355929390139154195845181165530645758677865309298348258095722009609506079615195335024839695957170710878219502501635282442672957102371996207797947468486185745244546750346589146665213371170432643341172063694108123350645013880676632730417058255898416496036883719461989920084730554751594877657256699424116102675676907756594662472997650917008553981240744379963761410884622296126843615570189906256563671934329457091358690343017008515205405832563563518696580738955552198706767760739136728787437704567389327915495336619004190474122088923699506686905696120624168277394719618159584714577366471312052984234587770078904768145242484889385145837898102419111220795937134357003329587230355610008327108189373641562422953313939527140056053821787067604110061522125849986974682926744152056441041599972081250686221023128485093188819381352549667532681135427345407389581369333886972694063843445516648760752175167163460092721050121792481638105922492904755621876499452717985839120908290)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37783417923231691837953,424462765625859,37783417958417406104069,459429742229202728121930250,168832240092942513931475275213832131083,424462765494797,20771653708129330985201923576828432,170161387157183600294718227028892684821,20771653708129330931158728048382487,20771693327047029373729149726495258,766340221563206798700276598905369363137731407322452518,114634297895,19959802656719111316161719268184631,290177174923205966566691413,110875611734,3733769827966429944173468783192,51629088962147486242294984299865656473471745453327899436159669,227304030166014491901694651,4558164018255499965,111948763838,101211345599,696978715322273213097510593123601095463617,1361257753439541589178813777240141701386961,19798008903380192885403207074452180,1361292978387117696813400426529118754771687,402469307618024,33059466041336783442672,422945496777912217527615001931541450714906188099825204126796387092,376077810602789,4233794912984699704,20284291499815709245587423143727935,305890847827435921559163712,302266581756268718383764289,422945496777912217527615001930874077744732022221246131407648887729,111413072818,101211870131,696978715322273232442685178464663237694389,696978715322273232442242402471338898133943,302259497341747723753034680,95841588154,658863766345693713197981289656494737462206,305895130336658291125097407,389271950136256,3188915816285049793,2535598624693243963167122985926,382673269658567,170160413096382637824875289554914743242,114632070091,91546620876,3367337155829752786761340818381,3410844678551382029869903477192746286207464536194942570060334339363826,658863766345753137946644446753577419543539,164844231745512195350458477219698381814,225989287270827243716491022666669102076,3367343204000643734258934486013,257530865491579326502671358,2476109802223759500191244194815]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 22199697406628740551821139138409590081559826895202804836905393723594571280031819124111751124795042293806923374328717650520743675052493237479109909710108505525573261548202283908515024552082513829360929834717111370094015548917621248383135823576327217486776048409044542189470581106362214296474084661116563018946975427223080011456856952527161869344061887964683378817823839105751804483944232388185439424643534604742432185935122216696774848453993493182138650148836447889100519889650058608769018599558381403095530992545803721810750482977223148465428284164875267206231254335562590368081775594863779878999667671887995424751930310292219990986016800875455412217403578391268880298718087970910339756851291090379423313204032814036116279310876111281239790582701756927947322322311440302371599168905320651080728046038846255075224479577571625203835527254799271143201673225049248589894269038184326192984241545416402229799864773832176092540407326734564429389364013004539237349519910047932541060157065864385794965288057262131191478121769563478236816393895010756072223975245015093662812226666580139928547035660776701090271909758868840703430083211793759714105652286042797860366551076136890246553106507285316814637549595282565177487254813352072136244812934797030214911608188247710965738544295698856355991458558179999152448367939938825368697127740659768800016006766954868270117705933243208075874049009373167362396278396473727991459421830622213217120423120106004074157366235958328081553883080052019227226646851494423159511452640682928220795875353569188068270404527819150286664199615597191644105671373614196831420601286858923686355233461593916812358229625984264783336890136261952275350839307685829410250386062562264063330391378739441639671647086544046668610974628914201779819933295363703876419270042532366698695298025975666342556565684052817767052550406333093397731457585186936577263573138460383758014406601137331125486109258347227003196620554687279825497106496569306721768651069115280464916500969856885668772002992095787998936705508865696002061558155850469342142941907928726722072100608310389094672190698435829314275211950576395539308728696398888016875530171836135965917595883770450427085439292859326304235422812707753261058698704835179706141690427456667598486589311153281651721417426028782713254985887927216275830580667535571143949975708622355520471405308912180575562987759648880185901568743506891073497296609508667362125222692008864796197854714155711422178131148902350111239892261805788070715841724061814243518261328843874672400681414359046557753781888078248838878457392209666603719909480876902984036199166039034665745878481377735259711288030880510399277773161564161213460090892505314510537409584428695083022329986191817197424533908274948483539684097772075703105052273666373303045804894346042290861920878234659096355307567845713145440174341856063733806774111903078110927346938784884842352414649966031963899365259717931069429395160338258762603116949037249731406)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [50825546362264693787922013634997964168904753416106527056368671,33060546916242468639776,112483800099,3060299007143878265346250642469,631625222361400860412625312357990850499622,37044485240394988852275,11285489327549098226122877491834695917585208474,275159607235239617199951386381386388638,3367337155829698736959615800497,275159607076763946997125635692680582324,2535604669322342036312996517108,47963552415404532176119,37340479534194119316729,295012141214655439283819770,11419359132954730785157076769395212986117690633,3297006606999295242,28042366043830084113702,116242683175,30019174585553181907322048366581032,6204203507284027241812406616326938038725076465349525673312,113023030625,11285505692343544169766191274552645283064911222,29370187000672422627866527957063031,4558164019866113401,11285467506272755901034289770537016588308714888,110875743625,50825399090029789812027122840089309528868673281132821423756758,30506011840789780014169704448693720,302259497341758688804050402,8478217186171063334423089928500939695601949635653555795055014476597650727951178163819890580559359]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 393675059630044733719435732152381566591749012652491322610001117053183031453868702585512736348683832265962843764568821098915043857748375080974827359156366223076567552335820857475914022337003378886144176911825658092605069609824204921709516508368651784549895350364370275444156904543575979036466063979173676880824146765140048502968204445937006778684749820907889251886426835891300004271761480853831603293269556946737461074448806361668469529622330152433302569532558492204260174871743403105244587784305818350420783624615686256916216219481355686443005276289278705503493568244930063234903881072727228963549167389486993340160738307520071768926845579713595651060232513511868641286481524630150438440250067020136465104029152010388830721457402288234792863092542383201055047030505150841078647552917604918714271057095243506264703227871087263232157518794590551552057494789578157252042233168111875296143843848050450180801644367821382134966496397468258057278837894112129367992313264594233041645370930402604096119119057387346247989192730506754408529776677402140423218177709035435571463356416610732021043936296444881155929594634984864458716589806595178252266257694496835795681339470846766985138448431575622073770209192870444769366347808274915196448861812530596197073671426980617759648269999226521899391559145357096152128306732580329085094814576338802691266677958160623860615711321924268465380149352482093148380468471663737100249264963468954786377938145187452349777942280969100010756654058371652871750726391933723588062963422038692052959558561037126087677485081458507948778195062150668261155793654615566542478479647609529827258186141206929016632440558684350166506112284219667925117208503027507499562450781593506972861833124702894723078468092726976983065678042725196677838869904644088911121544515597293303440141311454096989188161468785824137483434686234140722891174903196333002494610056436267222928354052376609670289190132142770732571611460155258085725272466359096578261326576181091003858311847841845816460565318753595229732643356928971801192461987735414493260469631263208978582481744156736387434447581591481035488417566877037853488329583563952155262876159401114722990336965738591320888541960921989308122414812928947306800136693267497444822228624819490432053365194480514732030118318770035547700052344028761073702341958632226176604476989875134817541459580911345600306193867784642543838753473041216877387764228269714597080315314774237632519467862492782901186841196952771067570018742582357183496408198835631122413997686250614636529097117200251870923354592447050006757219628561840988243652736671351382970052683024806959186163837214750093992818677451292937290618599330054741285930740673278618842180211901249989700213247719680251106481626245605764628844314768218780265413158787573522620402307498596599887006899030845813189206976811520930826176939837785907588519781926315652154878)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37044485240394989377042,295010370147111172987033107,295010370147111142921770516,4120019211105230444888230467093,1911609144309572045046792853019,3733767409819642805337719969373,4060590835221856577763650639456,36159041524856930899663,3545613823508074340164679440108,3585227905355520340315736446729,168166570904559894440344553648928626448,101212067601,114096838431,4143687735260190585,285334240503047360043423654,11285227987367826970943601043471524297201063910,264782796933714012697696231,3724005351684450394136693708781,3773381483992360453135567820782,3525793483219680904740856797168,284125610047548079492995058,3723878398533872699523302987764,2436545287220325404174139561973,34093060229596624230392,3723878398533872666546276145145,30506893365324092436534244784478204,276877515816481471660201983]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 456646976103248199084312974517012393955954754230704967849153703950382442536315447246010528092822092451904474859423864462623827080413778449479352379632649009075012876781752773744940887054076360332677247945460318616854563013064617633876737869457886634942788288416595391535051720284961639937752923857561963458808283601588685711054867491546825239279105529909653503168547553652212326702316043996269546571230877855623903739649030232263429957383260912879645453820675161105350237213610549352999400779500067692361511062615821004503377334565543286308681135340800789876848400732955756841479412378596123845274730762175510407554509205264843914534884737541350171843742957810084897543039412069235376956291783038655544815693416428346834499898012033079747439912941999039796131713595855961960662939748668963015348109674139581521343913770976637416427375832570878433184749809987541987630600559530807096705160311728052989186191522887360398246932076095381794150121293634555720959882582887831912783233351666143995876323412944827704523987373173851641699167593736627550759053832657255331155183984955712243757369034563126839998541433737926741234659112458588247668753461692574344051474162560941968121576259924129393490693865558227202038772238995304694926692932851103329987452117809925056668177995902689799062337640326824461049191127160764937343591785135991690484771856720508888567851465407814398269617682873354918687775246913013450968771430098613605182097822556988818703808846667075367472010125923805061194977888864140120061919802100586315846621878008153651354602492453928694663381177627264353560623814142472880579476224331967096736313099477741639685552525446234944539166630426726160245045990687530436145276126786621159725153600683004444569387878677283940454216144692351812293931711967730263196933230574252080225861993940677324501335943414948723939457398949798982427535805580972654219717159648618782944083635395649796568018672174598269403291658747680260274699262064351276471416523585543285782853986776971800488973678371071118897401166549280947926170060644243696042551276594780928346127561062330202890134495864920706252861563217121432445606592679439352460921746557729599178252432773765901187630910814160357379354624805211241774246875256309804672581403067296942953242755090075788046040993127604189431035834946849940502079457138073699381546178320833329392299652746441966485832227867373527028907894816926688323538151675020795694096755066601197019128223309042481415988658404610347337840368599856446203992560474550270825615080478605336876378933898395652401466724731010886613132223051250429104335463827249770344479529569744854793810367728154099517409741429599332061457442713758096223841842951822520214173239141232779572162138503400507605135885916174085488449069165299818543233761147540355170793153262163047505587792440767150052456616600906720895216945052278286701229059319956389424473900867790152665780)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [33798524879930579916800,556420262860801,37340479921271341324291,111947716612,101210298373,28485087901599113353224,11285424011281255857446498534724092687455885341,664309614093431890942956027648264696371249,664309614093431890942956027652663548188722,309522350427382521453516852,4090301396164705704361229621302,37783526084392492177464,92448408934396857598928566452570860276637904803917,302264220284744117965887566,111410911369,664309614093431890942956027648264695847059,420059349457047,35422054577399292467362,20284727293401215450129747753408686,560817235499183,3837530919917459633,766340220626428511670218729565756388007847108706998627,32912918909462147307876,6130700605525378461858385939013155690116698974886499195241,4125668937894861162,309522350157131351112620397,556420262861166,22717170371062339221214503979587951,22717497187232710561607077348383088,1361292982525214582860863865667549520271730,19797929666753426852461062468540788,2505867516882050368063757490552,34388856743289251207546,25963376091141152090979393569036670,11151646761348331598317585911633837668342339971,110876400004,3179184782133857213496648735110,20528066695875772418876772320418283,20771693301654273436540653080844788,33798524879938096110072,111411239417,51428221643749351170808454298410754684379680235184852596201979,1377612577539563169051416701913231637223935]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3391763113074087330201480826182309519469030203766248525304933605207209979909421227428208114437234653970195119864043711319499364316087881576455292140761089850160062619337900934471650157084772691993792037135142319452466335744571289444241563988716029606726704827743155851613186001154437564756138597419027209670482982880317739978761252937553361870893285052131945580938445700350388695761432217529843429907520097445183864666281560036173037743516218842885013099472267979181587087093281395121180840900973694759177765398180692037988015407884537331670164923195357794953926904707973472431828275238851844975631605740813979826760581051981005386482471569154630097714571710509713945505018255241366498918855518410011780625897120336258615487451629788283273221072226404919717730830432406849897724215351518863198947861986699779409281962655180874886422053751645484789288570939119934656872541732353946315835687885274841393969826929515264658331732571856617970384039835561063540820038855398543668823087873283349420626427919288789848701968887399568413070381576780989238812665798592839261912446044181338033311494427521875309815317060660203129594808162835410381904039839348140907926668074910606512788202673913402227935252451273504784272834653512533353963617583937875610691530020669067004170543691812942491222187579717991560750791509693871888072891699695196692338423377775780267871447913154012763253533834499681412581116017822566959867587464984357193230888128505130029189380350421171018285736617817372704809616521707150222630940493961847914117922400485321581201677044427002877133692067766651394959152894877926648486746933347828237453371455917566045710768568387141656165175915878707613407023818287971850959911998443588801212203496302778707590261261037998325881447819507448684696946673698338826600196059567565015664487486183240542595109424347404267792910691085127330924646891227349398527869580712429496331501004376535531231911553869965274515941253745767987428808787182292710589272175106143239896630526442103815834289940851743951074663506369268731278583742102355032648530769311424521974916265119936932961716534191053058053648752922433386503028340726047290034725737315457747724384354132378427724344398329297658198453049903337521142058134294339510682574289807823454752656479411389730482247542573139411035372165325987806754805735331947776264486991560887677379425548164608198407984372764439669004094407859980171177633652075277500214488427240069194856242047389480336281345495656002512131843099873499760882266380956578380846749512204657803566460059066333756762919609837174396037762864596460797587394641938456386224737754976784116323747863108359283012428974268593941239663074697696474674730349696308209726362879801322152652743321718757418217362901803463583168084825827936504227152902950650873435025807405992519233809529805922903231439913145721653070432052264447831438550671006069488246380612477011824)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [273244834714931881091111446,111413271090,102822943283,6277859087371836172073623016341535220556157028405112380032,162184964378319173215183153337048144517,25151445798270825302425736919587462,766340220626406704354097012137652523280138433324817164,37634726994360536996622,28485069856414278294287,3327733957856800478182537337616,302259497341767517918272273,27599103485792448584474,2416692307115412004495775013660,86177913629,111950076702,102284434207,302259054493789160862653218,309522645683396082900245284,1361277029841975522937827631293876716837678,11285227984044594722204482147848615068489915187,3763491271455589190032745700149,27009294301716199447350,27009078087144321030975,32322497081878637583168,20284737199339529108391023922518851,691536856232068149970167837660586129234757,3060342538362460707106332810055,113023687496,101210692425,115168156491,3367303305168825683815955045197,36896965337597373913934,30507289554499599320766981722610514,3050435380791761079496077876052,3873559716936424278,560802744474456,4486097646648499033,37339470982985224526683,3525793483219680904748104555356,30507289556917450959996240072022878,2535609513438380739717872163679,102286269280,302266581756145547311455076,302259202175839138057362278,4269924863460907879,170161387176995478397756489813611289448,4630256836665088873,30505982130228837687531035611110250,103895571307,538817878301548,116241898349,115169991534,3369075193469049711,1862074615858022669599455452016,309521907741522755330186097,2535534551182082530048075471732,3260977809441561461,301050571450086498612484982,525612465724279,14929646220678252659882457786391420,525617834433405,4558128831200369535,372358007887384040822152065,114096774022,91547016071,36749283289817326230409,309513495017344054816709518,1399409255779554689429230941960204286827412,3477168186423909269,170156843362579415745483772752447839130,3098610698277526427,309521759861312199807736732,2535534551182082530048612277151,302264220284761710151932834,4060585991253355815747913456547,112484326308,249904681062567996982391918669844487077,3260942620773981094,479409889450919,152214780576929233297872165124455013290,279293744178296237845060524,3477185772706831280,2297839181240643429174569278385,556420262861746,3050362845242548135563302149043,2971262836539134603908104985524,309522350535433719812594613,20771713134087214172995318522616762,36306507316255201631164,297423793991242611088366525,398071260978110,2505877187993333316507334777795,114094939076,3981525156077116357,170824946321165830320366159333484272586,3367343199720872966578720349131,27586543299884011492598830340905932,4558058453864946638,25151356648453666738968737533434831,13827855985172577886860988621878318171516640218,309521760131561170316041180,19473411068359431344913098601667551,110874041312,86177979361,295012731618481804732931044,112484981733,696978715322273208258412699375977610353639,295012731618629172310711272,20528215248681076870153557364743150,276875449492844469414927343,279289906678977981116521457,4486097662754626546,308312833230977064569084915,308312833230972658197928948,302266581756268709793831925,1377625206584855772932120388746023237393398,19797454239742374013706674375662588,282915355792095772847545343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1985888230281481259201783807288854700934792075770530271046076394945918828851304365325146486449368726161708134977094559972952639725597878350873277420999584346146605837794318145811031529607123920021360699644741206113108876369456966600862630764088065886690247761532599222941005757295301823102489292000885234732557012319524336508952800829595996199605121300277342623743213336244554473962206166879489078664581760942971274043520896871431237145711571203627710797331128509041762537897854715090828701775163161255424783409579058899910966103709129390007641901244755018740082272633370662736782495665076824078772910424957160493042108015028420506715623322852698483311677999316996605324611570133497154075723470360534343168849156154908653553646609916044523604741864290386176157668163436569267018477418084341859551767701361512286307576979265271896200831288274257860002897591197522835420042126219782737118780101290888498152290267992125937594539342079069597384167061955787774971256992845755393325461353000857771216269326789221083410185239795339297029079017274793514785915739548871610094718159514676299644151329270120993042844049408416570682053310410960862689570648814359654643297131563971595435935141226988974772362620424168032122330443724539628853472949113711400268377447403568642360776404515880810640294174861862143317999394150073650499142878388592053829269539743740420178567208160707438320247331753436923042796368954465164997644619810789521930238270431318639599231683241405035923905174549347463238058759112232135106041216184403425258275573290116145615490958886924883978360445103157243194061510078391556081010076352391496796104091152090287752761346196277623785598591831261305129428196097590184345671833142803551324925364896984072599406034074185309321690188955686887132378875623854884298834322013585520204592327777210017279866790314684279298997896074079096018245211945316183659095593445848268953706975963713692530429938301846742343300645957961217506135079863396890137135763346195071562721570512693364773556994588300373097305440249172846164118486960118087548710697451481100234024439628198409137042933887794126528637269097809889228099008137831426511431374390554492757593210896030247843186363039681193097293426123274404739896931941151650201204360823900369585852667740098776952291330634059105275946624411345962836443141568279469417272832210712374050831815045580374939561582291582896505053658662126005152534858849547863352831415378540011534385741108811880944430015838688935870087026603466292798215178847914663563927373396072151588728225834799147168684314357471875179855587360658837579879055390043396303827605864702925075994885781039038228112717924004629740750905771187419880757394147702106816666251696777542523787718043209471988955260399128131494636211980430966275382927048815084735782637430222103463793180626694543847963303551981201980793444849848229049906959939953605514652740591238834667233513004201659581651983649193777997749349122582195793523758122536581661858342861335793681907656199807339942497264465625936707523467518885030652189124322830026810770696280598146454322732109468009901861623208685596103671481414442114914635236243274956027181175140095223191923211648522024138401629860186226576033674452565297335589)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [138853539361006912886645670751543057523021343267849,398071261109258,547623098326027,420058275716108,10385792149421420763507960182348817,3098698659208010770,4107661106390146067,37340479868448875387925,424462761401366,162184964378319173952458463128876817433,20528175640647991043404181798165541,305894539626554149828205608,170826325673629719019530603120256785475,162185288936486913341763872886028016710,7602063950224085729969717507731544006716293672991536061514,170161711675737259902396982686874737741,1938418523693341162266463522336540906888275,297428516916231213524130901,309522350427380325113797719,96378526808,691532202716999668798188919050690333285467,80427868042682279378929997840485325920,21735802026009447979176904018893072293961801016428852966508111567500135156385810652262,295005647258153567938288743,35421784280022890716265,116242750570,309522350427345136446741612,29045579300823467150449069700455533,19798008897335121065679019956116594,538822172089459,28042438110221288938613,16949758826588878379705581992395969566388165750,3367348039703904180576147086456,138853539361006912886645670751543057520822320012409,295012731618618168333966458,9318210499984561166271027779690501505897453066073119038606,15416493386690197004341560896560272,2327560624582138650465313660052,162185288837445663945639202531988315288,2535609512847130060672430939293,3545602941995106187784695782558,3525793483219752968948070620319,30830530399284500837716258462801058,3545613823950796195718042426532,24989840239634091834669517110910120,2535609505025602478228135156920,3723869935315031414004725882042,2931641501136716885981953989819,282916241343917505790713020,3733767402735228284338795322557,420060960070846,29371434983276348355459085185129665,264782796933714012693470402,3369068582705437892,2505892902848324621792047930575,37931063907024174619858,170161711170597271531782439770377952467,101210365141,696978715322273226391857163640258417695960,20771406056040140319321290149993691,3723878398533908723922275441884,170161711735139033661652505464700411105,20771406056040140319319091126738149,1393964742534258987936692394651049270189293,658865096222746400382963514737704817695983,297430878405691008150117617,2416732202847744537838707055859,4090355797825615492788354882805,295012731618618159744031990,309517922289964942516788471,111409929464,389273023880441,2535534551182082501458357329146,4161697735454432507,3451289535868881176379717789159447613577350177944778131130456571026708,9087470332275108326302838331415831,9087519874057114649233279112322330,309522350535418326652198172,112486948125,3763604910925408868345191472414,30830530399284500837716256315317535,2738379896786754848,696981374102783335374034364892250561453347,2416744297419774144177620950308,3733781919438559667069225147686,696981374102832885620882680437318565535018,5122896724951734832846758703916992872884126476290828334401084184993098,3477194574166564171,37634835091749662825806,115708173647,3369068596664081745,30830500685095894941915049104416082,30830500685095894923902849618713939,2525699947904505646831986744660,297430878405752606573141333,2416750341606096199809630346583,4341991255739342168,525614076337497,658865096222726593342039800743729032371548,112486358365,31436801094388406164830,28485069869609223134559,3477185776999669088,3733767402735228284338795847009,309522645611279106643565923,525611391982948,309522645611279106643828071,309522645737445866371554666,295005647204097173703236991,1109316390876112628080234274176,3595125380450553594401579933059,556420262862212,93547390327543215083769007136911021024138168638921,74444962808275883206897397428308286922,9087519874057114649279467459517899,27585225980556892053241351174528460,766340221563234053191102172739417988229759836068158960,3356908326153598418306605808817240809386182636488278743974388499553791]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 125714099986662525724888103518153596318817417739745088060360412791510246185443245828604440869225734881177138352456937562567537141084713241363548559478821358057294371740125837537604191590830501412895189001647020785732167594237974776127102703489022686018394374989392415584231431233862325491332018800806036013595527919256775219847501229115694957287587679762345079876871608912890108200250812971756688588289145743742550434288212916294993744980527350312193992596957336547661519556909377481361604774078818998798255155310419535201070644365079537858552915446015262446998523686275595058934861395043792121865105180147582671945578229467407731556837199329155198425112584402244660544971490830564560355559027820437241714416194814407523807027328003835061988197173770711204464000219332212398188172612318479026956052235315327913624830557022011348878781475847688771335392912379930424621010263087349216263283526736660659664306096014756424457074324026570897971630830806711382079918572843962320878383610839955886446844791543612560265168588041473365138713954107536428060310675498879926914938000644777976700585963358118829823108240602576006864756006553561927518281183018165190609113668021779934791840118121206627129450793780328918981112036315805587988126582096116874556112377679814429473008031870494074147813470281874554307310096019347240848294565074212223019453963413820539149512576089234258029029635289736040241343574433477872077160919074751168515768947123678676253068882292286528344239324124577212598182148580923433787236387351010336995263768361722727427481637038351481924398541273304781717166703967365099833274513683631890270368049726698191817545888743768601734321235194133197857213780515455040071124447093468578982445125157053767645445984821995343150184889174973272544814562785722157490018923589923430428613785125424651521321299684796635718286225282561481494062515624363821288749018246571995580589315501550212109813802752121565341645858165902321243903064049963345249615804407018127794601099609775505492715091138749622275265397105275291730835060222519873594565404159646186125013458048841636374556674998865299711209550067931546400343581325135768598798667178120052955112946712791330643973540973021566204445752159615489167936502427231053700003330093329375374625701557768394948867751312397702327562320719802508791127672784827335959418765420348153908993754015158741158853406109273104158080676700479206597572427129894010345479452628442015838504723930281908680018802723575130279815283417939517197620240531194775417584446546916176712305587711189508643522092499247887698852799076631017132751744112061625902399175656134807878628395651172646492296250404369232537504843112991693211770075869957187631188631901347072559549726536289335453946940689586779640868080306035078668869560858205337867712026308385397804534434058978164346295394269792160503380900217927484764591806225449075653940395214242525103427511574901039911972784638177828958155151060674108188570160915793286938680605434325625027700570554123216179813197026002382255629818910085657307935963013771806465387683042435203354895636607901923304460201812548326978843494784464204044786839504028614686791224492756978264670472649)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309513052259448690256649936,11285532880368669261486383492782419021138927393,280497946928769688545795874,32765291012639431532326,28042438072833595481895,33507749037381269292298569625706342,280497946928769681029603175,302266581576071948140879728,280497946748621297888272241,309522645683396065987633011,305890849899091750149594996,2756530658900352887,309522350427276937195003769,4558128830395031424,35274444596012597583745,20771663547568311732479262788132744,32765309057829366865802,309513494981306463583969164,642511599809138600658772494793726065516431,20771693258129254581605860367638419,757338830213266662689215296081322311718356291068796824,309522645683396070820257690,4558172851124182941,297430878405752597983207326,2436553755013400604274502836128,92448364643264583258277390867307027047618509184962,309513495017344050518040516,29045609021056702000208238735564741,5397422868256738511929983410149545717218877383,170161711735139033661652514264283619272,1393966071762383539171636484377970086584267,93547479530516037246098150981759872784423457759183,2525703575272476379277361487833,71916534573512680140410815152553565014961931188944016113737701,6228819237007464838755380023323531723167145869098720600043,204721314463197860641601115324068831221,309513052259431098070605814,642510937061181814068339217625901857284091,83493560316,3080135061992547499192058257405,642509605967184538575884338986858549747711]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 453330152946480676047813450584091560507075370527293892298356823443069162648748179069040806025065972174100148149577186396283501345834203239555073091109839387419076720429950479770169002161723886337632896828912059682142394733334799540625501868489148305087703015426805721861310528482657224930340972730941429460931202147604508573969152622264710656547100429076189262322866668202222988490529419444461565672093135445843357309815398176226417929682015822275617760100557313274953865817371537358980877654648603259807185869906565065155013201537931862320657209983416961979269790846672529335123680315803808060363838103640235469598001604912357150271071278497540641140899532793959360615856065597061214383421524340965533269155062876703797766751962273272855989478472091890585875349232294826652280046947874991058177955955687954165185381497344390645185527038034526135220003074620169159017298271472426228857570238872271322093336496752465639595806909051639612889092661394432653820310874116499050994732864812295137328728258904770205220421982637838768134763926688669217030081785538067447560933332347710596778888031315419919669938477790005477465417266782110129833011629394303438735477460528990351283716606505611862510456324415119455206086671993795256842244232755254427085894274951101512825215601745931138029066025142826634591400237586796751792850140067373705836049401536823535843312192373155687304379676356216623193481068689310984464316216884137977421424653670822995876330835386303322295666215922846310842931331907194996821007784369616187651200157793771913881024000856856198864353108722499343123097661054666885587806732382558268580611892929976478049250381805424953088634465601848164612387022437251797682873126275475757577028602106531339921030155088168181873434530887331600358147790058568496494521128672015778606617266906652768697304623698799040532806564415561623433128973398791324906436216157462670887570960515937413449177303130956640353047708057434848283754058431495156777565270130020516896374273588461116627050094337509080126857861725605932411376425351442738885336553337740405063309184067685976301172187395009903351776954206748163851532628989511811540985684934749320366920493951209825567193641935022784689299249542204315222388849231311433393719244942606575667153686477107876015352827460485724243986643956747939870538315492241868034858345114715344406567739032357153697866014006811074617767739162945363920023156627740993480970473513890501789118922974348535991678266330576867683215488802395182268047472834768464568931355810905021040381392256242985274632367969515482762425642919913103454471604471285589505773961062487905286449877617184960609799319498646622577761514915965236019843476671169579116692139875486984912887798246463926870398517465281677517686206190558876570810081683514369260528682980898933174388058990613447624839784926565586911723175916454668314121729514626995717266845511800674372764389884208)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [50825521821370795600613849933071331627645209077107725624582151,4485992062123253781,24339961183164980600140794237689878,170159115022168004117679893565305266355,3525793483219680904741930705076,757359659243108339553896169353064930898768678978756789,4485992089235234998,1677079671731478863020802715933140145742012,112487014589,102820978878,696978715322273208257969869420820796481728,3793195786736214438385439809729,3783299521305050705862248571075,3763492480381408776064148611269,2476106173970254769057214931145,36896965337597374439627,25962752021863695313052502594986188,34536448719079703421134,696976717179873870962226688604103273816272,30019174585551263409874401182163153,309521907741557939702276306,279289906697023172663091411,19960188889175517412317796097073366,114634498263,20528264794089861336606986535084253,6204287329884674335462525479870080189751084848726414369178,46408252814086012636592812352464036720314986209707,110339465644,102285615534,126335280994292522871287856879275590142285564120275451509808600529696859710016806760391167]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 41240435039105768296742778773920450047054327587734777203898856933979560679223532123091292829702278662531431623969583648140032374175004987436703042101213101507325430513172817303788282781216606393522245440750536423518066594304928767823649901686224586195881823005262882500940366088567390757809696870869985916579676156169667557215597417888633575652455900019105284917405114903214895405492833852000240466968211589580644679576471605058730422650071296779806180405721285884892293833337263143488486966544562419997582297942407233756170124244616987455154131978313341375745580306664783803857644536396271406679205787882792411719852631129145072938323627471109261732340543501290621847900967030913444217252897327913141676012740766221579733842344011166598104696409853402808841128100116546581157007244516548416020688536246733128857751922050237558924454795638791973179125325733486134571151968122735277421960020199246463930742301405065177463311790311184823456177849743309418702037259737906368103602031881493352277075316019708542461495064014532935266816188319735901909539895824506690608698756740530760423133015730930333450476154947074640656259062618048354047342060494293688145284740229710039824446954203028764117488417084767974540654414843642553289620518341922716667790274823300254224561486615506583542176048550378989485911743189463616354734392764953642453838879442355379612836671531091396569073010683089337163436562727405755967273621072725358164648861987095710334699657315771837427139581376863391333103713183217974505113309959023120690909455302024287884254023452928208252919180352518866249013365270906476777727882227053621383714435216743406777634779035886632403677831521023384525084378069588015658347728189445274452057687440364781069681779806418964158709467620550903472780179769656422295262022121461816882637261352239080905316423654975928041603119479014620696529462710197973446591767036644674893628788718472535971080255659645027945065221892225764493625018018156900692610941495995385648191485155320945899844000046103365081438146469587936126976980154607619540668464268461320609258189292789024914619043999527326508059268157520342312191244980333291687079458028425568316605893519127827801510888534442682371004415682073379239236925022078443901893314918613999370253824965492913326060890468424712313935536440348123439013410037279203071409606914195546204665543755030798275739183171797442454357083412934490691402369067217659338489658760278235710840857102632479979692549060173495621553817526039026714732338956633865619040055735192384359007535765763773049116477754230584055216401088524379116700878436897171564923888279350456918837926940904486939945731704545207214088316200044319385761726422638096367864855359461353304746477024690115752967735501203217483993994346802761990670663117005562164501076048433752913569303079602210587455300561177955735212458331717361157821625277928)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2436545286334863663240039080458,166173459780891847896168860593630814732,2525666093996663354342570271353,34683968483316572758650,93181881091957907836548401858182792016517165884035,551983294259862,212796772684542991620973262,302263924956694953518244559,6106004060973001540987366423318431338723622816825069183910,27585552836625947547624596363453353,16949257887739018778840547891358382343382967215,9318680480184054412944615946518939096877026104450036442042,308312390509119294735066043,30830500685095894941917244101141436,551978998244285,55620039152135909981176767495191981802311140240071361885962441371509401699900674064416426127574273388052623565823]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1869054393580493684392424441879648750770820546895449006381789251278266586369396479070296006333847621777918066248892252720948352215671721451826041671232128460035842971542407261393477874512810802391101645082571820388942054362297379321568542341114560237654494565205559500187377154748499285423108637513415515006970212354272621604563478265324808202117993914756969860286948757477432472591120112417070370300992199133572991970055835837886594166971283309515729262685300416540653709760564093319365533790681030114073846181705260034018156095343191951331078797945358943803914961082323015690406511174363495902811275572802234103283651788797193743034266776689045155938382326102275196933644445808350126012759316952639568772659687943398231442094987100706243847948894849011019295601476604010148779196055431905810628465640250710107654320045943898737200710544413127573808416741981956745815753840825036790920541146522953012340232449964880232254416801360129329271664563162325001971528295322327514824283710585257960735662607342918653859220798188860384460305015907186442911367617690766477350572730797818436878708846001340238710649838993993716529723468286857522044037506296755574907715125472954171356568272211619454727864176552075663426600280039566825100456668364266518977388090957663448495958358747558372315283594355377423205933719680434645436428199120862954665829895213449435050132269682135203444751373790222669013776219868663166383307708443559975281916413116519088944891037804157366486785574324700371820669053029183808122540091482559048302283548407888223346618339765418551216851603080813122781163783271702781544455318766338854544066648131323615930432658610735873138891753442327146007090681483088693195423952379717355577703682993094605184585867720923989174763866139023158342066847768940459301161797013973531778061692351849865094702229733331602727000997562269780577760312887453824513075040614937801946061576761392789451640682763691292905680694653310499898038131393167479866426985262317925179683652657021410166015361793433463377565291772098697291205791251378687470867289023617729570612260980847549337834748156217345248413537796068982437296703248327042772468273326646060358222085538761116919052139372769343910457412541318477894221294464862342340017580260230167500850686911162778179731915645164584515556387270545324699532155791929815810576173065984513170181127119010992856909102234051343793554910574769853344034666559903703982178344220533684327079020970653547018522966725348188289973591524675457736540490522328877861393238854513363586993627028000672535980658321562169043266289400082066801415254901421181686840494668073592904787443563685669383372096215105779639399781726656757139038575190270794863795333682587327626048927229424372855649372876686879280451534432197253444652775708351080314755020424749370679116619117894993106575498016992069451468023948919396)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3945494161643086961,1388518229604536188026694657193358848566456,499230627407100,3945617310974354685,2738375498203309385,6106004060973001540987367153693160668632980739911595238908,2377131424497985585094594012670,20771663541523092230245453488006655]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 203345506078680024114495012107974093250004004455394060602598136529633559258535073931635426589171535191456741082328374447357685922904923369963461224344322778303111473757660797000536375873053397582301895872279537344162569645602328547571923694424009185067548133031478444218803716838450339660468257814963137718364077685840899072390667030808244473736833827537860030512391634981715977134257790010001927195745770533559470923346705826453188058589718033409387842302078689748471988613667669219322679997639726281165971947665380033600978328128913498402935132981273850935861054321379898330432295932538692468395143509719647715538810664265569240503976997605074414817927256713877634287286834773051356015120770729009213296505712107342504727268602399828805821812339885932043344891551879508466501750633943342908675701416862330432443702937409509093910896872889592319462053246614846764292672754560249886177347691135130328457250876491974289306245442437796956357592602052730994290223020382691593149446325567311028057298540410170168736845236287411109021515758412636524084282662523232437951704951088327013463528762713953833426251642960394519203772945081672603642911775013784546906894932763967856491082865467305177611928452018094826950450268326935987474384336554166729510285640603089156699466656841153512525223758849867842113690391961837949921811472835741124551420214503092590699716198948982620847349584608359428539569679638302393044135247647990186934365318042718443347964484033030374200146067424098851180400620266052361321792583336164897689019267052170261042638377523591655465095761133234956644393666218981867978425267365948944941753323662891599344309469140427200647977305109144738533280971823130831580305424112129160059425907151341814356492035176931222286779513927965792134897104614085554106719739912110767098461869931948576857990928249580889332919523786423894727298317498001064513747598126373042421402960305806974490965977693757032145420365378359115880580123340330702589927521588171603947552047459610478502318920505206326244994140424155208804492227483244634653936817369986404875192181626435744188337104726497205319128020596202809455217310283878556726747466580275984896244559264131782221269613240694999894580942540351502132286898657823235568106050459733333917304393236238568633181225983354224773126480944058662359617704003656764772321120021600567199435635241873692470997121836834390860139741037084837132134686246482137392285718086474134616871848614544117275399959048139287197930805199997620736186681595550242546187055308857136909500126033279534661822884126759587749668860340477999277406454069381690193838529637438070617074371526735638417192628489676322641114676059136835831275818955046332274568349925265021773064106471185278359459046927764314450120129031230737791043260616613736702049611422844)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [302259202175828147773613576,20284687640629609219349619707815470,477228047836721,50022003591764737619341090023437135624944579045805437028836982,20609404308220521720150790431385209,631625224633317973171051116414002421966460,642511601837438983355489249093791047624320,642510937061181814068339433798682897163905,170161711735169264629589194559416739468,113560757901,6106004060973001540987366423318431334886663967919905351407,550806724594092528212825552316995526479122055140648692,2476175090564203125058901190390,29370187000672274981851931969136376,30830530399284500837753645079897926,30830530401702795198825279295760200,3783433712218764044866278074240,3525799529029460675010841683889,3289467313836215772134971793980715824552724744625412863045116573427706,27585315147302701476153288563501051,3801394362704340988,30830530399284500837753639710664701,3260933807230691327]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 17859591671552650084926308651356519726639441073182280663741755694922345210291865928188987484568754127111072298076986524733723397307273537034357416044362539388449335741025291981502176205401566543608928754378910449833907107455055871043662965443674807365463750255970284025759698859692151178185521511697054523300547238347685230605789032332950489812575856370610558205750232156871975600624856933026560438186473272880483523567201773539701946921343230631100005871099036544528486155657002990109150569866332206669249430751086362002778320446780333508464388189867961895497394215297782580197341363046371694372769355761601669256402530679866847287158311869733464773221265683300743404614829054635946255078718578795446766310221367601171948222577840055316600809202046846295501718214480424939588221169741164881561883330160999121854898809612311635013850442652014261989570934886741797959470887992430346890631101567841840646862284502178244732793406329386259941511451478906805231962999532068285939028574228555671463438338096218947809749435584842226943031306204598806969296636365602580060305898189572277733212518562237328003342682972675722917909732871115159690284441250077876184163771769636486884056621284322506861068644543199109751103759843328294148954230575378391595072585464978522155425728487098788210428205156233073263458237627534215160740582790907026558330560572737174668543144638792240168235079829547341342464931753349286979929460358693400313604097141719969050122769467825005325824277539645425088796399831022972604687933366642868961566649586123558519218510885895757117358826110207296358233562089378733586114852476487763829478161823902131422300486798573346933387253005627279489321285648283415178748111022843190463923611686835886305251603727352327962974824813902810702041207825172641338761099820947934586221946212935244979976750033600849604556189241165837832234826947495386402844853703862710476218810438514271579933863235514872448993367132720056054422580996531818693684988452942530145798322942982808529214954520778629538592320631262238143082686134962808557577076516410571464529155475103117079813089893956706094864577876360983695140529883437450433139471217762727997052144158950513097172815220568369115853733987360255984292546843471012623595503652796386469186998947259458541203334861594220023572993355693740589753903111284779019698500602920786057851192972468059102559017260733722041249466854478931721386613087424880241290221806990382276975267869896555295580636752888873087682933148386285691422549610528329028681894053705588923615083433142817532996418603098334784188630162844890267788148459672433554376344586354246340980140717752655979460754784058733587363146732244752071817555533210140765783261551793193045532680886386289472802704080582688099771919357853897062822153640717873276460935534154749665943930962652572915747869846993922014746395034920)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [302809199885406475345838662064052605470294819778165539884743174165,760352814284418429838828994917528240469971541531174935,3723878398533872666537954617368,19148783571141401576415857472317467,37783490022612003596316,309522645683371896060454941,51428221616809123259721829919802978018646183136641598930987052,309522350535363323956406319,766340220626406691059545166911680949557882443954825264,170160656782407118145964350968360609843,4149722516869668241446404433972,37635915977627375839289,36750238127716932397125,29045668442178144994629058490050692,20771663547568311732479262788462795,4486062439456844072,36749823435862002280746,309521760131561170314996012,3367460469805146355487904246061,547623095970094,93547390322061475664214592578466792999501446424944,11061997270267706689821433832448518973616531833,10385792154261699374935314304477566,1328608593064991703392811674775628544551307,506866831876548246721715049469235610764040310478715000195944196496,279289906678977982727235985,170159277281444832740711441588470655382,2416744297272200191594118556055,4305958076245027224,93547390017162493377072697193855077608865867409827,3477185772704246180,6277859074215288186250166394481941222872827748557811263947,2476109802223759500195539102161,15543226269492502637048402965532873915738562439703645039356027525452654096102162606591]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7424574622711574728342021342434702246402799237194142192075884380036004482132786887534392914476721725884493378625575683437880563071452662661893555160815841354379758993710051851512933466884093679183444737634216137055564654118202497922258230972661803700093162532710420322123163087345950285401905039988034643773437124918376296142940330057704603325218492222469097879694344987051824200652708278320840910997945491499272968659975210796582810598612668428191289316784238965667564808401659933495746726946146665393818427343865001444205361229516049105348105781106939084486122913624031615315922902701244117182319417239674771752263182136269692366108557105599171409024170094713823481029780686307738547917572715532951043060435401582802292659095402900925967238574721587675224575334508569181795051797012237973913883775348018995014740162701959325727647082832316481145369281526112041859874917317009142047488306193596337609029145961793811252546878340615414012596135211941576548106728303465001351384777083776144392223413242722729673657384869859747979315437682829215057506627384477161987777811069998416012826591530824422281387925066141394091949572913869020675142393312096993669026334438132477388899805509398895699833591493863821194729211925238423056162732991074421235436845849969891882363350773273466538920986374449645352468377909483465077753866954570711669846954688452298250885708744257734921557561449269779244120765496045251408864051542490648027491572072730976686597496504500488031140158089098701258751433128655465575437275526355848245188106883949562878375918755434829302799994027645380652307364666511353513170249135993035379218569841881195524270984494466484927508194749500371515844030566312000504312310030151110384905657214440104664234463734425653285413780667892402389603469849999969567877079013351209522972868241410311621077799746861126464670476741829883464127893441363694677623247520465459056986898526980500460011785012906806287684513507011354747773336541870438621301406165514801632133920922216989611271903910065420047805342882163881599068761420783849003005327581207744655052728321774547358365963704268312249027312190976144135711831856857931847123693102133500210120185277609411094423194823685856777175072894683736808666727426053375466129773150451859522133279161418183331778746987243501331029430965917229729406010587305469400729374922709957693600140767785727714857282758977883591229579374003748372405656606439597207758662973936320147225335685202085936438586336804243518775554039267130762159035300017958141801427178732726877266585902309365398313037031880770656065011969125793235348741476390601297193984333985899343604182643248633530686116522147636310598875574649572992194501963992718890839611886208973391242780047136760758079403046492703103837199832512815579822864139558567514488787718451344548242839300487451912835698284428907663174231464759111490538926115106973749331406352125286416070147447627116470870741828)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11419359132951565857674160590290507323965090345,302266581756215933235702314,416362875505457184965156284742329386914601951539427363611328031281,24989077562165678022353925388544562,3603317359603591733,67236212388796002448579178283105525177158678489656,6204119697107080609653703185087658187611297907345013516865,20528175640647991043404181793942082,255111390304730586752526918,19797810805165366242174784928131655,757357464582068417914132185692731360137183265421175552,2129499888817248675023968480012,20284727257128865654763462301920014,3289467314639831931799706859922188627924387886769722534670201550449511,228896475407217483910149107417718627942304905587811467287438031251291935222650,166171187616185033736987177361410173819,20284539115630631654817051710466942,6204272359723492423332959741571968010282004875498054659055,285334240503034159461444592,5787337779943092292429278167093292489270271858551527746553,6130616781828159087198483648781653877666995327578354756607]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3679366515768108917096356621932866154049278830133041843448768950985368869241109973619132290648599381375046168678792382813148127757004301430578387840500424013796033007255016289896889541302980785602249927651337493500203408304886754547269169063302944856835718338275400394321501448023169186840137231269684125296340093192158236218819987487198442111476029181139645573095192103365927046285663537168708248738167549677880859593087750974789358306686192329880508106947705713665657490328753109400588677767559077913469882519358067171022925558214772060179759460749180978899282875196416344155388980202630369021237039250609467244892646795602049462763711498423226573640951302862645733448922055391384414667659749332773812712869286067604985773494055340667639523619010945126133619916919227790898867589586361557637670441469127333460220828292051328790479338389621345195971259634577211859420392790416858315221028258273039499874475104956664184513000381727075763659841028479053802390395101210303205536692175961031570943067244460466161959695165941931451714778809443111260571248241319379169701519817973186477440578553981835935203893583005501586779858330262893420311455886369104753774092648490004282046644772319016497917247602658464086829799764549702862092556058106695834081540056785658475066785868135893387269915848754601045945004578231110458335278934594744758858768697420882422602356297412031356427364566159196330948437412395567834932350736716534886074140237697440528154324221324095492666868354459287377953904404692862993949692522462019387727406365691908302582898811257179550038681922433476939341178416075614996138922856050041121063725429197272661828154944042219456506910676138238919037871759929716437747998598215219876019852101614296794663579766139888828170920989081494076615884617587011572116592747780814738891596767100398688333321404314904822758719552775689149129567192393794403106618495445152150229883690572772227786344047609640621399147289346289409872172899381568912525262511814665102623425528027309589894849867622323401654672137361924171378571070934017899792260277349951535373798791513658242253898054252689560120124915577888521599689678697953174242137198267749304567902369002684142919099327926230684284715006673681446058924933831441993840494000389452534824307061646323071723694486926863545561122601170062385878603424839446122897731947512143540783759948841514795872432340343487440192728484770947507687958640585285640306286591837547876138845254420492699998866608389366502512166277763554183640585040542990207792991173681000668250358645170076018542529994927124913905166028147771799468534703542529719485861053296121072769796875490314971951046183201813855984325506905166712105729268913191465471601095117472200956108828787777961305586340783622841964166192129237925290964633868221620644019743409873791528396121663427866566176027572847096)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11285227974737402068481030966185797934082076157,1377609917622336805191896802986412217085439]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 43176156010315368551411625952979024156083182163544603640598421423495864415295500034626116107890082299019756417622529418322317335277666809218276309669306716933577857784235960717728062759166060258056596721332092278590947507806913404028877543267102720649605455516744702152541624942290877176962604543583796578855548571886539148991205006925176319966607675248844664367983559152539269804453634404068369882353590895059464467764853436603580956009148019771406366152709254840660444525203355783943129250329068659660294390411678972291240228256443168686956606212852673073446343775071629822448324895670928037752756979439739841575965907573302126716483949457408286689307893335683830116698926734858289110615918428371280405707973349394907752295866688691952923733243355834590981676377713040100270875013627325062685800338669235668737981249824591657091846313893664713963663389030209315887223816636184249697716340696431944625557867096761086349441433533711361468680165242280078361542821639523765566192857363665612802168858372528355708153313896401346497615184700923601205020063202832448811109445721226141798465349962910561200931646637451725044054660054626746026135051848508697395579914834296181336690605363253927584354795433422695127509988406634598685789794646079877813417991502777788066913997449083019587627108413024293798688929574599825551167360689766133010804524107823145157682930320439685100424482032103226541710429100054884420942494059840921833849803521745886710331413181963072893306241789593574873957370322335771989912885485808566723693142386061602370002845909223465850766573457125611781328760925509010409120958695043806164968384294123478431204424797819924362748241869236277601332587149659079933150702756721688634619661054923773886785054430246405772485697284752409207257655593031147679988156212213972384050224592349274467058887870165426270439201312718457500163007402183827188858356011975240237044688132381969192420581450330260181332701194200258090982405132172362734461781639486982663379622405335254601682322171516543375353636492893435425761495644699965326504523772156239346372967795985770813150991025867139209510688416316834136221716800474813665819826211442635342443398923299806389670372925774679552202661632247302645550062584837213101138873257250677026564289137378304639455788465326464261181635810899557549291307629234152114995487884835770841826695540522279085772704089499994545065802258831064662930466055152656137834113298686508009262472517887995700516931261213377423601972660599376114362601259187239368325072785691521554264547829340882510491583100411870878751739743159592988628969994885345390631832982598488515593267662011482158200308336545108712677626556057729289475335645784162139426037748923007354241002350361646763723655484861885567875455168484)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1938414530897631989056673202812536770309869,3367337155682124784364033814254,3367464096582533135183515365103,1377591303886809207872834694546232903118741,24989077512599129068293972283928470,3070215825937757376390993588119,23041718632864447039367595415973784,4485992062660521882,92450996152976081354748153743719174429909380411291,20771693327047029139418804737716133,228897801176155453139850609620624394606362393652810491499056619940894615711675,20771653705707346338470061759672253,24989166711986083212767897655881663,102285094848,696981374102832883203326639481998398861251,85080734143412212908225375046047018949,255111979915791469944418248,270831999689199201240920012,3981659311526522829,3981615318176509902,4414013658962210767,3981454773641162706,4630221644776746963,4053725682061684693,3981632903651667927,3981659298641620952,3981646104502087641,538793986895835,270832001112411451891298270,180151495297674999057133537,223669134248026608568676326,223669134248022210522165227,310729355677684741332578287,228505427822291087000514548,223669134248026611790426105,23762252784846697705469,551988125052926,4558058486882971647]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 144643366875462419424523288754062163031910538355981846532993598978370656117885855323601220705401791421458233543973209434852644748155028371714405634693800935794897062453317914371081899805238475056795093004193750284788526411195212502331889637807739765520314875436705066770526358357209715998595868095520603812535126361419398003268930900038481952479181493103640253822970742822168634348087285102113810657953875533921319791168202336643397429719803541323006754090671652215176048000503003363719908478745101135888836063906308276837169505751436403316401611063725027827259118518842693226109772232513754093930815372396372666118834510838786106277033705371590714189954565164341440084984961006558620474647573801215018041673539281389000558172236788195592560995128069507669884110742201371352005435755354899453613864118684139414194268055054515341870370172314250146155533368988800106488472007855650572911052910760323129652566862179176357354763238569703482407746565784835005038991828120298908223450368384857271335465121143228688062145752548350548953554550447379404205856248133910555025965083392004605800464252603233928424789949706440028541633779465209036799952613236816824477654832983623055705504440067983548924842364670924464816566928913363693479366128156363744102612756207521706516548195641318372983308109401927425611849083222277134849193474706433544337729246249078909269124239988943902936847578427808923210575847194901288978978542295162277863374952865857976754673030308603211867233485843681254890856682083295847823416219621106024033177647345995610463560964686146373153973483190451500046009315036368530062839536760859827795063402142815659680444031165092072049772697589950878182748496295192634746318722809427724101181461532717220054127932600333953785174731155232400903704295401678669390684015425350826025494152225176097210603855933922043548360808242788756792410412715281126916687062089975169289950230938759517419342306755624474110737741924982265823302833876256377880289474126692863637259050659917300099795791901811824007351847352013148991783569929677551443052776655304201351203349360489910447125659769126725081679184912640156107687006892970163250222800975194638849306694501111747137121784459002719074450381632688452994185149997185099408161696712926759602825704023532308830669636658704399523271762200116918378076665896014204504040181663863366950329573089676616158849150205838464741244002683417430037449240943267485525490142611480327615690811028687358693735564033581593442955353816101021282978935019275282905077088828270656322166804346356058328338359934573272427576719601015925487557963387685619370862306645583262933629386756180681211858392483035259516344692213529869045532331282746847476132924515226481152653473010183025815634501604249720741575378362024161834789765716510998880129748983327998481593857959489738198780353040979643328896949697621609153430540550486881862436)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3404994012746756097,393640733716482,3404862071351422981,551988125052934,302259497341730101502029832,420030623592457,3404994012746493962,302259202013680962824384523,393664624668684,4630221636186812429,290177175409486957804695568,199496669594750504970530835,309521907705524744099868692,309521907705456574378946581,309521907705489559727779862,309521317409670403855233047,37782823437078512807960,309521317409705596817256473,309521317193497621741449242,309521317409637418506399771,37783111678449780797468,309521317409705588227321885,309521316328595364502581280,309521907309106805178380322,24647768764693959979045,223660869926533203548221482,23319405004424556032044,261155133526670053709983789,2684468656881676335,2684468648290824241,2684468656880758835,2684468648290824245,464033369698358,2792555049549377591,538793986371641,538787543920698,766302216900178667679938043404303449930530938575302717,309521022117447701052928064,309521907705524752689803329,302267467199971058545209410,33501971603150743547973,499230627213382,499206736457800,4089714909279236169,499205662715979,499222037278796,499222037344333,499230627278926,499206736523344,4197854075820388433,499222037475410,33501971603159333482581,4197854083873386582,18418309811444052360123961214021726,19798008888871312018718887296774240,297431763849446150641561697,302264220284761723036840034,302264220104600132871073891,268414002007485336626475108,33060546916242464485477,23319477062019666849895,3405114985064247400,4017696893364416617,2864630251074170986,2864630235773349996,3405097392878202989,32911783980348633690223,2900667821904900209,2864621454981017714,2864621430015537268,4053730089504813173,4053593750060937334,4053593750059626615,4017560546137944185,35420937519715295998076,24647768764706844881023,35422054412444897751170,35420937519720664707205,35422054412439528910983,35422054412444897620106,25238064575066624405645,4305962458183708814,3080695257157218447,3080820601482784913,3080809606366507154,3080809619251867796,3080820628326789270,3080829409655304344,3080820614368145562,4305887691393020059,270831410744534701980823710,3585291941550207138,2436495720376169349639012364452,138853806953618399854520977521846110668990039634086,302259497341483809823371431,302259497341747719458074792,302259497161586142177210537,309521907597407567254335658,4629977527157010604,4629977526081433773,543192570933422,4630230415368401072,4630230415368270002,4630230415366434996,4630195230994346166,4630195230996181176,20771663609228988823114350293954746,4053730080645263548,551988664086718,4630195230996312256,551988663496898,551988662972612,37783435950801519587526,309521907741557948292214983,420047266590921,543192570343627,4630243635546239180,543192568770765,420047266459855,420047266787537,309521317301597208548683986,302267762383909433500446931,199496669594856060234281174,199496669594856058086797529,3675247393647800538,2540320472987250908,19797553283410211893474991456006365,246650385541165439238975710,246650385541165439238451423,3675383749735198944,3675383749734674657,3621327334833533155,4269845698623713508,3621327360335425765,3549265342749094119,3621327360334901480,3549129003307249898,3693384928871461100,3693384937729831149,4269924872050847982,295012731618479604097102064,4630230413755822322,4630230414831399156,4341991236141723893,4341982445419245815,4341982440048570617,4341982445417279739,4341991242584174844,4341991237752336638,4341991237754171648,4341991242586009858,4341991242586206468,4341982445419311366,4341982440587407624,295012731510465797989478665,295012731618552189046370570,3008628865952395533,3008752011254706448,3008763006370984210,3008752024140067093,3008752024139608343,3008763034288730393,3008763019256344859,3008763019255886109,4197722133886152990,4197744124655579423,3188915817355161888,3603181003516719393,285334240503047353600979234,285334240394947768404554019,290177175409486956194083110,290177175409447373775483177,229723652944902799149248810,309512757039468324679856427,309513052187373504032682284,309513052259448694551621933,280497946928765282983096622,30506893262559936794384230951694640,290176585041610207894221107,298623421516761037455208760,4341995649760178490,4305788717898084668,4341995635800748350,4341995641169457472,4341995641169588546,4305718349153907013,4305788723266924872,4305788723266793803,4630226043360194892,297423793991231611942416717,297422908439403290253013326,162181556497696453617683797966828351824,37044485240390422311249,2436488465935591700976024432980,37044485240386127343957,297423793991231607647449430,28042366006442390663511,222468326815498380091076952,551988126101850,551978998247772,229723652836627264711307614,267190906926366589356519775,3981632903651864929,3981632894524862819,464018068877669,3801484528832033126,4053725682061881704,4053725672934879594,4053730089503633771,3693398124621803885,9813471366382761666715909312297922225490375025,3603181003517243762,4053593724558258548,3332927624226025847,4630116079847354744,4341859285082583418,3332804472480739708,2535604668584400202544489116030,3332804476238836097,19959753134280950566036403993194884,3188895999033880967,3404862071351161226,538792911581580,538793985323406,3332927621542064527,538783247905169,2684330109825724820,538787542872470,3332804475701965209,3332927621004276124,3332782485469409695,2972595670350049697,3332927621004800418,3332804475702489509,3404994011135881640,3404862069740548523,3404848875601015214,3405084197127860655,28632319499235529208241,2684437870556098995,3333026603089932724,3405128177592971701,3405110591312245174,3188895993665171897,4269685154086531514,4269863279802069436,4269685152475918783,2972595670350180802,229723652836662449083396549,3188924613448315334,3188895999034012104,2972668251002515914,4269645570057318861,4269863273359618511,2972734221700182481,2972595668202566099,2972490115086299606,3188689285479150041,285332469507516692287599066,551988126626268,4269685154088366559,4269863274972066273,4269863279804101091,551983293215205,4269863274970231271,302266286428166768788058600,4630252435397292521,4630195229383733739,4630195230459310573,4630177654647828974,4630243633935430127,69061617428364239498195012453802542408591368401392,3332927621541671411,543190958158324,3332927624226484727,3332782482248184314,393639659975163,3332804476239753726,3333061792830796287]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 933744492988565816874316882222515823229471432933424151235916781187118255618690247766133952189682126435074043183379899804019346446165491232488451803863429806233510110800638657432293899106848486187984491331228561812732265242374919733033232872410323556001584200126279670138033927894619173314614809271502471347432268531003370836343729615607488983943814147940592239925030236383342678483440912436137382519957747280092164217836241210279720848486946455924389276117936986334261050164246329144961221364866539339140690260152753415266409138063326679954838507493704433167313990893562879576101204691091946191881838183229170711010866783820257189103853649102271964741890619192330614076701277175827338871480843388069498614750421526630235847956540374847190080796969848580078099145970527200015959372345261070155224219986949290946606802865231680199430970869937052116331963936485350233995413310808768236916224244876848601067165194213033487358059043199834774434455321684374916167286533176734177578682750048198793156421490333874952537591357728947519445263828853731279286105330075474734919327719753538123372479346760928770271812138567395158638179170283215243188625861573040244686630121023773442313354964602772245390128627917570332185052161879723005955808397801840391652489425685098722915083528168414244437100332485995268612348913877134076344214035655945909560211323359854308978684340801807305870505057239245907432324167568267633037923897764482414197597088039089180573988636302232375722520838516245814708289607639687619766231863809838258461677143496964137506543441568585468758552282069414327062348077437057163451927956024487185049387456352006892595260509680696144183445971472994614661682725113528989627778211210403344207764151458248525113700938760427338165347033721346887632381972794433266240303464346414068996153190024463084446042993263104083440673237353419839398850972772828252070117779333905728963023992946844115634730703137340515623316913895067440424530911975999467522947383072457696886483271320499991653683489220519458076280882494821816976940244546254520600133602901523712664781481990755027675994885952611037788996641622462313045489621181696821824356001316375115832547846275154595524830678786996150175999500641354918623650055498614528698475721739547387049738109965370300571471584101335270692520198855514170928482863485392167675116997879071589950774911819494338655509804347060899956001838969069032127705176169707958994190313022356543545394890455653947936777136989404705971546443304227448501506793451579660406220624041135825259306440944657423984327454217482662260720071416621702886881425642515168660787799429528010138380846688438440238902075882249595187330051531583168633150981892004265572988202698719363343232702124753618436907824097051118802138958644702212713992892865424114207280123747094968571702927279986172442810668781300834507421409326074584375121668597378829881954917245590112127641171025004795444231885965176322065990297843600685457007188693141117655165257917159206533180493323842179094341256523142713908411212904214425133964289244996547359423097772561367411978220545014198168047331124516767224605055885176423334767437970292647507874117362766202373806482011881933813986449411002403398780161083031435273094374775038914975628612948435254350205459405706814695332765695574394970377963845387210823200794808874120330583596300185070518459489106299781327407488926707185006838713112708339366774341623873861392860820334102164693190275181220755534663449769902950663411388218245883743626463797696100642157139780560554219053317491772203975406519081283301113162510932311473627353536907970082763495449104380521414514520606290719485728590647410540836683766287801964296750021067364662763148306613724910031691598841410621714358918763718829788543186301758863911455251099083116230737568305405398877262794511225474221303141858713737883414161478132003073627944685302102069529654584119542573194542212189921277)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3332782485469934081,26270001170362353857029,393664624538118,2720497445846659592,393640733782538,543186126320140,3332804476239360526,420030623461904,297423793883118828311491089,3441097576556474900,3332995816763437589,2900650252535869974,2720501866173313559,3909456569066861080,23319405004424555049498,3909478559836287515,180151495297745367801311774,270831410744459934653264417,538793987551779,538792913154597,4630239227298984486,36159041524852363833895,538792912630312,4269863279803904554,34977260665727725253163,3801471333081690668,3909588510464160301,2684437861965247023,4053716875229278769,4053716884894921267,4053716884892955189,393668919505462,393668919636535,393640733782584,464046254600761,464046254797370,4630243638230397499,4630243625345495612,543190959731262,2972734221700444736,2972734208815149634,2972734221700051524,33060582938425235845702,4017657310945817159,33060582938434899522121,33059466045701002932811,310729357425085795874419278,2684437870555181648,2972668251002384978,2972668238117483092,2972668251002778198,3657351735416795736,3693398148513083993,3693384954373354074,3693384954372829787,3621331758382002780,4197796888597246558,4197618762344837729,4197796883228537443,290176585041570624938750566,4197744116602516071,4197618762881708649,4630212847609852522,4197832090420261483,4197796888599212653,4197796888599278191,4197796883767374449,3405128181887939186,297429992853889096216687219,287752387290181798286275188,297430878297604634275164789,297430878405691025332056694,287758586296972062819037815,3909478556078191224,3188911411792458361,3188915809838969466,3621195377330107004,3909388381897634429,3909478559299416702,3909566502781334144,3909531335857549953,3332927617783050883,3909566512445010565,3909566512446976647,3405110588628546184,4630107283754332809,4197618762883674763,3332927621541147278,3332927624225501841,3332927624226419348,4630212839019917973,273241440297825318705836696,19797929655872503819723293088952986,3332925425202246300,24499978430414692037279,1361292982525214571979941085162141840454305,162184964378309493100609975650167304868,148890087796595600361562812088629605032,309513052259184775252423338,229723062036479717364347565,302259497341694917129941679,30507289400954952147174474691392177,302257725841576379597599411,14929616436357486114359244732936885,34388766627288317178551,33501971603159334400698,22138362821424872436413,22138254743830445437633,302259201671372181002203843,25963376011343783764992455565390532,36896262505542622786247,26271226347392419574473,138853539311969029122829371143607828352345989624523,16949600934240587187717700550112375668002960077,2535482557924872072731292906194,24989800474418070210788005243400916,15416493360085563678317877480796887,309521021757150937992016602,2416744297419719823870529909469,3404862071351161567,1567320846757507808,19473411058685072660197194968871651,1137468463950213633782085540954064596126562461124834023,309517922199866557123801832,297429107121780425292919531,27586226269958409709451942761738989,29074987313809031049966,1567320846757507823,22138362843415642256115,2476141237542020718676136309493,309521316436785116633445111,162185288936480853510603081779334394617,309521316436767524447400699,13827855981847235821748609190906284972401308413,37782318842584285459200,19798008888867769306870518056891139,222464489172058329090503430,5122896720129866160534002574633125609398343907947550014257658837218057,162184964378315537728825239904514781965,138853539311969029122829371143755402304935666037519,2416750341162257288770757079826,2535598623363961233236098167574,34978719988140865663767,20771406049994920456817099624198939,29371276393953984314038998061626141,2079987119258970392885989290789,4365041225465627128369691169316060227501050378955277644584,309521906696472109850932009,3801394362704540458,20284628258196744309849920029569837,20284608451149031329361088131969839,170159277251727013371112424793306870579,170159114992455022814199949761973105462,811315582583433294715595239389520087397176,68698784440104404431150799278669020079979529941817,20771663541523092176202256616796988,229723062540843293210850111,170160656782403490482611189653387391811,309521907741384206396109636,229719371822828707705008968,2436488465935465547409900450635,5709649635917709332824704633677059488398226253,1393962747637560176325302601899714329523024,309521906732505310017303379,309521021180690185688593238,1763032157831928708369808110427,51427412246616996328978778692971828130551715057752434233226077,506866831067178077980059487006354980251491247769929740994214802270,309521021252756576087946079,93547256185468715192705526918443063693862191772513,32025709556336937317218,267202861029015902468354915,297422908439403283810562917,4365041225465627128369691169058566280887540051784904913768,302259202013696357060916074,309521907741423790693757804,1361263734154008329477326439827453052269425,302808596964820928731979327183457628962581819069214466277307757427,35274444431052833534838,3981454772835824503,19148783571140663598300402392413050,36896550735918774498173,163514516952075234504828303810550346625,255111390304446878120162180,19797810801536521937337894925251462,921960911400797404042563748515067962775503753198744464,27156453775780901237656,37782931336518767948700,13827855963235447167829853820093166147714364327,35421658194631855846313,90256111996696810719640282846980375806796582794154,231612120114247312095378731021273423083939357446609190253047727805205081666499,15543226269498687356745792291537070218701198843137684184253798950036618026021916259298,7743792134119778768691418824956624946884615698686260984311305297482507770821715814366746932687379493026935807]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1497030909912713789755770149659198056439771647871574573239012817752916746733433061647569938177327707476295470727546883968047537029625069874646266272478750517997125034883275557035773152623027358141784362454786169811135995247842642844700101316847076667498844093359850344998031222457723489104624195749393016038540217154916156853728940399099562100001439480636129917641842871734044412996535502145779812470605984679402484090463410593261489548838861480049544662592160595549317950452481379076924809711711199950479883519520090790141409368962061752281596291085363852181016462301882805199646101277509298081274720679977976582181665261921117042667193310489471323414187965727402794606198429437598753486458028348285247415562236431210875460149762874247332907588705653317729052286202866441354603299532315350897591380318344975722274108061844953153553664286993060646119380664506023667969834608526515954033990208494289273778037224535955964064401707761702992711007321037316357153330535854710742614202175295423379436606586888391693175011231744015627491766534702881470394427930766544396262731206316114723366104905129010513304591701050175364106875683497383650134597398374283634738170940602956008628855180026882178823173125956041919211664972046912402224411573343895018929385973458994735422747495708122068718395809596132644474111760868162531001644382438985117710162383284531376433964241857726227583895457132980798635404779761691520889026482573121356243500805894049074337544218191429934456562284622706390839004596083587434541886297218997715046242581859659622430208694843666209441277659439001418123841526573619519789818155082980594127129649069863863116287795396582066065502897860131396480778695132580479380339043945979900530226968016927045426097902865726074151770753115625202242023133844295889799374226105330103187266305601612969615065346591795178362721681446272829238137856063957931372179995688875575397798567362081152679517188292678381443051226758287314853225355526795976170708315427695648500732480421846586009871673524079364193016443854611999524395778005829754674996509653660974138050132744736724469304117945055968664055271655151532442161562460119108846501347415615659008191520986447557024895144077320541958237573047233271281027352386082510469331271584937678274346667204444814836172026636248759000013138304600699103746007412287672644687011488087247593327605082013283358572628190338040873049408769511714052000560402703545552690606172399145772366880632675750654423619476975137969161418824544168089043415796689886790661223709046224970790147317529236310364167144640649440994831034366016598907155623381326566398676381138568716914660919070998016173598697657358651805117158462348286616823458917780759797934288531130923270475547160152767684493090987363877023845892255837674072628602802012382384064946608137319301170595530274952696874781131426549298675601412646706533046023951800128157757638362393415641704320139150724632196131668187121454137070529326893036302476155455260733829223786298922218055693084261579635358918825984197681749002889894793825613893336515795954080156027048598984307095070347330971068173978599918039475337322442675461390788253554283475015784164625760298986906685288901416290350833679715469903517724192240806457695280722937058201221091760444379108045313994303296202958411722929201865610430773381257994983758043872137607384185402316925498857207164120068378371938799544519588614998682700006578712978691703086075455212916844128981245998659476505666051335126164638138190368456211958235661358195627559821012453444682237)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [50222110750450331724532404343405635937590228633050308401869918,20771604154251719831275347082097760,3451284596341292926883392580647163386763759729723483720343966234621079,2416744287382799546939723789467,1361287664152759255295745901274572127024290,2436495720376169354037059400871,154208622293269348842152407516241114290,2436546495260070698146782131382,490433462777015,490433462645944,420058275624121,525617834341562,30587745525025931247797446598341822,3060342537476908872177372411071,268414002007379775994016960,2476109800747425380368759010497,1742368682610666580389324516650974104794310,22876683146655525811470,2436561002960453925088301561127,2436561008569111050928561927464,2436561006207351190410150884649,163514840876295564154697851095248975147,769323141899578900614677160718714075472406541732066718,1002343060583700652749051876816386074185790080760551723235811301721192740030933270898290898360,69061662046192841252469137729168584974774419076543,138853628841654126432736118168084929226944191313350,2416681425305836516741895042510,166173459602575275924135525725901567441,1904751848412074302232406989310216458152190053368621210489680545146172541871371773,8729825000107832254026420129456379615460703899079696496127]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 31574361510352818076655490744717353415545366702352526130699377612044445362848696520229285349053532676924826482782987895450439233538895951109246419181166089819430115749900214102081292662977189040793099661606929493200592549370299609219653766525640995341011732940206304317719022833055418169552198565703068025747922835258826148920334816434149883302606404906687719879895702755248087205377390154165673557430915286219847105551408345289165990314762877946318523887125061024619580327971434940140356981180572504355165488457365458947952468986900989331329273229625785834955110522696027093744188915326188771436708122014862886291018680117367004763270311149906217462632808961875245543772443075852272433566425228277296769594619220867102791884047649663974036348507049574818481527475862494863042898647881078677056340909692268455580081806320342426465617440218160670086381664866261327184745028347499488999746426820316906560410300371207566406437841145403026299673488003132055795653583292642780341882957439142911955167914794425801393128034029826781233270289318028997226483757377999401353041242063027990444093128446816781710213878541665717391644194064637255744075845436271741115908046416820299570079202066205821960704922999058948797257832260373742224904608753590698880542200747847898421865944644916056775549525505418784096253687829535651981956730827943982391109525370774881689959958996418619171662368447149063372834035884242057061506025603332875437288661833744807850060119119114232611184674824827147429165030233782251374684311842738195893679417588347269570855202417016360064479971861286982433522318965463149351348070226019598499429827340026868760935072325624708137038680558456745147851418329701848777247879360842757636722376209416223578232351122207303791274683702482495481672383675994136109855377052819164014995851168196305583476125579231959483980132446136250703415288599689734043762781069310856613522864153441438689716200833069743443966154679632407578247025401588470424348542106644742471131149504115868172528579883966794889981734160930092781436785609287444430276960285790741298829540052540806496003095581516625582040927769488864757377426760204959757973547105749865899919464491044317528658184541627035204262229533696179980904636072384404881976115716250216533748134518154358867002576134518524310884043567370850474383651207425198272766191439487513962083443202165757580867951627103265478535125164263203700805444150626395822465991005552444248671097929136213352414716703434094492888320569265285489642689638283397870199681357819733215686776457964872656088702360207321072619387923697593386789645329027744716312694183529131691715736625040396669318170165085434771587244683484358353827805192351025752365780565309989815930358978730414756850214727102284916359981557342308669991783025582861615076863316555969561840994004763915675544016856804812037752729583104823020)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93911516345146159403428029879035569619259320350297,30830530399284500837751455720814170,17710874126709763061345,102286079586,696981374102803172645335557707953472091750,3773381488715303467134850053735,696981374102783336587683127520878750479976,3763492480381408725489834440299,2476167837747353129880640697964,170824945994332724951062966655589430911,295012140674153098612192896,295009779274642124650591880,420029012850366,93911516345162775402442159205243169900422444791538,3367337155829680722554127005428,85080734143377154059456550792464054007,10385851606818608204597589185869562,3525939765605271714498201564925,163510459875870748584442810905591068414,93911516345146159403170535932717423387642600273838,85080409565402373894641550811883780017,229722176664830570510563250,14442759427285245025228146965657572,93911516345166098472431621494925429418073145653223,302259201653357782492657642,2416686261895963906239368542196,116243085301,4236974123305031100320692993937303767302816609797131873221156897354675855583810394968703165586686800170019556168114518015]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 161901237207403431862563831678127586915753759576087322812973264018830455257184337353762007722333596285663152200060032452793370110981197682767238832263231694444000009971620916549491223829651591559717965200778837287892447324543367318992930596334900831489299100789704554943782708450090869369145368483413793907381525126912245201152803733637373440724420303393456684665318129568056525030417630002846866284888277714088646924875451379570326550583683385315981498845131966771175710658362750354729252115893291174834564345350076530698534634677793335503115772873271096862499727470373701053875402424145406435192430450557690424351767094634382690052643105765542727520466734713195081659540297934669290974120537443639782221123222134020748683787825070147015950031930893930417538636976227917797852717878896163396339177704227733275936167940819677343470436905962682957244013091759167800126691017810292896289368158140646751808840382965813582640116829590598918344911152042328629060440702804859765151386482574368166200255890923570882963727211796544920946952242128275972799990460848855013094029212104242392795843524693630514031461857157319559647075896338197909522635293159968348500041938519519549836076468296056775020394137347875176493147671016316793864501723098843587795460205283643627519446628565268118895863500559382768902495627375406569117046815845514630886874680781238841256044022167426571718869784452469106649890847403145866069497515300395960306959261484785804324338786929399982778026439897190018755455253131012397554578396544358757739240631621819067260341797222761125906918472180873003440345395395216671350689300615426768414735076699920141096200095730696010705548705935376265441083171567757349808825970289251491044258415595316350273446853757531783362674338903438634794441165823171006207628595581780206396520742854763723845778645725183483994177208110460524588313927470576873376831241678870480253834938012248865210576450587513047497874703751916404028790539095911603283165506918681347350259080234942722759550068967601909079751876774881410300362547890094995447224169135054909934713340451124781630964539201592464208988987929119121463118556870737792825964734794150576169129815734433258965290772697333329902482110533062070920642295720083843727129044817411903967209896512913417660699558981554236852933831890951727900033818356876663107885523956103169997962657659551155026854260703705231389464572665629200854580172046957945228728950285486080796185254226291956792532185136515073104438597694348926293548046118166086955599375521007699693414390162084950760915182754437620367846814893255781767510546899742696124399090033865604135792734401696573331690042947995139089076961377210603468751806186930812383501122946120260473913552847137228244824695548817956041432846328076166211517886041028607758223946112828581807139881417168149781204521838076084598169089463901105094328324856916)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2476177507087226326479492036637,4129922732009881355036944906271,696981374102832845722641212280020828731424,25237938357724262512673,227296650657646893189445671,3763492480381300652298286807081,696981374021406104120147189494048882341939,2198847496917679060544667859013,3763492480381300652289695856710,137392082308816233767595726495869074719706107820110,2436534406887480372791766530208,4100204916478988746560422623407,3367348040441701879324831824049,295012141214655422101895405,78433863403456934176259075675624454384,115168033009,5709682305019424793512555776787413884755130619,302263924560206647998691581,2436457025451485512928756676866,30830530399284500837703066202323203,31141527145600532691205,383170293469302620197643158251211520279560291095460116,3675383750540507413,166168915966497547089565319849223993622,268414001088504703246743833,811318243473660703065553964796643552180506,36159041533649530730780,85080409585220290722954982036606335265,252563705030938630862823896467777960226,523473735339212687660431651,455773889440793453876885796,11151701209187929106446626628516005522747210024,2436561007091750057628170205506,255111390070404836789860725,1399390643017681828188457130334830554167721,3050483746679072898637832468906,13738587661523051016015466404740540512679311787,309521907741522747545565614,245926570768699079800233787977258056114,37782823236945384192435,411421338116642846220183665553125407374294927591597301453049215435,73116221669571376234639780162105457104,5442024358654124405543910168389030275242572242,3060328028448395935792596400595,3675370541366032852,35422054482813641800149,37783021606457233390039,2476148492572659843178085300698,36452928226402851600859,30830500685095894923922649418447324,30992779772592809460152083490486749,3763492480381408740888366954974,2535590161769712692616560130527,48012791606983503392191843541908087530466723220682539774425571,11151581428465219758204042371769728154790050278,37782823377703542733288,2535603459658580587915314543086,4044413297453125342622284252545113269250934355990944934311953161337334,21978168738500032625843193992954702995994364041673890722281985066662234128099274832383]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 121798995386501138411788124215319234521684927051280134660783452539974383075213945809189777304271653304440415756822010004784174985634990437159532195167794703320226316178406690140653422301160910261828068649445770678491414173410894786205046569565190130673175890370771400481098668624439100330189774224931204469835164643564715170530397994195017069113367189840034573387906406116427330100734715042177713773211641996022020803779545547090472491955692159901023168814459804794304081676309998000010515648568864935814769178858666814414574797456470204505708243679555364744462967289076202832100991277402022958094641385463410811021188701489765322577784875619135811235951835196630016791182970165613540912962002032635454705707098151628299354757084108860608199159331795636702486264918103474636680431453182034790165731624538536495397742781671541782144747477475247678000054828817112872844903699349688646771686487120867058279236008173546007614215107439246891009878545080733055035729014315891009287229356150127035872925966323553831490492231220019159278582607151751520105860326218116805098390624560623649725300884384193181118864448648691070719478284780854716404303559179273747942850908856994958653199881711270284390675224139644912536829556205044434898719370199227146985831970557045673711611995291995036564694931717341745002298425031838730946468155570467516466782600882587062376476565700331183020021579767181495628637607155272333999636390652743839519123279793423804031106728934809189004759385016881837307948709323999918550036608598951893552742102855592089578328263613986644892578917601273522092976436059853968430419700216143396855478632027198962026354931167012209955577913651139361576431779182485820454277184349372502214670540724167541194414952791163437341104978922365161212249182213830460167632642327439275364203975237716345497119722580729593322579720348730855516528055916151625301915282771121966583908889794206947077989517715651788480532647067658364342180092740646971481471996470591847478369669231943932968910265251272550380066428709733988508035015708493035069815293865135295543226795684354508136175313248832885963134395589290339630447352131887989599843920679646298046001629946909532882737921101357177233569204369793928995040505095604562420823453638343056831096100061611079489031435628104208969236231254555105830612078103510796042511423426405626749247999991412727901444256365260723790528430067054393276388785705049415138611127853808508346075887765444606535838540669907985432091394881552249763124046380241301562295188894598871824303719522833810210918876628656973232387232941606987982827546069564477297114028485997871535551713154539078565742576018136662474745441320368044138668162365737550592324073488448750470775479619829369579922684006269091912461842263680660507381068813963117475928400284482258750486152817773486880895193363928936019840535477078224423820786725579917358594277954352498676927736636893331933139070465187172139979831486078756910094545780054825261496392224695370162763111867313133742098850617845358460)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [37783453952021460957726,111412492981,1361242464558835671666606374814843142978244,84414659633743161154322140174488386245,16949595447847491206862208153594855487972489927,19797969284462345914264404980546248,2198847501493588624271323511513,10142066510860137600106537113402079,153467708066400394417552002014939257988390526565171,35420937537307482045236,3535696996449567440354935978806,25962128096456232308585561372670844,631625224633337783837866845523132459662207,1257207466085736356452172818860342624384254649362725811,162184071833438651110977222429020666807,401540879542614068965632473384550279106929023819001709351245102008,36963940011282621927301152848078680795639917640097572970216378,14146725444074393611809152570277665832375683334210190248082399569610555106892220120022,6130712575587423919005711766379016002753830312147789200344,11419342833299434279151050328206080117346941933,1897363773767471225305591383038793406724943546589159874200512005513002493787683839]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 40300567883240195919773012425389322195287944776590439208589072179696995515921732061759895963521275833781476807695025427720811092028604854639251037272653500190434881828461335201389295536388548676943900016458242972313496034290417763018184833508153474965329059141791116217986077540280180175889830342067944550717817815324194200616665072044490545527038407065941441128253850538661419676399717973804093247702947226464938070940913672394346340560545121500378841962461644239314441854806581057667224639073281217072950579493986578727909143106583560279305125697374211321961079804043460963641310123379697022080977525901188775246886045455970330668091054303807236671342664045667877406111743715712544988894598772091888113267724846502350319776207212146645912136569168010432383913425251293253791845511250317399187573693116269091864853920812930603230826536043119050078106997581484087791204018662203209916712453089050143367498956598838071079782288679712127540878709287750012994128753249314479852930332089274190552024353953728760052866660093081999442568825605307207514220595278651701597138266878840636708924273225449134708792796170643763275566967410765712786259293467588635367875901120833539944662967138050726059640868253188443443713312670366274287019060923325607870727854625799465106912243675682966296638139642372974421884883529776516935657843676194481236857355069107460825403442672206334504315213323571847362601665798047019262535493573557042901072405084152425411881201873452306132162868824136108892846027314510341455661867118614266434051412336780904560395976027107093326357392634257245535295954421455164391782312268808653466204517048767669972880378233115337358358515278369560514745119926532176546797021307286321516526611531801798852602861649428792533069424920928021146935445811218936982453339744174337376749399648716465789911652180051058198672756502135393964130107450499710050152236560021045328910940395124180039131806049488334513364453929216333699323656052583659299360903461014819791947161158192037244757725634715835357755506197101747179292361421615264818121139943329037322749365454382887878188184858747205100743723562843912040684458511907582759229571616808986091829023626621193130136862435910973494364824044817662188896199890709877414471233933752893150508471961307412976569213702624940091935239751606143316502906313751394538602590784208277177710669846876508367599290072462636246206186386995535460669515360955566903623466064040771475651354294519573194679558623143535506920974509229029915515841496682425044850703050668153905004756657988318832545465538066107275145875367761649739143154329587712428860008232675696627555183130129874689351667721440401931784037858548924338548138457839114247753332071982402044480148526369646137705331144252955237300247430924046069489019577077518473389486723841035606701371802500171524925789740823240878495800734590760134646402021064615832510630097955835468308332580)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [36306507113943987371057,1693703887820462085848111168753,1107561027960061335764775688185915369264844852772289810,25151356629110853625134670737816982,82216113397115812634448158456312263725352250949094,2535573241531253212169670245863,25962752096817538851017276966026728,229722176736945350964362730,82216113413468640701916397806973427004762735164926,32911783991343749971455]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 8187482312641745685338214177477840973942568076119394161672123171789593229994139803205827954436603823497120739258454600538813950235034796659866008081222019167992393092518685328060996420862217451791903319700924593746640204906714393778559115768856743285591630426340268003860953944080317869482074722597382983449511914982663899314993881570156080331633961679904959349253532238955944401259050269376342401057552970784231137355769923558475772774869078786996350354506762354822991897266914719495598563833849167184240958457019519061961241939134062337276294482740659670077533811424801105794460729930417640560211016519366188717456642667115605099165564637817810184684855472631002092141456356186679594693116240657567112983441016098423162095217960889536861726829018290101657812200716705835649548298087501992168034112234065970819678051902454470339326371435184124743721341958585539121149294529632205003715688781219507070773883044672158179451180263106714522613692380931136469322106298039317115959405987554101731676811646107984208640238008175643082439902878292780601910371671145239135340156659713122564691194721930421589595180489715629165575683279884362157475524454580487000877895750142097100160642543246355610333536436647847739434974163910989983503749218349782310358027888040413487009353887974632397368505246862586717240352908086594183060944482917949355013282546734423822231136330949853565376783315298223005093375352413032217028307877725492762796037929127807010454272961472654328781876651939181254508590138115284182699742327098279572234594342013950164722718303381652793250111365391650122390315934233268333106358075496959390011799855412054481108436332985368777813900617999835429513652569574479276049960497855496347919146079856144288712445837643933021063858954388398346093626465911390888924353348526482290478731306597190839760782430636117748756958396083997921434653233847603112761678665900761343170830145793710374296034116853067368319840922302247068046618432759020982907120251142515345224345351065788580247300187330475587316266819242601054396726431994519739552322080447630270191733878153700154866708770333943141910530294125079503529508921712836722117481939866998524600263031253917419053121415421471441886521777954183910150172702447343397756848855362574400560489929590737165279713472419604164015077601627500145550819536039623253446238474342503766074423547533603864143573206074745745624753736669505027340302978684162666919504840842201721440921253238282479036544890778716631220219005457731768692269003808075226667576387518325279793283319989694088567376958588314009093087046690296261927130477088962449209204057397568093699120912101933583841067211534173739759840789344453485988514091073752970092140738972073503487365805208164377557771604959929517363278011736064960700165687178396794612901996981458113772426026898891274165677868767821917)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1225115558462080547726871944266749448207908,24989077562165678022353925388418597,2416739445923920648079997681194,37782931477288739356204,80427705803212490794168719457880063534,10201218300473376920909326763647431034658673347777375387185,748371056255616649763451801210651663620611648447757878,40861371679675990270570344905404874084165950161139534624624031173203377723,10142403232972954561449865727884863,4659349211885359484967337527875132352230372819108577066619,3060342538067312797524101578364,84416120086063570990229068343508221619,10036146635646908851182897328722691760375906011,10036146652262907855408703222039930724307353434,3525804365470518820070296272749,6277655515169731684227460724755454226065695448828939845521,297429992853818712708562851,17039108837282380971061574783131665621480357797,9367540713824520818099693546549743730491072566711944953766,10036146635646908583785430843813327338610802623,33207003819974844039111,10036146656915205840655908777203255435288559570,93547256386929169663662202680197348514216826290146,13827687138645095589522626949017991584534151144,2786624394300560932798428270385706307460567607489005625925998904136879069020176383]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 130295019685688974795696557349721181407608249190720305321987816786345329886273380119763840572885879346821523609496483646705849801839394873529512094423554742100081512658206225151741645033564155013557741524313008547583555409010022101526523454497642596929563946970863600289356550788404161932251973066360613717878479406482285905339511636044196914299301536930291851194641307325920012360963336923754365100229905148417203651291418594278891417421919481271910766856344406218467178399586708906490440420375042868475156318710023308812215767606101176035074936490389961231227583786841781708936038484364173124667950709687396079516061688840521847931827300352499659183110205173012994857007437649350881515971229770282582677887679956316540899193441151803757176396930336489521740535884582932833092177091220542495214405283883539255221178238242019316539540483974584793389178133640716755723782740368376707940973222062920682813006865215456660631161564443275191418927875655656131495142289576521251689382397757607161510660425588412178591876834250215429360111417044551707636936090064808711088311497820537884790356466463584843588802597269070498822091715278899032822757918893708532536940048686251633921277310253922273526613205224505359547600307962125257044820036231356155019753691089903458879147377311652522803084429838457445354084260712493476562831482399084467511673138240708678044824305644697475983894132983492185833000336408086006289019969782721834095753476377317949124434514466870573487431766997572970325704593668121329067815276034097795294228187024520203542883396171565066157615302977595984228911581954476655008522171119997364114873073506603967711124629959382321960933825493560203929798750222360482933110274611753008016727123791237159853066733383946733258906705111513234679584777721538818735431090149149344999097022796592499636831623141312702037050724438612675167124337500870803920046835042274968074556313456813186791088198405233829470308670621725880579355440411135223437267672756931028059944345823399708336718735025821520014458161426035571989534659033534966570126098447736441330034084972234880345424368667077022815767936630556508635114034967236890309158296599018432884267619706622297768851213238182527067048622418361523358588370402499421735903192269442495460585648308775919304250501890447014974573388422194547585699521337505344337330446133771778126168444724726069484771778124482759403284114903617142964837713235746183543208165353541401394375324345878771843055739046131936956824204715542404143880126519994067834872344260984656494128183157101578128132232891728850263070493692664679927476390278497318636551659831421698543946804750578941833890413771185374199884789430706113845519037944852051006734194201860995467405670012486655892332987827834266858958516854400328712758813522758304324680199015044431385216412188685259811608260483601458031589350308770025375157832249160694427149232947877)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1225115556109241770481619976007450826293290,23319477073014783131691,11151597714823935910592415221631839080448704563,2377073388531291331207519060020,680645826567474810608463695609443869540406,3585227905355520340315737505869,309521316905196859664515150,91351301642396645926135422827269756965287808942165,459410555597603895490003031,404825861266315858121758827168901379645593059191993018946151039114,2535603459068176440475290058918,2535528505667360333466458341543,37780084912019614613674,30506398122813768730704140727697664,19960188939952910881536812889391464,9220061938410532978437154319931292655663426505724385837427,309516889110017669915689332,1225115556109241801913986451907387230962123,10385831804615748646023603472482764,27303433163058736710102,10036342674180060284590558369702884218369917413,122963732023241211512518700529424810473,45199669127610888329241799241549975820198054255767010887385599]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1463085863012380512360784825598248224970470046346877494888797176824862710602909104619336961332025512031101716881718652794686001583110892962073881055069587546648489663780160889065302422524681898995597235793867526704151900416247760833366952313231296084569741342947418425232902503797431155783427988127409844048921774341504121153587608469249072391187466126163559047260529225869550777337685888091471502085680101774636548623175478408643461834370183045221482659369631067733791054389248537358382809148433139674318582438696841061210928608926685753829110972665938495905966945727303941987146383368559780503523535512633449565738917223746088087392353718801845144404025692802020422051097282558038448887524260253853543712542238375666644451943804666164720637647680109147950620976124146447588299172712093004043067050728518025523163935122603963573609673331954354366890016255432636049504582622920483656182849853652511159894021131016813733085959993445847859044655649191970119297949515702001223884584732435543580547766517638551482307514417615368157070892616041353536974823319435571309459392343245646886474167280331624729284341984616205136070082572782527892977748194434744333967094068440632886930149314447229969699545494918058048988886917519329680164425981137172981904508835853613578573733272580074982556417135241148051520807962622606294772677388623465187295517239025654821821900576086804396003605825891788964503966260415157742846013331493065594611373238424605979139208141265969626284486654028310934881709694646911560578706481017604671113499836886202785149153684238034794049070074477868405535190764061266529566555639218578612673040258350816791942918590035970029850883509400792286006514604501091976635582585152026875250014549628928551800762184963854066408365362134955864377167112185170009765646027688236610027890301992062714744011499529149926436328697670943381542534475148001443920556932597710884657011377451679312918031398661445379514115862742799823974726079634196849474554128378719211386722062176898258399249731896628846420406816814506991645545362904269648767619857305813784125918633459428593938585674074044119747608991124943328893567492102237253209461509255429207468542102967951992391508454273665570838851489813072954114929874255410846285603167493295434137601215571866778645216878121916212414406475141372636587127958369480581432670011210251546546509960396147092114826344549097777958329748938961252263624733240944551746943971043327142096825414978824954244013854904730316887682279218635860267968065394591126723111982630581573819682584541921748537487837558916195183531735514748442090829394093023574947972764097730244683624380219756272402168988046157394136773916229723462633930393521701559337198288343766814921670653458788328887474353527514678926629015824964571903539583746310538943086711892684832683700182257043010239320809663788668724950756151634884988320176565406870277652)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [10142403232972954723581644893733397,19960258221071419885235932112896534,149550238782866427060744575399668662869,2476169040031660489190756139608,3060328026086924428792954503769,297422908222992987857732187,44196093150345709499121433168188525853360416764888432225370719,1339505602713875144689261292103374764589666,309521316905056104458371683,37782246776193080771174,20771623968536751586051419958657640,3070244840600149985260215157353,37782354875779351003788,29932188300009394863803443892487536749757340645541825609646741,3653831575936567299479167440209730588612947257991189283501,2535592586410618467304263205550,5634874059327500543537383535198076436455021263258477931047313906221750,2008726675593327367117515543448657571247894960382660537587948728238790,20284618355882403935119550254498503,5885489336131610768094205011862293852490046914621028090590,245205692247665599996003747394719656119524457760025286839796417258,2476167837745191388865363329790,5634874057921356132167446936769297164291770416235642104796371389170460,50222600969423856611624452290571692315461348326704903156450089,5122811145857606722310897559374382596567772296446922128838391774495572,1749123659103341018543982927897788518618185668488258998945394990133369333313618785,661554934166072781232173650455892659367365435758396308,16455488933047980147712772029045536584803260703391972400344656256818922395,44395317322198975166248117642355176075131192598460103312458678,85080734143412217483360249268320093112,363686439356256607675565522684844659714165335971322591098056786882,37782354875778276869059,31141076592100663509957,20771623922597571179288045741720523,5068772776195227370714728101834532838123377206636299295200345225872334,7181662175160535502204242267819247276911281104,170161143708827887200401932223318311890,44395317304230542929255074984397797588483116669769731693003771,28272869478531625817650020512429594597036783881165338962350898905627935743]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2013474994999137696745556617108804927169236365766434928833082037802629819649441932753138188063828937936490537213210152932711859979306428216802593216190565279324255148357152641167898553429753853283348098223174966592242015842852753560592385616489892507202138900362216561180670285691903735201398179649487193692305667616282141198466817627011430221311599428414336653370882434982599929890128680098265432874566013331894910048151000853313804388942746756539875065124440449609466920617269932835895814048391533219031771793766910156138492120367126972457735643980471385595943027722250937723873023139017582235344544978620361465528525457062686014617913331136514433817848825127366054512131809074562224871861599976415538733929768161285169377954859961232544212341370770810005992491493313018675885368752718487370727849383452835045317097781679448743691951258614936189267873013628922806739455528669567934561744430684464524838432058635011397945760818774907964777639420649238157321047335882692818501809641688851796636503207003334890849451138168557160052849859882449746163122975631614980252917659014667489818894459615799906854642041513470178026050202293102098498127799110477545687341659617920216396514971663788728420280220534708335107696535921822965733770645400256320707659376861921419447071900421543926379641469347184669004278243351127939306212776529572546753765221926185578173482243808522808179506181069531372529613011425021234996430507325597242273914585845012754228564611040266849685724940357190493788731993855411733343174730772281904778027958732870290829064619275386888988001639578013902716158184638858147253341525790627790601727719127971717801067365636413573897740175884035126795029125792574995579762061717419624740025036040147778408420905342206842463829634122763446737685116609966987703685253680657278804718700870178739124075289570847524166274256217602616516757993915136852538961000103187914760871378383214221546131722004934512857035575135545211726412397591942296599199084153120420486605617396006172888532988265139809187758134035872668812077995563130786967146642052528192536854301126901169283220578348314798544827424459773149241004043289133748577382740998059838092276159612879250541912566505487420489411952975623789015632172593028949875025797902551938667411375721564360506722650255203046250596795414491507892913043680813701016234638826030300436106168814255901297873915852458424327533050656757891221569026112621727217567970316443672154889485580996598441257029650173107167740690327176029553533442267513896387162634516126803313525394265136122628558490625057939206771779604755543850355417637751847013267709886303470191273478203734926474191630144040886009538307382455781027085102992166789792333934844856299209978631671503276261192563842197578741049677099962751073677256010102117626678151274200706709144123450311736395014285687015847319705013426523858449908206510870449100952787656954801590088353693687884733376267806522703228218958824414395828013)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [309512165698576534438822936,11419348279146289680491114768902450343736263750,54446556448105006909238044116428446177371521729608,85080734143412213646149181190763693130,19959772941321579456357981559211135,1881891328335020603547405010049,1881891320659878027793502323842,3653843553673592982057071831333811603441592094367207572628,295012731510395413407614101,661541779402353509204777806525898376429596455702807705,421295772389705979606185881816843230081447407633356646520594384071,661541779670104014370562399064826608823660626102371580,2535603468218860605868668306686,5709671415985549354707040990286425612628935975,11463263677204340705106874959490401371073168681,33264320470570636332972636346762604,2535530923518062800807100433819,661541779402353509204777806525898376231438072098506163,5419350256864079947405539791060159500153976022886286935476,10249991719090467038209829695387793718418610888815162607034,3050464403865959064571037173179,3451261559075666828399777537641255134185828520526991877754820691412417,3525804365470518820072444052930,2416695930350087028162329757124,3451254960384891325143712681097069846744701203649119233249304887870919,467937306214305160883388814198943866344683589059762857398334174735668852565984309951500158543119182819852716306351596,2069000542385453485155090354151721943418358,7523477359065502049702426274541037618734711731518293268056107238528827016344848657451932961182644712759903743]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 39384551168577112129761827404074402516000509398159770469878879253155745158886011075046420460713071495198200496830915690644879650496403097058044412828580705039825544444375651331693699970649399381382107096132070763493963669399063422278485867355606634789720444844546808016807688873331627598974707117410604229169451400248838095112032114213141785149314094177418272151438244678634005992565071678502228738875469303149204246441907176408890096220039550793397087145579075420340862121987174210856315801082299523996236613134754441819249748312005408866449479885764866135237470809779501372374706924727365764402680340947832896918885525213601747387876039503916959528513515265110382957436327004456917017276381061529860940764054186987770079571484742642150127076973374750617421040593919183897464178879133716986778754206618458600441500851252365458709177606401324651331226183842604920254092442650276973028238700391922774670630358099257038019327698932433593055995171834426538563083577772654572595174208376222899946347510444421740942912783445349915147836275955122476129539882187865695514482297233925375606688943901064551562406499748584964823787390153973245823460926048778873027026309486844623847024334366700470200159599185066356307560609201349383019541092914030619309916677081814435136372700715045328380375430213034817335953489655961338831224296101982561499392700498802608381216820067925229349698126095926041337732326890462155919489186697062379348510009346352979795490833554381602447052691096705074167861140511758738089357957825547915446588068285728603768022270475956116305161438417061008545980330960045060258598642425196198571180477488787118229390993875587741682280181160607961849718598934380066130973332878679036930408565629514874109462345179843351843212635568219662146497825659255407091582674812309748251415809795068304154993853929764025323317406218743963967029264992466800183368579329641382063807080014345333798527028799314315895039377460655396063424495543123730970775754603946106714560974974694045562136430176489067450067234789650987603840769022605679062417324935771277086624017631444738591066371970845442258041511178567698232704408008500585213496314740898234625926858040013964612386509399149724010768260893548065628482520942049453391231685209143725675937477384186415360021925335970187693105948048895834491159184752969349838975040093887549747666566977311257281094328132216830458879015752049377134193891670950467193776571017128233306945062218295705485878079982807304752854269441163918126786476294264336425522937159852656687870123832901538223669179828005405602895459200040605589695842177380833619556082013872200301907237426130529047781825599448899453711328776686512404703925210035603437685763945780930957026128591213079804280920701369906875295044932690922555551965606770705260738093823095312678954386447575407802432246983707598163527325874376398441857657782500838562511236425079900140)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1881891328040485209912439621253,80754611743451356104098853335680954110022740002470,11419321040603603848124106185642203939622635176,2426592200061886076538619446954,421297580194924937872312959612871374937726164751402766931464046252,6277838121032358253820262913153961748492158738398375233198,3289485421817968794644930514647812524099852297528705651511715789981364,45677368190949369993752153367073519962155180803767,166168915926854448217300275784241006266,19797969240931866588788846173636283,1017727266439542524530970463217936486868209413699585726,30911660032862813945169569738180289,309503605976980768979306260,446024362296944250424703056666226878474777014819538744,2416681425305836529936034580282,2535530924109403459470811219773,309513050025372972871337791,114094819136,3733752895034952956850417583938,46604268639800522338002357536541028920046931637843384822155086,9679334734405033590721934623232248050787043174,2476167837745191393263409842158,49017397663725133277441418482111798035999732180377947410974704,84416120135572709342965149794418214901,29932335479451367186984951612773358881069063127912612868573183]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2483739423846993377439594760362513549500144189792029762131564444331910908515762338859336308692660769369806651032021902082077369738400842564592237869235086620979496970716654858762986500960431777453889588283926751715811815974409782681001738419097100365298618931096181013971336194510081845013581918393077290197161699735166848068778497688348422290922882621399200235696726376897809569758324124810658424859883934182405371743655727470842767525127176792367576837358993004943721337016890923859138112440975906597178164203773776718782489026703099506161719884548963822655099175126432804692435777988523639194877078941179665979643782011608919526176678995090157559859241368148200803437125561993720660386856722065937618095362254081024479501807190228502997770938147870460405598243742786173571498459463823260130172227198145037529361393194218506798973288083505392675943277079320337937199682337762269899672180649981343603905329812544821660027628245861035601610448015981491733283277240119077717997147134887224457415294884144259088071718098419941681469642151464184548431088612004479019998047071554416861689499254659743229175002506836590203138996304808165577901520875450589090120647170230420367948678329755757954966255030670443482474611758368818927780951213792708141184342556743919366842296467633070945973858504694303871758764730836308766356001091761614094749080871162144325554494498522326814499991626640729756446579245322317793237488258365781137314706406171684061197423177448470433738028107906261636088868571936686964825257962672104072137014802874872303591952176533572219945817682966762097611036789519415040833166617318174155387987597968997411638031418924490258880922569352616815216714837123437908883690695335588086786983541637856331381618767721361765127713288527458504455813380494050495800751564529682215391992938325466461621542742025443440383793729019577619389666506326837687658691944315495888979447496458714596314954187212191244569300058797341330536563263460343628026015303551946271269946595681239417475181174468313261876482742705371894283733345835615613420332453051569308927514976427726752105126177763937565777182840607437394790320471164623794534782978632359895223586904806831337095456441046728953505054031080589094080054423612273933899923706557955733717461557002909985840913405699702840891622568713545734386808591733016341140292305315584657876319430096100599377844179596487617839100343180711534824923075503035533945637564943497770755222667918488204682311163781724158343696588260275604946869578123557343811932676404263858549209139228568056266663843457773198932772439862251408193319478163651548260411875191605078537410782340395762629399104536542418533434685409279818401970987285766989524623280067727730261450639432228696604186937866416869699345591445338148363234342769753517578169614801488013072943178529033232880665855238736463151947087295569684986777555849224229933813836)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [99037871517773590297284867405674104838,31141022656657273669828,231611125858319865765902767482155726583688876174889618490555686610591577557289,265987146843692323823241529,2535598631481681683525235722682,35568889702121206860281,37782354875778008730107,54446333288201202444421759846951523207334819973630,2416750342639113876732113996287]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 272838691677701904075645780525862442296957955843248369552035075887009521419444575519363783153712378874654311122526145978257695052431969842280085419369158203421814911984021690451099952362338441079693206163697981317311729172521528001382866732466885392146628006651168409015902300452017212332661310170693965035142268624972874672054671712130971754091772919935278597965278742965995229122374285458348715386660802233408411659274902363391277292277683434759392326814219285512348923925388590953671493704682044920909497757264871951662177239311205540398487523360951361107596471553811584463242538761316773656958550157680728854214309518695456255928753810433859911985145199634668195481313825978241446225725126967400381488429181879268027911377339146145126199124530051644224376480268361938630307112143876881488391862355931797870937668125435850039229104708919841147163472752387396858748460786538658819422501461334236395726354480955915124214940324979001407127714386571587738873542103797600519846213823197088690805746290970107202871276006462221020057867282824147575222790395086367727841324172384911545155093834061418183171857489642981335909160950471031329646151246502660108600736600696166580376123791478127600558898392302474361449631317294351200174460220244610394504495326876835800813674635300379076855938954746976187893619557962710611736859320763581347266553564942396059467580684424608036191553672477208224557051915795702892966477309570550252030561753267902358467632433863348904969578782574636268001702611771612793111165130798234966792611672972629681958755014739344483710882747498086029816693763515970776918931017151471083178666082408567644373641847721139842692645484937840847139620377056905601065997341396439714886412094946605996793131875064290506450688567988622070444959431869978013999542225785065658954444313982819461433100912726946450452050317397828603642297284859876123470933716184891806074621919869024837119149736228335724409591104075203160622643008017946616715897658056903672835668639904357361441543117310219996037230848855214257482472076627617033175414134112016560483241353649097253004416507948569235645359012006829303624823460438037389327872101856031228842898734299196780295049666520058828553272658645563121294048149267060103594231280816450332987065927571329410391812319638730327044346747856256178911639779678090348914725562056981775311373138997924565990966417192356541879740247063342623645390941517714233887465106560740436110299458226698671432019105951755509649750301482917349458149217821108785122102348677322390449479158121301861601943110425370493422683444992010469760386654909038607263249185263425637891089970515772664838246103254990510741793073223867258805240021157639481469609079390424848212502867028863519376881580107890426606753794955835261581757292219231546968909858081333094700319436980361068155630181187299637251297)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [696978715322273223973710376501420252351031,309512757039222006694496845,811318243149102535327345917434779437156963,372373503224470152516618873,285340733216375397418683011,285340734387447644272872114,19148892462711585267278837415955125,16949600934236530676082781609807455463519734466,446026555709082568533707767951097745551879767631776482,296214868171344270060178147,303468423089032045108415206,246650828317073000866433767,2476177510334213595597859080939,309513052187263525489167176,3653831577763801283305834827606822942114767671146622798728,85080734143406171230948717427214666656,3653831575936567408372183473180693805635490909807031667667,309503605292420430405323733,3653831575936567408372183473180693807258804388293472209908,27168239527783874193652916251751055851735415546151155046099851836725709823]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1358244270134758390072234361678839899828726809623635839789835603587449291936861824647707007289167479107940988501759083368181938770999700712478211917937047135856223448400378471426740795854577209515384778831889183373062167606369699016727774078484566167289702651962297276491889048571566378082025288583425112992595111920056251951315544985081519340106560100493584850854813457109290063631787986357690241947437493226547046541048209523115125623372583850230461434430790086973418561305181759954161080752881249313184374412365652107184078542112627587877199705951300299400135376335981800625576041817690803905397672774358011606523040716131565697848879133193322475692923683788444033584291009891846540315273814011297058976940331441815653965564695495076892589572370430915580357103366444270144139715772642697638734592835560385975463464577069885465615403498081214614218558433460009736273229301642535154337251663944886689725561106501435737648481620371620636236442943362529767159641102127485042867493418870743682853847094875225599609000669186541868600282811157431620582046228921363471970306629980449340127548729483678774158477126585498467787333104149181235438251632673986185055759172470472905670085960167404450446143820470368647684323970187587972282854580313220300559168232044777841074033328319184026141921576627870117086500207346644903343098212574991111555817954296502292486522735470336791334474415413921515732831035083373554537624553283868111659252809708412587052012298092761491759020505341630764124769061868614270729548461705923912367450053115900821042957250816717347031948912946752741952832757106081582512980410464569678174935170491640730452880547048245230219393366743121904079866409077635200993565666747574225599000758017209661977301525961021732499188944696739492026813310824278866190559687859580002233059394593516833490059817216438173591936196322975826121397284117900232915369244197356003583979052821364234142247589581286696315514172808474513887946577432178643688864667768180480368068211873706807235326886830545735185791559393953385848643254198550573140428396166988563669710832364163285863462331517636611776925633689046789420374219777181349388197197505345671465147822231111280944731180775526468658319621815302488541071815227459837479176903138096834269149711835520276457716602169862858231422698174121172114759792321241113381431359442133022223599425885192287999768466387771678035375073419808934024137472399959824577153514330788519218997384556673297673745385986984201767119348665268683651807942592578804681858480497056399191913244686667987363900296389973736686785700320736861828048364005965549274437201803657794159960418353025274545209676847680845226691589149141859888252853429539558099198259348033350237435281000085358060315846327376321741730448711215818585235194388679564938111348023033607231037807809366020457023971485826330115768886035114)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [217134464298148175147438724590184085334813204087899717468392213470578163338262,20284826350367532187106053782129728,2337511298315580491887725399197,87698885795242416144930194487543044973927798328480,811313588741439617341785883678929666886901,3773388746107648353987053833462,769328622530751578546913838229407911313107692666408187,86602893121250993141985683382185591601746070654206,79295384934594484303246126550102798899148210621695,87698885544762028005222754939613190631169526254848,10705468509875217886636867875036857960477150465,79295384934577203690244008286273029756654139002114,9946992691406024144555068304011356492608228611,85141569889865727327090256550048766307918681132292,5811872660121573813903253898286044751273415986527098129672,49016514826561898649215857293634891760404355306003464270564618,80754611765229427911785279846137656105122732625163,80757064977889633922466162640712551965802730802444,80757064977869695177971218745083496678687383670032,48212751625151664325743513452383289787711483494331125838302484,9946992691403427956511719633064922447671643414,5542090594148505262725240006052587857032764640767018716442,7181700286785630647312150165775279634950966555,6130640734379117517302399963738809986380596498864951708956,49017495719494505868277061932989423294902246882820929249791261,36963940059182242276852931255281137544530338157603255823027488,6130532961784515094954085135630010756160065135888212741414,6646324495054017876911256878905691191878012209,6646324496383245872696172751809498252158356786,11463394348956551723828990660284454394441682227,8252087019764458791886113266552603291566230836,8252087019764458791886113266912893461316160821,8252087019764458791886113266696720679202377014,11463895259886781296773741286100375150472908087,8252087019764458791886113266948922258335124792,446454606187833,93912185367522056500575729567905586084045460000062,93912185367523385728571514483778489891105740344643,27746155157168282291524,28041753415712228658501,27156814204506832850246,22138362966560944573767,37782318842579989974347,37783183533708445109580,553788186685220698850969713731194373305637427951226189,553788186685220698850969713731196144355200290213776718,553788186685220698850969713728776521666408169601813839,93544490680668742407566564621418698070407053757776,37782246789375407639889,297422908222992987589299538,29961115688649226374483,37782823236932497722708,36159041238945516768597,37044484954483575246166,430393384069454642135092567,454574999821000794426854744,5885441450033184567866650728697741785563875776784682110298,5885369595302464366998839373857497324728143787536566635871,3723878398533656423386828164448,432814187241785500032519521,1881896164038821640171857726818,411053227052551430178753891,411052636774753270959328612,430395450176852902573919589,461828554846783757162073446,297429992097044644074671468,459410703171490512589704557,2416681417483714467943953649008,222468621837166408423984497,5885489346362122229410525439288087681504028052212555894131,297428516465756881175825780,295012730969827117337169273,295013469380017607924796794,437649890538265012311772540,766337660232949508879156263257019894008122615876472190,295006827435313357928189311,430396040454651061793344896,921946295269228938749334476678552651215943421561294209,2297882708473485950775833808258,3763492480381300652287548378499,3367377055251668440787756961156,2535598632220398332131711667590,3585227903141820966268334067079,3783298312083885018863823179144,3050435385071423718998961737097,10385792165138046732327299279277450,6032465227098019240644998670687240126468793046569384168843,2198847497360905413836845960588,1267804149599607110458292784525,3545613821884706816270802406798,3050406367162404153156858858895,49417856973862449814365221163575551127360692586243461284285840,19148892549756606345514295965273489,20284846164659648968971856384970131,84416120105892372283584253660419345812,166173459711564787401826440767565614485,245205893016832445961328948058411823132095509113410051803276299670,84414659633743162039783881108589170071,85080409585209414523171599816181042584,158196469005401442247471547499281206681,10883972486082852280463296035518638619420839322,85080409585228760140478706284349246875,664309613363294855772438741512761229233564,138851130853297562717539738885108193160889191288221,5575850609245694561698136528190170769770597790,13738544102721141316718670392890527277299355039,1143498622293032326428185247381558152072130437067787680,811296308128199807336563201887505033907618,811296308128199807336563057772316958051748,6646139356186212821701125750096630617792761254,17039108837282381347396556389648739557519084967,152339707526094039401909677,29932359987406304081859536187818984959638475789943515462421944,4139818997736120915357194603961,4199240119621819168552352566714,4278468282136083506145896517051,4209150892753042071183292911037,111410466238,116242304447,6646308141559227020340987029426676542183755201,31878135707108065430979,28041825482103433350596,27155408843908717104581,26270433493932590255558,18595290918178687569351,280504144097781209816550859,1125480859335222871217788846147118549262601680134786509,459410703171490503998754254,459410555597559907776646608,3653843558058097915829848101398654209243995781854202351058,285340734099217268121161172,54446511835725574106729704140763497038845229813205,2476102544535023492533533167063,10385831767129455318485248510676441,57828314449995049487958794723474066906,85080409565415668241176032075117284827,29932286430614594444658257210458956952013381370285940722814429,8430373221235706532855530884670704581012508126,625340747904521094452598325954432509402200262430850255303513918944,61873392464255136472175230347455422115771942225064631687106017,811318243473601251719489758502988584603106,625340747046260733112762058525445873162173003001952462761479818724,3653816610160024163707851977329035131822122578185401552357,2476177510334213595613159968237,430396040382586855653428719,6130631751987690482781359228058021272140217788806883888633,50221963681762049515213719210719202328049307674763265817103867,3451274713471208279275382020041319536258935101334906143467999157079551]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 5778262674498570842984896884983521941946137997940832415890361912137361128995013337058377847924053938490755664600773611249158335199604923191741102437010266875181615639181504896028303289897299984479935650130041373016196791495570069859323415131198077935324460967138198397391767262480732849458768305515406076074570722262983674377504154637017037290223495175381583031124797152227821756016287438695588391478547352298431049710064170255547399599547696997290884941266037834167187314036274181462539275336040894428342747009929706083189019495860158655190545448047685376728780036886682194703518671085032442281704188885072050181806458514184765319288254082004333789538417423629082978596491204211921985204242533973075705720345545893572186497883394124518731186489181606542052140850673089065586633909686897479985853044676933901227297721803538412158905695345420359617347108955888464731982706474404268236791546458229830751640306481539561303640734913215974942701730852756565354191751900562025768393137808140464578932044332183432774426983801672843905419159055911971351457492807954491846613375598676153254342628034672793105654183286824857077592179996832133216533159126463154871458821296232562677057507909845273036418219430616470087513641275753097568332539092442329289065614793637240280275048033738161485648658251670065246626867274414867709455962754290366382364200344303009118153373801261480820011613875986889444925235804853987456744924556393975837191456901091507023832389955300010448358988250807388460680642699664693496844046234382691536758617854847928894321937359558187235624005992628234297807114167206538506632869753031941333980890145540266321033456416868369467236164262198729091011325512945054860096186570208580358900326102682618947102825124242344260594375189048679089171621107905832642106860686909235575131729394902474219277571507284299457478843156194636197373417399325051768876464620459054866721347844581256076363850181719449656319750361868381240261211138755651087585881358944299117704621890073521484497938762309737937015239570584989791884207661777002908900717509947834931528627701005063645575659442866785765989435231613599403493264463858571419644308628766789872378932254181116021330291089988946285166979460125430923463015753662256463326675102966832997488039709429699332381262826627084154497598762300471382676352582851179950226551676698339045278269302376695547181614212656742160500519244516791166236914278383885176241967310414732130538525432009628855935765958829903501928769003522412739744303320487517281281065238128509473757692722174429499545559853830626940698768703786013825390294563135497162818078659310059403060265386617964907895542825215232931178073198893783436420309654154964845246372456504941838535888295608077888923962101264284131557040116443278651520540597775342599941298524476584613440438242996843094005966695903269987722781065107516392792623102483666501812374563071377994980747678338216839037739118135647837263757070766682024119513701526098864115519271181323362270090950018890953956494636037813488404979336023995107418529198116621665945191362078516154536531301003842359004262772405260425543920172257094393274937773417620434679818718738225225358828571787623370714094770517898612403709609158268863896562708013015426736080223030095568872076511726173366208815888468303616473318971521605233498913412785188649682969392735874176193660304155644639027801061237820393015332191331128538155054815446195611032473528896149894546222082005628560223967857457202016209)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1002343058397701581851785438898508964246403431782768379876980532684905947019687288873595588178,54446600897143584811879648816500023647679808458329,302262449072818556007992923,6646139356186456210616369422333576014948257373,295006827435302360934665822,297431763182829821968076384,124239058483287623425694902891930217694114993557119,3653753752801256475561072351462216133680218932590882213523,19960268175372817058301346541948774,3316468407760031182256326758840685822280862406250354773289021203205992,48212163042095496023142393475450413665961041227618729992310640,10973273476174827403229743978531705311156555634,3585227905798224174874593939316,36454189438824588595085,49017495839245568960829907255485256985633767031063755648585635,54446600897143584811879648816942601388061201584122,921946294912417015572844506416401519249992920314204156,7552584047922520191572742196543350580208558609177452138494,4305718348077846527]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 645045742322694569983780968199631667576269124961776919679569319202938472640556160625775259452276251917353312974265466299800367733253965315483200089430225072053837339102106967467954682075075772237585318182153925228196720246691771663390254311811308644248748825405567595841661654290358839817038911508594478285625301438353879108935670336780574829274192484540082148275577863374476852738775538839590473552617851075162868727283717469439777991382707724606870421942567786023618410115053760764606133174558513669543601455553600451540925208336884346077796635901414824919340455135838469325086169778782720906717533163327240051433873061346739816924250686356110388620742861207727898073742157790887496064440523898315558817325737344040438317352507148625877046525702240064996494147004452324205552830615368684149704316873614918939234808147854748375247244683797377113049353165964816071795808842950604472699249263081548155708233307462961557768125555953110799868376754221438699915418819518529415193596024873244097876493528654015893136530268357489779604046187474719219360848033251384124128706377031290776397153484128755196317453980998511067758972198460772778173856574176957551579419556201081768995181996688079782048172027542318774107762985142616873569157792413296150676233624048747245609646146473872859257309448823612160832445152458860908152349355697686305139208762869463800852186787004170896560203590669461407339858105261528315482573937975624343355050865716341038444945148552157353889076092444122459524057192553984784158722904733228452232405129979105139229650552401333855553528831588278955398410604794516136520232586786176961649951476552546892474887696633511728198761790856437943134916436451956998331711619326448340505317314813071865115561588202930551766019009113086481810606929357224430355926861750795138885878771947911473756111339707737824925356150212673710825352878676936635854482640431393059080320191161154863896380536926039087793058282729593875430248870867192864641080111187735950753022085800149029085118003208302900224235855705858267059444875007932108590122085731931930397373322178659530538139588964034498442841256391734465620480686598690538237747619506622485540638539750494556904532609379831939177089406458377136192503676674722361134592137158508276158219808555993812449448639802779682417447761056720694498741712409382479671085986111992005319519635312502357048982954144117486742174526269343052082052107640674706573370893106267031791518974365507464864497010664955445158094679071524696617913961422869992471485689794280825061485798802263731692725071651297385165124239971657721222637849069852774425802858775457723538982169794216989696380849419166681552109093415820629045759783850226631331547962399680775685956086511737921521712169430605595065273749674047460538678697034047420818860644754156407408859574232439670154918451177113136)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2535598631481681683530337079345,10385831767129455318485248510840889,4149729772638447439439625867346,3451274710056023576499391834383175949980252627363407820970815690559670,921946293975742141817624226467816697447712553213513975,811296308128229517897505672709534353510683,718443887674006637397475477785804448761482240127324444,50222208896034826827969265991296638926784805308587989542031645,613651294017963319779046645960373505155600452810625311,297423793991198609413722401,1140481351538145740030682645361366135895017697120506151,411420335276314324662245740415769821239336573854406676181423149352,139213472980127156596399954022987095874661098606897,2337504041660600870256363589940,11418792837955807277984185261628960795165380928,295009779274642124652564802,78927734593345211631633309811387221189256167739718,3653849536695920805427600947710750004806660266652020429202,11418792837955807277984185261484845607089525142,27585315141253940271372237661688215,6277547761941453215105983222151478763514853391809783976358,20040902584564361847966093683347880,3653849536695920805427600947710750003626068645934609125887]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 55249104546968930532242166845956348479557172722925650219482846899787552083905988022940671347060568091778107451847215695342492696824336264980848328726420752658532586701824106756634807684286443820247517735850497841465252339092964330496582579533474491446029542971683583336574194807295681956038060324673103355627910475577156264628133256875381841100381211480353178666464825163164417079226964383878969778612555930293736445068265732273153294966891274519247965699257757579923112336345189791138389939726926264044994909756994641348249770527000840127322473621942059424434596687832163957947470277832082594420393314796841123116777840503711273194777049595649653126959330647792653908387867333082415223091876692411850330062974019167650641696924682617909564445558248452382095194390307918789609693628211344241453918611655871772431007678625627176887151882563405096667196822287157442539547753760559624069387053888180757883137486674961865928410233610699422687883675897050141114368767405281600659829759201639683292711974255852445962491640928269781180912022034415689958997721784741576489507524193902291273964247890125621689678542949569183468972976302589446605430121360352822351381284037738369781850398674970275277560737552532713319788170040504061461439810657179355034277824468760883102390856171821542291934457052535201437558395205399952791244457962499823901589502244212041209602069885257949465234293373436533971709713894705561079687901488923275977477877550401619245437345608763507077112640790247550718722521160939317308957386826174008335708600371863690779436601899134057818673222106327193628449068441046890695319802146672036201383651532394363472658153380749922141970200323919201784753126081274079767513649219071666424846237806713722225103752540439793563743982003454557021342512372653429839719068711434731915107938579440547237838424902125478891949348880139074595581665981315190995639560577934889922923825289614871284187160780097853245571373069629142054290542485790180259808505283799197513015809607132021613313665405227602557466706805516540654170218446183493888137960774409289190820196376429622116544585976245867291138685407041464172820985431060952205809287064727121869510938904484686842934311347054449767121425502341498080831114845490020451433889142315233761235526089158800195372630383288207514141985239027261419599350156554867914905163032421177902754404153745585959319465622265906490306948809697496624875333790211129997654460856278165638752286011210004080031814896309071749644547134664652988572650209470240933109996680934243091532053847269822157011754378231317802909245486462241692213302611181159861080075209163824696031382414040137616928758579403917186923232005003476955552447001208763131063066934168703663544739476116048090938115964907615332193489378870562891887571337249587116534231118753706928762897022989011402986636230157793244239203750533123133103803869057651760)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [375994821654145085757936156,696982703574168054883624878086969122574895,89893234744567835771048044759817388200389831348829,10385851593519833838892952197583553,10385831804613682916967308915266242,696981374102783328121069743014836098224837,43591848267135271025106755039788512634570336743312263826297550,6646313586077097755356402443222237066870838041,50222208896031903824694604850074229449577309194452207817118571,3370394880701909498936198571893651993758775541071612115653788183745388,411425156237584636507446721491514297620315773755171524650646557550,730414678998536768080819000676699746796266520883155848,54446600897143584811879648816942943663832442000286,54446645672863872514670671920957565689646239634342,28042438037623453111207,54446600924371492943578972633343189982399360324550,766302215606550308628450882873464119513651278435505103,54446600897143584811879648816942817563042875626460,51425671190995866282215317869565801510804128791931518414935016,1233273551280232934587664240744095417158036483302249453,1236227607494670773473148051788066330378531736996729855]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 56602049326011778812954062002259874771440623791646633144636981307398690873934488735069008760239014765831992115079267587063419709199477685098689347206041462486058712307156100779320495859591827012506353532145077429750034808165032955878468483980319971113578025050786196883774643112667024444498657444940682178138232121101858006502355796172622425049935610794348000199256582449712161658457113427842321073592903174057239279843563964858169416419940568932041564106998963149652594099135581879264948346317788551946877250467827384574319544888124211208657706134936245767454384161059122564949843325045581427000815620745557188696002670181056707471628332543940818428482597161220797811205419599824069863906022013399595326474926574717855374917931990761666084155588940496988070495347587963217519131803995975213059912021138040400127853942069983964787896443512875812408016527046554820197648821165074173889317180513672538026390075532599131762309391990802501032881912394096911376325596280706175124864052519281746459155762416352652166133021125841130653445094517615627530702459979356202068868317929986958377897459521643628069057363681369953213547105911462789959537683364704000438407844158041257047633604415477421937853211878539888360166498338221229894751457867777827378576082297632613100795288133823313558507212684874893353742802529196711763339891365410368163537216209896838511373581375352789080195417881056357550247876029129120918251905408282369727889258036039216030741895285702750593311599372216439440781127323061306794309025143700122310857480490749810989398721367994037774087994291245120565291015091734023512188221443782096421198821452141355958410232927249917658838632217487599455869387961892660181418106769177044099228583944322331680376960046189438381557500604099395037077409938113047389286207971256873446059076254507164162265957704389198636535118245064712504309756171024118244421310847100026284463419501516340801834544624136959418801466120337600298327368463490549152677491774707204181485621604370655599840627988915057319273340112136827438791100274399832377499976984684004100969897502364525795001187304842534632495396921207946901491676756788765004312811047793838432894039743677772352413906315634810925359823487307650520416580181348414063121871139284255358069887821275560226097883519037201518071234671008484189694569082156749305171792641743381740640412932972060425925774940757165263171402012141394496787436950428153246703253488660360583556151627499067947561368663345756908985966587211897235285127288122379902672431582651527691917521419620229120905133546620525134929529870174995748120371694067075312383336597146255364864346132970308965420836380041893809148825403105633732776839719651836166029447190253546874612788280708055745041333602128197283781257059115884676360802301494250799155151265082148413763488020131058447665060057448719590379243793391324823144054778498128938)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2436495720376169118737812444190,99035193863309267321472860438175601877,446026555887488530119843303250395393622596924929266927,357111653034824746128279310257489029513282430808069307827825333499,4248750463800889492696113763586,3653849545830306038741756340227239066474955543269946086699,245205692149576905914303955827323928335488091117493022026105640239,2535454752336935972953032119601,421292558538056567046915215722075453176937274074648692723035329856,4089547767405499723,309521022117447692461954409,121361441449813239111600552129119110939426978325597551410334556550407673694086225657255288,4536632827517803472010900512511088792106176396761179805170,37164096123034981587628940882256103973247395163945716046288381,7552584051210898875567273762521452121226220331689210467839]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 295603545537114276554063245822252949307142546497984749684043622660627475685853089327763687781808488354874988796195811722431586426799427386200044906479990395342209926624369075125351730881131630828565411774343687556264339358808399633420139800852708389116351325281555436773228832374879582480429243385845858822817509482612875619935015068597108538500209353355726774580111151169321347617971606493039618682563954088440384875778346925853678383554451934064114082719702199117031781896649925647403641471684893748051068219287167342142972425507084678138374322603902457930694481705461785979309906655750246175143767246288585990756430132543242440641332525257756075983848404196848668365280235051372595519164275350471673548502828442711661178072186322008578993600003178566373301493489238108897846382411344871365349186029144455379298862944654193996661078856827126468191312126656208759678409801775763664238216619155094974257336003689887323016226200203295010374557923933403806381673352786801692891311838176406774070674042714704632042223279118623294995862121020111201939321472484184498470726995383313928103518963423796230379291455262354657876002469363519756580159551075739357286671527045263396981034848904340663752068299545724233371691425337689057204038828669243291475390635397358284912166492740971932280572457443070953341477747234204369648285553198718219333582265231532802743411552656108341268562687591519261835013109920992093945451175323818568024657111958353485637604838575449792637548081502079945884515398515618499218949765963754081928955220618480745860474944904066213981214510830564474281194217363445256893032885646480732918441239517963779791890864515857576691015021331539378973135966276619834999649638629097764943559052598250738840116806119224817630331887009966448573780056745732948050513473530071690257976520068814085445042667494390665724289192786766780376311162769849621105328791118126539993645213114925425490412130345102445004358657359214915311038912579101282190645564527160717695665086353401494958843720331524283133818795344597504371871140411827718000626288662430483780685960419958098330113435709485455835907700432551346753447401051596526578706149623114298650523069997481838471409151366741946791596748751132694671479498368379834539486293711618864363328039920525253909447622940961315289877863618017648803147477246261331223100234095910140159252387987874226800503654652693654922051928628313166810454526921488032314342850403978679578501492101257108714633525238320424518251035607525706659621244748410860159324740795504384253341077459948414117129605562691909162560080484275702511152560184170746627397737520912855610068662975599731993148251553823616139914666646739756734769306414137930591848535812650287754677502961746611758031570235659312651902468119559115186415770754508963597998902291549206056723724259428750913517150855252784240305688367029)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [553788186952856869141955628968638768513585498926536431,285340733270418592947132144,446026555709109796440216755657124095212004458697250664,446026555887515758028461740789409841393191350745094079,4512112897768715079314839614787120664252354604128759896012,31879288672606024259533,29932360005359755213397084757783457546932711805406931451828186,3653849536695920805423613101454211280587695662627099170815]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1171415215689021394181892992822023941524235701987901902078661934179946177123866591660012028777947615626794967541362903716441186368954820048472133547659646952219122566578079102038490002208279131617863144203963492540267286224356555769104815047152677186174033657940082854842213118178359588529158597989227095548711287331133565317565664778052850881813349180163349725175447854778267932240082774566549612333965402105286244040475604395594992845246338683560513883194425597204438033734850375166879913077371660139023095664115313796164022675920338882405582248583130831591433041582734802364813992494919238022240444283680383129259217845157362688652735767673936846079463214730570434905839842232480403254172463344287613890685345606786236536304889759724165938382852661205645373658321044571562856162253917842657316482068284828270533164631898379137335245404098612163433195484020310084519898238966400562746732634304948231085333378086486167124872095682704486695271390287750668281404207604727876094081769115201294133246087931838649895372295080115099090782680824317568777665604905842487283854686762964958207816171446595347469224739463611140649253025254964340126867954608614602899924526574961927544939470475917257712234299198248892702856051156174197399578131466936719483953013033964097665142344619346989183716964563455766780302011833494990765610065498588149081974452345978790589906479921598490387774680655786871256273191511919499583225179731533806877863454722153961340916259892878435907100288914623509013289277576799593486546677682298059553351385942871155851679285407436774842762359880979940493882023217703469842989229682311167018361983624778065478092947173203084882279171315966004952535747986884580061340770810497228074385530340106945037208450674674344757993606451107487569870179492334628580772818447021813748128002175349064041150674664946673058046293334389844817204411017551995389508791162983493642781577339366101688146449568587216046216543543507109938608388372864256664681327025460476550594721426180950589875375140587870510258288865976235602834597265442667859087482588564687313610069521064929529875615981843120485365536358942992971154082561979901967566045282671076555791635941691138285953193333430651243528974934267544899993339731660778927200904705882814201281140971228170791467281385469292454759267657357799533832861488122083438782133283809638839796474403777917537669488908874339043063643423424046160516923351110115030401012580727557381166533407217687586171307551315700809272958317440162211290468532293813381056661919927716815138882849401942508816121346320814289729977433148104006459122547873548759054330940131588331010587719901851970567978417906891781776876369147530155386426074281327303593573343307262767956226487191187813991632355399591850588011468545230782891558026848051940284264737493239565786905838122)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [54446600924371492943519549093458026345777043789944,4021714325787756883530705215535590294951414134944933271677,3316463471246138374631193783185185433547707647572573357522146420512903,1749128177703472388424150137989743501056646577157433725353831977015514668102244494,287759176592580082392258703,287759174430843465161398416,29932335479446617306663610227066430038175699985309472205494425,33502782352260217526480,446026555887488530119843303250395688932633890427689213,86602893121250992736258228087493785882999967897855,957864159686679170455677758624000929967611046949476609,47812218701356703205503672150819307724031729777661038222563595,2792563845909895439,182566099571367946927134992,156866835044509382479182071457368693010,236611995357473429665434152799663446291,2436561009454392650077930543380,1862077026182183209119203612955,103777589507629409378043840014440254083703317027106,29932360005359389614936724629813587021786395256316379874122174,3853619681370250740002324470808452002275360251714769866758487620700090172699856286520346376233786713431505611902069692890,470412558467449113188710845385831910123419368849075712909690979222157004826939455580739351944250993205522189135993343]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 65308508664821049493321252391397629041191363622093888587401804804120235536279738455744859516928659062395140305091445067816917898372371711848230499281568129732624991441312452799627602191813947953633164260383062078916167840395468166360698186159606278969036285301804476259737919059981472229508319921022973481119655677309712114416653216921584729906844870725289719194220451031817254554286073804210127219618929546261235304785041325146188598792640731515105515139625657172217197697524995779842746590307131358960651242632173177088479995311363269042981594844032814765100324529862990775374066560321631001333559782090678063387574531124866697031122024062365561507687577737028611896652018275569055315686281447687170252996052680898954324141918858273333722990198699318736367293637142418502229283318353111904100807580688326635076454070925429998440039106513396464578369818053923006697878294535825108247097282058000776819401963175310178094505120145991081944077773573935388241772566219691597971765731739359201751395841594435828687716357036169346742664110766938223827564125321699137844924166802723013866481074806465611464350701978073004445634447676886739530892768079850096796929343849426617614428371511271078611333618456529985938278194541805197422775741666805736650158429940950756106302819553643658601214370004979952334268508056768279007773181828895580468721230548309157999064100028541991811338947917747200390087144031733284377975554623230814752681218256954711265542677866581109329016047868440448980460239779177513610931016676875845093644563579616830784833309624311047011748818228996083076142971712160736037905238073412069322756713142703930644610829615323591567279806920032302507213179242008871306590709828259055824162127521093154809287183778110111394977992262035775160927016684853250381922650745316850478532619384178183141683629597194378949909729829888859234096926666048911243062916563733027284908917939882576154051116976576142071334400549676933718514729622595037788922202336484248540288153645844063940905350592252320813244034414966271852533982735946890196177484763994014244637124883292452689930571536089755503627088173408288041045425331674226916719840585115039015131886001776946969094962045312656386841425968590772414176839768218862858602519580930346221534442911673172265698888145647454263825109588098917082338437644979753275329961757072662975772681028798419945773893506205518089251482594267253588189809577273828263907731080833028347626304091024709694289023226985925550796921267794037808279925483346021371724802767888538183625087828749947608197947318135349803776781722146170349163728424982396794501555349995060391627605064283070662929616560514861566586911317461138345732838204201387054122133241531072442780352303028468048574240336289940105096738973644209124644946939190547716481703212486116148121286804183226192679691210046154311917186922926069277605027458040468853820148906)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [33588878675793662202545141379062386,295012731132145826366577268,2535603467922793871795249633996,3451278016533682485429317929707727112626833610296793006213537647745776,6646313586077097695932862558310802023687052102,696981374102832885623539588053488385710919,54445173605875461431112763212381364441157808872270,85080734133486928239318026227102833487,163514516238900872653389720038103374673,3316468408965234772323080678564965534495861847347882013786401558944598,51427829085404842557025326884441835357501263710406805573000030,2436553755899456908317124451168,6277850114115240157097630831389810386946149898387331144550,20771663611648464424212892707150698,2476169044754063022817587911573,394968503971530581078374210421171332944787360215167429201879817113,3653843551481608178561236629379787106885221665364165712811,1361287665045284356579710550381028131134382,766302216944638591969376103019091024284564431794265016,35422054438827807988669,2436561009454086264556117318590,170825757766162021859799837332712807404,158196469005401442246895086746977786861,4110115682525761090597178858478,36307480041008087784433,6032348474672160179103195751907948140140515890901820562421,232515751636255973266051981557308372647527327405871821618488084556582346480639]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 11974406496833835137022334692574669608537457445689657096247920364169185863922058730882500417244068983386704351222595115473868437699795436568238856967784025096226362839618311423522473147811208894968633425511003525014124113618478846677093974616456516694782300435493933302641712147770689728659938513579119000678085945024261312877217295967421665513072073880863358656789505972207734206921324554176893329686152504734429028351700900340121576645015232654463713247536024837455751049306662732032037956167970291312474776215670162159648350075534242032354871380179312126978868060598501631735395383254557643254831930690677988276044584524155660141838055730682740714318379229323879491334563066904803654394001359565912794609192488710930627629672884737897264048940587465598552326588769111723015865206624787108425892069490347053914759356914541429401906136202695929882660899258179404568917823274657794145179037010534380995292794184038092583677606181026057072842433114558663211698547927048782597584045231417901232145040574300632503902934592605797180944878299748501547503714835278668014759327450620487432572083501545993683655302903681078762832612221556368848805791226561158803287749283559072566121338512497551530478116984791347463921932498783173142794414907986100955933007714942463805273147335858946723173464069386385538411026511353535569841756962821603398869197050895072955083891227278358207012530980863019517473571176516608905813440806092870287702326293690098097656754388002604717201434619713912941507396363478786126030330970367099658370652257773465388076419443572854495383394976772145267952381787994161025641031543395069729394020434999737316009649660773932540227306357238103579857716237867484908705003719644573107573604701730130773653731368787703633724336672612363187537416584103000254004456782024902993091359403023313658907685981776084521474900464626705551190369978933988142113787615284478694522231922146523391654649622344846758608924382208524399519830749016606405445804212139342181236032505795857507110382000528036049272543358713777966176049556570908710367953101599093608720283710232701720322670004559937557839608589071846817465983849148527394770678901689096847137147187226945416113874376969696248636245479228754128926187419123147192342395050097305589744537809903365146397722923085648812503478569894578107743570298071053522485367471847390838089875056673033072258877507414303169012587733584593775104484169166853578826565004887669432224811591262099813574002874422184485396218406169682945330415459400903643269598252892624296547203125313364849883488548700192008233056286754068011726699842895111247106717389170016189791393452019122846125797664918241588895955363227083629867042553642117254914695404735916329933535266475266003059441031096309395120501781512870267438604836954413642221948185592164932357184757286529926338048177064896516678091717696485323903951373232233798233014684)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2535603468217941781359764331553,6646139356185969412977632228019834039502298309,170161142599512709235038012847466798285,163505510452893620888760570232463219918,446026190467613832575056931754423678720582167424851160,45399653593874533872652548338065278875309539261764733154286850,446025824958291130988757653814707737070494630730980619,446025824110862813444593974436350442709856893503724921,309521316022363785593576829,51428000973345717490988417692261813562441606084486317613178245,295009779743183609250078098,446025824333870265429900205851707625436340508563529179,5689237098988108169898061620849098244440667720595394190825,421295772880023726893336283428408510814625296114117910032381042162,166173459780896679909233674677873630708,1682745404511260103250252263290222265339090827439227770138825167570692951045465053572444904959]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 59446032156855483198662105667305555543199130525790094731999760463823308426944994670161489640064207441031699157887939073758954725760652984763968518111390166161333308870530769013968433956361271162839551583730975247119204579333587336305918032891272339309930672714996346070068092770050756172503355007579368091270013835191731465121861790720148314799704439573039171688564822647521079711346959093000218235292482734931861115750699750959761155485030907775333295114801659321720086834037536338348260628429258479933018905438759613555244062502054498691006413633319910733739194955954074151525217193254016580830374215773907947111322942101784254421897155465246648589241909511663210048028748265557013144498688711808899059970534560871809706023801855915376936527100275571748712033126254655980473098525869005383552083563527544906871732177097631295163742584777036835134958758556654097738648660716476238543692775664996114719309447004413987495026212207873491162638145661221441004574733717054367943393928048269507035881012469890652112122181763899249761613437394764312693468272720772104313875766909302237628515402813019156380885519098696552580317380301825296378444397997201239407983119860254571630985339867478146557513154835394327620218684051276791094274182646447835858411536923429706848983349342704250462687822567099192420885965546817501074956475154672472145523014333271270352804294828862948459706338272179549773138507309417048386265432143757895672102565526492754359625119199498440997478851545288880690405521626435049740024654139874590631092945683173023124754142225894634483033938929422457524014114736652977212699461570967018510587295173172256950106602891848170968016784554163741281031995960405441996843935636426305697723535172119526111745623292269822232470548695408982014639024174651150859803611148610430680361119787655860517665272340614962799433408534348220975729506126842304366629186831203283807235200479125135982101913378462403084139363433264119500122996055237487829319963694769082173587095803518953287544960783093227710401081664380652819231939153352583368286644617753741449506836157851276060417580629041689955790390978177850242444999086401279025246779144541470569331922743235166981651253976777481031321083633178522500165969696012131562571715390884259608503195761454472952541652338708852249968481185668734596732209827701344345104925670839068300071189863195844819129660608036103725770302985109552938794342053954400723941735161065912110483946442909889253152831131231564657771621776308385395282777303749920621215728006179100386837133095638594062131343998716170328534160373191697513211865383962179814768667208452352414023677501172464815896338436696165507702987801987322275434405840593002047382401132562363947146751356730595817606761413774098823939359358706201735166336649078112811210085958577427086007236075617843009587188905647382046466424245822753522477)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3653816613448536652173574727045976217071154954527864446540,2357311070483304825872080264860,6646302697041356225902031730323364207104286412,61872534221854921275581989436549344804507831398702832121994959,6646166584094587850516646380480391499819704193,86604320368924424240876093269339201160630093406144,54446333353540735671186958572736710597797011709899,84773741169888088938809344851822851563901946879974,6277547759749468406168955085433581050402950906410236305386,27610166906074470281121947643408292452085215978062687494481327481974349808,446024362653799745030280858580654220982524874865958911]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 40219322508653121381091001781209684783461908326113666360633726034147118921646265224636714067160039854189592548648185592461741052018685750814105042688791482550956368226515014802498353137150899717445771675388241148876557805330579249996155908873898078882147664041731623376858542541925419323590762319520713770239756921744036470983725727890337966307101914935112316415181518652552432304404622668569517801154954520660196351014071130460514173601945519641580503991029016436325839349859547018668826304095916158074613018927663061955799265216502374965580777931482088694590287881534757123083189613363663726451774053572979080640622583870229278960167901340300108940552871740892443387097303312626460233049201761612524505322604871521495493045173803311289625117086694600408329110844259548864756026634915325715224631460439720825046548363714367222386716394402427899953805896286538369212541446405110516102332875959215758748865303116845197638547380209706776106177944511167549131781736334528595174055036595755997619350413110457445085621165648496229370929454166876247985048034658836765826583592718937948605041145046071790848874856578768481950119404081192209199805785463999248893844486849905743901627322503219288944684322251769836742679016988531437845140347831692758062741014179722077910214639759040298163479425279359981739271202132479934020098927722672082014280218182110210035271574345696351826083278354640807274646236308793204611044489408169075527598644707335941104401671712652136222615765590758509688597803598494465720269685182304568511312721287290690521896879765264295188229773307389246218741964103775268418444991097802823103938547536809122702488362732103072558147335466723809248310742682775023191622774446317521185304569406011255035629051134272550434262596321657968901704480562936309104251174250609351112982291242770956423672710914771205719428873245043863187709323795020916379810061319206359951137151945853921050152543735066879633441486162060444774649504689636986458572636476675532334245788463109902965160638846337918958548248361009143898167986614314929929584966449993416077741079608164737237373313551395698882282748377897807308771200458205841855546757428171905892605009029045754560535292675942198569769404585119016420904107560123534469543624383037061598944528370279951177728703005189683640349828501642130639585263113187671891288695599176719765276120159983056479546979983040483025953678915255124754973024824290221822395194134294435371787913627845724635731196716246120283219875491628751456920533814767140482862075197081262080380695125960769999110993841323538675265096019201444437132553842681932878368537830000357597298407800456007245412267952626057731363928690567487962041548595023793649436323642541329119717566709886014154034375692702354923484749980013536930734172649106251705364566067395596511357090491572728177429185629)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3545749223199817133236352671793,811296308128170094357620923406277315321968,1125480859335222871217788836208539090630482291734667377,309521315283769035771764894,80756752767436915749247237245027679601626299949320,51628696340935388884585695148981009791570761846643348529406244,9318018915385867271029766065424858420250667183566075388231,5689069472057011675160711146784114564059191084629133025694,47611228630646106050702099107343836744139140611453359412404657,1137453480882063879844836092871499885255731544746549691,46604857133056549456503311032193330684102070321167157410324962,213517285822464407273331833139097019032239038922307732260563542675343952241139,4587543794228874666476839992627392839936161939380571842185760327123924135455153207591215068211944124719227391]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 61736825872709453741724330758752030431461375369649177263966410340797594950872253795374836142108950856218727504255141148862641086874201280801040852516343338416250555524978842208048036671146379850294727188562435543938720694818832923697614435666311311724221927277476006001621926400082925428396376402069947636140188515551915169438819283253653134826812670809840225675515094217188449362614639482191845278467330354678927381666531914352780815500356043658372698459989544377040224199423244367363836860609700372350797580866095005482623809634686783723712306670285579387979581393113291544010255082962290989533284179050349037341235013981637840509924944883973033648753173972854270305835014263424429820233968220399685443342174839227869318352614502033726698104193936337984335223675477476482854190136701716857931625204190589879343036513526857013282267498326071724005364897341129328656678531800914142224170819490849010686029898344031245860862845698866250039944628443703909823876481955749353659346915861390130638380167612356723185402815185090445727043216886335088358035749006573842178974631559878836868793225564730049575682422924557775580818440143362442228100199796850558322471762214781446753013891312150973740673119605450996461516189527977932911509125021451787955741044798533948672389454230574256272164743712601934042201922346280476814331849700948493422148015622339813449780639449349824708345446687549273580948194383696475750070727802125039482524043695168262103591132389853983350313407304532190053053899782370279902691913408469027384062021582354113333429349508191497964482521553807263026140913873563178477190063716824052976881307670116299753318278163581162534908395155922121095869469862094774727768601418813545284482326581626276987792916178416063334413176591884447172474100202147517465753132094889840528224989471623768881284459550844897460892901180388606721568269607528257042249721495175507230740123631008445555998313028612296077034173849349688771533642189600516151381645401009165104392800517591649610420372798261932279701866011494712740168709533434739371475714198960129707523291483995283377127274454325301036243625911490844452658547254778637274553285465808609809292052823593175635321964261220986721952323508283947863572243859104542329377197902326315706847112562241112733345370851987678902791570979100133989727511877916377450138127977810762384602509763622539320775291137583111572130399593316815757380472132977521033377288513674199132264680051948206496989454122793758771016577723004349793401974756153236352636008670499133713038092139053183290425642154783573675032038730196539290369391579089556686295062147295096902840767256229035814625759262090276778930824301296612230301173057365562124472095072457529432259967092877343488360889647225396707141569591830515066697709071133184190406056736911715999841985309521129123058526928360174828746445496561309890249679986)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [5689069473519137771472121736894644418876920638121666601503,340157484753698526739029951629529071413522047774493969494050316606722376917544,4830871970267927904817528143591229976234347097901474177588,5689069474249888590137573195996486835235062147949632873070,3653852537524514510598623327228544787972819384053080711799,50222846354296257834569991226350022798449382579547508325671556,29932359987405573108000746324726758232513841068859130045719176,6277850082326330578180177496706858188083476596542537654929,694466488288209433003016497410170234672328549115814630,6302211370091682415890138260737381281695426468294958179047,1851290281426547458974125163243141908423418,446025459538312978296910580477034254533231632339362687,245205692174090849353934846217004965475235441054962615144181326728,150906690368001803402226391840514748754280835900316,3370398174925292509813705374432032600337610210049224602727066008216481,5709682305685905060341420011986984233476907951,5787149187769134609468984341376177905023073496191478981603,1871972089624493958834545320934,20284014123867096710976497744372720,5787149188865439352322430909028156237678197673347697796086,1181537480232126691263066768523352961868796,18418636601015251169435732311204863]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 10378619080283957278848729702697417950697136242458209568110195124645357761380860277197345394085511076910854848174162069923415892732394852456006628773196105890847680184071456380952939462202576042936245406865352989337614215460356947513457840275956408098082223927215032713318588832264698621549205455502925914270244598444609265275884050004536461791862886208481752964238635532464954726344620523571556469557690821407884003915826165133600407314463728796282797386315308415966395748753540071656453728761239936296631487304400961677387431917143404461310893085575753130839327579287100792864790168717375422079367707118130652673203267268662168118139277318154014370137811869075554483374151702840948642413973317192070864058498555799539518335196387128140089845901286195982867023943934100565312366038008308571511755071323463665167448399558241295976957610286613173691139132326534008164202532567104306664019950641723056615917398312925962747779285932804055817127402860801700920886926274148236588069143261987675674243003587533824236388287612770022333270429128328469316487910256087745427955189770349531692648535055094659024105469255415234513147912080651724104657953640602091768487972979401318172101653303104699820407466531502185199936519960676893461787205949786269369180547943993412908247180338236796646525425779895940694250238852690673548472065167776030115763184029087761436946185680496427606804120469733170528594998244574770663851974984382978733991040857959367444909449860191944591100646052681326633280240438727323204002456350278718265205023533408403183984688661620684162109478851609329580531800224272168096969045965304184496129573264137951944919084604846000889506773199023966215892707774609862788851470997130882391516657366536735827589383138054439335037115554056584251406813282470459633199098480177834086492268495069801296020909512029116734429556176319096971154624903147829598465560644267822904412112236533239217977306463024336704197140170307094927404691275968297579955677548191925498354971535959196318936808440744985446316032927006146507688914209023777823629834251865545580714437887153598974308573911948382670618118171774005677547877752892452844050411971167555359388817323679757059993967004470734477975228298543628852641045548897596478148256316135636607380034062120095021777898379517728343608144330072758016706743873728019850160149168077490786791662783944887523080128445177144532757428592853717687646972720318511042663097276664969552392915199879330117928402410476771545596814569532230840581144050995586953779353723246323909264409822111416768838139363901564099159154007613380987049723581659319924068506414409024006976097271700110134775281049381976791180851219626336916202187369407912007328193617383295043185036039215534791811842311988880470643921756867162793321255298100468359354298537373884257846315884169707532619823366673228085111983677349495392345047344)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [54446467228793982893794782301077381308962690753688,246650828335091789369042191,373626868418714375785603660423896570423127155212773399903013636346944596927799,49016220629322227165673510137353766978915776964006063782159825,694466488422084679602800477685671277074060540065539567,2979411465086732021006463579992553052878181304768819449264191273100788,50222601244796341631050579981042289873033512439480459268744703]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 52525153502266250071097881963484624999317722341983034413410065892435358219811434677435550308255336300562262600161675040579467895110013602726342832386075236265510546351416380118280607450751660088224099304328622841894606044605516404017941602048643558570063917873991202992821256508806711581939601999931701495108560935722553443050681010938524580925410813760992026463945278966476887860702144631643545525159973616038517286252163550624161814169062531912824878934287711645002966671745763972063039577359718868966225985666624197237639265185647730861597735427761648812469759338234649421780626937034017981118857345563963585213067169650273052087258767514672547395794159855701494027060577243234520423844884211276203256953009308365708879991014053686664690006451580915014125189303178721996029850097514268743833082683239784807558870098360839473527922136064833428269702476873978978891297329096112677672191144018163234614353820651082385004920498888278624609028948832967507801710373227135593974541363616423261622375593908870738800440877480393195918261855359002968923011311153969350442929242380612961652105857168015316026190462509799882849963942359999351798094460841535230881460529849843734354635428146517854398680687390166342310610614423321820549497959504734357356026243775617573883436753871096215910975594833574272557754710421913309519797572691343010859436320264431273186582985802627951694620200062198480101130426772681023098736530061475174067132118914297298910160238705317238988588659023977063120361274360956771822656759447718329217412928661572641883203083771355457904852349072488922726232085635100837799814461931462659319828877731354675817901406566866617773703229317634857862192085382524399117661868146912011823824276025726045387548099476686239736469872916027697232625522466017320308374291606379501366173269452765691423937731496914753506923494870572762377000920920340565494800254770028652355766347361088079568868496621644843178588291719900281055730933278229232916199475433203385791923940617771707326504194445750881407018062210149284489225961309178850524805349043485846596151032302506998666068734527583897530846325954733243858494252453054061128585788056831598328230573416532666160511744094526352766976810362324722315799288347537481838627401063913612893461190755406851485808801113579933201559852264654716421889660905296886341500284684623553685016635654188720853043767785316817100657320464747125761875542352019111019311474929541493480997658291505214738384493865037424574046331000514765272782472292634056255507452463257397510782304168291682621441204047263474259941552341568406686367267231666047496950247584554012059433103895039036088747995996362922108389790024975002696785119060972073624604406869649191681105600198448172926839271502895208014327025158870398506395812085384037042298432359345131697024493043554146849308465977260757955673)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [150906690368001803402226391840514694711085307455059,6646297269139484762509888694484191090471528026,4634712542499666204048089921710421084219410358033676134129,6646297269139484762509888694700363872585312082,37967565145164110190308263462170622984523052342585682505131866,60263830452377052307803318935105598261084900272893250119853915,6277811198344518559964849925064214950399839778969777792891,2476109802223597346412715403133,54446601055056537840431574977064595875910917220334,585847233659499925401653991001460335860829971290754960741674969079,19960307724162634261576700943755256,1852895992666161487212525968178395028424254931691665423824208777627366792847353855]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1342477070415221174619941331235029985303499643345129050689877551753122190726328984792134787138545234494050731931285072710834037733457809045009507448772393730477417177767923664912644399210745510799819379628437173315898133041303097274010676603093028192358637888295839805758633320330712664695601750725811339919023836116288240892912834531514120016954232580847446117959679002884204354529870024361438866132427429683582116728214367899463767039414792249080083635697013525619879729519879412930913470303023409154829879156814907032651755453458288678506266024869753138669777342931693658636828093202199860445591887637728273604677054701604947853616639382034574057790233012492487877453615332384591178193141761148989080402243345608422571742394567169481643589122132663604297389176962086388602192456455995885334015267733666363137396731498384908143336905075667221290092554342698087689850513425238470919206275799157722988322176500233525294973364225483881157414413389454453221549103961957166130161212081741829292981482861699446881521784280103847854132790291769395674334355257564534596045597936878845137527231515759408139996049250380620094411602732355619851518550954140107415424653513493480084408176728030217614619673241356691908796517924025110849144476281489490140206823826751908751813801530033453451446470381381676312354333070293194786819557881720996998873041571061210749318045958414157323733476939201722874579978160100366792735595336136075572191597544969157183898811571434931554733309421534471185658204984561845936820806664757468240277388231050017792126344798979246369229363508474879836529924223145071032024572124879783136823669325613421316178332650109006284014413968622113570969684905311881428040970944738754985386909745389033034107021914850566731109685374097546324458964602485155988921439694968459182610633321754057152226649025010150119286895137759646855239463322710210750789955593060505052528578463569224011411598398052932747590191730759833913544882468292242229238479509535327124157065356547926600728195794122110640655086971455259930856048571402551948656224260420355198471022197514832696361702815073380010928760269802205080451877692730920527249957451736961461326590223472410764662029937189264409425549715443043875882574620779161110632576537394548817101948622098901982959636998462862971090637790477234130080512238090792319989277995672296783346949939714652731993329494620132684626511857121118418403493513081098216939359822086074452332066526898415632618335424793614450473293589259436372288156704402517166797070140688456935783279868657756038709181510344292258917369685909181738811052951899781524616255853721442009151853581822118444780522710328918068976559844184551914715715903032803538797494720881047253721087630983632408661606863965453771162871116563591757798897582442094515088002071253865526510649603626960)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2436561009452933263878620211319,29961115688653789784272,170161468306544416700959525455744788733,811315584611753511048570397258309778205001,921946294912417015572844506416401519249992920314046795,82961830384414377429838065888697942475536785036948280200587622,51428050049120889438476155277302700097999919146627015489022317,54446601033261850358219857401738116896724985244020,51428000724905784911926896078357660329831325230460383741798815,51426529529186553658622872065211596033015199049042857783388589,733377508148187110088239121521123758485504848072468976,766334005675860555144444498536419789207064257080781301,1043084776214020493213353796878365771839263461433090970394769155592515887692274611176428464639]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 648331297079734201763135933558262202103000014431305575668956028228323874803282063604039680662181844576806057515801413236306030910259534041266316308218904759907483690591695518969051702285299569651285819076704473630098169217100254448130394226584708417288944822604928348111319534678239539587992936173687400803113208348301411098039152655991663294315046966463041408669022010872132853473891099225045212685348263364816111305188531571701760308002751355844084347651603076619118563229914135296234424186180043175498319773112406059244013912683329866114995600573654790627500491568284571955113733017267320459616472914737758180495100684509433188794103256012184010013116325859679504912879075362968164522322277873972119480550274969717776841424722505872869232184049471919417487400495327057463134315777755784883342421875782484440323776679430378255500203566573993013593505083525070117198895073689673469886467453791587132651755649161326337278526004051327046657382400491574733332182401618689271665459582899679455651909118575209075117841139005595246784855179577626351550140527306007456674322321149843863365819736236386933282774059111373348056455581757814392944011772297380527499171007617379871100651609316380847131557144531742819086111691330360061100306712107188742925388104900196133624530205524068484897007971873873451037557224681039548344444101366993704585084635011826291435398442680473558882342315394301650145376644002214391457884807834178588086073832682160888002024029270666615664530824211411481615068924788004530413934541287039991700574527873261215383265848729080393999742057572390916067968561273012258443724271538206856144419164985976785186417903224323771579055115365698287279748270964957452719867948703325841970607900488595828318012841851235482277747734180846309605042001691616732879265050380251342751064682424121536405544564187830980399679584612595170914277746431419494390409650133110135371537574745156013886623683174581622709034420701041519297920017315697430651836968116743405941026349272230121792917089534070940559595450413022437503852178428822131927555639616162955907734987009566106568562033653611479634694336417376938915856592909986627790618549354401226527433421652365294875969319518940597523345433566060415044845218649097933165453748866823452890019835987827334257038896197039464719516846091263389658230581116396609897496125766768565771415456423675287710043867707131139735604195664924682397863269176531812350812444610466794690667947482664974804727037770754636799097080009675613515925142787504151437939192183173828251471476176337556203761879440112856130902669634388213483022570870649383448869338225536871474738037113423175359971073989174466249479749607490655606690587431944672354036197805822275533538892831355020873226264169834096714983601058330844300763306221214772348938187297880353874025837021324)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [49017471307342098675845015843833661353396898401290090678512233,11418792854571806490183917754908100340659186285,20771623891165499527020923795073649,48213438260994646689461205519343193308289172095482323293629043,49017299649859935632102974999543817866416865862225408285403766,41966082546468660232450223772830446962953690845594979948851474877790481072,163514354573912641961539791053739879093,11463944325025804908398554343401751285510007483,2816385683947050916066070854909097822404544817900067076054295521792787067236707180,150883767471565347828197062756922125166,6646275474452002550824954660570942447761157018,5983308618096183923208181486964453023144260706360670219247,33508788911849972164056425696947186,924939450533415765397726535897021856140637439198686200,921946295090822977163280011594131200546926515792571385,11151407175972266371531835152553869065375738879]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 960694376143166237526724505823241007966189923852562704110991343003706130754948612990490861258282990478682697736007222271330368020933971676563731201333235343012023348045246242783157235789077242938090464134648208763561410615883547699217653904914957345734234656430000369607641145791611555147048535324454783745087707273552113868314455805751338153005473720721447874834774139702015884711901222166900460260815864739104485531306244219979508950667106252726909817251715113553161222400941300768225841986113405057179012893232395464034694130676251935638956645866203354330369403105674574029835987923717731391234101796942095366057554592293347987793108842384782372370149253392000762181833455396501672707789840130902729378665006916324852917726355759602684926743800583646250855339798552059999565184822932698428993119776928315687123585146199723248027372116760450147092521354192511388309398749756553569096352367991939832734414027063997443249866187986036188184485823902034501186634612921132861466458111209395342349922547799472586759713303052822932545430398588448569564978631401667632599687473001828963894543750284445859632696643533575572832027765663091562740065444396042361218741988698414233176591813384504485426909096575598865747684428230500725965599156052208609652002323032740017772199932063439619313524300409197162453958443869304958480727801787150098774308541156929131793246604176347125504293520928043262911853465861966095907923640927408521743762649683585271547335295342569566582138123700392985875962248014488159360092697006340963025893332932724703637166910855727871394331146885580633648642245509282964782730463910962472172973463703006678621873421910689406844474794535165561411773864781019760968859729286081718496288445104908646162959080461757194868218761971143994035522499816239832555617447411569726076034463339976907489863181422193243813988310285596014899451626715823357888714141850615517496776368960697929841974897460930379185598453734025609708636211890775096938102687991560788605112661930110061584440570254816244066585745229393522808685321013813153248093647642488206767603708544883921879986236487732732493940678799335537210485517689522531789393005072202393496226569138417899204369029233199961515037202006441101487211752726868022489723695221742416657080982240565896329500002184025162788681902444768403253249998491619477817714521521907197075061041241483677008717699935476050436373009004693573518608561165346952749384750064731350812057743177857275465389265872057348738385914869346271849458734055811302458594573178552437169414828870471578938040373330837125868002381427855480927378385155605134310011309770111539834674170180117052891557944474251497376378940158619019298381358793689327008844624456516901069946297168243029326615587776012271861948685449079517244770605526030922744596332589327899393238747091286277855777248449615271250309343531561374466564)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [93912185367523386053090068142205216674261760928783,6646324496383570391249831178536281408178940944,6646302697041356255615010672601845434822880273,811316247197431183546754232449162703465490,6646139356185969412970377640084478136719174675,6646237362826907405717045877027079363587140628,6646313586077097745452882129191396446810598421,811296308128219614377191804000700438866966,116926777305502828424765353812678348794466724146199,116926777305502828424745544353902851460442560064536,957864159686679170455677778433461033612503979691797529,3653849545831331998269393008807252793870114944193802464282,811296308128199807336563201887505033915419,811316247197431183546754232449162703465500,48213830502017915657873051184511285055239221536627498895207453,1137453480837462375490880890814170490744802138116779038,29932359978418433450840158167508331055638834228055818900302879,69062598666582204241350010377279620195364602047520,1137453480882063879844836092871499885255731544746552353,116926777305524096721982607791355339328723075656738,927932606109540788293480508604992773774909804112473123,6646275474452002818222421145426263673997814935,34239318913358515432601,6646313602693096967556134936699534995968945456,850110566835741891571656976958478599138026060340063582,31141076592100663127392,6646275477775721864599068309705432035125816753,84773741240666821502040665003138452575483486727661,278649784701110970971813301486688825197232630894660625915059222059068433264118,97891352380567438175661143688074869053812478237926348737544730078410353377353009728739212557496315391]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 128455395638488428558166950611344330057997826746978218167550606572115188261959492926046425998001014805905340707171139623783761779290546868909749532094837111376142089535957421346929853371757953045799737083193257347238626600545847487812041460593045340763014587001773975781668572003240698893929244905596359494677201057129352078408165213303760580770759308662987353508271124697553317761221051357940209485419315413241397834067051626608538304181616781817894177048991239387283325306625969658048736524809309098899065774656011823542059056496382199074144890460800273570936405876435153441337582364690415196621038840303204993256981163546629538024991021943902743703835427872615891074793234228197213814843852167023969518144432801094220750771288172870553046878849212974497825946333348204284737008267568625886580244036357231378255098613592639650651487879371600414299696467000657108958130528152921626416054191335232918485503961560070099683196878349795395344360413657060584371841271947569212178974117751585256748536208840129411835310743541129242479953378506293716863846397527281096730251349696022711846470960262574122180515312003461398283249341134781249880107880082857666765227194088864522151390859081154120993562328190821203807388382468241831996349938638151832344906119021017611202080334574129312717358751053632262266156728542982506386276773603730163805016333517528133565950412494217955085138023982758241551346081451661987723967355068802193086088598881610081249139967504538405786943390194678443679088403272312694149956747077657757951506358937888401307427228218325155695027247500751892001570545008698641598643911622220632533889057158079673474535138056764149939115097432610215732466770240574044996436756505968259050513895224728652549320687018974712492640596322488296187785939367606955387754080727115312202836916667637879889337135941495242289193255749613537116822934587029508993111826748375799582714850042112186794620823161106133041162214971965103703703141684697297062991207722288428845281820946340641015926936153896223020092185760035097701271471151318221386863950897478064170792272627936229288724937246163695926583754727076040131851397534819763948075484552223875654379157447667261827689229426120384087078839831948748447645291709650677639378993690049983830879399138218258361738541085514912323444163258717771394617005711981669272014900480480976798508746162047114262109849517742267265125869512964500861742592695709691738947050520432359820668739913398137696996713915180982074408187895392662121797173262204189786878507464938974706855970448551898657502237842897772930983068238236047085628753036614269611343566266639917805632662821891933263019591636931363608656306118305303502595487464100282759150370734070421860590953727674359480950913564597499139440776915776933156262880212685392244599742285011996356742873698582942860672998480442559955148077979250460968959503646767595817738081190716)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [446026921262897865506381625063708909377700637212208679,297422906277429148981685824,2436561006207351234392226951030,99037222183525600296630729227866402687,13827273319397114517846502950127519997608521602,125625920423923577723664406496713338766,124345745148299464136217278449916995596519818605019546372651006203108135518203222185111446,22717170371062338806881139238268823,811296308128437491824105994900285665767387,93912140766031659439329446496469040787322448048092,6646324495716522424941713383380379594883264481,2476177502364517550238366429156,124345805486160421527211612037128104547268854772613977715442096038990167797420323938922495]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 22956972525263018808585296638777304932546330411328933868511386222176651046485371103150093672733403962148305266385131787171784710047904277325836383184556009323473877537870433857609344497472379567498498486059977397884818301413144357794151367272259649628824309430422241760824520434217578047918661454017089176832364496116023865167498435891364964168351917871459219713859531901304079851391188798260597906005387188439884268761104869809691836512364737920219305871380481883926695167704863956395644347856301672335069098900978473091902368807298944041481542095996447319877250530479490871149608618399006983993320198956815321612533367809070305284226398551011834744585677377865464857198444020857527747273513683726307805706556760294168312508254768392956418076162438291155460110793785342344291072085299461946084097748648738646782056747450288451979111266419754114813650645455855550846686162234107786760699744700649276152696512153708502099251423031340605813876972646000454515772122579175969553941711809784291516117292535473494652211398804368318526717055819050181108724178362519550983652336150238020781413883241590456577443987901888250833725560250159394067873136936896856711071865175480907298323559220996076241876648605360027341301772769295380075255124420701575988018190990549321539172139672185715654017844458739799925237869848320794090997291747857675258341215623759913298422483994555488280996881673841215891301499384706164381490991902231455644305056687854058817636078314034015183614669500277312758070430944743259940216963529151183974290715770392363826489032739229063271296155632865958571526011271151293906717597873773821532013828527623962127736631210528310545580295572369172155585037200732054142198851536304589187183623115577212013749792827519183150100899045281216235346414667256087220949270328126430606302579218871025826692375955958465701464162457667427674585579423347907210020265774143863726917113073712150339751048934354850346003350256247116957598342433080579335583230032394671574430903243884687433877535947047646248256961767207416057960293797675176432533643920389062730441099157862572295680897867821222525961997192190379334535402944905819821852180532787124997714775096415497852162783849502019024939823102884594067026014233692817061311920502922936601620509025009970184903070519718141822514621892400697177362086290840949846465851892685634989225363196893924533470664186291019156730488691535615253696118109101460751160717174176819596719102984691262584578804905580292642118772766233162251603064177876516125977830421505203712583195914264723929059645449157592788568597062775647689531571233956615289277905830235499481285483525765084411547851742025395803370585653255069241374329105235806503519341762075546854007921616276373024978561106615756524762959450684029285902726833398525990184122406744535461990105300099006787040079384)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2436447354487362119921257050249,99035193863334654763684767650844438668,295005645690614989957918865,20762461734531203251125248070079848831564825273458979760332890343463645348,54446690268929026160385709141219149977931486261541,6277547761577148241542786475713711323397264232891823223099,54446645498633981386328293150889522905843269169507,54446556453549524779913635991957546475635138818499,446026190467504934905670943585129930467102748251550191,8578341581464159648586361939481574093491657736362680805487111243509654607453934243398551769772543]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 26399261097388837649669398441020632388849606719102906779202619368111152708109297152842114787747652654494089775263127046509889829176701267584618639434177945831343170237142020363211390506106078768348216638536694184274020276115596810117640872233437504047624693210419032363753622923567893647063118142972077258892575429191207316982805823333823591698199127384303159112870692602765588756711239022845886496878196864197682946388792119723302472703198459336975456877081772374596254753608112238125901789039838749025949237068456580422021594858672773563883423354616007489509358691969073637771295670323807389657628061491029095993609893452450882507306774719701783098843836438175982032382254224378318780803005011917833191533846300152799136292583022266847628170726545754178289437231198002869981237773251987088930591703018653982757678155559702309609795953599108807676496467391146515236245288608217667546258841836982992457857522226922598086060100948400563942751412535933261800917020318536919642072189279906076515275908671982820494059065607078692900793403483459086133085743655247296611017267319976993201004710522666649670319253207186704967956467012931738720098986816171296811803090002809063324607298833113467067353011004020839068538142968919950870862053416279109417861946855229040496936962558553632870470973045901211370044644355134193486626127562064596401869064969934899636635967032516919560546043918114176176518605188927138893725002980982409407361990804807372788051339341347864071585584528777227537107928458883871982748508080053928328963729518344376094856351274838038664616395145667738017065407714639824451668840026160591466528148559540964147955739777974832029373024939172534704822006511558249348665206963346250523747254759623430288820524797904103674576144874775278885441763705976446114766356789923079447272267955263026839188397321360140970096849465470684356723402377694125761724723743259310864272833556703842981871470749474114723217319450851001366772062224593949992299642806460759157210935548774949097643455361922370875818759086125590316342976808721699500434101114369490738387890896897113725823167421530158904520084656387455051148459591757315210385852229231782195844915159053984726473804924906995068491851172548220838262374621736803797848830046655704516274250019161329468807801922216239025296836364753783869922497786823169982216187856735568465737516248626793205013306092989593683182975857740762079820454305433789191497568431937857057557380665969543469833140851206780965497972096568758303708925174067654416709124466877224285236327283777825480234549383132064037272503958220792840076651845727651727897153614848451666071935847134840180695783562662457899702528415474101200051020006764757221223259413755592640483848707711966415035932908062633548947001242749671814478194234328134922592382532406734478527591301850160782766039699987119970525067025)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [166173459721432030938356900265022386755,112907647802842845399705220522708570490412909654597,706469437109002422113394247064037350448373476746883721,54445619697027275466836336937120287452403250000545,49017495839243373943081506283310681907955626798137445008208682,99037546702079258723357512383886979900,99036978794610356476585641860850971454,99037952350271331756765991328912700224,3370355374328113991234376509825934661297142747535912624480640605909841,138849301751135485245657352652057967034704300274559,20983600749729674085837404632202441339850885309952589212538733296173904777,54446556295653187263835725799090756815155706655635,404832289533414383487629610092113550340571916249558214261550805933,404829879126347992809696204985652745365363311748705153284326749108,658548624272107272013116073953237314107804186007499714,620404637438351069483261852516048333042708345594938994448961303516,2047237754590229098209132613229237546841055,1128474013930109645573553647230214380802448093569020904,658563240314483645547964323254441170860019246909289450,29931550733968426898832256379774831397907606107994497202451440,5068832026612708377244841811495694803122709814442439117039879284618238,49017520263368402548550087149873970060734421679507722099160063]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1252663002166449703037432967941275397883710353658513653305796366088324086880089023894891387032427578153029180269512049265132312128737243023329806426808459185511739184436150232799930216069308665050137057219871962957874955573497052343678463244995232356194828648298387774036815879654803213711816299853893662584381698177873693689989479791219783032062791567612757648528645923758636387800491344959001188623537051438403048659503617880226901239944241422719316039926812071755795223949715197537977217990315031823771970702350117015098905578848760563204749377566012683483987874820548133274351570143147645490857889754918841704121328635471513236381598644983438879057703214852732123346425562039605400352277653403701993131647693140017171262186590802410010076423173637666041068330478706474360063619103741904611396380732737326899280067511669580539333078158548205312790232305811010181537250829839310588756928500355463374007429427239619019782405565052007456853206589680559003221386361252206049096456553330496415153953798085023318612377547082184044092474643097027104684169474211492100276892498793420257065733919306144151494230041214151970309781208343685596282709486017243874598626116113215513623648115180568238366264929913799216047733345568513527529472736600986654528174582669732868503960618694711575221559542736890950311951122969477235467525098446471680313440808086096600437423795081520846951811194970241668375520390385018568502143248282192385423820243048483636772104557216697827001739069727821852623417917193135049213049022162504464904417351789533597565419404422930400988179381816023448925786790581531369229357670078208055611334663975362016613256600902366482424087479822870541082854087491555754136958359848353102490404460696857174664072037375673137804842623220946131591766732008618068201339022778571111480055993708642905046560848001003718178413859616895891542828608245069852702896456592945173542738311407369051282666077280645248975138496436964565886126202930553795687891574866963066900230252699279187683713904858251470496599088953138553990684166145080613741159877217308333959986465238512078802636098916231866489123139474412634555352036955517116774381058988797260018321708677859804678967590771155295960537464318313168203951259374675683558130678165422501061763319562718134471838364280213171389750499487937117811795932078832549253100677260801876400719698202188875434630064775340297898754960817637154905991973620528492105006336166250194169913385514756153651627228591474276682853895753009299917920425921533235781850277209990631384083596677301603354315637558725679113466154462310336882445467988814864609959250158242742238462456046093151243479209999085850654159995676379928190656426475337692146786049142543047014910078427948873165476678809090030376339536182415854403635030477277032151529564308096946846736074533376051310885324543319193048028537292770390593957162968195586086265731238763992003689)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [6646308141559226960917446849151163537533367672,54446600897143584325082010079452977609120257209830,6646166584094587850516646085314471921957402094,3653852539716677763614183744320593391973971128886141679103]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1832938260545844360941247187640354633742107636567915380917876687559045211152966847155896925103465224671125140655711151038114810112149616255564723367757832450759526071439407516809917251436280364303769213662591859274092320539243275275131246332213754923811070536453685828778478258543754863449804306918561753430283357670752580327354712433474986453644793556900306883378053552197694504616911366668706653443520713330542523622779427618189622422778416393973003468129414243341232792143754558373854352235690945412642937173521095414203875151182163091979199247953170884042726799447714425092319123794468773043035006016795164218671553643625391336203463020207517598782007049048162160351794226658204477466225875606705456728200762227679359513645898664691072104516311048616502735492926411768261375920850682879184206786271586790786709023112290282440245327723420325646720933679292389318465718130387241338525225955159454515475399910086502674332857708747472839134461511222725020861796318633090567667458477208702519146221278235515712666975775103574615944446631595842761427949771896975427637689652977079022048597403303859121476225865210841220014686590734585336598759462533372963078126968530127865080425192347496430967894818972944292619152332827392280771078344184030076667094209358861346468353321321588958329309228424707165346921208988407312789376221278367676618381622411967946548405981191109370099038567555373911825393043756017019974492800700308556248564668420457990045014794969991500563245818952014983064870093491985657152012036285534199079228003105379657724304784827278255465488433919382913079005484373476300476669991481627448291819625582963427021214183876380051179360635093807206357481040092518481095553532479976798151589081673592875273136455161397449479391567946181844840012409130987650307767169942988000901180309261339445249870395296695644575097339798526673799610320306936322351063163287393011118961022115495040998338920558428121396633497570600080140120993090148610451143138049176990418872114642246090411638297630019100442255421680548223162738907006965572802625334964905761157693334997388582110965081485608971362272277034447439331567801703630196934548599654375023783483980160715629150771422892627998433621287682913812923870200878902214687799804078189898983055978562583463185985128409933161228237989772902955636195593907265790345864068661761454376014650980031104923762891327098747791096816166568633259370746092210757833551950773404198660215497819621623544583234239809759862313693664406655651797694460730432679611504410378141675554984546849218298544453081236713767956038910135545630299909857541671411135833881620566835007003942530735377506893886371216223655577042613082591559875499613109127582574160533954400061116167225679727652477741653558378289587883963720220780826243888136189524941031333818016903356832190536591389548203334)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [12089257063391359066281118129911692]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 397 s51 30208 (Replay.Compact.unpack 397 30208 20019623503311418640640304934660466752435993402886998566178226400014691604365922196212156299032431892182841452050647573173619727503229573767629435479374398251797801031380506584070657838573706668834261787903533727111159764523906493506116157992800918829304246174146248055380230124061315347100670809780189210862503105388367757546956895792761118566879160452288213864730443074999065127394759732693117682247432883363916493146107171367168744403453085215474833383067386207049285277347690073211322360462961505362589870099303222551498203822565494768964174784223327650856824221966574441839461570610333162269481250929462869712219736713420854177500666374746634705748831852394805346313262725442770506364526705796432247387773821817523097640058110721110667541809451903576069052872383893184997910739028787967947804128082903470277271209862790943215268162945119962518195813689697730295270835078104456973198036513442855905766661435773531756602413492434163586109966615762113423592977848531768785630330656545267892130100520105781734822294131163978130084357770459986455834473987211826162693160717170104353091009705535253075285095632068755505631250603528808529910865850035716745151178085531819654927099912245842869172106165522225063805907431585742822794263221945346920114981023848025230953835048499993779063640803314826477218564908888847002279501745712696224492580800347249484412411101093554817863616188115249601463256743411435625264768002849222282746515065253769703413650272145971943648890914803540621207044662708265514746452149140224335478815768980998424176380771951125706199325517365330485017352001071425036476945119889245360782082541669247381913976051714520417561428116633818132991091223477560336235934058383191130284712800597094196537783052362168439810812939188097064481067451196610569001228871311274051686435628002279856902400844548000350955219445261057345791940349786137664187880151084285439726137627409634351984385425378460915344436584728202978521514699344571885701881235687206141436912849832098591871095545760349422102175574213237439355493796691806410637135419621403754171309634911429042754507751817361640491465103815375052987307250751806995808699208271169059855944185579514160856512774641611133334549669750426103619474101967795413020539617521732)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 713623846352979980297966747127876876494700544 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30604
  rw [show get s52 30604 = 713623846352979980297966747127876876494700544 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have choices : ∀ i : Nat, (713623846352979980297966747127876876494700544 : Nat).testBit i → i=29 ∨ i=31 ∨ i=32 ∨ i=56 ∨ i=58 ∨ i=87 ∨ i=95 ∨ i=149 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (713623846352979980297966747127876876494700544 : Nat) < 2^k := lt_of_lt_of_le (show (713623846352979980297966747127876876494700544 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (713623846352979980297966747127876876494700544 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=56 ∨ i.val=58 ∨ i.val=87 ∨ i.val=95 ∨ i.val=149 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
