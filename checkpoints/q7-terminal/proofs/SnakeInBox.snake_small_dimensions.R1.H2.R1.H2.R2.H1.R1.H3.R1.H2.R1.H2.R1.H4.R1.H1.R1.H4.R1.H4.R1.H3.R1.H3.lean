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
def a0 : List Nat := [52349276161,43759800322,52349734915,52350259204,310099059052551,327691245096968,433245435105289,362878838411274,433247582588939,433251877556236,46981419021,59379802542095,182526178594832,332092513292305,340888606314514,393665164447763,464033908625428,340889143185429,393665701318678,464034445496343,68176969437208,138546787487769,208915531665434,138546787356699,208915531534364,354085430464541,354085430333470,420056665133087,490425409310752,349686310080545,420056128131106,490424872308771,420056128000036,490424872177701,490433462374438,217713772433447,367281180872744,376077273894953,393669459939370,499222576205867,376077810765868,393669996810285,499223113076782,244104199245871,389274098044976,389274097913905,420060960624690,525614076891187,384874977660980,420060423622709,525613539889206,420060423491639,525613539758136,525617834987577,182537454456890,217723437158459,437658516033596,446454609055805,464046795100222,499231167189055,446455145926720,464047331971137,464048405712962,499232777801795,55035859013,60404699206,64699666503,60404568136,64699535433,64700321866,213330760208460,283700041322573,283700041257038,494840100851791,494840100720720,565209381965905,494840098885714,494839563849811,565209381900372,494839562014805,565209381769302,494838488272983,565209379934296,248519427788889,283704336617562,530028768432219,530028768301148,565213677457501,530028766466142,530028231430239,565213677391968,530028229595233,565213677260898,530027155853411,565213675425892,31947657317,33021399142,31410196583,31408623720,33021464681,31947067498,31946543211,31945494636,33020809325,33020285038,26577834095,26576785520,22281818225,3664450022650534889795930886258,66311590003,67385331828,65774129269,65773604982,65772556407,67385397368,66311000185,66310475898,66309427323,67384742012,67384217725,67383169150,60941766783,60940718208,56645750913,302267762492004626020765826,274910391472259,266113224183940,266113223659653,266113222611078,274909317206151,274909316681864,274909315633289,257312835670154,257312834621579,257308539654284,556419732115597,547622564827278,547622564302991,547622563254416,556418657849489,556418657325202,556418656276627,538822176313492,538822175264917,538817880297622,279308438048919,266113761120408,266113760596121,266113759547546,279307900653723,279307900129436,279307899080861,261711419117726,261711418069151,261707123101856,560817778692257,547623101763746,547623101239459,547623100190884,560817241297061,560817240772774,560817239724199,543220759761064,543220758712489,543216463745194,279309511921835,274910928015532,274910927491245,274910926442670,279308974526639,279308974002352,279308972953777,270508586012850,270508584964275,270504289996980,560818852565173,556420268658870,556420268134583,560818315169976,560818314645689,552017926656186,3723878398533908730531425292475,3723878398533908728332402036924,19797899945310675616858589046214848,9220262507225836201680484721893644080099473214212092465364,35421874411419402932440,295012731618624758158037211,19798008903380193011783305884504286,372375571151522777557373155,24989077518643758166367118157287652,19798008894916531484673210390745317,33798524809561835737326,2525695103050705262469591109878,2436495720376259463441191571703,33797930334414243959035,212695059805520153130821520931770077441,20528215268028465947680331072147721,20528215258356764188438848204869901,560802207338771,3723878398533872701722326700308,115170185493,110876004630,3535704258564855341206421967128,664309614093530952748518178316784275427609,135204780247999487831008955497707008274907452805403,19797553283410212199752756032049441,162181556497696458340464649410822934821,3098711854958350632,3525793483072124966550763606313,191337842970922,3525793483219698919154666082604,25477212356275247885551916492427570,3367464101453068113964715118901,1377622547479747857947681376623301908238650,3819169040028045627,305890850151293329282339132,560802207469890,37339525026180752970060,3525793483072124966552911384909,3459043806687236430,37931064005943440937297,309521760167618547120083284,309522350535486500937535831,20771713134087657903742970188534106,302259497341767517918794076,309522645683402679970107741,170161468336282792088992256736158781806,309521760167585557207355760,99599683953,3060335283479269315645158265202,38075268793209763008884,3495149591802810742,3603213990211228024,3603249174583316858,39551188485080512336252,3675280381415919998,46712951170,26861305980577678692739,31583672463447323906436,31584104822205691007365,27451601799733551108486,32174472685761461817735,32174472690159508328840,33059466045735098388873,33060024498686499099018,26861594246142497984907,33945143970446965805452,33945288098829181194637,27451890065298370400654,34535655966782998516111,35420937552734740287888,35421207775309989286289,35421207775309989155218,120960507810195,129756600832404,129757137703317,120959970414998,120959969890711,129756063437208,129756062912921,402469848453530,398071264547227,398071264022940,402469311058333,402469310534046,411265404080543,48110946171231213261217,3855521139105272227,4143782301851160997,160547758838182,160547756872103,230917039886760,442057099481513,477242008506794,512426380595627,442057097515436,477242008441261,512426380530094,442056560644527,512430675628464,477242006475185,512426378564018,48701025817604971893172,3927587530309964214,4215817906461675960,4215848693055984058,169344925602235,204529834561980,450854266245565,486039175401918,521223547490751,450854264410560,486039175205313,521223547294146,450852653797827,521227842523588,486039173370309,49586865893890972717511,4323948278252310985,191337842971082,200133935993291,186939257491916,200134472864205,191337305575886,472847183614415,481643276636624,468448599708113,468448598135250,472846646219219,481642739241428,481642737668565,33060583070399651058134,37487819673483569205719,226526510551512,235322603573721,222127925072346,235323140444635,235322065654236,508035851194845,516831944217054,503637266764255,503637265715680,516832481087969,508035313275362,516831406297571,516831405248996,442485446314837330269508069,37488107939049464074726,35422054577399292957159,37488107939049462239720,37488107939048388497897,110337102314,4630248007552471532,37930991539330003735022,102284038640,3773381483992306403339210985969,696981374102783355926363594151307116155378,10385831804612796554405292660101622,37783417923231691837944,424462765625850,37783417958417406104060,20852733812014747527075604208947711]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5360853319386422988422720290386834145653167168136954290139926696098350346411388644804940578059411773041141130330530661291949849012737347070468660870117695060676319654780022961040496144799123840071455150064194217986633301071226837418772615517796457702449147959076450456050775601719963398682032638107751929360285409056363844842966528612157488046057073882350177226422427273082348321561336046669633311825976511925649030751715549645491645613670680748538304687420843422428586670190549754447260123253318243643907859395586820538493329140262804988368797243550617956626730653343543084127572481734955237999445395682114391124453356903640321760779370243307090889921345274319918988862491261199578240835889365382701146327209774524654494503837095172481662228779778984257488849666738726827126210486862321317658686311969623113508153014848985661588161763451072442997603777165214943869724266340019928052316199193842992249683134124960439444699613850328731650198310628772805264413265141346511863346986235713742213087160638213439776521125734218858664804327917920956977064950469259134983256610445416138940081931184257889015476388879754644965918695802958478293812100050966543831006566883705259096952191675943562394762994745087255392576897278150037944602018562190444449826620473172377115243189546132590993483484559562542257324223003747368293421338645619360968263092306690627442475057204862070763719163061874576873185000936521333507685998418905149886804829160994753191351323089522938047899722030545018221439255499132496652021382084326709106486872458725112822265692416795156443437729229609891243598967141469557791942553384114484132227551595614961274388126130645628399981581005273609324307194553446246879570760590345202146116422506942160671146368370306358576029681986867329108056788997310952975688180453385531910271262161798336049359163938530196046425544023770849342862860697557337242169115966347690402447156045336135315788088117709767213039981230870595344889140754955658100179481939485354765973970966550027570055877797967968507015733078801562660221209528394059248734576282211737678369023406283027860726677886030599523735747036890373149538321340105051362210914425487228396654503388403905895055790511562245714610607664924861446539884546932881688284096792314724191812303291073116612473841971815765161495940060824936263280999880904554323501589125295902333947715271560693027924035554702745117688024753014854834399721423611136265697478859045307711453742759757859738864173741904673472383858775363661255994402157101761447300825577279696761581687319753202934645493882991655212786960702019212023438256529676356243264064665130277612194083392945669318373673873825685764518956160118236837769595940568687152062340771536711943234418479867282065131131913047606618313676776784592295917449075111128519536503536160571694675190557496190890696464728110156757601566704101475197267074185512175675460651519334540523298660908205960277727781021256600085153230843239248870418706870831708171710709496448498489917026710883915004803410200751699875290492144479265381215223315231893821855176478933809418546429489640337062478087884079200378488695774707386315246382633251410601889786010260382558158206530389044809812516206871399693574383587476409752630620474950209673897515887426872248028992651443524713131264775055060587282131723240662736074690522150164768918358944158572108076479403003522303885049615694362075104463232984429938319532523897134093983292028838530085393420585164641317071145453000946205711443564685947637789349173987679530138085540921486226281518801016985157809937169815260158536277257761202510819877278144252179754794897951974979259727847910323929130761728342407631579910402113807462281943196923794533757978101822371434704986570899325877436084996360201008511566604577730922794205088752282744591623428488729316595540468750732956656668701089834857109486064464004306319998184818410543380548571555065004639734257279499169877046297327794011941304057508512540646971488221613357453427410566919232620964469315346887810554115461270244419057021286389946355188936445347834769467981682121789696898363752696446711933320110028843390212380319261198832137005275910414420186425449783024802753183255108429330670292796702722)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20852733812014747527075602329408001,459429742229202728121930246,252568005337581484426898824344882745868,424462765494798,20771653708129330985201923576828433,170161387157183600294718227028892684822,20771653708129330931158728048382488,20771693327047029373729149726495259,766340221563206798700276598905369363137731407322452519,114634297896,19959802656719111316161719268184632,290177174923205966566691414,110875611735,101211935320,51629088962147486242294984299865656473472926567366173622440655,3367337155829698741366789116624,3367453216250228667713392874193,227304030166014491901694681,4558164018255499995,204721639496670498505683745761158370016,85080409585203365613906420233994539746,111948763875,101211345636,696978715322273213097510593123601095463654,115708039911,3060342537476944929574579081961,19798008903380192885403207074452204,137392037979602913309452565247773716846504810681074,124238523243624787045550071064579196538841528406781,24989701502079217574279316853363455,1377627865365445133047878256378329244537606,376077810602759,305890849557049109738230537,305890847827435921559163658,302266581756268718383764235,2139403411345411222045949891340,111413072672,101211869985,696978715322273232442685178464663237694243,696978715322273232442242402471338898133797,170159358411083247937815052924868104998,95841588008,658863766345693713197981289656494737462060,29370137468563741377268976310457133,305895130336658291125097262,389271950136111,3188915816285049648,2535598624693243963167122985781,297430878387738208871060279,91546620729,164844231745512195350458477219698381633,225989287270827243716491022666669101895,3367343204000643734258934485832,257530865491579326502671178,416362875799672371510657135697903322471668948910564284275710923613,112483799922,77102688583550947931347103852014474104,3410796948673714532697634626546426338353466162335392931887671956607869,305894982618590513372828548,37044485240394988852102,757356368455943886181793597563577363441986170287723454,4110107227867452187326191244226,421299991999758991350895375002989643143901324084239979009851429887]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3576296376838329938148317301083710058575449376439612017326589516307733283625701766853578327349958947344925279507804381455122483743382933832036408456201653242064875395760636018375932432543664026093990394334352627232200172911205569298784336917074255201894966499705938811000970227361516839920701062966816319264725778316921073188806775648022291779179139304094474322917859226397875969220347675737736702576118456237876674722967166100884693113707286820295151888574429393164719074822452505117993553332388316312990989914284881548293855066017457782602913241746798355763843746727338332939776786452991827645672921944294332191676113542933268420406817410966322393697513008296140581828479340214403510482887929594778131926925634907618257493578893117463733908910133190974546916308546862316168663480033303928089478618806893841853076199303370380121987772705691877043300101630591225592012158706695842970257204364873688980670950804290545694604397865806481043881330674360702843668970837615217174404743704227457506840617948276864031907176452133758868767871506939379501598248826672559775996267460574593070753668459157862969455406165639322516662549089699853228207493397055712782711447495354519371792676411957657731432763961255086767360307616835528413938408592110717726197444596356337342992057698810012016450549632529491485401605288919612551346685576565772156755548734872743418498232984910808220582548886722716763525395881000007358353351100697659708628455132908231508215612314714475070032032321879058050536955081326036226209871629322766347662780113147121482125832131473670781699973402141492997658720080473110182590278668313692846906134987069323292059448277825413975521076015852096959674762576598458634856841345501401637197419507849721777994321023538872805741639695734498890574676096213407240514628955036693863139900899633184622490641115676011110601039316921241003068959102807697969827673642381192330790244252808014556333777699682318786618328872835741423289123377747776091698337628802661419603447985100545241588614087302828236654449763697939917334641182326080506873485411905997217097164571231387280866513856733473977524239469625371652496940049016230589837408975783489338402343939484949819704026465121283586132826707373874789351397097844233270124594614515626440747282809119530910185718593757901222502808288113455673778455505177370319668634552043880933139590784730576296237177894029318285956785936210979596892763033867530588629693843985452264049015259559092937676843933397214075766422372237298146003729805991136422662685807798685272180569649345951518235836748933984798720352044263095367561098992578335062158089973364041811275620147963649415794980277960423492856235887295679447187669587946332637443227914532323979876358706104585046026781868738722020985549915980013111335191292438469441106646666674039599495676008358236342722848073748831430640595389113255575755374568012348710866522488495805608292122542776997465182795496901751665632231976)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [92450728571282212668398612413109846971257300358148,309521168916921917546140698,2535604669322342036312996516958,37340479534194119316628,2773248033166826051060082414741,295012141214655439283819670,93547390017165154592006772894885602796675393295667,3297006606999295284,9220600771409246614411905397070417508953457531567163446582,28042366043830084113720,116242683193,3377240671420984715371491235131,30019174585553181907322048366581052,6204203507284027241812406616326938038872650417939202086273,113023030658,95841326467,249905248999749882156587609855086531972,11285505692343544169766191274552645283064911255,29370187000672422627866527957063064,240600571909508486167482597028780217753,4558164019866113435,110875743659,1875126261897481558535785587245291750361501311502930242100076265586261100183066050,1030861565466670122886936008317676632869669434581449353002925114320039516290074939697470019050,3068354698875862919077414148568555782801759068265884526825079153122751286456260095]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2131645277744471041501435545776657017791784700046044183743938537857785156687659905247192595021512023095989031407160109610949256909075927189627168164908258530924391175082053449800624584987748004368009077623299911091634900850532264810043045444430822176845968579034531278419720771635041228566136513219155275854470522057382175767063674389661274746710187299415206631136222517786583589808976940483224183436783374840570720965937639756102156035631410524883625127121262336779275512688275479472122195757472832709220139935067400527372773985097840187373482204769157829533150537234914643100218887883213982021241894055672617373203543853885272448662464103827364625660180319205295454853793167030286894360832249605199673081973080617303637385928122615449479975020207676750127931393032029640933742349994760385042522372847209307981170515687443283585011275214066286225715810254653028290616825576497034379752954461665140478092229199268957001519998760424265885401827459868180585050876026264426112636426927926783760726777473395490595125303236342894990933385082468018036980249471770913964050505014470492028869281725369518136693254948532389802572958179968113422071083171888492931387639902585182729426170815953717455828795934763817785952033104949227049104965802992173995421382796788521318166354109369441431569739423475518258093818478515242377817729014030766373188381961073934334696437096376023111020525862456453231924933524563145724891427304185765679089049764467574679066883316719508030865815900486957263191206826611450276377165080111234176602928934944674479955106978723188086780740705129584809645931687831397025644042177470583571399933435785219454286685739546826511444035418532790504428014037030201949639363481510493943854012041719708522615914307882292569025405955195956377767723970699785789300567136082899369521385396743399498954406027540710900651129514610251364553647171248795384763638172950154904587356402093280981141073869190427936923271451500185954355125359655508682167635771343771739035009900412663332962949469145909407574923603015413945827606297707893671306876969800185779400615662185011757181338433017770098374973422170074489098542235981462955366949232997529498104909014176539691542052760301119040920591209803448269962721680476063587440351385526348060707964580677090948595748137262685932033835849981179643284100954773795976845891485434182595583604258100389496484384779850570711655017723693336724424144888662652822405855994424068175543745168210086809335761293366691340226902301953682908334979864801275963698378516892271769140723361042043085725730700581727159460113114807292531308237176737505334549244064196978244955074325061588561829446511751848424037623895111990065251657634105228371336154961744059135044015781910777486666939698881706891010275580942209510346443956069566465487682451969818815150837496)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30506011840789780014169704448693811,37044485240394989377131,4268572015819476077871829358188,3060342537476944929570284115565,295010370147111172987033218,295010370147111142921770627,4060590835221856577763650639645,92448587672517240169097547812909900875314496444293,20528254882109575451477268050909065,110339331978,757338830213266685288525648377103009073866848779278300,36159041524856930899934,4070501609533815233887969482720,3545613823508074340164679440354,50825399090029789812059789947313719621361304817398860848470013,85080409585228759550182895928864970750,3585227905355520340315736446975]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6838445088080142987255283250648864335156917890767920114024275911022569282484456493359678593727090505639838424590023087363705914514977400446493605355090870449115122523891002269028833587376985014969592257739132789621864929399015712716623137379210793728633446062975075515619452050246238082372491874004602244551074871151681864933842760320515742385775052226777991940693881422209777676997333457265101908789777765986965178550995556771914073517305293505796235575377784958668938143472287913001035706807560480388382278295598541497038782065964514935282921102769480898392804650383209498211080516243165560119931133235582025923469645720292989200794681657993877620980468024352538376208973860301236756439555385289763878635203598772754211507169549305844909126049710790915441152190565033798980094959487326574672822169403796812644185564719909286817517304616555356910815824863233683281931913146738444054904015751023712699259633174985358129426459985575415304932332272421557279432245454238867665096816694354294972740062431368237520535721808975315494021288791377749386868136880015764545890761193545316880138140337724520712781899030375339954461644296306213392870606320241785095857361412092923456021599283420245954337478945224944335181652107162518531061804817851095550249000893251310926815107487187439922319292243598807158852712158875435618378856632348296280139175506732147851242767478028664489010444206233117693802782340750788089008506650277673597492201398044319351398461703839576127051881981260563683497948943874633318012437244959700397375549746699867483436137027858755569626349835526376004955290965871079130657803002472994001310994420202316520180453920391524305053565160495293632119253129000883799842041546278189752895959069487916175455626352890721465863954862146975213803594738183717712714916205083802755824737250066180402621966282869176752402758493391957142054763474404947775939217532378148318141573505581557091237126794536917436513166499107567795706181876091302166389861216094680019877808417386113187486360299985792587467831793130906553500769054525673365836485580601777069293319642584456407288341057878407174139208364423508666396874289940050051172152360692532699822167760043541346782018609618115642455989833852316447805936732800738325300963391215592556810967163120960450834379723467815991763638296626168960504280228880639235912865132774780933591545755287384677236229845798765656562228694376188398311276560208803214716409596857823311221650155483607650135929441664599112810970898955627712501312624956115528059878139763612136718144275601887478976276459755160688430412341924911800464291790362724326430931359297804278615536570465845723845419886612389897740479896667024710160984279015984910927673529158625197139652269178143782802240366578791050957050965767479470737178280541630868675314841313347004)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [101212067847,114096838679,4143687735260190853,34535655966782998681757,285334240503047360043423902,2337458098200963729383291525280,11285227987367826970943601043489538695710546150,372367600248352166950607081,3525793483219680904740856797419,3723878398533872699523302988013,2436545287220325404174139562222,34093060229596624230641,3723878398533872666546276145394,30506893365324092436534244784478453,33798524879930579917049,4558194803240311037,37340479921271341324543,111947716864,101210298625,28485087901599113353476,11285424011281255857446498534724110287426558233,208698694213905068794435156147077814574,3109834747177866667601219721521,664309614093431890942956027648264696371506,664309614093431890942956027652663548188979,309522350427382521453517109,11419359156883755713065565757025962237458389302,4090301396164705704361229621559,33507749037381269292302967672215864,110874171705,84567300410,309521907308831910357997888,37783526084392492177730,25151356629110853625134670737611075,8430373217248022545501992191778898029346167125,302264220284781517201021270,302264220284744117965887831,97452398967,111410911609,84567366010,3080142315842685162934636976507,51428221643751908977319317047626782169372469375576088217819582,92448364561596812438765197571809402134071857813952,19797929666749884663212764908788164,18337378265199348238056383733438917,420059349457350,51428221643748985795502580706777014282035940785377177020307920,35422054577399292467665,631635194086427659470177095390065867758036,20284727293401215450129747753408983,560817235499480,3837530919917459930,15361078814294177681763186329393064626846236743549750698330815611869497138769006860799]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 189789317306823974192563953548542174331074505953540530685125664606651417048391543765801469455963624287108800207416504357043305690531436133845098979028962843593238982304326145365820299875053297873497055124202047844071827782745363704975833166610285720641054327264623768647208340828272300004741783063017677823951694328145313317702942815173287566779305909806854015000490204867353719147675707769160064404293181954466996660115868932102557807682911125956076139405844711684640351103472605116791560945854060731614481314158246708786312610867780139167965406104117454032078390878108541004888681276327764301800306677041021237046857636498914138594607695641691289001642354631684714950181905163802058362080984571058861493943894404987516855586826090564775312922224878554565007982433370152137804509752353801102859122696631897280715692341194580314474202720104159433718771247146355202739887161957050182570099735324169265933655322598493977460682861750286132013770005988045360110283864002043621384123737352358286312218783433377960905677075461595290046022884848392561749347678687740399583680509659798549106568691790547347669473495212209025610408865344553207342252858980265347791254538602698861180401135275971211744562253982221047141357730706907091066729998932575326466687035959910690203265062497058226489928939182520860549810279702372292560305797648475463694210726316292099070139158247419874301073657757988560463282396879614618265299166974171895519853952623950676495652925563980347370410217369684729128159219485128474270376935773312457049023272224835869104626137307634508029363878626182678626276227332440854397916671876600976477323884094802620104278760506275621824346221905488264276689848413686498309302307846169740195565776413928989250366104606531558150762918675285118925918792731758158570068739441682354213455287933406815363388089113494163769507724664874105898808990390485860809624728248927310376670507102959745539111068288717350903809482956338923542261117586227688291118460406558735174773963178153301816047535757391368379243140608001157131752658064054032958757371468527449410775307216452358993724853348542070135067309188060422406250569255761910142937766151520839600063182328788253416904050149806406039524139327162454397965293568239811336802211834172408878460759350911431866008817813511520559895997838387933530722452674589326687860002537969345307690471233402434311022890461300913602276144824247753132514673848384262564767018252198003274559415901620878568915297360858630388513729428495031711141546972667450931414553791829541360413999486645988430234202179053680070320730499381752047156514645725865214736348232418688081537438245912001551016805238790005321212444595475291073827335310543429247586853860729197157275100007379610630382110892752558345263532705407303545631473292414776336526271419920672155144867464585607834485685448486699020071066108064547921094662541306960139181299261214196263640242012457588788386222722198)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4125668937894861411,22717497187232710561607077348383380,1361292982525214582860863865667549520272026,19797929666753426852461062468541086,2505867516882050368063757490850,34388856743289251207844,110876400293,33798524879938096110262,111411239614,86178110168,691534862308419887157918266444672762976988,4215499005671873248,111413271382,102822943575,6277859087371836172073623016341535220556175042803621862257,25151445798270825302425736919587703,278086737036176476679150464,766340220626406704354097012137652523298152831834299279,28485069856414278294416,309522350535468912777796497,305894539031988820267146135,2416692307115412004495775013785,86177913754,10304078169458791172989369095232414,111950076831,102283254689,86177651619,302264220266747311642549156,234558618083362594858605479,1361277029841975522937827631293876716837807,11285227984044594722204482147866629466999397300,3763491271455589190032745700278,27009294301716199447479,32322497081878637583288,20284737199339529108391023922518971,691536856232068149970167837660586129234877,3060342538362460707106332810175,113023687616,101210692545,3179184781248341435960600042434,115168156611,3367303305168825683815955045317,309522350535433726526888902,30507289554499599320766981722610633,560802744474571,4486097646648499148,99600735182,20771623995149945858724748496477135,3525936154175503944325675490257,514598557031378,37339470982985224526804,3525793483219680904748104555477,3525939764424445895595655306198,3367337156862716405091914095575,2535609513438380739717872163800,102286269401,301050571450086497807178714,302266581756288516842920923,302266581756145547311455197,4269924863460907998,170161387176995478397756489813611289567,4630256836665088992,110336842722,37339470982993548123115,4575800174833409005,168167706877939507701879634460953680879,25962742190879372928752422935862257,30505982130228837687531035611110386,103895571443,538817878301684,116241898485,1125518863953649527792207782608148443378821927966350329,115169991674,309521907741522755330186235,25477212356275247885551918639815679]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 829973392484526205271896529677500122834699049272403544358619166046394884870866838130513317676525110514126495747836501568700630840647386187585615457941975389144973258192271821406996141006487146743746264695614362502924283719562246475706957373904731063187036270400379123108712067455494352198091605621149426584552670738677874264010044103065275830040781532281811846246931478075267305170578420848539504730369671081549138025212965042928553465050220855979859773465807882676595313146918396572267585666014251578345793682338177728720647144752362037924485743656578032805104559511092463832856447629502741325148939178237398674877867935127023337859523425396849779361227282599188412914075843229214614325271307100868348221360890715219930319051861320383692274713135672581325879437683306166495027418172405083075389474403327117278646006055072791327034131160332069437764427109880775439589844317764483857424588534153200787406457488159932358282079787832638508732647084719410705121156402022316974750179284262422294527108563521159127490470945081708383366065064097242382227842918479249436371229068317692974448634567367924180681960044168940975173608318872135580352566515311375733989257346527352054732088397983204278146331350383970141245491299853235242944084662727424706895962430235973132947731370226136565937970564884793159704537577142726541506312796390042667325459365384660565443806642301657050567940704316617534800942026189858886202155556348389822035411963217371137278943122861690794542384357374631245682301137074453710350509319564309673988058915867222842246368017301753594690435397299611064958770207109280274804901202712364785923277650923967210945207431273609123097568499016080487532826931365395386445602746393846239524938953397094002156732169361137308371386993813372862384409627076383529046028618028625087843208419296500368459906667628223661799415111612787150574944552976947006367834221432410370860635689270291362596176303887735318947191971474907560122014101274463151400642345026716982983361657843148267159653425766338000278214238012995922751216671163794768206695474441880736612668985141465774359599677392144204554872765356850448877875317961777663757688565789412121549487641610293009356987469876318306358127457631555366862791792383631774495743156352787845825500844076957934260645416298317143082355810553383112498767545865681651909073443154366790150713159531350140338789979742859791647936699976651028780073353316285666350148468320177801357889053654579188018646229049096747443330306415816797051719968706664994382020609862353644420286440012513921403952705900545192330411214066868549707089441619398315352202399409545625387879266074208714748604507757990255273640627544719360836001323335720092257503065909450883960091539136296284724910708151065043620029074551688166787006020069889216560061255885840109282882235741360836773841355406835569857683680027211955333151152367644845509446654767804030835350732889441851785425480793590712418732628297376930952799703580898248530752233809280987613556656650902433281697793891125964025528549817629113012329604806897574061335054298886037967357)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3110011273959380845404286163968,3260977809441561601,301050571450086498612485122,3525959125095269033894309141509,525612465724422,14929646220678252659882457786391563,525617834433548,4558128831200369678,4060590826956706340654742838287,372358007887384040822152209,114096774162,25477212356275985773338061624384533,116242881558,3377247925271176428908278783000,91547016217,309513495017344054816709662,1399409255779554689429230941960204286827556,3477168186423909413,170156843362579415745483772752447839274,309521759861312199807736875,2535534551182082530048612277294,302264220284761710151932977,112484326451,91546819636,3260942620773981237,25475914801686240834611530360069174,479409889451063,25475914766627096899847910121708600,556420263910457,95842638906,3477185772706831422,766340219912543285920252935231537006780334420821711935,766340217057786531082342496286740134495412657796848705,309522350535433719812594754,302264220104494563380239428,2416744297419774144188359220293,398071260978246,2505877187993333316507334777931,114094939212,3981525156077116493,2981114366697530317484437544014,3367343199720872966578720349263,15879981803174877145328848730622668100157971538,3109815400085126236027799641171,27586543299884011492598830340906068,302264220284638547669556310,25151356648453666738968737533434967,309521760131561170316041305,19473411068359431344913098601667676,110874041437,86177979486,295012731618481804732931169,112484981858,3733781910583041524623105072227,696978715322273208258412699375977610353764,295012731618629172310711397,20528215248681076870153557364743275,166172810664556368675304243158059916399,4060590826956706340654743362674,279289906678977981116521588,4486097662754626677,308312833230977064569085046,308312833230972658197929079,302266581756268709793832056,302266286428096384206183545,3525954288801622707424866737280,30830530399284500837718459096669313,547623098326146,57260711428554146192515,420058275716228,10385792149421420763507960182348938,37340479868448875388046,19797969284462789789208636771966095,20771099040865178006999031496318098,199404727513667443779312955407941639321,162184964378319173952458463128876817564,20528175640647991043404181798165672,162185288936486913341763872886028016811,23041728543638316726492927288286380,7602063950224085729969717507731544006716293672991536061616,297428516916231213524130994,2535609513881102505116381748410,309522350427380325113797820,96378526909,691532202716999668798188919050690333285568,112547045106935424120458296917491974223529373211843,1383075706306169596243650524668088471035090,35421784280022890716372,116242750677,309522350427345136446741719,29045579300823467150449069700455640,240610795382999844989780835923973217499,1393955435828610857809000506719036569820380,28883300214535773545715035251449053,19798008897335121065679019956116706,83086161675905019919774934559399484643,24339961233939865276169993921371364,24340129593785208087887380202265829,538822172089574,3367348039703904180576147086568,30830530399284500837716260073413865,295012731618618168333966570,162185288837445663945639202531988315374,2812750898414128418766790991088,3525793483219752968948070620401,30830530399284500837716258462801139,3545613823950796195718042426613,3723869935315031414004725882103,2816387498941250960990541065156752830105360789077590135039629542349171872942005552,76335540641417213970739513053668540485283392392984842696826178,3733767402735228284338795322691,420060960070980,29371434983276348355459085185129799,84415795478391527476176748752240155977,2505892902848324621792047930701,24989077511390203248679343109053774,14006229260377033055490433442288382719963340114,37931063907024174619988,101210365269,696978715322273226391857163640258417696088,20771406056040140319321290149993819,3723878398533908723922275442012,83493166430,20771406056040140319319091126738274,1393964742534258987936692394651049270189418,3119739471842978618173023198571,658865096222746400382963514737704817696109,110875221358,1393964740424858685848497631381590712786287,2416732202847744537838707055985,664308280484059270060495355668404334894451,168167706877979410665696264634315480436,3060335275214119078536250465653,4090355797825615492788354882938,81092319840687598359182690191932005758,84415389671689935792714816596187159937,82956426626,295012731618618159744032131,111409929604,4161697735454432645,9087470332275108326302838331415944,9087519874057114649233279112322443,309522350535418326652198285,3733774664850516185190281846159,2738379896786754960,112486948241,30830530399284500837716256315317650,4197788104585780627,696981374102783335374034364892250561453462,2416744297419774144177620950423,3733781919438559667069225147801,696981374102832885620882680437318565535133,3050435381234500951661737713054,37634835091749662825889,115708173730,3763488852275532119908618771877,3763488852275514107709133069736,4288364540335078647493603499433,75531973569517812292227938687337557046475387917999563443314097,3109852876490368350158043454899,297430878405752606573141428,4341991255739342261,525614076337590,658865096222726593342039800743729032371641,112486358458,31436801094388406164923,28485069869609223134652,3477185776999669181,102284238270,3733767402735228284338795847103,658863765939916729421681056273052638420417,138859159981768959488972957163405730169981718404552,309522645611279106643566026,3733781910583041524623104548299,525611391983052,309522645611279106643828175,143572851294920413806687008161421499857,309522645737445866371554772,6277859095046013271192680889752773188594742325245529202152,295005647204097173703237097,15879459168676624240752039384354393350372498925,1109316390876112628080234274286,170161711745072780073211225358908169719,20528284603544651814689164659236348,20771693319784470300892300208381439]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2100062699130562551986189794837768970470713723718920880718058998364163850659237620840629201617002383293683452643071534345084859578991995832968627021201096350081480143263238319676989433610573012244941598740499637245334046114432233984907156710725949122865247368431342031724486291856276018921374222828712812534664252732738232499633507488000511748895465819676540140303658030649796404142672829779533964965860253489630368610164609997797480482596948215043454802201649480993775918010128875966571262206446464896806741736558898484717164111276932157150590219407784641023500943513663644291900338174724738874386182636231514863817169329189393894095762994092296611777702587898734746156214126467955158938998386079114927608042562681559872733276746184969098071373045223097812701109721377974260513373644108171530411621366675169146533379363436050576100469463349993173702140082348730848389118288587887421877064757330564981214180383920743898099995250967111383855613048047131179362124325854615649227593983769895934997239894902995558342513944319682350471033351978170664543315442799137167092512564414284890935530689778166688792533174232523086009401547197597535007787600925788772643519403178190921287513786744009721242418641159714702587356224021666052598518274658967576923174113190075356018248462527440998594708619580684923580735522977223967067957361948027114504583674615652053386784912958636490968101216646798542389690862226469716343622790446513069135722777418431046514994640509214384064266512223302156467441600828991349500796682909572253049487999731052209756993814504460392003549331784493573567250292498230977418389403434719020198039853374628902727303980425440843815920229965506883409519237540411801201966442947717015909324529900854238061527663248872116054807784172709863051462871116445124393494972697515186820324124257180664600735823327413264676894596943783331394030673576629143380521171353420163143530854747975587733193736043625115627966723175180899151359461426342610380536665309201877724859791237112138183771449084340542497256310025149286426150618158185967321934421096795023477193107942205859544373439576033686631812828821932878937279013915699448096795652120940588667455768954382169615601775048674783311673459667286910057853998975632152738575332290720790984880358630510228481517923398598775481321409102552496101406422143748294074569487434523368342632172295866296642973261859470265686340554350267011214339276770006200389416947437677282386352082410433175952327599928120217529545149139479252486816889257883012635937435763358119686838245589719758021653469759949341670568344319389720649546478536738377709702877513552157599801661390801609244585793503964908992035526325654601573397860534456954332128520323901535626097538419488287325365932503936655225521226510263068666111901745035695248264741474516438984781897133020682090950468521201239180788685560280989659972338764089287670306992660199315726387485874386924308402620869662572956087973408293222918202519461751518062174826892110482815150858571434738034814425691466575086985571806710647877561863496991476976750266827812348392838025500842911120892236961759276151884137764226519337727338659119197773302847176206867566669937970198256805991188808170829645181845114886507045624493364256235651147194923181223364715236226078844817486674829719887955288437284225179318819863148230664756622560707102736210941616562452711856647001927882450013959912770379390044216885087547957091841124602444336450521376721369900533332)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93547390327543215083769007136911021024138437074484,309513052259448690256650049,11285532880368669261486383492782421220162183058,280497946928769688545795987,92450728544056964534213452950526306907310391205843,93547389989936579168813639299416916116450177228774,309522350427276938000343016,2535607094700252709088658792425,28272963861384234604080741246829720548532990811231174607743908958124613631]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4145877349602378345623498661813091149820991186211337769427976298051807142621793400581208634446693325363324718042787258509646327554777973483934046246468321710590375119034597040628788898716414106831887704166155322045782028716527273611785164772523075941410447764984968659398723058344400458937431683902354369895420809965569381833373898658516950700043663109129644536875717624304400121997914722121151968688026952080671143768859704304735127119261365503557675881144602550585742359596753402342267816102020467567287299177828341059740079674675002959369211657711603790928429416388310805542610833918455021760790202675623335128213840831066170962816360105068023790905464557068277479127076371704838819018909543939055011402065752119723350503176497536674238262083444904115357133559253278803339626443839068964262862868498492935024458848045712185194177586376923691295148033405818969922705647947198221988336248328525816940543714901419605773294858473141339591570498953833059022754403124548680851402960033156672552568046967491382541488803825424008115836804498069508096868605191283469201361477601173324736226356414476037517877366076224687545904309412069168412269777479138235725125163814715834080039398732708835653092387361752493279379271843514482210049268342572213818180195062347697571355688635165656372081627377535173992383171512315141276443236364797899896465023504967677615038978926778516602665617991227477049514887618124798734938500253175671968613444553218119285269704986600138998897150626406006749150527515513359235940806602729335189199331732898613884957175412312580066276679964279341390762729821351938614213062572823592331973811329287172935248075087001946132779998525001930378027314050471112420886791215051750286287882981362210863019655637208157865860754868611385324754589074864211705694572177108150443865355339669020812344754912277609571410704295802487120987906077685417823966763548222335189403237858320916985411844498962223618861972049806427085493680344452161868749146114560051522785158821705760032671464212539528582180005759165365920343686029396843020023591155635965660388861589376602423801896555542688331553207856898442881037558470998871586627805846764438110859262092650433115309983131028672194281591103882247413735996328550072631887131823224375426537970346242214519571086248552136109845889564532593016841301040726535588283437242975060687092309987485715271459558415133890588907132010967635022625285084653689261233184877880944460871088450919864373634339768135837329576168945401207066735283134128686142022925112507181299263634776111644313054088925468393446489270830799633775906641511884965148657204661068676478379239697866422152317588857589919550220703692678762298571166948438085369959570449857292165999601689012339094540694071759487528)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [249904681062567999196775930009555804214,124598456623153011471657067090236755503965477085247,757358927332667259326136603597581765387139794542174316,757349058003694024270486705066272108370565356594077814,27451980106500565475455,35126762484450406375553,6204104729868589587521283671558097662179645589035877834998,113023492343,280497946928769681029603584,6204104729868589603868129725980269896364028207941565718843,309522349418450825159221571,302266581576071948140880199,93547479546840949659187917216485177014179809173849,280497946748621297888272730,393668919435638,309522645683396065987633528,33507709420880832283227825762804089,28272990846011863495277385298824715384415505260528834948903768142893719976,3451292827882699898379557191187692038468410773787342870495641021981135,24738838339765076105071455633965162054134121067847928799892619307982430684,421300394028667855449482700045949449823639577002551982284194193919]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 255788229327733511623631038624763459583689478860741528066705410194396928683517904245632355088177235892621888055338574163745780339289970241556611649598516007488047922151810638440418404777399621256913838998379934029928226210691752002256747628314133396567687545074404646747825796125556689677325563633987727528461214360632582413173752228842111410878158501124791083660803918331192467095242198145543771757504729725308124212077306775309624718284610705218522177090700467514658297083169645788973534857137308581389946069954638174169395827267889958825393020875156069533582737007402076172077525965330176367725529618008418275164228819719114517882891868764766733287075995054151959502017284618062683320089081490430756058302387515370875118688303926880693101990514402085893189191532978866232027658947821806675996844791791719725475924297644784664979789079697876944328642728885201342930711567999330086510302401856782837316117561702754149614484534908690305612309467002372564686070292839733323347329232826039812309927990650111714161615678223602492632092717128895905926824704071216297574133285055791922950572475171192959477593149526319522421865223773370992934119606727104942241496823667527599430012981347125981828477681283069665673426654207926956283431246577021215409298475116671415713104660779013466628577440130835524984559275600903944435549782151623660344948943614560253990942368490398617785310551113443342754209427628228423485609839711867266504539048388149959825348091810599697694798158494231000360433268798294546892152404454152353111451754312875079041778479077627126491737851954404999660118004928508721384882903569174010130408956178931446889515574954167627331540520979442181874822493688526579995213113990831275905982879806543593949986973619220396941873276318510906607372644304307135377706859618833834356864474629992464926512893124349965231450221585086304828892874463616428638617978152918899847640039962508621732969944064374386478422325597883842041161047859730799847016591951164328237827104070261274604027039678162783834869942589462028398130703315556111203903033503175891618115610154899731570158021808367366311322248427629187601721454295807926326782008043837673811687653577920870847579814449251234925102554033835058029728467416247239818415428240553907882332680212327969986831150784282619091149470788240671736787612339174894506794412497752395731667717156252624552750977272683014735536308544306877641034078149078185532429516858620187500851519918890011248882830290848635297026816117673290735617057534535484656141685627742849549683209669949977711443660769016963982098904118696241391087648293159458592306431597458295185622436044744274462511960070383053209436576580814977134005677873734586178775282639857708874313014943304095733191862252858624520975904860119370421487006678627318786968932230159961668210981529104192967840346675709)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [757337003157786814882968881265918747788752877324771938,208709323365309940006852125174650544740,305890849899091750149595749,2756530658900353640,309522350427276937195004522,130085065081617213740672935076590438530258501345908,3050464403865959064571037164182,921985396192463806251533267818976231068437240087487130,6277865082452622803103947752397360668258329254244359447209,4558128830395032235,35274444596012597584556,231612120114245666590649749352336126300664681555161829456670701815641179857587,573443834146398990926389698797804254393502564728504374627105283194449020524660041704595097723394939855556,208709323365309940006834097582001529541,112484786887,309513494981306463583969993,83492643530,642511599809138600658772494793726065517260,4090360634119189770460926124750,416351424992880260224280970155017257435956441807055858940435669887,416361670399880950523444482546998601580394035193602910327059129241,156174857215111188381315355173575792523182623506547273858811577631540852596222875258495914,1393964742047174118093802532233617602356153,3451289535064504797153582459555818355798432370090618012231876846691272,370931213622675587800268975326715242275291196702332571126891678690733343024104,797442096851945134223926022323528097889529385447841226616445325781055548478619402016863923189385143657471]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 15880359429238131005580690114014023216663863670726174174706950886539509033272928397315012119368247658292578730338702371101223265966924419326467238804087939818503319947472166948121261045948042869649356319973861348643597732489827142547233958228028645759958954744596657450189615444390660208907795924209542288600805943331879703025379949673748378320140989621482916817020047605976822339246920004148030600075491448374282730816371208221377903978911427115116381776878588519020469205978567431611349808696687366613064421245564327195219515572348877667454513258349437542557609054158621097520104932191813179410741203536580919210076482559802590504525580986655026694889368376856114218872652938231711668457975955382706890528071948845186859239636746389855240863767795461117082057147527109008443114928202613200865170717034144498035392899671389101046581484253250464827916180615761985753750707519751758650561547350928684676089788915166592720489476441918679456581268005689781278101619997748556303012699522062960759375800249393320430033911681492925529358810174062900590090331853138888020546668669035745663342248759508381556933568234995844105001969267731070737389468795818098799180607597080509183617672167836395487873164746234115394276261044860547206770524465764699168137066722218364629589494949717670404909861989653345857232403823956649033186373864144647060306928046259848584474181699197145184703499924052552208487365363690053246853729805038131374007326306296915104276951377303131288432294218545804288628337266103019581114541366087690202365195620782774155184476594559642732718416073524007674371925689869743585093355372303855767567479307981117533108720971722001326259353569656118737743239899704098505488424028223048572312406043709120616907813432098837698034037377451163840047243283187539012650699452513879880952273428774684548643907149317384246002847386851630904039488709423909769803828822307160947457636302278763603441431896092180527246425858247583369812309435578833495756731809964400086701646610485222209268557124013961050341301268497789764863714101217240916102077805545962022057423434360116366416743698851861042887696797838974626801132051142858022624056624033971061713284187370063805906148964936771702400401904734456426364748254543468690828285233806638730410011397458326253472422194948333304841620254445674669117189472856382921862070737985101586069318711929600606950269344241284366355558353246707138171425259511148760722058941009909368012467969767589764364178423648996816814724219612045260941585631761807766827615354122952770183320851063038689912527938573132297798304944139597830835729183886268433452379778296138992949902774324645801487046916143707408239793349283777519101333778338054468456616966491415325353470908826417032967108977884956463499788080197356662622094650745988966298020448879114500675081319668138476)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3724005335744968292979558851695,757338830213266662689215296081322459292308880745211033,309522645683396070820258971,4558172851124184222,297430878405752597983208607,2436553755013400604274502837409,114096972962,92448364643264583258277390867454601000208185599219,3119756405364967568840316232966,642530211922093228260602117121942337004809,25475914801686683592498096408274212,3332778084201669927,309513495017344050518041965,29045609021056702000208238735566195,5397422868256738511929983410149545717218878910,6253339166392069650441609766942614534242928339777752049089,3050387024349290319090062861762,642510937061181814068339217625901857285575,83493561800,3080135061992547499192058258889,642530209001119204771914347996292895090122,3451289536070214358456500216544011494028621858784738142828039087498719,4485992062123255265,99599754722,24339961183164980600140794237691363,7552895364217313386428050446887012296197777698858902398441,3525793483219680904741930706410,6204287331710659374056400892115017588185615005470704838132,24989127028991774663890339074188791,1875119929628029331063384880157493865305087375147155277088941148250986312635426303]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1907633585139297334932826762239583649476051371080921566952854608387311968364145118255643690436873483867148703522273746338456191775524469677504140003524788183276586342208389344060040238362777407498757576957921276706683200915715643798690250155854316744887571386186678399436820864264078714088072297907074501649464857616040078633729383810687272784618457663732027768573173563307631679287746185432449579827504841363167048422801460632508466259423469037533287205213973470911269897478129203681249441228133364418668024996862936725779914181519973882917615621516460974787600186736164909311001019789655588998837372750182035364351058225513056021661604618569910592494789420545267489905399381448010044001064689994191006295328703237952491410100018423319246084817274510167898442918773459416163088221442454086518891821235133302741502617659376796390144721358077846600018419220679291833017184137474698153040784693219545753078543954174365801386639532300210769315979941333050711742676966234742045185434831147130855594524735399449183715887811901905859418026771616627382903336055396875913636515238395506101104492894315720896930280101038215176981427265094597276503693838703153606740741922181095038900452446556219648002133153024996582237360909320195182498367515871061056829623150794256617927130274211560898792230822073105598238418911583808964644220074052979989824106750774467501768871709422491773509496426165327834969995574607782964226510536677114811760174756136046958494318277187326650636621831616548937682544818795011307840071502622574403268736104331704022931893364319619927363638709687503596922926257853575841838986401097104873906421407367332669622263569757644932200918910020931475121952336067896743017453785895544088792363419079077347881074370725156983944295954453959732292392906858977632380009496445026164952490339444827133243751720779792930626085997133131998113061683966930055540562602828849713389104738482927884785783309914396356868203389481269861059946293728724590198028300653930959098534390009183500275455604337858476653246596551761113160145265906537769399106638062506898458631919776029035310484542390361484691391122020863252155709731257715088323674806461711139886630838501236333424115153543197626659968612336908915968234584161503679555023635012658447630024271032356417551855973163899592325100515960260942169871287687109805365346754971260713271509264066531196506897481346601177798018832670181655239851137078450739843003562892832672797510915355653585766972488752255565500836277839810589619829625819828552988974840794982882219960286653737305815293047917541688212402361414455310104940179366547840161668858038520301811879361459120500478956147244580613371429662930586788605084777960963044774920738839856133103206944018892207480530440946921059104384698905942792469275118097971952882883827790784689730982531878377646284796232146619448)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3451289536271155042064673248816200017505175080739639070936342587156021,757359659243108339553896169353065078472721268655171169,4485992089235236450,1677079671731478863020802715933140145743464,37340479547388795659882,112487016045,102820980334,3114384168278190254402885721478867292465077780599874037364,30992779768966032055338205408339573,696978715322273208257969869420820796483191,272501638120482277302895320938495059579,4288364540335078647493602977404,272501638150191628877184956336213763711,3793195786736214438385439811200,3783299521305050705862248572546,3763492480381408776064148612740,25962752021863695313052502594987653,34536448719079703422599,30019174585550968207919423057208969,208709323008734861253301937428802119312,696976717179873870962226688604103273817746,30019174585551263409874401182164627,309521907741557939702277780,3109834742898240070094595466901,279289906697023172663092886,19960188889175517412317796097074841,696976717179873869753300868985079542261404,114634499741,29370187000672274981851935727330975,20528264794089861336606986535085733,757359293198812785090640317366953148162974224966494050,110339467124,3693398148512556917,17039457217298220337597485099141536086290540409,102285617018,50022003744428449309894560217820246828674533110175571322513356,2436545286334863663240039081935,166173459780891847896168860593630816209,240610632945336339685649941583673862099,855681472918544544413623805145316331656503150000138776580018898882627670063892990175484710296507280435182,127827189972872443500600621791200914204714315826014225383714708729142390471945658094233599]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4873097723274131173376125349627676146929325349748726095304500032728218242803404313272378706957190434391056257870465036150812116829524280245591453877342967340793847044607184562218204308298279085405555569615179110293031172019350018674975469920114158137979677097823316820648407485820323171980102441422031388371940625946214285687954887609506928070457003790327545936511057559262493102771366886496282535350829308847612375952379781374254001611559135366546236988591556734096055540804806425092719073144194314850544784075937505238480955119337695550439095745322340403729277970898440631462790957009557597733363521465161639438347856802115987130748754757688069048617951899589478950761957807602534110127334592664262115805019055368714727209907957513267818479902369638403946319661233589185938493674565865821749275577995906020037353874149681942632663322457183340995728048307440458666098925648316372708127818694483806592139100777028570029437166172125692815380019452110733029835982221399238981614484417600374690961154160338294461760626908116740561342437148143767494887440141830219878249099333273184299723476506715942768720395805785489827618515440338081433780019226434876129730301933234761603190905464392393859491118748667233547055299976126039834870500248411933835121558699718084066432212785581785423125823358459059682953090586251122616451860000785386318175782161574770041190051747447380478124708728560400786448041710351112885200201640535785995134156146245559611516719133631544002763032029742596852682623081549834185233091206620724135752950447286531120100078288856448968804792767768318588969536740930432539033321495963078753683963061849145864138398254075873621216328571477039875085315506426929168786628384312917502477075575786842074206216708673321367623137121504795157229765444764146581450345152752478849689361079405846719691382943485438728220240322774712696898156940683623808745610719370026910666863951787739133372502141279453846198862701866808094119276305493000372954435213440975238108231288105239587026096656430171566156018869976709776597975324201227386587649250199026928882672174921721159160059006614601297450044074699773946104836473887256508975930059437583427535042708443883577832434948401037426038147468978580586614950820132360797462232285846918573197981256467830146576322205514023108233942420874940525770307368740836143006813079954265816578378191073058674294233436256746757422988655555325332680136384453376463079703463897493828969147069101874968974408615776473763435054010190760114115549375087274560174098015719360050803989453436931001722263577984669827502869598016888712089529559054087174265277741554236414889026017247855971554697586536925166321898982156376365199452567366390726913743440649137875804853032310084523501951067615494686890992548020749697974874322546531978100004343149313087804415116816802474361509109775552707718656601782022965053925204916604379654110154185328381610388633674190666)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2525666093996663354342570272844,93181881091957907836548401858182792016517165885526,551983294261359,25151356629110853679180066631493811,302263924956694953518246068,6106004060973001540987366423318431338723640831223578667397,27585552836625947547624596363454856,10466981253694809837531898367781259,308312390509119294735067532,30830500685095894941917244101142925,29371415154460002060755459133319566,3585377809353121316944775391633,208709648141388999696997771707120265642,11151712112846152234418418380363709075732769219,409766996111305821635644504329799269965165628768212872027110812133,499230627408358,27451854034301254445543,516750706150440782726031972060804444637914628334107647497225611760,3945617310974355953,14006267391277313937639409304773026286967106039,15300370422268736495948286595729185727682925628790944087754330065039623369064666245631]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3706631718267379340467358120161527555159091997298745612375854570796990034234966765736444323785454902991290167157139714228368430001021032420196305275999685271045853350705161798224126959564810239808490535702663381948988765793789491091015321401629030219121717782032929552882572086148074881985467204242010711694049709997340882804063638403433287043748072742652213416264145947069123435435039267807736826945733244095486312433559751854419248853621605444157452997319542316812285251627070033687258692746504912937715471670628461148251143163309161125644877757811565120840446212119005145515939452649547889268257160246534857181393252233223978558702724876281360727380681272938159884337105385218038802741705682447766963809309538932452514193043787587911589232913739150936774297046981076621809615961412118903616928648418569942773659893089092647357044863708835012024286727714042493292524851219194636296796652824209101397678559459917883261250945793804700063780757110718719984143035378695614692498420866658742360204590925439473412291445292263253976740014670134322930125204377041601397356394150725146065018432097936088826076887002867460693702517378075955812651348498186717827863094899128560798018280725755860186735613199764337584060216694508214725457896646141117379567684153976442876635026115022615763244984786469278864979439189546682908063126925624403531936763484828881681415613686167226096696251487331892935458433976859022757768576726975375573240959750197967473970509380348921094250260252081742584213775938879736904012252618178239131389130547882978391772799375448702245367039551886588424405269109625643883795866532535363836584481140972146269618779532836934143779786406667299509182687373256627175913372506848970956441904097553985473166666215158976295965280011474500010972951365120757399817400345941668442793085417023305449207248044564352114873700476958887720728675231664632131531062024948963410431360536447013843489731451659467328222591606603404809561807538273809059143785615279247382385730998387978022304540771522896244349136557409384715649281037654981183666354932805923500589403905452058660744025018969376704202059390809325636854191013092948773770548801366339380907966900330227093229100339112414774505423428498826037534438269845495223788267843502678879652832156408216180588788433243860261585456331317597495755633273879772817576831115754413292308701550450836498034475647206684167321210381659601922975102601072397642492130055497983844784044347709482873419008600924351045212815509949273777449734572225842608570727194752010913721710705870401741126455957631647555182586227882714864701628330427270926596126044696869345414688483171111067478768421151247926684304926564254391150441967679972151834972777556708423830417001008760368033166079969812365826231296969991376590520243099206672175675350036090031892553124147722769527122295078468677678416556)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [50020385267490828623768511723054372197441525795310577354975969,2377131424497985585094594013997,477228047838038,50022003591764737619341090023437135624944726619758026705251239,170161711725262117242627418276472040360,1393964742534506615845005250788481444785066,20609404308220521720150790431386541,631625224633317973171051116414002421967792,25962742176372263129407865928821682,642510937061181814068339433798682897165236,5442024358654124375833349520759879645194005429,37635916100797646777273,170161711735169264629589194559416740796,113560759229,102822685645,18418359261338250560414974807026645,94163093782321262697989509443643623122277330224843068126693246646744794577804807676634986724798165273273232767609288918029587413454704749567]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 70720667722551449438927326423437033756156138814639980733657351592705096637865535355925956829574881405021666810796982025241869707310923665393337156555218179272847423417375830751997373043914573180554520879711466458550021932654645446715782736525110264128579409706189574854172659659777952278913972692586580478827557790738318767468945935379735143396422858546138773577152049977802570075981516955567850185746752699179850173016755648158192157226465438744477056295618158386014988802325327022375275838699617756217881313843120080966703700596365171837615942572548711962815447657105703700346205935356716194678422653253571291057991895073984582851079494177163440878001895054750863494271565093731847626981908913149269848241397811111349454830721594356219029090509099529776115438421844456209530267261649492577629862464830513282554859022686185947996561262647637135861788250212204326822344780072262772618009081572034211370935685186272128518733821292516445701505186186177627923634388098289360028599723672916063705608460423737676477604709723565495051016460383934671013953638477020224748596263926531734064751294682925546475259242140270380469792025269713544136186677753153331140045762883420054181894279364622976963677457493161505971875602141062969250063650733726517972226850239883300930907883921500937265941594259218822227872110923205264669032872032197513786944857271999596837017754585213604095056354278499071707063989303746871970066611931121412551787878384080673412302907085978862392447036811442717004531481213282217933825786464826489150817860901768503691949899184221435912230437500265422348670587652397505451610343046714059540704249829043537984160438884146279948019335826400520146536558093872034359452082513997376120913256345827945841233201755521398143557214493820819724345171334613134065183794895301306712076742073675059391240817517302327041607546135892150504484943123675394393316437590169879839841819838803689275674718126993842947094873551628807593272083425851281391702022353354130020813674481353677644543772969914256044625695882448199099165045069325142666011358138392110489739988776329153525526543723963684252352713153111457904027519324680953602241335829887327068298416216176787718505366855981911810768322229242704156718277878049119926964339263125024955888263891869379143797551457986001620101326954000832952717984288298663353614073930007858597409842009793646336151065800239036834352495577936253200471274726811377161660743698480771570887949609826550372893063512394423587698311913156769908561785718870816104029996676671121917609420823899266686891862306078296146860260645954785382223997368669371622939625902073264948719901705926388252545827378323536585415862107289675285728715384112175874839483393972734136173702584409799069041396188313632121843873916576781628106519895079243614432)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6106004060973001540987366423318431335034237920509581765702,30830530399284500837753645079899221,30830530401702795198825279295761495,3783433712218764044866278075480,3525799529029460675010841685089,27585315147302701476153288563502178,3801394362704342115,302809199885406475345838662064052605470294819925739492474419588214,757357465518830408610016803519767490904370906621783178,14814473419757456903285774983325850391289030687330981181131674877346915710083676417262,25962752021863695295038100595453167,302263925118842116449873137,18287972338495643736959500963883978350512385268,139590355628434815536266957975757792726043533356278,33264409611925756971076787517762809,102821113082,5709682287737026711562158594838956714828475645,5709682287737026711562158594838963311898242306,3119763651097492908273138937093,3723878398533872666537954618630,3080124181955390943497016487175,19148783571141401576415857472318730,37783490022612003597579,309522645683371896060456204,696979380179679841139998367530663976447246,3585207351550533532157883100459,205386253494569008598351994437976370488,15543226269498135082154377299315082376125809144770551988379527757922919278371446631771,230707494376621106432652452115144950405436247772353102875158894503663168826879]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 10366210945296352780884454517714586666692862813535434633356497162467409795810683963301896326245746098486969288690937307637258249291780552347960658733064240432055490174493374329590727061229582432773712016898587589000274581145888965949775430430573558302680627866337522349460939623585496885660048472517168585454321037388772792511743201891652495259406284810306367245116693846090009384948785077376642635932646083613932349069672891628567164436419653563610403903989194102019702726877448968658305024980472950703898978931818822003014214089581408565951177149655313852556624199482510203295046612285356434601903131279153564705668648935904531592996323578331138663202753599807197483996227244249610802388391025120160637773114948949852520362080311760863419532995721196055751348221881996533021179793596717235348194717565687453200982902952667396607017894980883808403407941994512986165279465228438143787004826312946329716780378248066844031623094468062522093132685227217508404325044995986422524334152928889927861509768049622936754533642485672174960075873635791304170001472610253586480344164284298676919413986385430294014938613218829706166413247706960600819846849010600535550758226898324043914241267033879725142596192821830303211711675581082590539187528310286913941824359059739941582874807784798371736249162274536152270269560348089441007656228477005104454767338430186524553673839045904684605466234861174523442942622496589803026797789407369130199863128670696917115146958915446673207425019981526162719903362231026695500568908291743637143238980746087258841750133274248997854548249680554928198281804351621900584436453106592217696429945001933809535857560861254311264895275246043016605341442028184514420505195658590003937233340203849581171029672168391425034261259599307701530078314947686734644800088952675686643646879704862439116614125200250989207630605821845660241500240106067685529254999976266595296133048207621900121949162507767704189212333859346792821122166741394119801394437168913739728716720433495412551185826492086905369973040577939317406112637043419602849333676300706154168833370842408733605283621582093210997508133149678302677764800529547786379244372773472926340678951594150005505298311313918052875812748028387359855744935549139743152137629809015151096375394935416607669587468458274680833422074558082348013458897065719177669266440196768467784977310472721995466556166448754165750313117618786537043832658908852441091022895523023138192277899477519832848043939568466637171983436201321478884745235395210382408411626227672497073663762871102403487875564003943325630266199256454326768880256406885717240182954905610678058284047234268827966650226331637070953783142886631749354625998136543912151837131005157860164959703862971073432447899700063848676175240701982325547100880210220909264536894911425719277598479317390977395793583159320688481617987660085882077193875158)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [309522350535363323956407833,766340220626406691059545166911681097131835033631239706,170160656782407118145964350968360611357,11374757642554504611391089301319163190629543463,36750238127716932398643,27586582918810417158651229908905625,3119749143249679667988830236314,6277859094678139982361173524039844305921144282774892359458,3793177644583769981838912040774,4486062439456845643,51428221706616939334686507311576634094524172421623453710200820,36749823435862002282485,20771693325836184497998393256947704,11107115989197711237973201006131927408287297535]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 15318682325697101838472350823525002729784515744382662430245549814633568958457449073832791196454502659889462607157344205944182224468495892985092037666932186932308795271824115882091351885205342345377665667437422863892868620488089395811175367803230029936166133542410736653303784595862251162277322633388566453875320381898533116742309459635778577071915279117659231076321449016215310234124639259760131183494794461733980222293565920669278538338071747801185603931605621524639502248569713497794975068785583782386016954899714085273873310749939131823487549517696475286985222096226088298568109331121107652559155272882552251431054314588746154193866552474533178875594539888134754993467966379824619376638179001317541630948027477055778438287215288896288722516127758460273255041700762785179499589509425424096032615892545793091874753252618124379482532484226479084935533411366799031550589821610363946110732905579895490958829815880305813744315400271478572828532314953113366184409982823658485585672317438837107351698319075932373652784897591605082816482076125821053480997940481583979634088091763325912574730570173029314451126318189553664691710744640845826304677804167605121236019631497702994708571684207201830625563203364777308753359318917746913334372817109358582130126861173358043495326979766500456129926290069999645092686860968610060714876869585875744690134666107757394741745867426192351978215241171943073689052907104247847351313991795218834164330851163291539820776857844866644120543395957129365775092608068920653737412161607426565082781016632192127246804025399480403678110250087399372888245619858519354475394504384957137329702653099225124267766341508073128228731644913543354744562635567102843547652318718192163324182306479513733532069790704506790896996797920303100419626391338131070593370469226092945920189216430372100277960041277101565560563062517775111490762748630086431930642804976081589656984052787379358479299022183357828498671528741699682021285982546886909289948687176712414954839465190625566750344771688026271935713628106418829284076302595204910579083368752211762804998861455143658366701131917002634463787725930845889903479714571715334488190052293910033839067187289988871449891921539806551903814883889251989911670726949098600546082296104477048138440571071259654166498197497651474790334592304141420579963681921866915670145574265089667276680346916510492823315963424214267793891773374699030936464707874557675175140470261318460295955349973745531982408846101630380260844294658597334843162727737915199353203616222807032663855083118171958176877453462335053055685044062585992934466770427828443154670407107942759020102825206771585212364666077048440548238355547294437169807637544763832959703272172499050704774004969784015348189143861827980028752351616290633355137177473869255896948900962992690852437415182824)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1355849119775111235104150513443836378886144,309521760131561170314997861,25151445780136052564490762046451816,29371434983276348355417291932217452,547623095971949,93547390322061475664214592578614366952091122839810,11061997270267706689821433832448518973616533767,272502043768674350336303799883520782619,5983569046729459629253305388208847816547843510651994485047,6204284322478609507747774597301019064302394520886043390279,279289906678977982727237981,25151445798269939858710198861115742,170159277281444832740711441588470657379,3109858921119466423303917187445,2416744297272200191594118558090,1227285049213577089408396912880703525914395683557552528,4305958076245029265,11285227961440741070543402366777938517905289706,93547390017162493377072697194002651561455543824879,51428221535985161228776616538597869316147012192768688158323199]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2289475633155484054872434130418376310541325647113516202915075455437824484446286807262155336652728294411515331941302899582476618386097148359259421593824005565984745182091858456813129525514620899528488562970402777267124361276603412200362637895671637632342760466539317000522559591756154149404173686212811105606209012709565846720815552834333157722691859559099423123829072064802650029213524215352327870368315817663617368576954927746002326587267107625325976106307814263932702772757255326098865370272709124360916282040137779262672581003700698709328133747316936968312506000254148469077340836791578594086105475877203271969014473884701620047702720515571301687417816749657726663966213183127406732329843117496807383394824941843195111423486223524063309712605350100732701862982537590037037233887432121299762321823406952329890206511150065852027233361536522991302298742460307021272626476260821350279024573897707231986098702784317733302369496266356464952773531002596299516106512166985211476239233464196937063609861664539713738845799657223211941770625105119488818350945703045597940852791866682125697575746846733900016916284537589311666064501783242740119202302209521966046385054320020934496924124296047221055794008585401263029979653805453088121463003974322222361494911201410780233040875481048306925413321745818969411887873267962287995471867629526400064761825222527326390953658688476373507046150040549457075897942412681131417942638031646681013520543099365747788701336907121953196323470997710863859835478454330512538940965890117427426976770207872397439251640630517174942857275465821734532160299637096674247940022647040623514817308939201879655019332445341685684846320132815939532835771323627176478071513973873266380272910100115598480444388378770423821279245171249060580761960562612913673943615278798149203762264177318802208401839352678428963623280115526820508118742163242335988387270924734975512397495212054667682749467040614037199824609707944460724163542487302634679184641762627297746146962008337011633681872544082299674237967653182358126723026141804709827655331050089836943524768213503406304219388441368723868969300306227719036571976969355604287963533980628140553942196579839081682098675660694330248031656505557429556670841412398611772006869731654880461503936481882972674190412189344060301565326200626907800336678136775196640721928159627566949257791306155537972454038754988257069674185470970719693273528595650156538973395272618168771389087543339038354095397571944687010026397319516141625920666056924558058602631192120772301383747918126668728651944092899984292190735693200141152249039475866710605153741698727197893266513320023888688816889103748243174538337932719651154361171400756301841816763375641357338584219295972097835527956548125192850918660251937871702521716222431711542270934393268937182102024791304577756628580855087646288)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3477185772704248321,37783490024808610935388,110875095645,11419359132951565857674160737864459913641505396,3723869935610143290387059749494,30587131572048587532328062205768312,6204119697105653253048705763654470718059656567385389707907,757338830213076082628719163059932239440378375395259025,92448587481936513598167667371523341848198150795924,302266581756215933235704469,92448587460137172682383580812668210499047228617370,206050461002477416947260970173226529448,113277662121132341228814012267418279940931193844440,92450193353371520847523008316566025726004965585640,24989077562165530448401335712133883,757338830213092438115080145712420224405821723276915466,757338830302491428867197298294456422962632571579446074,6204119697106411538298418253922487560771467011223333024622,3603317359603594095,305893359197098208205812624,50825031291099982043302605904636043952820315999139570010469287,28383391728876942668962580277002894002362557120170190554029018394848572415]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 86619784991160264822980853478953853400945870181153842812089896046243488808326290596081915858840513344629138400525757040090925303945879637085561572530211090583141250650316597290249419798966478535797020347288668456013530566815412403845423075073565934356452565261850579064339693567122445215532930790776338480158910688002195989303431548267934625902678022148145879260901314867183215569193125037506481565947518067389227399818067828632012353753955112759556435835623351121887357694534762680208393138381566410258943493015819244545121327216288999961711771345053375945482883525243454789942447517828220608772704822125290951514181531362437214324658860102797964358158312572325969148381646941133471329681831496203684862982862621324214988959404914200079529444306417692535292068709443727241050926007149321290300265825364291816896077357038938260547568898073740031646144050349858285379308835029432386906301856776686109373432393662809795918976442538151172946487328525420771618192255338053509148361583636914660183004427048687895189720330867525893792290076767371687033920638642356895033327034386196885703131377674939244912153566896952811941599224003984684728762090109336439457023691056677668640661994319598786759862237786897937421577518686860984920258284455520788886548554839350045524816355151824027132220500007718443298096905198034625460210594602643147416583839537224361426746358850875099701889227512719228583482198519789392074055143346456246867022488513780323831797058770140663324386077268595288965418727623897900044818645972496516141102938286622034911311157828855707427058008229897549841102759048300940467963287432942068289219390665660824407094078999803976358902777233800429284172818131244758033082033420071269937664852425995895430982471401563664517378472554843451324988822798360746172319391392393823011291636985128141266762385965420332764003298337880021708580252101085768092473267999195741105052174283057200288254751305562478496846103607422175166037430009013386056950723935720018155543732009103466784019072214921406168083231211995489848328296055109021206467043141857266259116206784756892159698608317954586167945566442173373898176393870708144294317163741500152765172620069679099142108350280833657015111518468585044101182121482761375402900480627740812149030550908632886832454572206406193537618796822420032128891544090499911377886335718804486102761861813792513946298577482995559675500706976210932241999962702720885068497714507148755996043614084865091705770193705098929243569676994164886209099064637862129417407473519322083682828813014661935810582128748068175497975343432512347597620895248012303633395577720837593433341670742963002906662900469250190214050080426071728275918371902487940323389718183179890902217763543696337497783754564870548017351457076114336818273242845110532546581171351167934325072695230504630254941542272530970819253986138392)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20528175640647991043404181793944853,11285227987365068028437731906345917596421764486,18287972338494912748182892922052079125076555144,757339561187011115017998188445988669696048600064112094,4080396658364232834456423642592,255111390304730586752529892,92816505562829835780721148435300655590613454796268,302263924956459640847971821,455624330135168541371700539379356724586586323780983014868470324048069563650587417490989975304668096957035257906476543]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 101236589954916091873115434069217710466419886752047702891356942439827494655403143497857805874548266788095279427782277384502068998286012798985307878719110518325319731847876856500682321724006516678874928822712988864449347396148736549131995538190736401758508156978226329583722398239414687410750330554685658859011938742992626060434348550094269086552203453921744284334657103735663486306036218809559579374180800653641182310252402567321716300249902708520869750313486211180186701453941747529500389755085179978744098663479878972049737968360420195123103311779958695268844371740218433617665181150182038868392028127217219987843309630255157246554399443646525507280625817584824319687406283213510843505055493457227772946059474043046829428257404847088658161424880691121025270693212058623715454956685557650985102957556781272022057843756985151382003874709314891783217235661013257767160003036325318665530536511555098260477613459284142284305099966766544975007924682281486342599803805885558836833964005150592478687033333562563653674922876898404619462258523483155670480180016375051389609902315985880312100711962591611795974731875446489238741658986008710648700419147946005529134131422237582551060934068552695586588760406042382985098755323789939768269202266441501293663895536105081223620814421823930092942402076798197855171440544354208894531149421180376978607167198133509958994325747955913563206533836445917926600170240372935198995226539674947242913835058422282793843720217895293320600046875474416269727806090073657064953628869259074979468347900600416227317790494772240044255430124986946930755762413005443745852241147585707592584447311294119228705309521944462134095245691763813632464114898061082353022926580358861202824049622690429350400727734057269192521009011870046720632048877064211003263539530539535512476521510661260524347361329206324546936377049531775215663111636492214219930742380070873138126826839078182276470233580686375214369915222882905836776522931345268628346119448747041713065385232400816168763340883168538936021018584845868898274659577101406081043902997492273570709917781395827900515515070641678309099094699201273319259573366597073482121317263994344975489227359142925870125772104278337595064081067806241548299787583017590899339005400028223726554610823235247735145371878865537341778729817886470512110003704748725685559929548628004221444561443419431423051221967230055211680928015653191784760245252816672576053931011288230373471311953824086880497004448673685171888825129271663484384943036503643182314126853010797818493702977686981679114150321470299035675474967936246528784311971594119892681314809822529565131258721367754489854386742155492176155715530706540048356969404056860549764047921857494916229995999695977268443037561765488002265062682320264325717858201132427106918464763019633093218458796859226703666520)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [19797810805165366242174784928134771,10705577408876509317022237539558526352801314431,1377591303886809207872982268498822579533540,28632265467048273000165,2476146073245245059220046984934,285334240503034159461447399,3367464096582533135183515367144,24989077512599129068293972283930345,3070215825937757376390993589994,4485992062660523756,92450996152976081354748153743866748382499056826093,20771653705707346338470061759674095,24989166711986083212767897655883505,33264360122129184241076088981141234,102285096691,696981374102832883203326639481998398863094,139213740610850934896288347365232899535729847383809,85080734143412212908225375046047020803,303459124867285945358857992,255111979915791469944420107,270832001112411450280687374,267202713473161289217783570,270831999689199201240921878,3981659311526524695,3981615318176511768,3981454773641164571,4269898481625085724,4630221644776748829,4053725682061686559,3981632903651669793,3981659298641622818,538793986897700,270832001112411451891300135,180151495297674999057135402,223669134248026608568678191,310729355677684741332580147,228505427822304283287533368,223669134248026611790427965,228496573277049315358848834,4521886730267899715,4630186451814725444,4630221636186814277,4630252422512392006,228505427714204695943624523,290177175409486957804697422,309521907705524744099870543,309521907705456574378948432,309521907705489559727781713,309521168826841096689235795,309521317409670403855234900,37782823437078512809813,309521317409705596817258326,309521317409637418506401623,37783111678449780799320,309521317409705588227323737,309521316328595364502583132,309521907309106805178382174,24647768764693959980897,223660869926533203548223334,230928150518874904297453418,261155133526670053709985643,393664624473964,2684468656881678190,2684468648290826096,2684468656880760690,2684468648290826100,464033369700213,464033369896822,20284588632025342583100157478123384,538793986373498,538787543922555,766302216900178667679938043404303597504483528251717502,309521022117447701052929921,309521907705524752689805186,37783183744840985622403,302267467199971058545211268,33501971603150743549831,499230627215240,499206736459658,499205662717836,499222037280653,499230627280782,499206736525200,499222037477265,33501971603159333484436,4197854075283453845,18418309811444052360123961214023581,19798008888871312018718887296776095,297431763849446150641563552,302264220284761723036841889,302264220104600132871075746,268414002007485336626476963,22876592953709183285158,2900667821904902056,2864621454981019561,2864621430015539115,4053730089504815020,4053593750060939181,4017560546137946031,35420937519715295999922,24647768764706844882869,35422054412444897753016,230928298092827493973866429,35420937519720664709056,35422054412439528912834,35422054412444897621957,25238064575053739505608,25238064575066624866251,3080809619251410894,3080829409655306192,3080820614367688658,270831410744534701980825557,3603317335175968727,3585291941550208987,2436495720376169349639012366301,309521907597407567254337502,4629977527157012448,4629977526081435617,543192570935266,4630230415368402916,4630230415368271846,4630230415366436840,4630195230994348010,4630195230996183020,20771663609228988823114350293956590,4053730080645265392,551988664088562,4630195230996314100,551988663498742,551988662974456,37783435950801519589370,309521907741557948292216827,543192570345469,543192568772606,560802203121663]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 304865962521148486685885218093275373158604834951556550203339355609101121922511329867380525271685027569292592986427012468534884605319638970817558056289713563072805437883110107123364997011646754769414975630882738009123258844594290942498742484513815330866753013552407300636629133632210686799577224759949976290718543192642566754910489199732103950192176998035280838759637384406240243323202369978108239919306381388277812880538795903191786152264734498826677655683116363474471643849731921615647972440641426006750643168521646993936820927538852188993157246775836052251932392919598357366147148077061517893067366195838839296017594580086617568396730440646674401398508579339154522311175092956905297009550867828221138599000597531497503284360273606268096483836787561975932165748685841370976508849771049820733858232058129723950092900261681168085828631447628829966169137524865955970739783859240438002636948913026897408114753502442494703649123433416654592143215825173506892489340466393724800017905206817388898664458244731962843397043757672444870489704363621334765198526496267255786413144806033501588099768423666991793823367107582310149089514983412272500225854809352648417588250565249203863249881334020830376065484675254222567033738609387454639268661925408389123177072486674467466880554856831225702932710475626126702570351859089107667597232938909077878672519493491710731276626039825210379590253039604938971361366490193077316953978476046713008907051458971605324354817722000268685845070724073357732939312924109047399661190567063863103679642687877067150030989825512444177838717836112720600445451238058227434200182263856738786029204465233198969061732555802509675812536797584991676103515736887029982619662044548133078065699350917676489627947891498811468672957256188349096810550118104391266900906926763455211153775448349952530322015463433023859126367278817728176939061749330454608922308028683478722506104550829411012337235181544544809956676464121539258219001148285045596219028482175976168276083273899922098568288950889660272805500440969559194230162939128253348262268076213965501695513826029856534134101143997961460839667223866435849522871404098221843534174591191729871138572611325830370453678866890176997213378008743988102068845008958330889175293101427946127492298564331882042264887839316124898765471572664044897582110130384066558599891242451686935632947350761875723150481405175355961837104007765069408170062733667109542670924621217530821401720225615310818675837916022521874762176033275966583470586782912216167633791410801796655491522561827514757354005638760518111157781119364607107543140595477472984742628064155239216413119079352445662508609105054377409899665243052002183757812292256349627927512160480626293496670380056603528508278869666645394460199567273936580645334077212755321401507827406026309480326937784330092798562178682469487597633605795966234571095371151436062172860030529798625758475555435988908704568620096982067076145760889262942535320274878732483908494107030355883856571671981535754216902074002449126248839871688887771804787268858566911358436211447019267602184260593074797833449677391128552717490203737593740187697057124920606197746471128222777323896222326477040917200521649148750696916290065501486050975682492844655632856612181063136765384505116926186899068334708222464874)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [420047266461696,420047266789378,309521317301597208548685827,302267762383909433500448772,4450046865303353349,199496669594856058086799368,3675247393647802377,19797553283410211893474991456008202,246650385541165439238977547,246650385541165439238453260,3675383749735200781,3675383749734676494,3657349536662009874,3621327334833534996,3621327360335427605,3549265342749095959,3621327360334903320,3693384928871462938,3693384937729832987,3693384937730357276,3909557724138584093,4269924872050849822,295012731618479604097103904,4630230413755824162,4630230414831400996,4341991236141725733,4341982445419247655,4341982440048572457,4341982445417281579,4341991242584176684,4341991237752338478,4341991237754173488,4341991242586011698,4341991242586208308,4341982445419313206,4341982440587409464,295012731510465797989480505,295012731618552189046372410,3008628865952397373,3008752011254708288,3008763006370986050,4197761716841625667,3008763034288273477,3008752024140068936,3008752024139610186,3008763034288732236,3008763019256346702,4305953661016815695,4197722133886154832,4197744124655581265,3188915817355163730,290176585041610207896189013,270831410744534701982791768,3603181003516721241,285334240503047353600981082,290177175409486957806532701,290177175409486956194084960,290177175409447373775485027,229723652944902799149250660,309512757039468324679858277,309513052187373504032684134,309513052259448694551623783,280497946928765282983098472,280496766157000580476975209,30506893262559936794384230951696491,19473351565021291510603353076971630,4341995649760180336,4305788717898086514,4341995635800750196,4341995641169459318,4341995641169590392,4305962466773645433,4305718349153908860,4305788723266926719,4305788723266795650,4630226043360196739,212689866983696452170703740038838630533,297423793991231611942418566,297422908439403290253015175,162181556497696453617683797966828353673,37044485240390422313098,2436488465935591700976024434829,37044485240386127345806,297423793991231607647451279,28042366006442390665360,222468326815498380091078801,252566706857274159915996392706610051219,551988126103701,267190906926366589356521622,3981632903651866776,3981632894524864666,464018068879516,4053725682061883550,4053725672934881440,4053730089503635617,3693398124621805731,9813471366382761666715910492943643313034770599,3603181003517245608,4053593724558260394,3332927624226027693,4630116079847356590,4341859285082585264,3332804472480741554,2535604668584400202544489117876,3332804476238837943,19797929626854150348697509834275003,3188895999033882814,538792911583424,538793985325250,3332927621542066371,538783247907013,2684330109825726664,538787542874314,3332804475701967053,3332927621004277968,3332782485469411539,2972595670350051541,3332927621004802262,3332804475702491353,3404994011135883484,3404862069740550367,3405084197127862496,28632319499235529210082,2684437870556100836,3333026603089934565,3405128177592973542,23319477062011076917480,3405110591312247017,3188895993665173740,4269685154086533357,4269863279802071279,4269685152475920626,2972595670350182645,2972734208815282423,4269801718156769528,3188924613448317177,3188895999034013947,2972668251002517757,4269645570057320704,4269863273359620354,4269828106435836163,2972734221700184325,3188911412866332934,4341859285082716424,2972595668202567946,3405110589701634315,3405084194980116748,2972490115086301455,3188689285479151890,285332469507516692287600915,551988126628117,4269685154088368408,4269863274972068122,4269863279804102940,4269863274970233118,302266286428166768788060447,4522135245129922848,4630252435397294369,4630195229383735587,4630195230459312421,4630177654647830822,3332927621541673257,543190958160170,3332927624226486573,3332782482248186160,393639659977009,3332804476239755572,3332782485469935927,26270001170362353858875,393664624539964,2720497445846661438,543186126321984,3332804476239362370,420030623463748,297423793883118828311492933,2900650252535871814,23319405004424555051336,180151495297745367801313611,270831410744459934653266254,262366419826826023682226514,538793987553620,4413943294511954261,538792913156439,36159041524852363835736,538792912632153,34977260665727725255002,3801471333081692507,3909588510464162140,2684437861965248862,3224940212033042783,4053716875229280609,4053716884894923107,4053716884892957029,393668919507302,3405114987748407655,464046254602600,464046254799209,4630243625345497450,543190959733100,2972734221700446574,2972734221700053360,33060582938425235847538,33059466045701002934644,4341859310316304758,310729357425085795874421113,2684437870555183483,2972668251002386813,2972668238117615999,2972668251002780033,3657351735416797571,3693398148513085828,3693384954373355909,3693384954372831622,4197796888597248392,4197618762344839563,4197796883228539277,290176585041570624938752400,4197744116602517905,4197618762881710483,4630212847609854356,4197832090420263317,4197796888599214487,4197796888599280025,4197796883767376283,4197761716304755100,4197579179926239647,4197744124118710688,3405128181887941025,297429992853889096216689058,287752387290181798286277027,297430878297604634275166628,297430878405691025332058533,287758586296972062819039654,2900645851268135335,3909478556078193064,3188915809838971305,3621195377330108843,3909388381897636268,3909478559299418541,3909566502781335983,3909531335857551792,3332927617783052722,3909566512445012404,3909566512446978486,3405110588628548023,4197618762883676601,3332927621541149116,3332927624225503679,3332927624226421186,4630212839019919811,166833448200844065786312945534809815492,19797929655872503819723293088954822,3332925425202248136,24499978430414692039115,1361292982525214571979941085162141840456141,309513052259184775252425167,229723062036479717364349394,25477192395701778116195758050720211,14929616436357486114359244732938709,34388766627288317180375,33501971603159334402522,22138362821424872438237,3525939765605271630919479998943,309521907561374354469698017,309521021757150937992018404,2416686261008466443715965368808,2416744297419719823870529911275,2535530919975171037148501785073,1567320846757509618,19473411058685072660197194968873461,20771406049994920781076272794876408,76335540641407712693357599990801819202067082884380925459610108,27586226269958409709451942761740798,29074987313809031051775]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1773808514410892621045805950620528822924821806892588641840021480123953951634691715184069653925365226630017375513568276839161258693679618757942520453380516682209685665490030776694693268838534949827920043214913919852194089640594318960553107366061972601303940188798155606376211798993893674326471885654809493515175342405505284658835437672030659967777768347739264435450347432178526678457837520422415830235067791309534684218664741209499908175755472601572483759025381286379065875429806827376673611420822066223585809099791183935487500671229276091832278460491368785600164470036407863348825812120219276309830657732374827211197101018888120146698174797157520505678511079280669477722038784852711613816430454029236469572843721336525196610657967397837356802344894298747388734375271389978965324298717000024794972917659297564156420944715831762082939661144478145867859517076600629461162764957750345174608188117629081431583543841318762054411432245523608174187603274033930485361965755244245088204086942066050665845981099505436699626090918997175765850529416359926998514250191221194119918896279616086782405556023862949072505172724966509784933043048599389808784642787553727960942283737325942559855067068586826889221249505712462176481322996498129955398363270984175266436450652884275119829796298769841646301049802361064601679182911950412744559000030058531637018778544595995694531290551373684705431924848217077633483492170542512498608103311264397477311681357401382500045553084788378683540992782971260935381524827906994861074155752963302171834892248238636686044770709969250208127651143367434865886364789107954157883533469721513061568308991492877659589687262143678704072261075447521536931346781151984750156172082572768507309449929856831165433297493398159032948246359540017177497204940380987725831138716234768042914724063835531054465288554450610585972437876825857550748603215982853614754858278721656171901668630433210717160988313038219483341101413057846852261946851454989007597214272483007627933086503756344751271560349012118378996531934680031282423142545136369219212339752251127533523213168998623331568849523494527894858596522313129626361551605070101885261745643863691653643133344762118748206171149330005018850787206624854027752690718296815130804134305452670880417599257347437057153542677077337790917121584358229814042408859233302500355920819444084995928046016274255511028835785205307956795780834773959225874241491205841933281455364301083097623278739007209369096032231870734618376406916128066918824868157723700093147708072674717636476507782862586426666509043561230985289654033103225145423276330710003779892094748857417679102609159905484299773342173050132709528656021370143529278303107388809145601968017953631130409608317775407049061784352422483260990117798752297967319034792216456932624059605530463180692466156900665451622801363778034249586114614942708276970892771170076418155353029761215375729626856909288561296290326742947821635367871477925154807680165853832792836691611265882828434779300884261621185210022301621265108933390727860191459522068511881540980907112719163058538842376733957992418346622166263982373157999302956620231455232255419199831719911785670906835729693533276799293070473501246483117063774715653120888079048422104322447270723945574645638395504150910193864441138834021210173234455599281445394770312824422334178652936886187248243352701951527563653378995415036184998401862760186927415923960494278276825390698590970512378369980946609277304812062595642352919154142105050294382442425367503731955648478996890095411081506093718682324131865469090885787428360526213752898501335321930392961592934930982844524451054285548987786888456501584347458420515895801693163735588604055801341458615821042356988524039564909716811323984754197520950134099027918559766706853558875209600957953775062343152338035678397532440137295837594061918794649656108807352185013918155344384338989940490237)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [22138362843415642257923,309521316436785116633446917,75531973569515985236720811792326989608534520056041836064324103,162185288837445656713812928911064578568,309521316436767524447402506,37782318842584285461005,19798008888867769306870518056892944,222464489172058329090505235,23319386809697280735767,199403428320199063127691767111513946649,34978719988140865665562,20771406049994920456817099624200734,166833448448441753461715264958628805151,1344880329785986640418701525711879939439136,309521906696472109850933796,3801394362704542245,20284628258196744309849920029571624,18287972338494912748182897054158782634474945065,20284608451149031329361088131971627,170159277251727013371112424793306872367,811315582583433294715742813342109763811889,27747218013295130458676,68698784440104404431150799278816594032569206356533,229723062540843293210851896,208704130097789157430266672238529428026,26418584129381019335228,143572851294895023707945573820360571455,170160656782403490482611189653387393603,309521907741384206396111428,229719371822828707705010760,2436488465935465547409900452427,748379094425418990931006274633584034013596848262920780,206040644009171758631092168449699134030,309521906732505310017305169,309521021180690185688595028,35126222004113118542421,1763032157831928708369808112218,1227285049213528019626406442711705702065825750274882139,208707051695702983958129855255788042844,25238154653643356682846,1677069032714096548783299598226756409571936,34977260678922401593953,32025709556336937319010,267202861029015902468356707,297422908439403283810564709,4365041225465627128369691169068469801201823093984097909352,309521907741423790693759594,302808596964820928731979327183457628972485339383497508476500753004,29371276393953983971758818305948270,3981454772835826287,19148783571140663598300402392414834,163514516952075234504828303810550348406,255111390304446878120163961,19797810801536521937337894925253243,10705577398238790850778677167023327891911260796,75731590048247416401260574475402880833618605021440368989485709,35421658194631855848079,516738853216630149479214065303379966975443926267197977575161674393,90256111996696810719640282847127949759386259208858,20771604154251719831275347082099356,2416744287382799546939723791008,2436495720376169354037059402405,154208622293269348842152407516241115824,2436546495260070698146782132916,490433462778549,490433462647478,420058275625655,525617834212024,525617834343097,3070244848421623517908958919355,268414002007379775994018492,2436561002960453925088301562624,2436561008569111050928561928961,2436561006207351190410150886146,769323141899578900614677160719923001292021170906774435,138853628841654126432736118168084929226944191314891,166173459602575275924135525725901568974,5709682307677880567197686463136536507366423508,1904751848412074272613324957528507699362744767336312130703955278024777200789240811,401538869496790080920015091472956908121797520178776197349600312304,7343335524052487621277928944650845667993445114036365889746606170220858521266522045567627642715130,46773717426390891208232950340692128589045100755967]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 413443442771620315722288562705194165425553257908011865898763495170094674532261110906326695740648746312612355095875721794579093232849295405777696362730615423036833571899432613041027364558894622612563253577628409463315649359652989782335369080693088255487492120375228547491027811396241285508853202225811788865357670125890580602810815452839684300932301338747057084054715180684933273761472818120246107316580261315280465922289601685863767793693835029342723605684369529235487994499148386125557320010443771709698743619844438295635391049287479521698857601251506127903280785734738469355067008637484840631531882866595790311473921001779159608998764808708853634792550005366344903640945420438376568445212742443431336977995410771162360799883639429095294370343502787952058542507350504186470060647469775680738158184859303321310548884889702125105189002166645532530018705069858778505198944123964193292681207293448306959404971942349472735790012861200988166797748358007678206413162850825460658993839030783159847859101106765468741418476959711833949251643700332430668226060886415397091174329265762436410270494109191822506307614436656752870113104199012053705039774580119653499694817418336216408585026199558222911715127963957325955048341537658176959493640156540931474220590135059458258854084211678378625529593142836422512991391641314641023002040483645403357775443779737153630850738133911893943964825426149377171032935706117986950073347870677454493647185127951493243701484920664722928654142121772494428664910624570341136247883934184175682434987975910380499073360425188191085592582244506177287748463050786828514370391288491073787051709811379559258120717033436068771972411385924130599092619022729594302389097620263891649769855730191126671134382217286540228599030870425899198748828410942258115959977615473862001867467014413582469365361734689186457759822966483401703837757966109274592182939914394191107773050436406876840916644436318697668111859988929842565276503367273858933962720588002154646292496594059098710997046548340671894542236333226884626362115828995131634289919184030444788133791312259964211991785714057953650814362407492493936207086739833627380508242056617716049684964169630423579169916910213956836352187982911215688065291627840545701637507090286175331410222981135142936060826304686751207749641038030465390069326452838057427445993733362729311268725440666077823057491520876527629775015584982736494510266234500314864712407655473991589318403565112951096731731823928672719139925643518024762997033266646982263847283815495429029342713103169253340887070123553675748226429011182049481917006691550743932504741163861148094294015837430054881562800374592598912027915470629661951440053444429721127438815178142936523865663301058308864678050993360305428703511292466519967730862739308258910197294875147657703185267991168406359978199515592378496958906796423203097625333857253340031023535342812490416544352010480837971522427261637285956404348702458369920278280199437772543808490641754746009184749936836051148009230230974880711632087953354066176036854614021009556248078272940570964880813036758285125162628169209342)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [30830530399284500837751455720815668,411420737256042635244915143425039516925657148664113324435850214458,748369230270485459867223516515892434164279215033072703,17710874126709763062860,102286081101,3773381488715303467134850055246,696981374102783336587683127520878750481487,19797969277204364354459691942296656,3763492480381408725489834441811,2416744280889203348413743512662,295012140674153098612194391,295009779274642124650593368,3367337155829680722554127006810,3773381488715285452721039752283,85080734143377154059456550792464055389,10385851606818608204597589185870944,297422908439403292668935266,215212115278336835681139814,3525939765605271714498201566314,46773449817457148660468579454327747244654714469484,6646139360176006447059373920373072646038797431,5709649635920062122052916833288008583154547901,658847813743574397842858034550433634729246,2416686261895963906239368543555,116243086660,11463808147600849536521049737882836698546486608,25962752021863695295038100595457361,18301169937069542587735,3109852876785534289533557620056,3169355006441117672391949958489,3733781919438559598892255460700,769323143772993964397422536385421408061868401169972602,3763492480381300652298286808444,91714937419377320236682081964052944846032863214982,25070326071839013749163142216170895,3763492480381300652289695858075,769323141899606140484643847818784215366843601156750749,255107700018984580598349214,6302295182096353457696462072439923736701206356399011839444,736405743778259486780535860388033360075317884466511327,41965610704619871285602817869372886729523317192171772492298316825364446697,2436534406887480372791766531564,411420736520348981139897060320863871351041604385473096440225906170,4100204916478988746560422624763,3367348040441701879324831825405,4129919104641496128662692347391]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3432575154918524435848020066648487053894778151652461339511320459692202499542863551181566070647165791465573913544429139320954327459178069263484377385070114404745877120460916757494776094780545080901780822953926023371749783658419777602031734304695307894421150629104320775999432089276745711535935234722403466861732902581451406270237358514534076120462577811598074125245536242471182142578373690618439897147144717282146029592295362178484000114082952069213049925737764279749088231924145962411853037734256369111090297996409598185012902947728159327789987963076351424092532282129715434324339348035023608466897150486924878017494910365555827085562632475995217359364857420270024017187296851121350124541010022890340856803652772974551132684733061359629409382131516391632039964760068761473505797761855207759559233966273602993538110788664292082992164376024229328727454919386536788255245079927862980807615098663791536277201303947489809871236371885479621188644304717318773959060000566695044304424577314277755712728133984775819056749870842693121365099840090838788690557473443411191600169071206366804737719819076894124814822065818684342813425748841114733808887614094434437741612043567893075387585424943906629415730226103607149977643186273488113528907061460638884465876518094563430560048537231218321228960752594246762863109207513911062428312741876177241112368719855501320434005642427712420321611884936924247558998224362155631443100934543555465014132911578030658354407488533627819358768495758449111196958998611316135344024374339406224533803050341398548006645080127734439422481208121000428517419076062223944093555681547580768070429422506214721453176459106172950813695298517716966436135506557305610494831050895821441355409191872998588897203626514992863355743736446568190182629887840573742998621207253079797867397314280057248150241910337036924173862661495187488900681840326048350982741969955615774961867404038358979399022064186308318849588280089776778602774629770987004277274732759747591263105841914863033059362178179274197916641706346825416242486785545017725626777276840359651973659545245207882042705141307946647396822618657579328354125242403586802432107678434011495655339400084537275340924713882978000579365488386262214168792757482800679604555493495859193602197625707865205437129900993621061939941263028492015283513971418480741493341859260914131358873991108578375045579937606782011144498096638864745277107958460311702428576979042570832677652203508417181222669653935880679157484384943734145858990617554224202951362950446364580938547486042798715374442608260276820874235620670581883648783369196219180826655105149851753358683960769750410946098458411223266490892444533040614620229833040463932114227969123751284473558689364659764107339591378748233472312965435800923910946933737587484735884892390394625822939887898311137996324048558651205990286463355975795061270733566088352019646318393420363568545628773483208862008686893762722609726442439008511145)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [295012141214655422101896746,696982701139773766083240795614906877460011,78433863403456934176259075675624455726,115168034351,31141526850896518725168,5709682305019424793512555776787413884755131962,302263924560206647998692924,85080490744589824357909921782606413373,2436457025451485512928756678216,2436495720376169389249349238368,10304702133550994691155538368675430,3675383750540508775,2198847504445356001016184389226,31140392033962993270379,19959772941321579456597678852161179,811318243473660703065553964796643552181916,85080409585220290722954982036606336673,455773889440793453876887241,3060342538067312797528396545746,2436561007091750057628170206931,302266286427966640489873148,153468823522890191405473844596498964266445067337475,13738587661523051016015466404740540512679313157,1399390643017681828188604704287420230582025,6032575989194845413005499698693159837480582224115976290088,245926570768699079800233787977258057516,2535603468217977900343582736173,37782823236945384193838,939895361583742079774142494009853846072929520977231717,84369764954120109480470243073372226444041361513987202505162686,411421338116642846220183665553125407374296136517416916082223923158,73116221669571376234639780162105458651,5442024358654124405543910168389030275242573789,24849198767891573284276015053918285879564380524585421027095005266648678385,3060328028448395935792596402162,34677824932519848961728490926901505740328710643178694027883643634673696767]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 224119307316956632661775013130686401083018148353575631386181550043266489400352537408757111501685445281211420585363708097589733563331812265813032759387002538054757176918085642802268732252490080703464603385840470087723563477918722185336814313227587142001241842476202861120813617137498116799332173019635412899040741037536813896475234311631964448896105422135466220614714726525059357034363442705073814879183451525414871664897889413375075308858025969993565119455612728857358191361308597212550609253800183848313125617172976410413382839255025464336237528716922447300666437973119406725460535372244544801023663916360005867606254710433971154818634333873334329866363178496605444587233084098028653729897173558798614275988733785168033432966598445224721157280887643695573703626034097708012969376956841666993895979661644118175571638712177178719142485589099607027202418415342174494433751344000194372508544448918197461558572357663295982033104143611359703960148558684883316403097934158980187920175729065706115868890231653314541925499541832970414022018500106218721221743931451679561514284488526063529650581564143209929944392985717812641764836787237548914995057002869435405158781603349313370650370855378209636480745896395261083537508769499090978097473318590448103537264703912676450838294645877792818432979636573522963213074295320147549484606572278102407623885455891432122134064071162299419129337079905961425296772141171719220285083357298765059328379352571182182407684496470553298482180694781980540682421691219488113860845709236232427751437353456901236772763409011822011930733524040614110226263619770300680901693464400801570946763061955981098352071843743684164481818603495693055791712448602926314280883667939224812374338962454808198459812138290279210771897879148062085387516992012520477213691640925440990442996874992165093084622921268187372357437842277756185132314366144875777306065168845483550928778125012573825790853101201551477299301769181198120231919947912275875920732503873971134972622711170430419719431831860833197827499892221975295556330116357227247874308290124574618805536713720707578261809033798295187536236006016422409503877704351277203115359964566855579138906806476553114777684505480685934850460457717934644584586026726191402240707729825628673057174313839708642293235017210971235784209399634498252104330844742921943807955285186597308960002071226457651626579479714499623521708214349866765502579622677029774663941986856811090778363611302315687536822845696126776569691024165433753945202579191485855223588686362692403277682162979866109490269819855199499012523163142310292717825410370450806428744885995700931315106030943948459428329566379707642990638270754712525187482272414650270451398480204936522354526597382841110129146430885445135913512711400869094573679235535221715273967500816749060480581297448350090265982825568637957071355490471834881614894857535708459319126527411805785588135325045108755715973831065981)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3675370541366034445,37783021606457233391646,2476148492572659843178085302385,664309614093431903036346816948395831869555,3080142324107835400043544264885,36452928226402851602614,2416744296533735676379334590648,30992779772592809460152083490488505,1257207467468382559425685451528015241314309182550098394,37782823377703542735324,37783453952021460959710,252563461612305571216774341843488752095,111412494816,84414659633743161154322140174488388065,298640689741153552856924642,19797969284462345914264404980548067,10142066510860137600106537113403881,10480709109403172948634402542045959392022196017274196466462451560724172350866451877513416223277567]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 13782257695616743520045167707001610228907273277132718713468799740634095176840835304144852564447791889463494853018014560868044937064018121077208296724455700441470471068006385217673859703638156674218507343518993845328987394729437773871047055829633958704278335399933903240625673346623155920530029592273560143304778126289466162122132845427473783807333869493183973372449415547505578957440621153230056870674937320379518999487712503129545231885740480547747695487654014220373839749857988854462559279667993409990624246297253491239272255539613115362802959502485837037504938557471269018422057388287299370526183552406188711356907212392877726210307232137070419939420849023697013761244731016553470390343361390829080203554406144828661864591107056544351180396247819470868374020936077222185170035115567182678084501784796781917379254837160343231428846631710157714246862345815628392693536622846693672914411355664845625789943093059983612915474861191187630592084754033547691092398324228555409954141147068942253802383672321414665063874676196275569762264659610113521366641348521899888705697171213513609422081032005302642858002269194710454750604157516956949994218856828532221674327737010937273649364264131532259195184831044226453465741591971029671196641607071698146090166958929866620080311084512369052914220480526520912559112885320223342800362136767528991218223434279169341502913660234535760454288050301724633174382542349904981728649446046037716960349583964882697654228961252536053194641938093188572096887627829929915662599787243582279302759364449637336873792086268416433626379387983625505066609512337275312951857004980836416485239010976095768128150774116718373501198278468532739890911874805426511925299314128459047654313309165017975745040447180265935383437146239324040121095922780842672557417578790905684711263950817596946234898260316835866220718158961535686042103339905117652611051029355477224944644758856041877974081249713448074264355339669635000464106548865451113490138401073486173555244569823540436377808187274785221737175919669425297461945562539103896281971605368068370738687093900412720131091918068716882050170892943955667103535678977128622351763807820981780263782343719672962677946492518345845220590084193636136278498841731105919162724435093458335112018781228963223817546677851589923009142974107674631151499297544161860428633148066502268105817926589342078402672148812391002904804919970799029810626397532946499536678889065559113295949060018649016769354585475441650041803063028549680300225351088841162543630257729037446929152138715375836407734190376849013592950600856383770138590120150994570724189817432611014217846656008954285986016310485021945100468706196556925492719034657704602214835979237451764751880922948326122981166295670532525089946476721041530461136034315732607422423831300517895043880106555589531829861553743375329168435486148837625772193429224841332212700212217444727057984185525)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1257207464479952031068586000514845325332403130538574490,35420937537307482047131,11195785405244956250344437389863204956591276701,3535696996449567440354935980702,25962128096456232308585561372672697,939942498401487954614139609847042979626767918711096041,154925819843454485548718666899851522926246138299263,162184071833438651110977222429020668803,401540879542614068965632473384550279116832544133284751550438097862,153467708066399729803554109557150380037450062808014,642530211029607760399231307950915949741008,28188912916191250203601,4521886730267902931,25152634223129637641771060069974997,3070196483124697587720091648983,1251185345600569497111992549877267114160258589571761120,24015403058947364315243420790768610,2297546659496040255056681772731832751796880210628745160908306531232702381243024383]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 277198291760373725875195053520492505447354185904043405898459331467880068481493563909537971156715702270105109420736175199894740531151939818629660329937796845395718811527642709874765683328245943894279774596456012438741199974844320419602208383975359573408037264312811426153277142470617646205944083463370854270629743366578109086549905799338012936322490787807066806618265434053721478161755150772673932272154506843002379865338103406423564111942769470995163294855558215977000027015404322358544653786524093429236221619134188538124403176276345522345742226809154480431778932589652144246605735023660559360061319185621288945197271814026539338110056755844302500219418187248544538747989860370079901146991354524709014713760778012975788173218447595507296217259679258031615892170120183103883764346701952228941321266296158717381988139190433904601899128029707238073540007235616190864760377073098462599608530160361363551287234527719279879730921647899820674531431804144607585152760884319640381739250819327169187881728947032596101543530846293946795401351073890064007281805274917557032985865551771241659695876192981100967785103735494299911458129432686713654265910646934431755003095413401616999101424620126189487474254297288164728028912796160030590931572447371293178046832600453139265618556353509338018479647705783866316867614625914887070288068209829426882438328322237971335496399151700425691732934938643179683925599078007780980220505854912902727879488282126138694133185024985452746815288179905027630195387863692829801879183188226736142581772962431390459887743987378996081118819147033071786210140051759512726078381096782975668571469199227925496143601600256283856102637696586479227832004727394875370092133048086063583052657641434854246041581066739894183816891396244217363840998617492755400607115240087407991825121592576120886418918985589036707610831232677484577336411299422059144159236050292488384967243025560725917971744500754070510048361409217287306701276719530811292404474888179398668719823115668891546397089383118848817071101177708377069099015126487210370770824539904391340887791164728210913032086997678264997564464320316338490350639197864130484411831169155272182426942240764518858120121502354707807676505213729536199468600331997401819960849331555867550550314587574982072473034650731397526318935330464703934502750789010714779461134585498447423530294409104747452843286365102255794544197754786722569180434781653969703486100060580950327365225367446078741164157617331853347310541636061677839284220608888782728275906983469241780844841097522186786422402190979123004480357156955822865610190803673406920730975331952080080614503658296773090866193161234955785617679222659066718217754548987336016951501160969168181497108819675143053148200421368437969841354616751367574587299923336511953387158138123760541524036376344686710910525434432582877594096)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [24989404378336049416796292697998398,21990086371065000117311,24989077512599129068293972283933830,280458814902513877818093726277788884530982728918066591405081963849505617921173,223668987070390785832371350,10036146654923392167202121940662973577145795787,16771499890906812670781910516977536929015547134,1107561027960061335764775688185915369264844852772291843,691534195585051395920208090474817745044793,25151356629110853625134670737818951,3603317360408905032,10036146654921363846979743893631130677023786320,691534194773755014191992912700005749146963,32911783980340043760980,8344616134675564038960557855785606075865716245941087951834606356200622581912403616075281129719234,50222331313067119153463447153936159907633840479145863060309462,748371056300218140826911897431302531189071849389475313,2416739460830457217862635636210,9817587571283557922953987577660917,421299389005667534474010595322349610926423176286260337832727856637,33913357587559781805196916691027455]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 37853571268374152664438604926690678174113350102978111395446241632484513347265808333391874253335900119471808946873021607134966481177659530168256534424046838879461835114115975896633558163989388308350732818063979772964755614341199437263576294388801146225185122762562658065909709707897809242059522199399025800432477277513123514639474507180095401470160000697516259625453713931093810718442048139613003263852368996385275401525687717247539065688957050348296762536988075238041085270004587755052283244698200405443901245598890430341805151057180113126515788899230489881148331121708090254965622240194721605941907566011351289694218414326905307571787649069284144319165660677347168032925161553631680412343459458541784780546753898015307960528407966821316154364346273989370010005187980233092061748346222301206214420198657199704438556391721825675414929097989490960027274521168697680444448616490277099299774663683505265591463264742909985621848187431793773007555279356631270608464114844521577272870576095648885425260934113621113851228867601972482229097734458388641607421223000086718969537039988160336477603568731800356219235000774799486305872656560393715305419318098629567564433559719725656503395680028581973475709417408595273894561309997390888716430552233033755280456255565856252536029466364162123065453067662747975404529618707577115414284114735113903265589380282393627912229413156430624165340665048991595014323993457217620634602611378674746016343099188136995183473155636806227600153742741823910504769084326020117857359088526701794363681953087434360943976115800837787880354733258323732744907129940789579553883739587870064154025919007151493841294283720673518450126613976982216947533027106260701291775140330758532930847330606443196184199854139183054621451882118165452558064561833127006039263409103813662174694797416749163662365613360810864475038900254174192890038475434707447375029042155118247196945869979196349643939905007992104527912562414681833083353131102835373141653331035701345726267765992591949315916532770734630104616912447888220267014940037958723178055172284011392979932400821403344363676288433104986364569074216061663023016624318321817793267658802314411660567181227584513728351498458250096551934039699085272016493384091533187962861047523707769156487711329778652295399274593251310733088702963111430801477356886389516433952694654736460668580259298817476196228177521217903853666553704717172911734314443692015549329920256247608031949382101948216253083519355482195667881380174611635279492335418519093285474812882758922068585111657169570631202343922788134780136316794339295726290470581074697365782999690574091937408853824596078026912547083303718135378822389986453705062178115625049458656143861579194148349139331842992525836097453524947747190287754890595838860232333396910212137503645317563227164658560162576748066238922451386627453948819514372681710016913354195772733713869137)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [5665053592030575735405916436074568229120198286,25557093993970636277845957253547748,1225115558462080547727019518219339124623079,85080896392779477177739268122187974391,4288371794185216311237523883819,15209772537005820457620535000397490135559128918,82216113380782259022282729918547685511073249544088,673538882216804075025067970431785221474765104661579733,24989077562165678022353925388421078,6032632860973434279742877804982870602331720011224783439860,15879459189946868638652610821632872143796193270,40862490626079436475409431378703644847926104098773484002510976469711996925,25151445798274071983428105694660607]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 8950342368122766193081854530956334624991564509791840474612733098681392629403674212777400821090715489466791071089686769967178800850327629013236459243333014680923428516677443683268405889268754881075983279597805245455158403225593296672775735237941364586390821457008595012624370983790952354145627047637193494689135036301933106933790950619717265304031326304815723408777315121786982119537074424276442010845774096315909391283493145240490670305624331742739557849705308878401964125799063362508252152354577711119357578127774057709695684136029893052594534273889724129610907206462365866757052318881488289174449681442226840017735227295630345857033487872522598832365354525706372502029758954467257450841488429315639754110338611823053384711975039650042789009926919136595884048812328904038489726364355101481945263959181951248375399519731345614382745382301757031662912733083253885030137968742345409144378019811792878344090747247724295135518352222178866668779934108875097254179444467963742746599138669157532347163904127740650058813620277623526670447862354733723470830580033598202401394561861632961171996903070335736948324812315870852456858942840227647788838741310756954983933920771899126972320971831605209163444614511097693722806403362769594285241193434863848370731378134526286843070207485925049091859694243866890388951318345269688729334494447983680085887647382322695074166291142512301314234728658919538499568935890727116551581057670793205721548221804895816946032886039376171195409879333055303415719695569915161313809482729553818841074640397429916644239447943935249024605580343399998106651692269049327878967114276925202331699500783701781306731864943801149079473848344691561287094984412966041259429477261329011988849006382258946337092537742875656537482976537770668746851990677479533751568030207974514932519538840973883705711076099893214894525234442989719422386457052002105660747190595921115787987883348012222875296086299792483456490315118513637521336172594387072346192591302047265740904819758254733737700896261750174618981813824518573159791106171095294780157689094374592323590219798432092532657391762691739506872917534957378989301445924871822391381562090057235014226999596578885781794311038819627677305201285205313659916748030656466258307771992483788114692423290832315093166867932468412391599450392782932889502759627793568058209588082187443732380691758474023433208483943931268828551962726743339221252615884848692389490824091054960713543180453253501728415515488627071294213217834008810996516523703750806160907164000245219570625451065477213429747393076716464541433044922683834559561716472972818528324862959859842893093200395563424293554718997493671437064866709146963434815229106452421002167780700810946489909567419013119045941554592830393787750555585543864620567513819054755546643587104087305904074502491639077692864730901518092668)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3070293205454354057680053291065,204716446090554824335734508443698776122,2416744297419719823872677398587,2416739445923920648079997683775,37782931477288739358785,20771386281640802985644625467656262,93546007354588080982933212703584788934342948997200,3733769819996553682239638685777,80427705803212490794168719457880066131,238182738796581351285213268,162184639800244037890757035745642694744,3033258956220364024004371912233982396916154552249164833175729265789021,1225115556109241771690545795622080001001566,10142403232972954561449865727887458,3060342538067312797524101580899,297429992853818712708565092,17039108837282380971061574783131665621480360038,11151597714823935910592415369205791670125119593,153463247770352723202382241422094245039581254469743,2377073388531291331207519062134,82216113408004848619594310247294757233563037255837,3050435381234500951661737724143,309521316905196859664517360,23319477068608146688241,2297839179764705720685615663563,459410555597603895490005452,10036146635646908841280585939844930825079278037,30506398122813768730704140727699927,10036146635646908841280585940205220994829175256,10036146635646908841286631012097209503769872875,673529384017431404657877877540474306222941478811781614,1951195414073269722978795080175,1667577984220807501030421355516537608609586601127703833875841150481686722117552639]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2693800653067892118677140643104926039703013472312365563119864890935846304837320135197231525549434647756670927775892680338054905389035249327450490904960815480942438872408746583171152553090971642982095146074170556395431005847752753643446777510303840883983382179250080271202348505268562140430225444471333410724470678013409718309338228578795181560297657966833244268949776458232861008693285734408198492332145529827834466434561147830248384685639344233356298558811643568572202570367392441255618465275571382275148891827694035811730009447271181241868836894102518898213524612944885476824116749296689018664883922805479009900677224610617004282106739318693962009547744501717845194413561520510175219751132854389854247647194503707560197750376808863428269471891750183398112694368506369704255745308641416459392028419627255879080578534922641345393195778171141820107752213481751626024063978631021250238821379667742348648851516777862976423557580578539438954918745825080614396942014030330904142662606412955640354089071611384726839715258405563166311795781069844634430757196241404497326058256870317752036072635852116353881864465217992862854042862876869787216745604694383998386143712724379827452708860044488583724757463516160356038145820392261730228971241930464803150850875418992276177141778548234499119492730332707961937380979988448999589316323302565328523236366304867001376053673087204600479326904465315949652811359467562852101435720348834543439103950077623544550814454771229617570575317886528887588903014606754067895598378374258201566833732063277063569828453196896354211645027233053142510399433621109885710821939535998016568716146354377880935776243426080838536022238818825034731941630831733855000718930335189798094776248456218759090349983263233573445422132883982928455026266934406435137171644688124575930759598300474242618442778264477429561409925275375021912824245223560976590774907258499056115844798428423213447768799683234438333427751793809001775108581755123063434408284364128551422939145542552499802879466421565977637528721003106827842818340110915798070547574199077051262323877053791596035480093904611019059876851901556352623322067668712256490534865229208301342381619499271018569787946427447496029240585343560008034139669294761959146426061460111362766528463082902648186356241318855860268477986942929728706860676237637617288473481259335011805711635399262013289457101907296064084756320637987510359349266229582984145790510131582402416190352569155656684742431716787164326539245192546073124879058468427210419553238083606611822052384542181740273803129169012446720913885013935164952767404750815460011520774405951468211250882142502449408171632657763851205902272912927725512359192219793488325200186271142205237610724036597112242100200568513642532084639386529267795491321162524446365166373528117837430538318530208554028357860473446377891070386102055109079279007815295955371362642330875180954608490991305762095447991724686943671006617883117148)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [309516889110017669915691542,2436554958774456262798872365591,10142403232972954723581644893735531,2377073388531435446395594918555,149550238782866427208318527989345077989,3169280052597579701017019173606,5397422868256738620907394854782036657358719733,44581197350565778476273291909685739966241599867638,3050435385071477768792365124343,3060328026086924428792954505977,309521316905056104458373882,24990355139255811107475573187595006,696982701139773766083240795614906877463296,5709649635920062122046871318620105915516635906,152735128668303742343692215488030915351983187249943,37782246776193080773400,3070244840600149985260215159577,1203323530166581819019400386885020149402406,37782354875779351005991,10250096494508445854449330358128078687323424618133685226298,2535592586410618467304263207793,152732541553180992604643271181354560912524445436788,5575845126176641799126768984643506783912676216,5634874059327500543537383535198076436536150901673084612743102911368067,27167835061106529758533760062574943695219755047017920304149367846932892582,5885489336131610768094205011862293852637620867210704505770,19798008888863045823490538482322358,3451284587703412460704357296192230229877437243965456572893698108345275,16455488933047980147712772029045536584803341833030387007026352045824068546,309521316436694950237522892,9318680482376618769020944998720859346758528737710114261967,661554934166072781232173650455892806941318025434811360,83086567334034467470168429595183434722,5068772776195227370709612846114779000259893410551888610444712185089003,44395317322198975166248117642355185978651506881502302505454586,85080734143412217483360249268320095228,3773381491076774974134493006846,28272114476593019964487405694284944323840327644723617634373130965004241919]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2572661523960298464254817291370722632311405898735818126291671109777820252709545313278861117646478258510634545544484728218247639049796426827015646908098441197447992894557420717790041154700780107916520711427030105620359779271851214081498155497130417761235639915464307359255603375345481743310365528879781600593130254178095121670653813278971970903332027869253762447358658969234093180345981723055987162977930856552285607427835451233571860213558801820228963219943023771913715614832701857228210671863887628567887592643407580561318644221539215919243058887745248482326541944992325863178704459769831407698580895832867465389049051212295223052842761028770522542524434682758938366341021208172435632246283966859273298310328121544528109179341070192681717172352310133412623792696525910956271045241875903452423677519381568750943623579680640302536401035683019296893801091556358351404492896088508653643586404254734643297383999218809132496166323855718436403765762762765888703337960014537304605094856939843346106260177485423938829912439845429980344334685516641348842051077987926918832320317011304583869177373938486941329769692080072791902805158989331717358052059611868299947548738104361769176935055883349160572717447236983537136414524527583444674882808311386670443654122477517059546418453707494794961763607865303533347584628388132269907811970622890836422151617942982937147397721313491812080849220875204496321952953176419584300577027791097783687073983915056763894770066795658570112671368949998261441471151964076652632006281438077184917617660436783647932181009715345772034925298794779263398109997959599422505066018542782702718889132940423654464976359246357431745972984355237744474880475783010784238773390939207817952656379591296825928794410921510734799026710869893990827179157843721078061924713103285223877775629683002398683551008639514383286805877959222729654523511506555677181415202910664661123504745837952558710314488497936354945717214832810899508651890124493439542984418245996450604233645763651599516764043729087832453250936648957737309366221398742876376445411083412661853945850783975267267946937484435283741070736612931143885160412848712671866526420873306658601080365086833133256077010941120174834161305260938615166163190348044808572163114620885189640256988663631468121187281654429515137640654757671920748110232561887780617140993891083243556303897973094480728275257569704187472876967634890286256414041088000111582916358119732967711491778877833380698597153045863710338314368961437922030430815360807518742229778350231431240788605936004437535717351338986697172695081018696503735725314267496026780969344108993833794124318912865947015547684325002315484998397481861832191034781140885541725738203901371976302135991154208849850100499149496649011136489015995630507254480664447267866821845017240843153694988436786687573370409968037704405377969934825925048247596877555181168108678789307066289428870388548335255847794154419684013991290955827164480869631966900443377320628)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [37782354875778276871187,20771623922597571179288045741722649,5068772776195227370714728101834532838204506845050905976896134231018524,7181662175160535502205451193638861906085989406,170161143708827887200239732258593557535,170161143708827887200401932223318314016,6302067688402831957058489958882896810023294692666351995980,1897358339497230751262198214289900363978080212862130154119975455848439378130816191,11419348279146289680491114768902450343736265926,811314917969435402257806361438579623644359,85080734143412213646149181190763695305,19959772941321579456357981559213364,1881891328335020603547405012278,1881891320659878027793502326071,3653843553673592982057071912463450018048273790156212718921,295012731510395413407616330,661541779402353509204777806527107302249211084877516154,421295772389705979606185881816843311211085822240038342309599530366,661541779670104014370562399064826756397613215778786694,5709671415985549354707040990286425612628938122,138859159981852701501833659164954035536546990312885,661541779402353509204777806527107302051052701273214435,5419350256864079947405539791070063020468259065085479931366,3451261559075666828399777537641255134185828521735917697369449866120684,2416695930350087028162329759214,3451254960384891325143712681097069846744711107169433516291504080866801,388383470845093892541969588646287659979144066833492457223577587194,2535586534991785399587039497727]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 40659050659733291104979176471824390145588042554497193089571456200335195805512453505938084976492419836439714962818354045890945247840810021976944326984583927095386870821477896398154670276381034134307776923938046871941017461663430098119631443237936817855450921684898615571333309238605371374142294983047352585179993319343492945447670172634540522243935556301220181144282443319466741006214704879929905157076026419369665220262157130569889651974639265593045330438027030181577947325340859422731790687450822294230193851822175763948636938174167850613201984286083306705941949761901688710449557633732382489985700654804787730729886824779477305414124025151190834605415877325503142961082037205114411994443138852330956122398105716917049108080517904957644055303459653559974001015151729495121978258668279189534559984395007549349954222532931370846304734829723559740495582571949257933763875236245475015335642230575638346620875051007600212499845020698720543239955982064224939128376798716360299024589056825784785479090835874874021174049001630577690225301066757466976973602490950972668482405065641632275466152704146590051644741062276492879817491829433812460324638080577688248302434569879351742525236132790596853976585929643593812627454026143710047944372394360924554600284708797648547705084831510970149200954330842656303930175398250013308907268232725060478177642634326303465550187713691311574628825168896978234490277324395391204189895596162753838512262551534559588112751760532713977399488392353928540228497936245434714283218809485762401511283214332644461849583869093639382164968999939732114574033627425588434171629959799512193560639276015895122693728016300860847948219095600880329885191538950557883463963992601828433507274322566566884821121295306085396156941814128151012746393402038671916971636983237916875518550272354286386121078754776130487402261595431267170951530339994291491384736419818136527260028925196126396986450219749197402522124329421610042689097441146837999364965768079681701548294911707748073467610123771355844309594995913012653969125693121821698056119347206689094430987198594837226592808172554446230128034639064299577403241420614012469205204330633117756000821285925734988024844209353455697169405955704030676245991040512766045746614839435594675569542388355177037451331517843251741815279398290528385881250353036150912448500666434113726653786841108417456382121200545237060875652275325120397038774772841859441753615992724070235503451246773945181544897119565838172243065956486090734277641088435852697530201213096707142460250578110809169058620562870609778164665876283771447842111618025554544342101930682665122629965246611992554023360537082812268597053597807249728050027756085180211468253968314927511564447395195551017526136931174884570831186407195739894611468652551083506343886718180343178385535645201004971515081007918431133253684268824834871290857095412460850486425161012)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [421286129903093245281343143787190645680866367741263459899633618478,20770663211000237664692967649857074,80754611743451356104098853335828528062612416417391,4089589554484498033,11419321040603603848124106185642203939622637171,2426592200061886076538619448949,421297580194924937872312959612871456067364579358084462720469192311,194659046629931421514092153,6277838121032358253820262913153961748639732690988051648123,45677368190949369993752153367073519962155180805758,285327154935450905557094017,1017727266439542524530970463217936634442162003376000644,1393922861709602211814303167871899021364869,30911660032862813945169569738182280,2367171069615529478855508905609,231604499224600726851144887677558075687207260817155589644224381694641932357273,22828167891958691968334671667635949695453787783483733258062214672511249633339641876128,3763624253738522702411986783905,154205701358856307108271455250190454509,3653831575936567408372183473190597328016169578431444340570,3653831575936567299479167521339369003072055001190518017926,84416120135575130884025257987127824266,3773388737842498116879488208779,3653849544368804401414841430569083976092098268803063795603,2416681425305836529936034582421,208709160125464915728159768217824186263,309513050025372972871339955,114094821300,3653831575936567299479167521339369003072217132976663613372,29370167193632089209687298455031746,46604268639800522338002357536541028920046931637843384822157262,6277853104348170004516112745995377399013792028237757337553,3653852537524157655104017911715621379039722524152911810537,28271561759838131399239304530490335008975143600966329913911147289266540525,315251075075191562160804658675179398609453945005443736056280140541298169101662413583259454046424114938435362299334655]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 59695358561826718724802379836822985623325728137854023752252064932917883381908845763650631120158930909075722764543946552630043967750889150524568815516552579451755352662467938442944787921910148115746711153687581913503319433592123455915199760170470381389156530476038454273494792266906354547655508276606456878977919657893707316344444543358673139275374486508425858132337018821416340386576038472489813784506273571132109242849243004058167034853338704919317977507123367411704376906127142604128785305243118459337598890404263187134781266490227483831452439123610117776051181246950428072755550774630879701029195611845075613219646182498919189896561248415859093342273699236338393335714860630764022564890274889017543406816162219156957329322930850539579046274229669052964200944630555171888887091607072682842555044876911058342050193018669503010953387058480693269317471170270897191663621674692713423936289649477465566849220356944971386837828604749512440129354614587441853954798874568131018009484504670181554294150470341279781286663790595945848792584089214884596389390314068871094179088164323468644067612201792536884527897430662336757253112550355556381988264449713486857983553438991074118452653764959833880512970831906689905586383842168576589196621240906830896289663132969988046838140370842845075479603995952472109095627205356691606126945685718697596277663246430031921238105485707064540579422274205355305263478724844263269107335156088350274551592608973177217112723148414508104013003202560574212937009172593237548969667937242758739265091975671216227340350757896968315277257289409352616424059178517317398180402848000286117261117460388997403472429099331331847171499469016279453106835596158156300683461379496408348798671444189291348538103967584691661943080016522813026887744547610922132840992619726187459592679073152100890717503737140253484873404555667336819197409674063474607321874766324140545031708613147508941543953448149116896781865421480518441562674723269289177030385179307775112432807908604009383348202724215989754690817552107663675569842361341992595746907174347897670053463919161064718730121161851584817655429210404597627934489521486694386892527330084612224343589183469875134443801924592928096822205870662487900807368481758276286710964765474486362940815733071210195182388762359352153438577178446091941094874117130090219298364603595511184735677738886804285979521735673458262940405999274260592192110410962584312712481278098400935823436000904046161308889200071088479823931328462144659156501146924766003832796221008427655414633466799876858605762394933952820541581961824646036567293934304826225082333584760964945526844425756362404793717295234824471998995863059458544997356032756870620241205539122889360112639626550274076115606482469353882441371419171034797625225530910349064905574437535740967006870264364611888879554124649648844432002444992757623021149093961146501592920060918326317270010316989023515253444535121230302516)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [49017397663725133277441418482111798037208657999992576585683002,99037871517773590297284867405674106939,2535598631481681683525235724356,35568889702121206861896,13783009409048811954792283048639733708977262679,37782354875778008731743,4659232471153609792120755462840169961970716553978913411190,54446333288201202444421761055877342821963994681471,50221473052707606506709027519795202450205086356430357204357252,295012731240249820347256965,49017005099412220117898102602114214356354035881981236835831949,3585227905798224174878352134291,696978715322273223973710376501420252352682,421293361124214588698398595591698399201110212685446057245021065406,811318243149102535327345917434779437158644,285340733216375397418684683,19148892462711585267278837415956759,446026555709082568533707767951097893125832357308191111,296214868171344270060179848,303468423089032045108416907,246650828317073000866435468,75529741932710067108127322357865198588528736340247618603897231,2476177510334213595597859082640,29932188285041060112841398907755103445327442542145924160606668,29932359987399726744595941400080637792241375450145238664663532,30505942510100737325512315856802285,2008715152843213737528498092870285782418430609458231664220967053087231]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1940994974312571543218429350394933004355337770783243390146445631821358818934927793244637553540400143865597370674492927836312403930341046205312061050511098191174565541313680023129385019692564418392012526350557337719839109248697393326895088207377811941411214048929673239093558019722685753005015880727062977467716048553492294785785582611668758229309266973143473209868707233058162261413051788686576634459888358136921305957733180672014825402358539250308870509302332944424236940297741715644951762026952118503276654576091399631668522717056768408406339110073664252772367879173521446369458245167537350403762959920175455430944680743446317852346910721935704203532827548377506498977011343159087552124699346010179786941731768153277020175130428774035501348101201668051368362390103066970337132249465348377647587428057500417808424882581522451004874904007391956964996575079527639383543164277985321754904847924795165940005121501220394908557139627674874345396287493878773332844939207464217342466842536152163671151689118131922161603772625046082394349002205360902540679097740138086416043021095985572442552103774056225360283310977849983007021559569471381746227340717598098162498363861829205481119910235619543830423052981219565310384665809966122587464497667029329511855822027246009453479189687563477094323978945399723525322749524001059116187174213915883362634438655949380291804446882554198157328217348614859485915378471438202728891627774408802141793934929642969263439035747262600816173556562993036056347169520804010928638790393023462211616324326060456167308179839291783298809294975008539071652110872282739578397998028204175563802229606825340796138547119385170361941124546839135935615707177975716022070480825796503057784636086834845675803382079108769164877952025201422929247720549526546893527442103824799772551456474061309039157039399360363876351580882264547936901805105728819856864712491433149431408393761487601053115109125342683385899634367789962363577408505982389140214265317616683377520765839270603719138123971602585134141356793807443131536276110118401909693532787080851099023034620872461845551500175810962274237542365592591704463438105107686503625633199046184225917890937234127238266258779915661347543922225632263952424613314457121714268705865711149650269558223089111729632640731970501185592426819705522607415076443438889899107573686506296845983336298787425484178389781789824192781895395290764019301769417645157093648464096411749821208598973462550119757957498021030767001484514157211978478168308294904155664794982183131470270567696222920418863680846344721501395191450762135968974597507187171927184509876822664140877934467388520104809019683565747783185792233219746583236965966982267591534257744468936026704177751505038805661278384182571838978136256387905843512360285220454699893936356846917217973108940176774528478338572244444288013421092724914236798800337394442150657319528227577)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [51425671262829402150910711339986868718357520141929640981484067,1339497626696803880154635852181521191162524,217134464298148175147438724590184085334813204169029355882998895166367168484001,20284826350367532187106053782131537,51426676753537549587320371541497737898794245089380808679773066,85080734083956028188793194526219588496,2416739460830619558569950991304,696978715322273232443127900230069263684554,87698885795242416144930194487690618926517474743245,19797969284457771121734125011751886,811313588741439617341933457631519343301584,3070244843846830987628990223314,625354206648159908496588648075819147968931541233753918255133545449,24351954234409974256621,231611788506802918310834244420935983812011188222335972053778203194085102900208,691536853716722482499812814089187341685752,27610220952691342350712105365301736748895475915744434496162001852162167807]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 97064552333687743978738396557369455727635013319467897020271089669157826332285308010056138507148550648964011710921156034912179919352947013424538378854224108682408109146669572836405062467635735614800373755683423434856207701878516642980731613598722217506871231350118591224761062969698711973915378901209000817940330473421908068961080617497978425759394967194922834724866273278539841666748499534832732998197723480045664755511108423529676885119354049655776885610914836490866028513916466688683574257228558382105681278779097054367206771040934256350173359438809765672234880708716136373872616686132058768426068356690835731375673650264888403396148005463485807615531470976972047756686069635528989730645520132253692489776579625633759672436187264440759533565806113120785567917135486437931598162361946954366254132759863332050870642373586808073836441839886629410751506828804181181182995889534154079248431598591293515919107399546336500331396256918395919367746491845457130280138038854817604792560342665087131671854948076034657802012402230313017508071862738508320850567350362951381426729834892305645334284787054238570987316058278583319143504534716245849296483564995176897919197113524559591071553974809883518695707351173813537889728658503703439617992772429621517285936367755970739348267698420822320834797793502496855805871590893835622311339387018710737120411379583918195458656196175555573661957347866944985359933961996215871228734901147010530197020877907104205820270902147483828949596416577540609219020464773158879113625750014848137891296996073260129470443009290229298020864725099831905910135827134544345778422002511608967959775104197560278558351107511660340829996411720017750532767949980776361826068902036316188653321893301492341404982526606746905849543449902651410606753868098166293462267105132182531310313414134937579438556083944358264835122328277920114532209723763258117698747587976196841546338151707029389352732442013827944623543788563680828738866726410588715249142617427166241705367352998127078030685201984196269205596652456443102881964697635403046106973248255006567579668991193987380598334573289694306866640303631157656486954280279346558721129357674111379461224642869527938361219424981239447151849042370425544118931487118201725206261452396413059348552843966015283247712270977681119530064801533606745358273067133289304335644404842767629991595747496232090430602270328509984473327518541975399820130826701581905116541533036433418352049383696853216167345016165614549986077209090946067325095228032820826168070816301864389713864033699485414233119434277355542506970487122259976039143673353237384739060654166294104619090907347179754841391614054155408569796333449145622986641754762933391770705338512207660162869630154824364945676282465301125924920570160190790268659866231214778225679198809154543370797599510603075142442925634167116105757382896503956390396)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [127329927430045962176925011157364266671427488205371790282616681494974616102831559986304006,10385831797360127242582434807993355,20284747107692889311801239791916046,80757064977889633922426546141751354520337285829647,769328622530751578546913838229408058887060282342822931,86602893121250993141985683382333165554335747068950,79295384934594484303246127759028618513777385329687,87698885544762028005222754939760764583759202669592,10705468509875217886636868022610810550153565209,79295384934577203690244009495198849371283313710106,85141569889865727327090257758974585922547855840283,5811872660121573813903253898286045960199235601156272837663,401551325669696851689578226654825191242689749709624604542301557792,49016514826561898649215857293634891761613281125618093445272610,48212751625151664325743513452383299691231797777373325031298086,6277664515830018448228693023701540154468198901821991605287,6277664515829215621401545921268444868610383560807776310312,9946992691403427956511719780638875037348058153,5542090594148505262725240006052589065958584255396193424429,7181700286785630647313359091594894264125674542,6130640734379117517302399963738809986528170451454628123695,49017495719494505868277061932989423296111172702435558424499248,36963940059182242276852931255281147448050652440645455016023102,29932310869715628588436562490780394847675038634920313323574376,6130532961784515094954085135630011965085884750517387449454,3451278005685256768599262446904702717150882596344991370303920510260341,751368231942918156574290281234334766168064424138134686,1361292982524630194153811987910175198172322,6646324495054017876911257026479643781554427043,6646324496383245872696172899383450841834771620,6646324492394912848234108427218463348952585381,6646324492393614774019474720311330724870280358,11463394348956551723828990807858406984118097063,8252087019764458791887322192372217920740938920,8252087019764458791887322192732508090490868905,8252087019764458791887322192516335308377085098,11463895259886781296773741433674327740149322923,8252087019764458791887322192768536887509832876,446454606189741,93912185367522056500575729568053160036635136414898,93912185367523385728571514483926063843695416759479,27156814204506832852152,22138362966560944575673,23319386932842583446714,37782318842579989976254,37783183533708445111487,553788186685220698851050843369608979987333216956372160,553788186685220698851050843369610751036896079218922689,29961115688649226376386,37782823236932497724611,37044484954483575248068,454574999821000794426856645,5885441450033184567866650728697741785711449729374358525127,5885369595302464366998839373857497324875717740126243050700,3723878398533656423386828166349,432814187241785500032521422,411053227052551430178755791,411052636774753270959330512,461828554846783757162075345,297429992097044644074673367,6056916302581568427997306287042411139916911084874794718427,459410703171490512589706460,295012730393408147817813213,3070196483567419445489120892126,222468621837166408423986399,5885489346362122229410525439288087681651602004802232308961,309508622806799680625988834,295004169302566346658436323,295012730969827117337171175,6277652541015148612011001041205344581650676844463834027240,374785747035486605189797098,766337660232949508879156263257020041582075205552887020,295006827435313357928191213,430396040454651061793346798,2297882708473485950775833810159,1257819624170995367112986547440,3763492480381300652287548380401,3367377055251668440787756963058,2248334870768829328350443394291,3585227903141820966272092263668,3783298312083885018863823181045,3050435385071423718998961738998,10385792165138046732327299279279351,1267804149599607110458292786424,3585360887933835934052590146809,2248328834404449144540293813498,3050406367162404153156858860795,49417856973862449814365221163575561030881006869285660477281532,3050580461334937879327292577021,3585225485732975656774856529150,9412097807730112050459514831000831,24341238808618049698204561414706432,30830896833163349490908916144690433,20284846164659648968971856384972035,19797929663115727281586552215065860,84416120105892372283584253660419347717,245205893016832445961328948058411823132096718039229666432451007750,84414659633743162039783881108589171975,170161143728649434052584973925286040844,696982701139773766083240795608309807699213,85080409585228760140478706284349248782,664309613363294855772438741512761229235471,5575850609245694561698136528190170769770599696,91353665804502619612698183168443900652617800275217,13738544102721141316718670392890527277299356946,811296308128199808545489021502134208615700,811296308128199808545488877386946132759830,6646139356186212831604646064379672816985756952,17039108837282381347396556389648739557519086873,152339707526094039401911583,5885489316034714429393402064814437257740397545385811170594,29932359987406304081859536187818994863158790072985714655417645,4139818997736120915357194605870,4199240119621819168552352568623,4278468282136083506145896518960,111410468145,116242306354,104432129331,104433440052,766339488046578434292933325534944040973280027404588342,31878135707108065432888,26270433493932590257465,532836098275813576277802323567132704773188224663082299,18595290918178687571260,280504144097781209816552768,1125480859335222871217788846147118696836554269811201346,459410703171490503998756163,372364058473490014717531461,459410555597559907776648519,84415795359503344080913024281377494344,285340734099217268121163082,25476578381077777736302817000904011,942898382875950796959790153773663204511531703106196813,54446511835725574106729705349689316653474404521294,1267801729533547841065360971088,84415795062391690023323689557760496978,80427868042682279969279857994205812051,10385831767129455318485248510678357,57828314449995049487958794723474068822,85080409565415668241176032075117286743,9318018915385733466550599189192753306274719371807018636632,811318243473601251719489758502988584605017,2047302232776710531101307436121495648884058,3733781919437893022165328909659,380167636883377421312892628275657880418182471426561372,6130646724343265793240357941379892488103463270304821368158,430396040382586855653430681,421284924699563044193989741004797870965365070905056289977122215366,3595107238298109137855052174791,680645826161727553104714243348733505754569,84416119996945185902975598298391827915,6130631751987690482781359228058021272287791741396560303565,28272869511434284017269269985579166954156377893012857428738348406522435046,50221963681762049515213719210719202328049455248715855493518824,70000267762188212726280306316916404382114933506826434744032196262523243770007083140779779973987620351]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 97678896220301794055014613889475914011313745926393560541245740548999198935496331494191259901216109076964767402167185175276009068922682576886735056580482519512973268118955787926467724834294851661484831622693105110715838837477030179809450885326290978196532111238675280241920646086874602592768526037242033324707559538759586118002642613961721111796503059320232411457962307922854700570346299894972463800417705635844002577326408132051442601878841272096410916825320518217989931618922522047507232013480524995354939151871742120463897408132334483720478335752138210772574216394628676956709784938004528568142062861546836798979959103217219256778586450468919374515090603230148377941866204707892069655407368497143444412492228171926843540022395051918111380462695156436195775623265453764157105027430371904784583581925927748009717056324544390012405433171920046701554698112825138591821829049583499362904719641591811533666708618509736756224885502992799636077780015814127897427572667033999299560519982013211677283906215531230855667863142468425396750762045132414415056681911017880145183037741392380304217779205786738249106145051929177905795111263400482127623874580698779479094578171955564798260983740591014515598747517724571843088557734790825378566453459116383417762792925033058734293863501595641204770851898466115803455648935401115282575996886364124523849094284150071434620842014721381778448189187379236443529306588439608711132521955648007173915500068326312598173504843714505339612805831005528629372984764853127083825676151503625578286891949695588017955512546188688664726046038339690214188959146079782811065692468959393035224336211702658806952384700950793305305209276885038537948855430987886278748131486638851871232122560300693686260475257522048952468852650705479545884430317099162169605747128725825447803288821594156279024349365296785506934473865073567545217418526532813090553126397281592699913961182479020198367066934965786535826642674233779089135433319377226265625116818733954306962374868623836598964912706951975776678537971934779634603030815252895854015481150030161919253152831213369856600489452468502269035189842264624396676082411243606555084684933707902774467518681570886768122188134248579017907389092466139602433822734104474104652139802877129377416013628740654477403036174657202005976158043413862102783988959410150605097346395319296103294249694942422883057092379077598955479934033930974973860624769517965594031543057161907853793736090618293463963741346258595117017821813144801980302498647048133564935589029379108662017422126692374884791778942440569469032224104063212309676789186761246125856006461520244254606583970646022601926482073632400837379667281504074336650226253164809331074452657485175604547126943118336341451371926481302195918625388116096283983207322512468403332297081219163126003381764237619993468943934283051663264104349875935965111937473404339983722376878500620862077606481128882987668490192235451373186178652061797658688415585353449017526369720650448748909321755356985559089508812888528817212533224233329098218415757791316104103372286346253730778262430731872090648120506244708507205740668461526428237901287741887790444562430735558353500055297595247108393847160737309722274878504203343414859281460119780710197216650751770948111570395756537632593011352365470646700025394819444959108131599907446698688419660404418131576323155696091869366190604057569114122125701741969248868023156504198503409117709555916956)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [163514841411156997637947267737940416168,4512160797389064718205532749014019721610982596949429901039,718430368650307335742843789746730282741674347766667044,54445173605879449358498940352092292324723648157550,295006827435302360934668182,446026554549400246778999212743182947977441369408722920,297431763182829821968078826,404843137346183901665186332388152805011566600321898344087385200622,222558905292469333131185953415605530994346430824083869879129912145252826535927,929593322716620131831079319603155614655911465441637651966306170930198826000102839553050219497474420037631]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 17367843993484463182157959564836607580097498539857780662873387494624626797430637184104031326352043717006749766820390727258760913294349431030894211258860160895416382202293545925877555690559035114393426241649452863648487495463345385034421477813304014247169929822276787649975197972349459283768564405579162222346506160898088910424726835511752239695778263993863576657288093087827959870550728895316900908304147119517374139076454857535261144723131271486522775059244815666483466653736057259452275999237861570207807262354840403017402591901165897544656865764564740859195517671316021282295250080027202511025055489938116700357766462934023272433674890562026759361617799859070299069653092182227505978470280810963050925478700918932612334616115770212676876921273881483419742675480292937469205333237771886332322200137480570543533696928806214992575671628013617318423798355002794666195944383482898479607936528177578531968875738835366850505001347209435874516678195188483101681726802721719435250366831460551003122140012164842388653180526463219150194976143348515152939157407675635329390807684130291708333239933510508849332519352044359589933512253154350173058829718474610035471719733302930898925027188974937486167035141177675513753178423815955859246864861906316252836075372523287526791051210012069119421435028322592903371969953231161400310166006590785852984893266567083986006475027135150091005865085765349293002102648350500415614426805398178787117739511302371121120408015821387080283930486607413689236071567412135168148702450687674511191317650551207713579073078339335727616075304377361147762792837893398013809544805693436271376932721428572877881807348372654012845758971347006053320204250626040347557111666593982094404956270120426084414000188449103059086077051027253838688182091822917358402265616442566057928439216357909450863980168769199209816626825716912050426389713764271833409893727915396624143029126790777329330179987771722429619061249339137461130186152666570057557150218349852773779438989838923407939786039875890921407917077515209182556862661112521999765008418103996600717787641210287460450769587804041560871398407400333732933513566661316207275580991898577339705659628785634413515564421756441395759573914058157961045804191162014049733585163979140831273923646833672285921867992687170513850484899144726406569573243056393473833761594155843308103949705411541891298484292471811616221600308359177510733003622638263065830535468979719663116613002280613479503245367993199743622496854436180109821539229222836764826799599689080309740954204772130367907595950572911508525361006213358898076793009671924688530639275507188055587103750035570565376384919891384583634264129032647996282491127945250728505742079116274580763503815935578394886355758686550868358562503555956433735460116670335923117538894485177829938560918323235215243865577369)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [6646139356186456220519889736616618214141253689,124239058483287623425694902891930217694114993559614,33588878675795875973998756677376063,19960268175372817058301346541951042,3316468407760031182256326758840685822280862406250502347241610879621188,48212163042095496023142393475450413667169967047233359167019084,49017495839245568960829907255485256985633914605016345325000781,7552584047922520191573406810541243038145010512707592312913,2535598631481681683530337081427,208698694233731454449742397648466171988,6646139356186456220519890179338475983170492511,921946293975742142482238224360274633899616083353688161,29932212790002841074572133099502728052775014668134912577296497,401551325669792638142583980353932281206390621607088407799185463413,50222208896034826827969265991296638926784952882540579218446457,613651294017963319779046645960373652729553042487040204,20284786733866947135600613030877573,6646313586077097755357611368879719909899950537,1140481351538145740030682645361366135895017697120508367,54445396656902864158239909406404126082483601857014,130085065032580659447221207749112354849509780642303]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 770275663467557197906192539080001043633104887537448465561547716614510326380528522303135323878830012475014738088077258489928736000971055795865731263500158116521729188869875152469286904824396007814564664187174667114355460111387809938870429027708215542208613732327207931604141056244332128226406650573267822258952557538686360497420580259433007782294471033868751999035468102089646454691845180158708147441182564705873806812594378393891726831340002126948070802738991225911221455079381292169103758531757218498662338292797617491596860203746128484227202578006100764282642604050308201896641524294184671113029594199808530817863455657280560776120039374626793075766318297175494749696393031206958090025620007742320476038158143761973706746300124153003276668951932624756354751932631686612668608901699402663824400393228414574241130276014472592223073897770971807738822466061212819254510626514024619947333831514776717503850582409019754869123205997523497754113364347602361307790449479427996546444548657829882813061128994957725128139818086886709394602400512910849098364452066789866638591772882660870143867965840797046144703555206313157484840805824527363685477309175581761121982154540739460661498656461985763464927541651417380839346688457711064534030217867869816427920190848494597095870935369049935882877984218320469365204717706283332816001535564043043517675213681991994726788281191201630893333666098915150354946477119189181091206064956974048689838943410710830120435309511706454559144815461320071376039065434455496609155793942020184317031014256944261350782205606467412420438378787197567513419840780115495789672190034310962770663848934895147991742967287257225604661793543831922338178581559471715940572026013351221054655000556260676966029573512939261191419819785884349978801100699253412292494086299982063009027912142672459288346621140051556533684798877542143592695944435403733420808732971418070434301072009574885365953918819951504985444574439804925510092128305717350616149257041520607373881304865383827590793456434274945279310149905742797031265914742694269796447107671455651352975414099840581768196246410293022354997690934028955088976875189179861246948054276069347599003593362208119760055921157256579828019711728667783328869031571978111191762276596720981645851805560320285387034958391412473391222284208986455289668550615847061562641168115261385337221923858694614655041203939305236982953284853976398147397026002504863867617934664624627603527360475376067258090180994099028976352167700914491523326587410011232210267713848370529378095569618471567585585985859864453911668300487168139876525973522974191590876529642538401085764075065673694550016142235785748436052843454299368319615932884015264578060835873467161045703771866540769403159235091429835900453602070994178175900533441856602518335354284110458217612627859740093)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [163510459935291870470231136093296450085,290176584987527429410314829,166173297293813483037523524167744805459,166173297402752206494636988358867737176,1285056436890524342526178921640330695989851,19960307724162634009317945595746908,295009779274642124652567134,27585315141253940271372237661690463,375994821654145085757938272,811314255221706436533286180672138687109750,33507749037381269220240975587793536,3109912123005168592740819753601,50222208896031903824694604850074229449577456768404797493533314,85141569889879019607048106917703623993150659287684,642530211922093231887379575965829861137047,309521316328595360207100613,99035193863309267469046813027852016547,28272842538323781275315369952512259339873252940245571244514175612795935675,446026555887488530119924432888810000304292713934412737,357111653034824746128279310257489110642920845414751003616830479309,309519249212351205114010579,3451228639543759397248329447195242777039468041677901426680190559247347,28272842538330209910200856523868379906546743130893168395658038781349387263]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1107417793947589057833171977559891002714430412308484767815486688994976919073467886298269808443922265707262187576213324856358788309357282736749295559995368939238582785189098914512762238364953831095919917250026001484654404182887313305816836510987401412515005317658673908005779677532565411808614864496424325457840431747274875527177372101595591817696829704637911251763963603615404997837987464585562468059079559033676269419516589366229532838834910744664311543902862659624135029931410034277836397996320407662512751311886275773418078006144101982188843991988949258850509872206062481463199944245403632390035464437854715254358674782248275321258445302931334624175360714835771782485161361939612318151192286962866028228396648322794560578039165175519918086529721723754563518631040088267502251870153760791709259443028916704952462304372993069040758109150677640481432292760453597334532319237199957182509631051010159681684098167633179405380374110672387257835384841384345096828854244049120048059721088864852308926588281906778979622237327802979468642495411734118159931934875600816910331173484659440853921869825754618286319703785643609941557557651568656033675612354212452927396038507774599033790186574806927664336838982797798682714749368176581202974436178238912672858068954821132862278949458611912899349202091460769224483820586238315770464410261701717229887490452908687470313970807891185200321579036351789743457681919337544462749398237065677335224383354949835435484704701568983472293943600491828515692362789357140496455637257967291248770815942146985988486712315378058572531634563796535932750738356906718121467199807151085919291509595988604747646866065260145956809658960160671709147631445163353896706917161249853516323362034065694802332001386674004384507620348882892682364648574546874270422172152426284632713570550018488092394524745316218640559212858762507581539669700662116713573357327495535784402158753030197958673519778560198914922100276821490153669904748704885911174752881297878134408319215266671034601541345729988615241355963568025822655002709778529874003430660902444356827727682242737999724642233316918788170458419105476618572887410665483995972087210232293308262937799482593062614702368363712568412444588728578770099133295289213576931273258449905717310789842754107189940440778956957315549132531516943541202966665134252988388883258951837957509899942701128718220081690209425151466291472541187784383566725652164644434444155087869539784729290103727197327605975820613330701133413251359994170111394578454980412579839281947795094984219847136175494998763077510614774000505710236187465142872572401436986596713358358276054210342686632277191820133417076216378394790301777487607753332894501300006661263704150151050442510840308761088951929674309126038481381830314802815813377311431164673997238343788211921099458062120480303906346303346135979769513434402389053248)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [4089547767405501484,553788186952856869141955638872159082796627698119531802,204710522983212065327464264934603611419,446026555709109796440216765560644409495046657890245991,446026555887515758028461750692930155676233549938089393,4512112897768715079314839614797024184566637646327952891326,31879288672606024261055,446026554772451270193393275812024381981911604133813740,2911919445945432995957452484577022811713699142116458426318971623890431]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 8946356073998531968626878342222810666197690757079174997221902917951331292087513413651491767342892970696300159333306970836146993832200886410747375537487385419248467627101515699829402052822356040685502708482926432697793467600987760512258670978720048115488833201314165596947062705865366179650293590426746265448173144856140758729221151920869707217066172071990004958932094066967002103479477708177492502296454988958088346185514804936241631016461265845809257418365243269124371848403134865541978464609490217761908967230858614322505239511544690230255053978466825861611900848642752177963970271028433626281005654054048108616607166934012756419707124671742468748091895287149402668063898214110765792675123875184956742336577376240911307908130088020115588980264534015121715499768962901045712469890718483239837867893990316809383500822685744479935643729974510993894956624988263457692680345723056357633424418454666245191318910026562503134677534290390551989825338637757865675724232231511672716760820767163784783936352345697375365343298696029337408314298672104237571039340682555708186885245924624096964031048517882944882861433855551590060015953160764860323660813395107234132047037108808382717074043409690861573220735485159946950595006435431127329416528874739291344653109591517447558746495141639937535244734574884604104007574367696838600925755823142882989357170709610656534635258986942793778362802286988844610666994584505394373912821159985250539268406738873157076712447489003238855160620586071618646168111541777603055704792125686765786948076843657552028493647346031010921562467207589380068642215735249132204160550612634278817710910275173569616449117781979037030621447652999560624233618322302989262883493895308843115661573251848666191076347361270918848709570374851550666164676389844171042023872778985930317118080948833260849810732797387991632412199057001850948517248135404981074784575143016900917325419547613592727311487899466417465789029504681053157182281221132203227565609133911008300736652928325480313458830743522352502152890281512389090395071077017479353237491625747403524693083147821416210412247096305510575911318992444809318551536275071602024897133745188081329941315148102868044254775781641096190359720597127161340383325517887930696763122926472683898421252562600635937865592707205582065249041026626362383649800023850249246417886135846726587524224358848938682766458418635768545384397300944204657575457331699807800768876446080646804915677179350529219872975652741349813480546482534242392761143871961073143667371569237378494311533606312739931687897701004673286973836866455001256233921418824893919893666451305780836164726275119185028829772523446779728691864272206374823170632053473114696465027498049692071333571839677393286150850121529979122406782927955362376788073662148725239111933577857697828994565480338038596974984910253158124)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3316463471246138374631193783185185433547707647572720931474736096927339,10618087030104005717689111415827050538953965968881645575790,3525804363404447340667524603509,33502782352260217527927,86602893121250992736258229296419605497629142605433,2436561009454392650077930544764,2436561009454392509322188578429,33588878675793662202545141379063437,25232525919089173987878873849224846,44581063464420836407424227548326142470050869468815,295012731132145826366578402,29931845009033061506871033097951400817030774670815955478568751,37781165881482762674034,3451278016533682485429317929707727112707963248711399687909326652891038,16455488918233014882155163703363053859392067317017503022284776567062060960,6646313586077097705836382872593844222880047019,16455488933047980147751684144763942762881629220441110312770262584358002614,47609193413711572572223058583042313771065326787794056353079261,285324204141051810653036510,2535592586409609551034958700512,85080734133486928239318026227102834657,222563984505899220846936166904540028304500376138775379394589617850471561486328,1808422775306652150124633523113304167639209058025418642332125263674649692548816895]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1524684460147920094494099568772881207758337094928000512746756678336829458697314043945188798545664449184380310600044714417049545304200150984051905428153585448313674525233018552163421632152587720381099744816988962078723239597825061733173114323000542893871005993310706180575507784213536091320019433315493449696582723398872384769476413295281529390058764937024956923282910358673022717946994526313179278038387829182942045137369874731194923945794875759278148669782932215733441664772567070013250146923355358681423119572228225555849547237156681027552684500693837748581978767553579868710831656667709853291246595858424680712639416575262296197814262981504471937674683722435428320418916305104757958962606437216856736785884137531279054520480893703730017297202875816548758937380874309128435763650833941849049466173201856118027641889689423900388924822409639669248299053686983470156409459670861884753474913266845150504583131221714817646951050848757679792508372213673722316326168707979223694839354689404218387868708020634588318021840834835242127059323514978568058688772368146611010012647662458374691016455762513539826550623621126607121206387510361166037097911672636734310742935341445606439101183278647659336505092372373059539447340005966617017026038187069413442302853747292730758718262496252541570009348271708194212695052531962481714330635911183767863218212917633231763814639985785055957256430290775120961856448947412586012161876058866623879677895521419120804311427330768208899399221799859917794290353357870449331422288695361189133415413512002821059959391326251268211434097136597443141594912809894755265481802813724903799483508578494252700449949759582036408945232853379775528277921123420467847800296459579568428620485139845815760595457381658205918632060637449197867093942539508575911446439614066553243739304078090772696915357921377301759891516727192908339219223751108540517922446165742655018158040806281072815409164966557120774922115462593508070518792580943129858947148527292667716846448201683110173990095130731484144800037955048691743953454022734548972666925086833027229140370675652848250780155820384603431182299945035217540862634750957118947481733029699703470363106317275115244707361670371781865247477312481603683101228499593868329800975475736799227078011200613292207905062072107937924549083767390232681849455089006969257961819160442577426712330578036854932718806086965321068586778953585675734771391955940187441280769447310314981115875047416760753099324949998977971263216174504809716800045060150712237126369874261376440744082289276324237650865086349355839605148074840660014517320543136211072234036012813722237231045094343038477070080654825217651844707753063621780278950123114828094643502879447764547364808519160305366011564282799445711040993174507114350069614434985747375339065073235875298313673143644542173602712210330526740501193741684997281960650677515670844952713442815579927297077414688689)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [446026919924809576181415375383337753344538621657407606,3316468408965234772323080678564965534495861847348029587738991235358871,51427829085404842557025326884441835358710189530021434747707551,2436553755899456908317124452527,20771623991522723966430907936268470,6277850114115240157097630831389811595871969513016505852181,28272869440670557036454753907175704716505360718432782160175953286263660869,170161468306626639892332398986271220056,20771663611648464424212892707152218,751336440223134981327751741207327736670323898980426172,446025823798581578004226722619713216132273879708000762,664311608097714575053719728855172609532413,939905227299548095674907673849061195866928212800889342,18466410945915757012455570489613520443392221695]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 44827723916322182422924746869695577032841146693146597277857843382976044395097222719811907097150649757812556716502935966130998441053293720951608723941777147705466950638837313242542829746667870203769719526393300520274759920794917332006750303923534040027991697180571208079557629417402832006448676066911288316989111875698333159059530344498907282732653284243998987261678521635590500714387189393617420965844643990911828054766711869306413539547645770975385415847558330632830720880395458697550338039200252597660985839931583644750813468943980321208146811558524818582498776608463577799105720442396870215286274296451744637814077760899561569427938840530751235141608593674130154455008369948094699323972811056346650213242719832872388992692151157517392548768760754258416794380985018268855121112789451609695402301791956298102985781791622117496164311607705059000348601748714668207761801668477351996521721622707117236949571758634835529994319425369262026965663442052984447132836672407445027256491732729938947753392691054689481255590550600040079526545341929129146585193488429263886927462998762403127240802540368457375033922260464383538128824469654757127875718992230462494570291883680108448572506945229197462692969823667349861728567214294932481973520269396176134732351758951121961642224407189573323982529513553680767639739342472792354731934517041166953846613668821994391062482216240836994933977750826204900094160873760546092454686594937444652228813437711141412103859035107893251504900578931474347843121949568650429620700408131160227378689155923900832817062193054293549185511661452517672854425783558635383452526786133529339417482096628419818966072532718727302156892910406817185550023659825730591625388391651980373311323001486661661487621410711836503661089473168903409120992147280314801922823045591889248653617769476193195241480062389854278556901555603594222182588122120931750400527512997880385578015832898956009899809396944258227337418426214166606476579333747381168730520932956483518804732957768965024924161323891991943287711117139120812937123651205637021494726412296965985993168384650403320286066836448912024016067714667748696331483680481443137848072150171804648100424483526048885991247352637733880009728866096279030809412117320197691428736093442237534598808927654843469591980839211985899162657046503168512245584888897720464394756794072054349793582451901601065646084657288527208070290807639920425210618473898699521734466050592536760257639086665046158736941420502329846010755415859037223554160060554797597564933499049846636053095180482320609268078780816177681712446738594393573205466718492478747547091986568732674160649059986657015326034927798753723147354792853085532251497522851419366757015044159084104703067716306013299901899508856779355512325468334998664144022101835730839594371153046638199536102827032601190482586952660)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2535598632220308216141518103148,1361287665045284356579710550381028131136129,2436561009454086264556117320342,2436561009452933263878083338903,170161142599512709235038012847466799950,245205893016832440480697802606392496916767754042054036389203207002,163505510452893620888760570232463221595,446026190467613832575056931754423826294534757101265765,6646139356186050542616046834701529828507444098,45399653593874533872652548338065288778829853544806932347282343,446025824958291130988757663718228051353536829923976180,134803034015254611783828686193289938892181195731665702586716037383332062749695]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 44144076942612181850549950979291130216765849164243553789811729748927592133064636707798251089070194616984837413756196518991107092216916855168934732646323440208206716444531793871487589543307295634578406896869282513903280392889445228047591357210096904120048896647057977822098392038055684471466558431252166622309452056129031635992932713957695207810876372505115955597117608238016759579650000688251827540777561422363086194708293986970046816213050759806514085384410297449034222265073765037303642458803249233384613795819135747224379978260923623898352292109881803664423853979566321395718862463715918744604910975535149656275622808650785126926057580101635909785878566435976787347212013448189498077236326234448673635998410195085692165471260951707730523405175142486162250426821836961394869989972980505590169307277164584120487005197804147076980883184183468889808926848768078214663047181255852566332885967624905569180142305235025967017320924148497774941058960216230005127936304657846171435617100488888393076043712906627863391019011306386784470842516484439597597319419036894561986899605207319478138252593037437221046208098183114175735488555916351732766912672696569810685689281903134896509535476329228009217965313313283159193770457699529568121728902585692217487647314202927135481180119688890907645057255940120721011162861366965729117038173615628552071986848667122762869453401357878979104075425234841965669800943728593964941924647317866279635688432187819725139807925250633315092837041251990637964688231180931846327808678600614482102582589366292292656894505349167645885068803610403936314563109961589393755345288129654869260841772082474725399563678645357232653577146578467168957872192002941523806172972214084984364915820143197175629911182599242817364298697069698524922811305917621752731710699647712915423057140582075480074090081965955966029589248858282108413861073400908022266284932645497180679739619019443024678081125911189925301427253080559738327037901795523426938555729820851574053377192476780179418652688051984171026246139578763080957829764578681352227334426127792062704494207756820479673831883102013234220731644086735799187874362243765937384863232016925738706111282227367096761042899886635200703695900556494704741226400496745002781827210653298415548136343288068567634151652953520946452872687168569628380827306114060776957490322717690188534451949244098086643648369034207528004823811423629646066360503245849923435855424687587374287223997179593116831101920695525622453064793020279771273546862164850131224487514797039838887941057856478824136491580627729730576098858165683705709368744165269564145796443379159576557581098829382999718514400635215215110125675755598135815902266915637431201223008012627021653009114763234802467540059369341608176356186697630779833344767291969592765242156508239266364202992717503498232)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [51428000973345717490988417692261823465961920367528516806173734,34677744031284670594087455011216021214283109354367541580369497777452803176,6646302697041356235805552044606406406297281668,61872534221854921275581989436549354708028145681745031314990215,44396298185192720764956982894281181940247690834100342070633733,25151208049709328626122071970473309,114734524669834725857212746813975248320689064568230,6646166584094587860420166694763433699012699607,446024362876823535888301788322635831994221958253176294,214412745690439722691873144362723389628774253965995593364468766119681122559471,3195135467046960291994629875128164582331762732866467889541520651380223]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1474310961740379915650773756124887484664678042559153566486815915428964532049376616268344475106183815586899905609006912318004299949488001012491196073771258557438915446071293964700010349171908336053288505228168553138066152189901849150374200458183806274030823907400856373804694400680854963490888272329900208051683555431249331448410914117598284293911411652293641647040645871336737514812225782491234890717177492299601047402525282374614986534486765589990844942141256451843804024404680697501534836647140726338672390206173209608039103161200173191331126242453593710062218765875474209071794644832779632836073621146690216966398988715766577908577026668065208792928145754357165078906775162736042972433009507522505444637310488256613667157679253349247219332959651598019275241206793120377383430575525039938864338730753245350263121260069364612872462513575710627482380255857888739737171909688009526435890221616311258472444917799591679122386089661217322869281168525947598729213048538172542283415737608048115942461389702454391451418814830247618226370799248832102241047789563706968005213095590318442360573669012864535283361791771262587136764113131894918876386590457474552653279184503174045791319584611210628569501917177120476740910841487977223040822908113596249800945464672112422984686001119350761894664076645557109684032611700574840421739979233657348408134799306079962749208413291974475680468433118843477282365098173249951754475313771717304214781414476896379769284548710590356357552868769461154782907113849668201127543758662835984099488229583441331100014744458529502559101290931162942076567793752881607621786903833716123339045935753802188708416353458054320904216391927615785735209237845361940971482342124621301841291941312070972107562502560111651838251182514056429971517773210193859882625685924637047770256506788866921486136464414784552506769169292655570098492031331460686920714311108043956210968200616862439718619974857526267901668232341188657247323862796175639331683405841308829802561646319170063880338156735270918032274446921231062769933223251347975502279526037485925617425828680495800330755105967497774736342656498378752198053669596340152423338410056131805117397473358010460759745208124891169458110760964730669081954138531677963238217996749443400304327162088036912260643284467821606533255537924896316821114106200257607986060531592149733277529578697797195579811618425779242895107119189222109017525403398589785591132345089915606832293104821481929374095698513231915332572459854485081248844187244714304607004350538958623902359073645995993690394560655714299939741239740552333331416913405004823639545371176456369079607984841125467030143559468972440568187412939989419181974892520031850337635626273529162172347746920219185562060938152485809977546443690597972479571044918980810286254993687885349800270199696077670006130996)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [3545749223199817133236352673415,811296308128179997877935206448476508317373,1125480859335222871217788836209748016450096920909375166,47609193413712304616593865153278265672380711383361871510693632,394963481676958465869144045025112523355902762734114359326505101060,37781201949873743292166,51427706485759745829017947666063997298794869275176199055665027,249915715000407560077142695483180115856,47611228630644643924605787696753736117804637164942066071824312,9318018915385867271029766065424859629176486798195250096058,46604857127068776623899621268640936982961671626145164373714900,46604857115091039732146754417196406521078191412071354157950959,25621291164316662113006987450719096723337226655584657886162187142961227775]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1857718661308867589283376635169114882453273967461649493129588432044965598302751590222191500281569422747723890890459456738815164232922944049563517137952131960558762751420085658983487959137911425515916144779962801952871617158083335014174001588812949525153892315681977442062896371795260929940676035428282234595943176549573821213725991859583042402593450530543448217444442996363473115825454526424256625265946910601104166689899486134574828419054107485913410763780724269605704707230525396601617398993003293039883177423824938793605185183941699224883754806003314356577099654515111566973569907802967416310763127823945211874706409442097452198443786203024229569914833926860679803192577931082541140063162741159189451752797700409927470658515172245303435913800381324974574811802998782147387505240015597928568049524627082740872625597332605627666445484914386035836595542971925480538064885184226931442496722031780208718140840200696230509736648138889455010061755448457260360696165289195639486601172634667694573656715229074088056456923783263002504888961519094620969892611432471292691047501945606587662466131962492834955876010814712192388588635780266377944452125043981843841221667989935728484558649460447090825626751480889912479251805884985888095856542477510001392658905235435808799032562464653444859719723403268368456713998353118844198670499831612652237826682701295809186304661321496996074246480676852598594628843901504334502507448275838473225466793284456711299047837700960583747656659338653234408150195409987655790768608781598959135377856306301700745601151857994679516125465500465822436691680210585195130566333603872816848771684897559602159348681658940793048848721539529986512513116324851024773142377127759262100934670165368668141170532891812903352481813103983550492386072306648602134292553558865528230765943569188619280006651016721752258354614911725469913883212073818045412311849940760451417006207059235333063030580554858066387139341131519543186568131318765218866577644188657616439269365081791779685431567928002055261830039723603268408024055244461298818721483876555089556191068453194227098831896922347013165443349177453353332613188714896476118579815769520491862397968489091230496291849948682159296714787033431467292399016831755470583782964585078553978267449348335589684512735264673010031676169465791237712209421423337012396287007044313032585042792215930727802114302527319871247259022690538489521341479248976266312852761450370854500824192911521075489661695789871212654019447894026921840596966502815930182103406991488344256433148592017430378791506141752944718186772228935191848468427240412895097863531864245479022486717496999327622676537978318633739611074564743222353606013978066685375769903289073474041270206321310782525961489124410030946193593372634641944998715308770643222030827056605084102471552235025521901435581217934025502023646120003428)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [5689069472057011675160711146794018084373474126828326021157,5787397628798107518823517343573347360206091197093214349356,60265988328828557429597745331006333965589591242139450498541615,47609193401735663003575334083340380030659355286495933007587379,245205692174090849353934846217005046604873855661644310933186472134,3370398174925292509813705374432032600337610210049372176679655684630751,11463846304426917838814874869052628059326540014,54446467228793982893794783510003200923591865461223,1259012578755551010600119138708157227730008730153244166146428530565075559737812404819746122232,5419275428346650006701602812747610933426300926027226868223]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 11954658199322515765205861591146566602708916583551893757145190445916524375485952459326180946890724932440057411501130206726726633497568458856155524496665672041076205900082405963957063873361867099520458721686508224558069418799915658166996736874597366173586074732751566643893311890826348356344709663621989806095444205817339139977723811849113345417207530768348003620448083927389934673555501837963466419405105739627055998157363229259857094325808301131359617950204043470494529475017162995042447665231608459916161721987442112099385954707072231233363758175934043883391214275943454689895280160292863953963544944744471709148717439313069924942364911784309205936153807814047936015597347502870829222578350505910913062215489867512420247310473673895721244918470770839273858647843402108161932116500928524373580948808594332614715891325295089411050046735092111138635881267299452081093641643650473355264028936963967743342589113394699684702509806366540192595438902311491941626011469921863827109799168362980834368970315018168863058541404437318738442683912199328230659780657668268370429165440679943109058143051431031153348975917130421643045421666377572037744016803129306144477671851123996127197866847694353413835590890799674248255102893650070179386232335526054922803403656781808649706687402230362960492781768979584833290522043689240677464135279084458770977977601625670141726699766294050271147678994642458835134611201197480907289513090036180617374135945021813174369011774546732519039874878657725906580778331821922796248467134922271096991612746325457581986464922757354510137260800632525892704636561401500043647806359614471181553381131440293923892239680175959328800384743082025699642146334826071410346031579501262230365031840289914083986221034242547729125034229425633113327668925712578149936526022137113579508425986568043752400073442395996749381316151868768181496723888107983962040803957463833916287061984746096964847531895121542467625067849742227691876027880135770893167021711918800243535704749417299811947029984172832941682522946051061612890102072509632865455596557820617458572420405768543194347389998232632385219758289060491967841391218324096629455579750755391448903147524112402952623673290904458197912486316355615556267866867107414557663652500139882090756613042266472724326840341885671231502388139771095750354353806088387219864789393428150185464105392786933571193236279672131005874691413249815218221132725112172806454093078919966751338914730643746864371354342292935006941431699882965815895960672465825302852225226108055044387567944391142040572822224307767550441013284733454501286359677770182290920063029641771038413107694163358705803383163813663184756310982550442422318898141395046779040662798482466726898981221769910811283802699457979058667090464024292796481257145673104391402289035316729322733899181865511268547867329120)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [1897363773436079435796148054433735009495878432518814286276417383622163716646038020,309521022117658816412478008,373626868418714375785603660423896570423127155293903038317620318042733602073216,267202861083215246366861953,1236264515272755527728561633610073194931435230557825673,74445125117083614537127212738891311825,609854464959148972708359201464459717241554,49016220629322227165673510137353776882436091247048262975155026,5442024358654124405543910463609006242773003091,709452726211286662450277668914537622166819763811445588,694466488422084679602800487589191591357102739258534816,446025459538253079957429548709828723231519513590557659,766339125169326309967929612457602724077315084644183008,50421334988171285940953645215830105928958077889358041340373999,3370381702401693255417172853601323554661645878613379189836854737169407]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1102537046012335915662306229972279974019172056600510114069820627155376518000190996482549903634229907731642435750381617811157608803967160992298394421356337493961528989906593751758007075480885167856136997156595897489508445053393113324952693692372236695846133900668803026157747540685697208993952474546509967345977547823962576310670384085136949264999130961609900481967912100458308282197067645957317288661402307240248095294884031477337220104330080111874082369787914968542422967874674885140056790469397630566274020624239790242614913575016915640931391387540639792442858689709322172884099872281269850772147911669060219289794542945358450349925232398377267506495775052226725900712032400053341629480038138451794513410317643514799394053317085475750181477593522142412696428087278897955635757204223807031487279696281913459630633736793214931834908250642589681082253538619998156600852631018532128660899975714399385884706388197082610903352591010150007620656451095109023515367546044449585402914575407712522174538451870128923269526039809847650514181329183235409821532251328575291862006018818954086384063799740026126028009300134566382027341095580491687794094903442466538946867223801838761513211517553607236737326741331264857774752429321340108078372042039557323221983753317760123931767831436613884465463513224536532915596529633438136425109518725227714853930140425299928515227735681019607047298130587500230944707989901940918819505384937647515396462138239091275846055924456608218645404794043525939756200991233916991671995438856032745724593322241424880473315567899157292027444230624439822082694873941640765626259792925625335376799486426757178027519418798772856182821546483509627751772301498188255171751931752407190246832490806968959594942409980112042742972330148718318638074976157209832942518391335037140697859271061674509485502244959697814448611156766859729906989872075059524789210407668223759645180641247912581629959489372084712432945623044742014504151396425341372390274092029363459246823196916749486693861355081843634976097042891247289350630230123472150818501625511796422606375513545080411726625019023421671140502652118934758907845630111632943313580404154778312760000461864923008749155955485132942625662433205068202299908823782758776871364214332064970579187084919600212636677569190617442190684249744714646208951548593134745187164529336925466863463276575461531842945098690645974365072444051198522709002038844191226066911160520301975624691625218583529112691944746440319075973610834482582853810013811224119283189354035608224023685400101335131099767872041960312578322454526926455214242432431805249849581830801046959460001071065245111926171400082533714363065753667800902682629159742060723311672508439481450800792613530839210867190357548582206567890109609795182675362249968046752504805652716685266359838084739848727653047121817768218124019625474375173572585916)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [1029098958465340392673394262027950882384899,74908605226802163058935940833049963524263649405961,394968503824393045472267934445282249679305406662510128639995997503,6646297269139484762511097620303805719646236098,60263830452377052307803319599719596153542836724796780260027843,14005679302253656759850475555518249615508827590,446026919924809593461866138036650029598273973745511898,5419553801659906146378806828675219542302741193439350255081,421296575858647285869820420781368256965078345259694394545496059391]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 52036981484249766372654413429691947709337082663418568205431539377476876154018538980292452817920648764593988615924776034891433000549660388474409458352793734002172273631476291031215312971643334250370320782838334678018350680846211832376414369622562993844230420167056012743178725409636159315216281013919282095422437960693878160809920421985099105565657338906592185981206298013302735015129162481271235142993431093693814644858750380136564698375034788234091920658322395398679904572759337921122756218981823644711546039257721497434178954006310541728206794453090088636997180261872988926882131846007648831844655817777382186848754812952106988199351077600340226975404259659032503312653453921747077967994951078933808797213334446873422769108088976300901423143289319132586980898627738765104669736249754948771181733994924483026031292970853641680790522577242710888296131115199659083459019467192421169946671861504216302278524723753702747076689529702670361556418284481337398695507218593247534596165855954748248939861563104730341875475541256290217607860955602718796599631823723716826863839056717132085926263535477824424218513717331998896740074639024209038172169182024637737893983153146842942244797025176761869988955705406896856748905958754888052009473643018364025739944034926198427807436301795057865537539413166850299141961445235177970377963952178091090615043106858402246124723694559393785953454880497477027409399546783653253622615867487639087082316300532855999960019062110031891328660887070291062909804242014552258802097915290818257204241691741313292077510908426964692218742908872111176008237685960469257783406018839775252076995721796561150435744031742264560290749278299244963219365570959306639586016854238630535375911805561041130020043803081507128402863562823876458448377475736767841112598719924575023479032927590230722312000186949295386392827213953883107062589470029623801016180245876783810368870223447653821247704668619516010805267176819485781961205124200155926687062651527607041932495168172906797279460125372627260246681041155441983787175749789186831699820596263016479862027928408374678076252580392119101113320883032981249802111677930118221841340553230109124712658891623891878397781217565023772142928336051805552339721813586216134016421973883681123028923678194672757190183252021601683326079876687353956982035942940962039719178793577557056619533472714010852011573914640525389701819086928689784953870173117161179417344896022155199446974221752759341385354532534142897590309624198843080284482602036076798003945537298846417122979059097947042644208725971627541912064967023385970251989541919161699484376841031192913301809967890756334877355150480993529804856450682422691965348699666837277651379016504357025790308657436391351927627011463912200576519869558223629963929664885478186937933528397179735636282681765672261694179225532)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [585847233659499925401653991001460335860831180216574575370849676832,446026555843023157988815462213322095613381431085952641,3653849534868865352816341111215741893617337375162265923332,51427804565476554256695106062107185061509935395051598837870356,27610274895624151646462080006769595750870036051004351300299940208499945240,3181657147253196481942641193504178996411437027235957212693519022059351,77103905656923706592079835640368361307,29931845009033061506871033097951400813403406916161709248802692,245205892673502553493123981584315638537638250245656125609312448401,51628598476738190305569856674756608722344338277026334226968468,19960307724162634261576700943757216,47408326155185679174312466292690683544384043523791573356277750,21238945028722907367801006149871890971663812377504193657560813707689582395018846588881115832770417329496005699375989927866367]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 864179349569570222139234080799927345493245381367350153503113574177735512643824573942009662714055132653544826253742914965824186834482421641316524213751783898342611904808273215948366742713172239615934347457273587171669199119212618131026210404313100661107740465325536596519337258153950615253961980112114074716005408547843435150265319437890204064210015641426761773215107329701131182019070787379310142029066153814804759114935608203702973399193605591651466493782556803404803271338518193382484074842291987070578832246198362414210102141602549592492112595881112667031529677744987001606171488201394452166623309844570267093727914281568793671161397653126917545698159968218503231263810086079825601949971908388834984096761629701612697740820897530698263752483646539761997731081632964025051406131750647416760813437062441457143423134626513070013146128452048644589227879575354514000915982153959511910927915967743831230168283648418826550246605456380047374802646290241032917150308591670307619554073773076819934597146104763632418117493510674703898329118916800844024927915491823728922924394304751955380707674598162526620867718945442371170578089890755205457102381057353256662838801266874628322006618780610811405113101672903937703615994329091653485039983673662813757052455993021124244836338540750830438456138573357434340849899599270554030116599690733054179907871798726798249398829396958045352147505266840431761788420496019461447709288544788049059692518420803612555479235362235425608237189193417817044512005857370276723369255185213058220414194002310329230358720461205892315874657558179434070235024352124975331871708191911311309368066876910406499215412411976880829079557072446885985905521360171236200426965070430531191914414777416029564884576000584822925933391989389253594375592102756837685837010534946144175695697541891690416314733361944041104025527424231060236723592832702057302598212490437891240468405942872461615811908985677842658130931749952158022500208873460932326088582027751616442500866076151187762365199422268021312785147634425136496087549901024830872670437107489918217677846543471281481674564060012474613462917386620375973138024642235489695410910152970480075509339638609680965558632780131686334551034793128771367713616710158837577023086427930342069993024235366979928919522715459595434745882623520044694876747254512313371616733773932635520348841403704178161453067642502065044040869441670511836243637539651138115923845649448188338083533005097391755627775452132753124552831941611526764838289741920020579312695968914475825223767844280867734749283056246588379414409891616634736770722053195879872685632501905295018424662187130429043290972919515263941206664441485154913934207740647040371453542601112790149757169215100931615524233762693689429046635603628466824473532811143347656461779392056109185743411462685080800710998945529474)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2436561009452933263878620213434,37781093775510749344036,3289508461896202480934172991816843189305677538073036462442168663863606,850136874935807511030362118591216112484762515994734906,811315584611753511048717971210899454620145,921946294912417015572925636054816125931688709319193075,82961830384414377429838065888697952379057099319990479393583609,6646313602693096967557343862519149625143652862,4110114482454468709940353593855]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 11808748345687406714609198666569436093638792757356723440023521093563862629776167910062934639148893044732367715874433247950440415814846876310656072001632815020092752567089438600619665669394770084857316336969270905720445339479106103283113531909435615024199879395516903773983431568884617260299300869757111537341051115345516037073492596986951495746550068620145843723880044237023223592435727234104846973689498691846515479751089630888310317595575142457498922285822665222578603011178231134351625919704544344352227512679654281530692095097645815120938278855672633929921110152842058423763777309405883301166424184405786633657940051768975590023567064052662855618638959143158031325813830577762123813089020732779460597354329675574656059047851740309804038196850403703454752759508899292558216167337250326099161939204076708469301565508827516790711235841377091133451714042806689680482383706813014661359277251714446633662814378605395391639187368459259162703947442883035823854508274333641181284356676214450703914750902731640243904367080643271183319022066690683579085800413028695938806160162538710763136151803538358489158826232853489986996988374902827347462196862890214257569423988901950812156727153212789937063028638100013511144383795742060222377129555195908867518920694179683958110184042909998797807116443682988661979982565489873549865896228359451292726305307746617525797421863504070130404111694402361730470421147180306804235925493755477348669379299498595694754226884310931784516345575341763995626080279351919016851582570132897257158864826567951224419484917900709233833698204604218876951569512735437157039825855779359291603312112799842110258188920376960180268215111609204786626533809109027287149404428511213925678930127690258627374023137797953783190489001671521803924589232408592801966758429472376612432560075306265449687188566672694373447253593847006183516746144672489804508733928260865471310127792117376567019274932252507849149629251384399499125792202888902113298469523913358059702320730652107961660878195665206999982501242094103471007277885859891698874322137504802047910686534986764515253240757147263546241744907340032546772431439731799803721220119648358328719685820134425752888014509947395643849630164643991073199857591700939860757719463398175787624949254034672861847146093631191768476247649206100734061280425706740239502083593837849529395652565775117575835173217916796166956505709682557878261379125478585708432524719458082626823278169645328519390183303887811431275444668711483811242310235736890430941293192588113747972873194035662538986231999040784393497148922166753040338544027804456567698437260345821516963165555878983943987742105808116588704883873333981751834190520642146407631629066913822431264459887866951248181748972124491441998546529245306759606832167503123542196740310553019620017185286499058433372)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2535598631481681683523356684912,49017299649859935632102974999543817867625791681840037460112095,49017152344706898680460631255678720091767065704123940163482338,11418792854571806490185126680727714969833894730,205417567683145294905302177835335037985220952177117103739299961472925435886878846174032733,6646275474452002560728474974853984646954152886,401550522347961916299049666427148067923269032082664999652399444923,33508788911849972164056425696949182,33507749034961499083568468100477896,93912185367523386053090068142352790626851437343689,6646324496383570391249831326110233997855355850,6646302697041356255616219598421460063997588427,811316247197431183546901806401752379880396,6646139356186050542608792246766173925724320717,921946294912417015572925636052397831570601681940542414,811317576425426970880626349438071009637327,99035193863308058543227198398677316560,811296308128219615586117623615329613575121,6646313586077097745454091055011011075985306578,811296308128219615586117623615329613575123,811296308128199808545489021502134208623572,811316247197431183546901806401752379880405,99035193863305640691587969140327904214,811296308128199808545488877386946132767703,116926777305502828424765353812825922747056400561112,116926777305502828424745545562828671075071734772697,957864159686679170455677778434669959432118608866505690,3653849545831331998269393008807252794017688896783478879195,14273288244638458205963355255230351798728324060,811296308128199808545489021502134208623581,811316247197431183546901806401752379880414,48213830502017915657873051184511294958759535819669698088203231,1137453480837462375490880890815379416564416767291487200,29932359978418433450840158167589460694053440909751607905448929,14273288245300638235444989331476678335802569698,54446645672863872514631059048626163063486094963683,8430492981352703727498379147191681540454020068,8430493001291772978681630114308236990657524714,9367058772328200256161188148136043371621843470936116753387,1137453480882063879844836092871500032829684134422967276,6646313603357710965449801798971053155283825645,14273288245300638235444989331476678335802569710,13827273319397114527750023264086300824070583279,116928561479475519071267149248446684380095839138800,54446645672863872514631059048626217106681623409649,115099900253411962519505631587574854366653703975923,6646275474452002818223630071245878303172522997,34239318913358515434487,6646313602693096967557343862519149625143653371,31141076592100663129085,18510429833021456632334357951640637763589436415]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 80626458699689375071410555438802926481423121680435254570993030907030577237737555663892782562872949978553897279902191831276594006691067532315212411121012432313585470703400350603173440718934306353203161883045626517453330490881896229133617174586703179951579910543754253206497702696169920264945554968319584180949519093811565289139184844395545832881064700770114158767887140998360779802872994598584557225243066154588311595793815556205906779258621569713323226891593509152727771619723614956278251734788580689584220562504626502432863431589116390876175524842065180708399927917705574765894360177886594235871525660771712395248885419807303888416247224586042755064345460761127749739288688029602189365503172490179344625120171189036255509612290208288075796903218891839011533421195692550925580939673553593191988685679984633014260963933508621622700663398514573385785518421785423999053567034304411900867250193316191834521321901857809700061238141328723626802570754134173809138345364273735026605044978988443222207110254538051317080934153518644870587698899841344733433477636945455000098498873247449161367417561176021644892861205171748200129411014622896080419483444439613895911939578819538727855012354863118407258392799104229618004958797531753668054474017450331999229226018761701505829161678720877701120966319073397173921377832494941410299047945954815338505393314001362169240904928748654057819961720178124817496937539206642784440710189791939983254849928744736191645656230957379041487274787183646424785588977995340982668590522961164636122993511958632618413929379993405288549523674265914197728229157604801276549771492400448784357594495914140974413687764120690278045803256007539725348697817837429231945930308931154385455999822533615382991681439488165572418704169009260153684204744437493732029601578390186478758764407410983879896463541268517641770242187204879923056405419966165491192256919519994000520655481149636355553115102003867658298885673937237556783113448556602024599981891010841209229043039689099869079601866847639806397850767998669205932864288897203253687517326452884235962202927288741299703725421215409729521679600928424295683104843238578470718444871671255221482315884092339392682515339318102938434739188602470199283505745927857460738784768478638788897086380500594234465773041359504745363663931113337397668282786865439329005316002037424238101774698883629919254173700219781093389504955047655549769126771900047361120121990610471571086763468590205576779660210690875128492360280436223745719636486148474285685763302878130661405805214485901533937806968643901290560688888799103187533474310276343085845808134380439649422753231461965933738927667774326538608598163030625092146250992293834278494123771129008326834391752407905030256502694192165932631764553619284472241384678771356509373430118495805123586243762375814929989777786125043898117251819464109323657593792713672370218976156925621812118809853339090069698621737285491181812783311402604487459360229388976802057945802880667001248900442517329282337400550019953910627672706776574891314727194986226139047191516253)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [811312924127441718838925131753878771921958,811312924127441718838925167782675790886064,811312924127441750271439217635201871967532,2436561006207351234392226952493,811317578453747188422527326921489875137932,26946898345897098573701530853371832014202549427174695656306722219691243007]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 45119627456542340116262922470477179301669379629689113031832972811785927493636733531456160449035283613008419096517586997183374243162092704201021142980606231819657941158657698298258721134182962299937392373903908088160573441112533827340801708312950419275651878516135720038068093035381253269749730947669038540975323307773760196783762837641131650455495989333301807137612055994181622964020417716424406489985484869342470743952270248071710381559679692749551264298987087544584982247386446656897066363219962659926399285899933999377088530794644562118903311638139953038544180822153912054000038119951302569900447122334172574991098986449481455553948894189865739344481925524824223880328523038370926522535943342016990261546514575790777708694721168652506145945177975746097737487161637031194927288366861447216954071787767753178908591177080386435300116117020265299083898707011479683483229190339267054085903756050536685907934202894642712337492964845438654343920711365136059045438447376147893144577535194456561767929495663888082327037060593507873128677801596490732929028281596029368862867701359894363408231368036281924448469676121465207546874761978940702858038576030972635673745714995553158926386316571096187497018742537796476183588296887012901279853313845948086094823782201131343620703492429854773540505641235137912635815997071058559393406413243726571970680427990555860810476585608098054762249259384018385242198138254544392089305411163831313902950719542131517636426664605775484661529102501996119099081498440756366230493573759354873328248637081423761010022858757709594113798724857769141719806076638900514896270118596664187537402800871210269321415650297482849662818157903758984455410674010108924212798230482227536620439574613208475597012240852742296624032317407326170142516139649619281466216189515233495402656557903772007834593434827817730498709701509617296116566974986451675536873883003921953958044121499658723627918295349724075759761517044178092668915313775795228605592228884283777708272156355102188843993749161720244218777365005629651961638127272937883964819394082927391746316583507540521360827375061302259509365049752808252271954489323220768689748627998737217288115849449616077069910121833552707363872032917279309854235516631217180356414286811442013847272832089359843678873133735700543378510885912721290420005282244542087910404897825959176797888305483550465636413653899958934054862859458284799063914745370596990376623476188705972893500579888290944806223112502232215779535084972606789490522085051092422826838202810757180932861496086006411994478706435674829779037740972721811767578395770329804686283510100901069684424429742074717762212529208118605894469731060076525709414605366924312515280693494229297700192114769278445346251703025478238669107325096630719366914033438825148993783604863528735837)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [99037222183525600444204681817542817289,13827273319397114527750023264410562196801517068,54445173611339253351185482297093182754234005354042,99035193863334654911258720240520853376,295005645690614989957920642,137757681030514551113789514374402315880849424480134,20762461734531203251125248070079848831564906403097394367014586132468791189,51425671262839998394734859636708275811082416903020194988586926,51425671262839998394718507473660721053730243527155809170257915,37783435739686965573628,1897272393208658705219503046459061915481723518632722489234061154613757305015957503]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 342358074768403091327798535293150073555046527374772945677661736619123782394393405552667964816109860986995541584132458566154492969169211241369893186247838269038727555260202472301300802274593734870163763078920160018332588361253932667945791850788265631181982593665054475008171139089517793652683084364436178310058279122749036156336861869510539731455123638926496859987130153830761518309462970747041708938780700386984391419326678256549798653427506297690810998578531508898756215987443517813050084730112135459091917887828459197716869161130122993211279779765265357222286747110503694260416863790497696944573431836786867662412730904051317757211211908650621555099816948306905776908034262356391316535884605428686676123502927655923775895245206861926571689304189489905260554057407355451760918121966812552838638360709065357232012205334432746872000648905814335128845156051821475599249272165990854079766458974700625719580591118902629077728276684144756484300551797460244190616897733676950137486953861045295940533526408028081246517671259908946367963914312273359006510995993992571314981615615688776483364417770537322410669362092615088521893243286763842916454609064761689770807930222771592380864087939749403892978045828510440496571014951630592192520747125083539522651091588688446782713308422705877358746619965461493073369365422728059547229172604513952962925345201077897407926752369291393986561425539056798904083126083488970802066562994328769516272372288124882492526844894152753821964386627645322535088935167456555071989132218818518802863234049274604635831552475550703820369157670182524297135838329135958416571117991650058927248527756336828608682933216972705129030702509995497600709623887845296693898521740433406006140153862544657077371888247556100206941394342320109139095350799983505260909731218614737071984348654328183120356089076867486454234729815934683333785158073766080778630798590189620390155495995197037621674793809734336351759278015616634710617411724361194402974212186286863822278607593632146601004713007183290813525129667736651909124302105602567539989713093203168302970449489079131487139307791875774675171009375174981950036172232444563811963531597878935562387675588732016100991073510568766672818943475883273417625962994997069352325028845325029025712380110291793871424857955071193829741561700917629557496545642420451576001466756912887077290362207140877945144815514790212942046736584937988670640272065569758065623472895302006490328569784019561018008324855448077944609068980391257896625492086840818928987343959126094692065969599287389873256472249555518119853408432596531532095820159656905138542628824963548872106326931535603821619001742502194062578206821261506162710882647787866468561235317359071927979350552774055700207850877871762768058060282859450967545937312589665150762917400803729828671156407564386960578078567494407179254356558053630969729761)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [99037546702079258870931464973563394508,99036978794610356624159594450527386062,99037952350271331904339943918589114832,2047237754590229099418058432843866721548759,3370238538885136764751930343638648700163269863176460138359347034913269,22827990026256629889240172180599289321928335567517128268402921203125495913597098555903]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 2649654384746001725386441649643666027297833284948099022255968734801360790502627828872347340457013808176426231068542629318069483820698364121034406778800511004810364833805562809447781557342118785608404896680273649390286264151458231350448068446932169474655384491869390194269698229497742058430290026066235554146726800811303828703243460432645433842926333363365803284266599800846691538614564330880890905280091054349430758776917793333586441197188012148326894508993332873295274655452270328696536112636124783716571121619910000611193352015226215390896801023568714681493260218396536658962883860908802650453722575858783218562798429328960045883337564290057873845417151972137214791465997516960233560095832915357798463346757640973164968353915484941049735742535659173529833545850852262287441101018535818458460988580176315011430840076018430971135589115365913339915633595822235582264078671260508609241855508776947502010288257908194051672361067830061840799156770211672927188902645312593080730831011010560417189627493010627704474996847540387687675037965701617357353989433974717064197070541766748083597523490253344830708667897832610919942961824690909681987092877610540803393284319941144331810292374019691389587923133223115118510481408403678700622194685589139419181373457013716278092743090311855215772705791846907139244787275522456947188133183186312309783012883724406674558774559534594095221557136344448795455584079452720860293208059041651864440195098557916159796538592203783767670341795397150765050764647230010333130065239732096801769819463654708211820891593614471712060597652606311444015674272251470189379512503626550049242501190135148900519441195179883209782777774506865389386680761228480346721924685839944326278590620438641767738721172785478513671787039360969048621424710729990480502750998237580867998065756574526023441062972881009816940831230929544156600415030531654673972287142498629297755209375843607996515366727476432420285013845131822220032343099660780280568686793229805874658394856579589285885631516971923751041516832051569463309909924208054611995644596378989683510572781544416124748744816120325831282897580614323022491038973661441226999075483747011185995415643884920126046074093972181209240673927611279015752096347090646571873909861612447231777625888346602242649612991022224082789151505101680905138306954931273884237493964351856518439741496934418013623059293064609921499332589868507707360590730321061413719174723440617950464125033550787876262126691090641384211088290324222846399168845196356743896518642055663533029861393459255428632616833546613388646681421529980775324805478426494114710749689046079456680754233045211970987251400321311763132934408425189531790511514393393032677807475235729362946840387708182126797552734735519079100065569462094278449538733823970965740344092956127882457715975413004338410075779103705435132919235474388392801444295218318524619022009)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [12089257063391506640233707806325509]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 262 s53 31232 (Replay.Compact.unpack 262 31232 1713323869896501846102725564506719720210810519798957473121381803390789585786097599018588749429222357027217764471780476244625869458630288600557578736748573086211383500070660860189378312347376892752578086836995709214649787651537072382216122781176761251980297046530289623356832119417748556096826054180481301094608048499659006861702212933265117279477370408844708862615254840728192738736556390736184354022457818470193787423498286433828628894639145237640446862992476967071457204088593300627502299198745963992979720920624837176553824000824996401494159472925920825702277947711762814470442896516606042463529941677767706040649216646059985100939426896006345304928588818741369309367622409401416952799473871684254019509607570024149539721217404407358427232839472679607401532407386557227941189107871907536992744546917921062285234293137642808897834011889259442511038987863000901164194598487581788239893474360551815979356647469090241491123492639426037408342700681817184877726027661305403284512839488682129195563497184641076986157660002335274595366625721300727267168905602237243891718336127990876647018599485228254971478414457963507716313528686882284339407294597315466251972437757924134287105935969615908525919092880335077143022315004914613697079080046292708601391728517985762818397348883600378117656113230253954929945914986836758232749100974429473628319038020545002535403865175399155861440839860869571493879125702996395814620942844548027224585415269778785315477986027359902702782347030356420401)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 713623846352979980297966747416107252646412288 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31493
  rw [show get s54 31493 = 713623846352979980297966747416107252646412288 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have choices : ∀ i : Nat, (713623846352979980297966747416107252646412288 : Nat).testBit i → i=29 ∨ i=31 ∨ i=32 ∨ i=56 ∨ i=59 ∨ i=87 ∨ i=95 ∨ i=149 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (713623846352979980297966747416107252646412288 : Nat) < 2^k := lt_of_lt_of_le (show (713623846352979980297966747416107252646412288 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (713623846352979980297966747416107252646412288 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=56 ∨ i.val=59 ∨ i.val=87 ∨ i.val=95 ∨ i.val=149 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
