import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,39464374276,52349276165,43759800326,52349734919,52350259208,28589718409226,46181904453643,81366276542476,151735020720141,81369497767950,151738241945615,310099059052561,362876690927634,433251877556243,46981419029,249064399554955874580762646,59379802542103,182526178594840,340889143185433,393665701318682,354085430464539,354085430333468,420056665133085,490425409310750,349686310080543,420056128131104,490424872308769,420056128000034,490424872177699,490433462374436,85771840229413,94567933251622,94568470122535,217713772433448,217714846175273,367281180872746,376077273894955,393669459939372,376077810765869,393669996810286,499224186818607,107764757401648,107764757270577,244104736247858,103365637017651,244104199245876,244104199114805,389274098044982,389274097913911,420060960624696,525614076891193,384874977660986,420060423622715,525613539889212,420060423491645,525613539758142,525617834987583,164945268412480,182537454456897,217721826545730,164945805283395,217723437158468,437658516033605,446454609055814,446455145926727,464048405712968,30335602761,60404568139,283700041322572,213330758242381,283700041257038,213330221371471,213329147629648,283700039290961,494840100851794,494840098885715,494839563849812,565209381900373,494839562014806,565209381769303,565209379934296,248519427657817,248519425822810,283704336748635,248518888951900,283704336617565,248517815210078,283704334782559,31947657312,33021399137,31410196578,31409672291,31408623716,33021464677,31947067494,31946543207,31945494632,33020809321,33020285034,33019236459,26577834092,26576785517,22281818222,3664450022650534889795930886255,66311590000,67385331825,65774129266,65773604979,65772556404,67385397365,66311000182,66310475895,66309427320,67384742009,67384217722,67383169147,60941766780,60940718205,56645750910,302267762492004626020765823,274910391472256,266113224183937,266113223659650,266113222611075,274909317206148,274909316681861,274909315633286,257312835670151,257312834621576,257308539654281,556419732115594,547622564827275,547622564302988,547622563254413,556418657849486,556418657325199,556418656276624,538822176313489,538822175264914,538817880297619,279308438048916,266113761120405,266113760596118,266113759547543,279307900653720,279307900129433,279307899080858,261711419117723,261711418069148,261707123101853,560817778692254,547623101763743,547623101239456,547623100190881,560817241297058,560817240772771,560817239724196,543220759761061,543220758712486,543216463745191,279309511921832,274910927491241,274910926442666,279308974002347,279308972953772,270504289996973,560818852565166,556420268658863,556420268134576,556420267086001,560818315169970,560818313597107,552017925607604,3723878398533908730531425292469,3723878398533908728332402036918,295012731618624758158037177,2416744297419810179582448144572,24989077518643758166367118157287613,2416735833167915194939288621246,170826325396298505237168364133011820737,2416735827854622320786284351682,2525695103050705262469591109834,2436495720376259463441191571659,37635789718500081963230,33797930334414243959010,1399409259918265690467661080921303589458153,212695059805520153130821520931770077423,295011993694757048844161266,295009779833293012843761908,20528215258356764188438848204869880,560802207338750,2416724952097614850520433430783,27747218134252147839233,3723878398533872701722058199299,168164867578382261744826546696288342287,115170185488,110876004625,3535704258564855341206421967123,135204780247999487831008955497707008274907452805397,1339507599233503450331789311464524487627039,227305210955804590183977248,295005647204103766481146146,15741011936721846200185857597640998,6302379005791967124251575430977202764504404048797311603016,3525793483219698919154666082634,305890850151293329282339148,560802207469906,309521760167618547120083285,302259497341767517918794071,309522645683402679970107736,309521760167585557207355738,99599683931,3060335283479269315645158265180,38075268793209763008862,3495149591802810720,38960820573146229903714,38960820608330601992548,38960820608334628688230,3026753237907804520,3675280381415919978,3675315565788008812,593748628017520,46712951156,336089347386791491111817589,26861305980577678692726,31583672463447323906423,31584104822205691007352,27451601799733551108473,32173968282603196322170,32174472690159508328827,348184804301455891679154556,33059466045735098388861,33060024498686499099006,33060024498685962097023,355432160788891122726408576,355439244338615427194229121,26861594246142497984898,33945143970446965805443,33945288098829181194628,360275537912893099765469573,360275538129070279925764486,27451890065298370400647,34535439789602838221192,34535655966782998516105,367529978328344006715773322,367529978598566581964640651,35420937552734740287884,35421207775309989286285,35421207775309989155214,120960507810191,129756600832400,116561923903889,116561923379602,129757137703315,120959970414996,120959969890709,402469848453526,411265941475735,398071264547224,398071264022937,411266478346650,402469311058331,402469310534044,411265404080541,411265403556254,48110946171231213261216,160547758838177,160547756872098,230917039886755,160547220001188,230921334985125,195732665831846,230917037920679,442057099481512,477242008506793,512426380595626,442057097515435,477242008441260,512426380530093,442056560644526,512430675628463,477242006475184,512426378564017,3927587530309964211,4215848693055984053,169344925602230,239714206847415,169344923767224,204529834561977,239714206650810,239718501880251,239714204815804,49586865893890972717502,191337842971071,200133935993280,200134472864193,472847183614402,481643276636611,468448599708100,468448598135237,481643813507526,472846646219207,472846644646344,37487819673484644782537,33060583070399651058122,37487819673484642947531,226526510551500,222127926120909,222127925072334,226525972632015,226525971583440,508035851194833,516831944217042,503637266764243,516832481087956,508035313275349,516831406297558,442483380261475680100225495,37488107939049464074712,35422054577399292957145,37488107939048388497882,110337102299,551988661916125,4630248007552471519,102284038625,3773381483992306403339210985954,10385831804612796554405292660101607,37783417923231691837929,424462765625835,37783417958417406104045,252568005337581484426898824344882745843,424462765494773,2535602258997208576270645039610,305894981898014571919806973,114634297854,4228957934562343909079353397759]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 671291928910848474232930656948637941020466905210023078091684391104641690395654098111210909253022652575491622699047344560053475535396238709806019738665489121616348329349427840985635428246232695611500971079501404941999212637428466613019632107786518612232897457956367288013679186878306666572560164251231424246383719598877635589687265299345559987759387916415477906625446807107907977830894819134774740497132901335007467800509508382706818525431232703987918667591409060650649754416327004115048826061324020027078309395273843644610402171645075037193052797868418794092189179954832240525791468232647221638187140853707791534495699035348943831710263960154991176582263389590292172943971498008391108013619727607995714281735857665922131929785761718059513960580655465747411488516528647637514534497577271706763142325388375572832538720529965340697897109733708891499581802085251694582275708850371857530414082731293526480418844952757310505477085140783350413471291228986379222377520228109234855206589694915891374645851417416507205586717524664070456036927127862146664110410202174430025013611961379516100676031442671496810723579844885637685719162280873886632706036240841824176477358248612997200426519704829567021360655191814995825555054795456167474028708749503534566627118840595061921002488339031306263748760410973377820104503334972180170220564851775246751553381164716947089857697249341134186507421698229688925091220254725402135741644834458391726344057272886643224741984707473307963658137474833234577150789019926987443414451808934124688913882443084346399093874877306159895267119993643038391021043827973030404562054454295047977950042136481060033778436255628299862851684591623627245168611970398437504096178601470302004792016313547226123312307476887352004847964866451423009761400475765875599406972912848737903176281428372597172173712580048565014243556986280142075393140496793620708440867524635085833986427861251134387380530536990741485010842730596606298396140251917496152026533681765886323135319266121801359653003518113674816771993608227206261960963715039673365935556033297144899500592094604770628187467190811649422142124052106490436717683273934103338918496096226563557758234355350245748815106782936456206874739123684621640454771842355003446890681269608687984872869886932380681487656463199193975035760520628066556539803029472640461537081234050959226333634845576281491362144765769262224928137510599260207565279329534340942027072936734877857846356842264866796519877184747179559402065814699571095900088279973695929937189507704142416183370988402535799971970352787112754372455627073115382981184118520363062130141642372518867692387019459500155853636584512251457120400088161541121669793137899004226088680585235611595305532397995413572404832581781814690393497471392809610145142867978803146148344350186092267815093098295159385277265521074436165583615713438343633619329835912977696236523745047905959050254074475689867224021721774757120507508538134450582985496484031370930834503412334633001307695772390599130044042458230438225442865560270963742367705192895319102173767056857703485203466615031578986444419752602240879348896313634810035215029468669711795737219495885781353417616629623964095359636283838205402821520529540090111006430522817468900075382112187074448444499571072940633074381606186748841179165893720176837048550965028678682817646705193756914420011727044038254209159409975561872223533584615023684093423635449716947638627343917850249118784073307209045256046969629829682648230355236468381832383092621132440995578228614551908138734232380836232428998504487510103188824194269625829950874997535727032613863724016409417649938588050636287489512051638655566426440250992149697532679462924381770263511470291896362670330116595768915944500734714867316817822919631672124295899455641911028112358593764591970143901045245790899069342613999316039631324093952204716319178441759127859025952090905027165622519241856141926735971120379670164807191022562346702213941813353449672927945669688882653264528093408676058490017791684003349465724511381867289831059685410549827361969586956651329270157419060895740456016789277836391384870078199134523213523422685450724094184147177337185534037502274610677749383170)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3377255187534002279948755931648,2505833662088422027065470259728,110875611665,3733769827966429944173468783123,3426771580326703399563829252629,295005647204108173386060310,3367337155829698741366789116439,227304030166014491901694498,4558164018255499812,204721639496670498505683745761158369833,6130550931679190519998742130196315040893330976712008962603,101211345453,3733767407458171298338078069294,696978715322273213097510593123601095463471,11285380413260711209325474011958431042895483444,115708039733,4268572015819476077876124324406,3060342537476944929574579081783,2416744297419269468320873189965,24989741192331213057467363187364452,20528215263192024294679633137406569,33059466041336783442538,28072112786036354249226904232858257,376077810602652,4233794912984699562,34805872774448708829977391659815595,302266581756268718383764140,302266286427966640490910382,149815069484073245070287408399830814094862395871924,295012731600610371460960949,3464769509604656885989145322127079426557145974465225443976575554851659,111413072716,101211870029,696978715322273232442242402471338898133841,170159358411083247937815052924868105042,302259497341747723753034579,95841588053,658863766345693713197981289656494737462105,37340696032472481895258,389271950136155,3188915816285049692,2535598624693243963167122985825,382673269658471,170160413096382637824875289554914743146,297430878387738208871060362,114632070027,91546620812,3367337155829752786761340818317,27586176753570044190909803967157135,27941639606689104620440561106174130759255454535475706144086645082694783986,228897911658028413654779464540889812561967401234085237806698789418844419953658,757354903519469059835588003437743744163103095248262143]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 464261008815500652345454727720477011950646117133222923032718837863755733773311444798892467487846386688231606302403417886920558317139309507282687707037955658984016851034609493534346398273399683859288897910160701579568335647619787585729407923460456040420998595881835495723487497683106403441782591849222469502565514239319219681217789134126792787143094876391113760172551219670400197531951065241621732442362124932765887887875562915510270099504117206188960123554350653909417622782615327689017494932413554232922690176429640451425965480506697741889062202200044387166248174711071884314400750056734775774638656870861531577121704814054818268976445518224248683877637382324586005554965717984836255866141065335425386754638304084340152760014603962567169841582908011899734548742451348847255118366352382020856410403339099007745828066322152331263786539393845817873671671177967939632674651199689252380965873231326034159222590417126587769794981686571378366998426854420817270496927714132372197604277323480851642144104620841784244938971242021856616960551021139894325641312135538047935656400595964420368378022954647176772897690807506661395630738859710479487734789028480190013066118057385032901119866966431243770843653844787532257727018649565766197884945519265596343936572753185137569939341223483189774174901358880353510021461078558198892593562770863212164946433941949349562965996814541828435231391331232886343794470822722397863089796945749937653849801944566396447640163613236885772061060687678164205033851678528072660551147034946507280535280936266481122649208563555854084248481338057097784553281663618152840349336414583599690539662557395124262369704358504615690305945918973057433772960335051401235854666132987492606356648485327655289699398664516882406933109977537103658459765986425329549187715216801965457002678662777351632419892451082455779773210103678267700798506938790395076402680490310018756959164785056225930518756282854056414626684972631946933139052801931570199910992292500757985134499635875046584765800858860606713993998000144940228738235292031813847123835775725298679152425021768064265982195568684425010900131207364935093178451224956018376820169742098705060222684175712460254030849656788559356833076195895586736883516856520999731126124272976402274322808606758831989961450789465043881281636425489811903457217062877291343637835068408412295261617018217046497694604362906219682885143232935609893898228625593037369723201661642710781664120924614220628484457830645350488858660812297755697612288277493289568162298299749853173502483280746657246985134501931772801132997626694083488264929867818867048712130580056058668429592319545666605470116446968854548961202069841981122574065797822575062679694637433820747399348813165295170014764679409632331694606746539849450591851834809927593919509005093947497480154584890420843860910965380516665063390167076733517879594341885087727419609228917029456839741)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [297430878387738208871060500,1851304241322616780525494457830490120000537,3367343204000643734258934486042,27941639606692921588727178744375158854737822054767305882985405598695068778,33060546916242468639851,112483800172,82955900013,631625222361400860412625312357990850499695,77102688583550947931347103852014474354,37044485240394988852340,3367337155682124784374502790261,4110107227867452187326191244407,275159607235239617199951386381386388603,309521168916921917546140814,3367337155829698736959615800463,275159607076763946997125635692680582290,2535604669322342036312996517062,37340479534194119316680,2773248033166826051060082414793,295012141214655439283819722,6277859091390251985568992513260353878067205612714467431681,3297006606999295235,28042366043830084113693,116242683166,3377240671420984715371491235104,30019174585553181907322048366581025,3410834804720103150979014400390352663447529510909336790022684878476796,113023030781,2981099865934131598199052441087]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3093310989278931573430351137993137131557732213039116812800199381098987264247413786222820708225101219181684379882950092444258672795243734752240697761853758730295974448326839978744396410567715951912776664433461777222339888643628607869630449800583611482281279820724393810439581440005250458857209281663874852142622713290497124479108524187939795720968572899236033245678077931960029013010676198556606800232042046593574085613779912926935443226434335832561705860990966075365091821511060934963696868183105224528727495453029105573211151580307949253188220865250553511244127172979541505567900957792304229021961030818447934490712252607844930846916788841036391683804211890853971609995807523938675217075847147237345638431894579559409829681485034323969949913503820239757238081367034156666240343970571899706418501426169797523652155238174974764778582305553459324098323960536226162724741504510003690935793596860323598735306072403533784802561386296040394252549927643970267600454955437187684491322817045356293334286974375687973427760196224002132178411723961360958918920963512309095108123344813821075627056108556005194136594413993705250067732457671813798903797446905661830903403458879141134295030302328965915963505492429310467351820135808168548742548378186164139429733834433329262154303742392459723632979318156067569544145355676292354731025985029515469894209117865863385162540916882009477421286141211335788344247232725939732764332042115050860119769615454137325002477427537994923172456584735029154656293339263216783116123958423353399099250390205746099889651153516917128229553667403428959758322343775822309805862290084722303310556762184538956904617240468329055856155259680232499450809494678174660506798192198892567552398827566454166233662730843274885380306299744581400642696030270228273263986948509882053615441519159482455078883741253924545092206851380224126442283096222216406488888506151409837077386271528147413498312801271902328188899345302991161512567609604883368041378385096873830757305650465298060382740072225952819160202113211623598769164783302841739321499922232375111538326684236451084481423182117034775550528147738759462515101375279859051866638480924746472438407566077993715590245122974189402604340311214188901842703013655657003138368375531469806750689289235031123070221413385403952626088534869456466800468201445092938655306464213574085639546799536066281249351970065463303322412241357338959994782329367611682826816611876873044444104096561399528992905809485828151961148520865985384978030437348470943932241284220207720151181634640800548950531624619248960846071303629711292662184700886983365430867946386355134252660399466777855500920152071990752378195758176095708351545372588048305406987102223083376893338611083708592093993375302560527231824820076609771440198018949311066175486109300896705704039102719550247776270323954200944022884276890626953704)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [249905248999749882156587609855086532110,19797929666754312025852861617870367,4558164019866113569,11285467506272755901037916843954420189208647210,3723878398533908693135144031870,37044485240394989377160,295010370147111142921770656,3535711512562530955135843833613,3733767409819642805337719969550,4060590835221856577763650639631,6204260381255448438399713711823713119750627409578442004281,556418653624122,305891587696797107715479357,110339331902,101211412287,3387157498479257399412772247361,36159041524856930899872,50825301043244633607370455393009779696760124953591213147985851,4558164037853321171,114096838617,28383391812807517980234925615275684580280433997563035433271291180376561663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1116741504936901319034994974876383021744518787667200910522983078685203631114504924230327656935056445230159090375030839462193977646160249353270954135502304724319199788161334747985700708316664273733098868414844311766938166401548385151467779470113928710538919973316429790320668385292935504860711123368726502877537157084646125931522644026408697374087781312191087860178614798234417376616423372954180111144395879738636316908796694030841497090969087241684945382532169127273317475755061834799931235917559257834556650002664183330150016683015607871567372708897158103959969884007889054934566800154884668184259345172412567570771219662207231542227877324528832433681616720389776538756010003218804366289857551383800741042404966464992881543855513078100757223500506519175001828566498495424007096187996392039159651047959871731434588544058283481543395818420236708362722711147512688120326918191951786966032542208324565114046147848460823358322738735969963241345965598708785638567692619689774705928650597270940733306024603875782073850079160734529801737906265504088522447001059432012921107439687474234108680148392804079960309987719384886372712349909060473742273127042829380969806045664306744843691990526595117045502167973811234586774370475443114050851212431429186049038353095854007779294914776898544156357701670519988010604608611822852151144259933626320505833722543780577051671892754147286901724781226408439198375982191324700478466203722299263082755378397290835586504916510777299600675578790614794353062303614419146241319556995766037946212202978908916965112750571864038358512103967570152223242059978496585120375860781344103875708333010214007169194557692479598529423607505544187934135466425636507839928898932864353136312377101306892418280157403856815665796636322376982708971361255494192918916797968775385886394276127930356764802639038931240782918994075562749023257966489376090555634718738754949116922424923741578729463304646790898547616027874796629026246124559406764653049984088508058315783398050545066101965962439605079024218154884683478128799075869572991078374878776858489793881294506044739652493782160807539590615496492277255067013071165118549128116316684658726011005462165780631070033951377581870705589298807798477287818426629835335717266543400934614148999269041252349168701847080060521679982819253433183741315962534441176916900293181700297397285141111115732308183190198469669949545722033924250322491122538850190811486339783530348056423706636657027129911257555858264654200054728721692041361336179500432627678875927110117761239386401008328243691853825049885617125020863798988836754745964868866874710801362085672727208652447495943677984982543598401641599619747609941544279352943284581898856457105752540260819137006249209850083606411070409345816524188235002535241364808028574718787181563276623145692186833260693763586524657)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4143687735260190738,34535655966782998681645,162184396351985054653791871044833417264,285334240503047360043423793,757356003571221733203090052687461964850168250432919639,372367600248352166950606938,3525793483219680904740856797276,284125610047548079492995166,105504938079,128152926073697919178840162,3723878398533872699523302987876,2436545287220325404174139562085,34093060229596624230504,3723878398533872666546276145257,30506893365324092436534244784478316,2416744296976998188243654842477,295011403236843491831715950,556420264433775,101210298481,305890702469599640033040499,309521759861241826231228532,664309614093431890942956027648264696371321,309522350427382521453516923,4090301396164705704361229621372,110874171517,84567300222,37783526084392492177536,25151356629110853625134670737610881,1029092311432568960873129787233581675452563,110337497236,111410911381,50825301043244633384259533637025096322830516665929176816851099,19797929666749884663212764908787871,420059349457093,560817235499255,3837530919917459705,2505867515406112694778504812817,4125668937894861074,51428221676678079186292287912026790248042598929324141079075091,1377629854744080485780309690983778647415069,2436545287220307378778097260830,22717497187232710561607077348383008,295012141268731628753131809,2505867516881636036898039404835,110876399908,3179184782133857213496648735014,305892030166734806952057130,295011402660312362194180395,111411239212,295010370147117765495494957,111413270830,102822943023,421299991975346827252135717672800087912385862146801760122644109621,51428221676678079186292287912026790248042598929324141079075126,103894128951,406215605348744638285912377,37634726994360536996155,297428516916231213524130109,1713513347334207395030744602948,79197346118,28485069856414278293833,309522350535468912777795914,302259497341767517918271819,27599103485792448584020,305894539031988820267145562,2486010904538577139145221511524,86177913197,38733852598609323891978119942707386943023349930382,111947913615,664309609712055054976368295504261634267536,10304078169458791172989369095231891,111950076308,102284433813,1005817131491544807280234250993822514974704120550005145,86177651101,302259940045597693493189023,37634654943363300268452,49587172167257499638184,1005811286198826235658091190386978431651306111859300778,757356003571221733202684384688348302875604907021212075,3763491271455589190032745699757,27009294301716199446958,27009078087144321030583,20400439420085169225503688418703832866423908766121546989857982570608592964939451603415,394962075606301460014333829860258878064490317130176738765524867549,3793203040733890052310565657055,3405132568928328161,1742371345853306816683159764288215989623269,2971264038381188314853628320230,3060342538362460707106332809704,1881890119409975819183727548908,113023687149,101210692078,3179184781248341435960600041967,6130559910779473431075445322112508668633862565843417307645,81881700863]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 13775143113283389357111267364931915258308674082752457899240250251419158661802837809937895155881989286896794180086221859399574995554205763774241585037094197306148274818871324331255253349813468772224318680669143458240494326410024655391161983545088153310098705279003095870037453196865233334010078804025995561572493895892041873379261804082873229828697687304399534461445560998587557574794553689140983739194578036037304686567055238283499084542889417924310278728538125475457309357068531178317678965640096662972463778533077584413271179981951532724798146669001412124734814344535317285720284466906669122746823879664499241782357647768104114996706163193908954413726701265011976621614065208641962136353698722529705784398689646753538923306432181257146102703882236473767853221462111638618652837731479218838700269260719033710210650006167322073452878268014103999425694358289637334567633144233275800404613772332281108297697829372856170452847426993999537553022220395135334812994412771730245496000992362738711532809022311551869493160277238317612300080481842041176582793021301302203917284180810485070768275653925093194592039431333288973869758250460609771733919086362865169823595872116406301207785377693664676785030219243156276268110685247173047320395474983330683586868073280755064852548645136959836072259559726758812602163954728512622678713980878122897932942087774892609715803283274830501357546270024991160327899995896583733643174119904862421741499199162767053585858289792443576484573688336689401825286022686855089472392527958025011703977457798566918168687801887159967203443369890021321046794785658109465174024968564793471410369525397553939819762780467395489777229131413308907160813733950724578914869729456249446351554516913750106677928866699230049368162695206054711095087113386880909670233356898781257968583776354162304424659461346784823424140823509580859322865117419373112887962854434861454996677787730760693612838190602594659460629669886133025126521034723367062128538979754051172242064842654093331573534427767229174233956848860592282763472384122618811397368369017414279381837794801513305917961753607254832868334830584105704879533645993564966799599531020915704455312720765861311340073565531693727495949819663599970961272512154878060477571056565823860681799592128794670475276370878879362680818219666801152534560842934740776585938719073456062731561216010983057649773896472258975294866397533816349182885582524245499538384204625998182777109092022088322237589315808243323543715330422311522329743682683458084109235831110833476912502178913185822558257822161700066509097941546951443852772638345452831741829601755984386701340729816287349153865816277890027664270740148968856368727513665081900509150321321455874964813785777837169473549044159375562715347307070894523304817709457855421722513840927158384893782497671064986032274689234091106718805563899189776771794229836014231095960879363258515989139026762791037528288940001481373319786531255649264158600043082594508739587913966818118009698232657498718209575522249916497982641995047973507884187388259765813635614093347988655256351597942405439564820082222108304261728850949)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4728253491041177143774593295017840020105108208,3367303305168825683815955045106,36896965337597373913843,309522350535433726526888692,30507289554499599320766981722610423,3873559716936424185,560802744474363,4486097646648498940,3377247933536326666019334068990,309521317409637418506394367,2505892906980521346705449622273,3525793483219680904748104555272,3525928884092087371734522665737,30507289556917450959996240072022795,2535609513438380739713577196303,2535609513438380739717872163600,102286269201,302266581756145547311454997,5263329801725761039705336225051919478990445343,302259202175839138057362209,4630256836665088802,3297006606997461795,4558164054496123684,25962742190879372964783418978081573,30505982130228837687531035611110182,81092481654303595578169957947029297961,103895571242,538817878301483,1393964742047372194545307803202066469100336,2476175090564401294441648298801,116241898290,1125518863953649527792207782608148443378821927966350134,115169991497,309521907741522755330186070,3110008828216264576697094708056,2535534551182082530048075471727,3260977809441561456,301050571450086498612484989,48213143994893400820318803336955207006926182731132962110348207,4558164037853322160,525612465724337,222469064901398921115245491,4120175154270810457555168402357,525617834433462,495492337173118414265320015438826904624060,305885241440401392973814732,372358007887384040822152142,36306561434251078343634,114096774099,3733767409229292945178363042773,416350219666702524284495302233467871916157483854133310176505502703,3110008828216264576695752530928,853093855982360808359468326059726391123464579200130047]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9006688571306578001006124268254693157000737942025607960407322092895411131228842165184133203061951847580482581243094398024614083308015321221631079867222341046647154840577257192262541490687842617061954315336754633582163265692176834976861644067512230150377974447626418731522087348109794079669610959852255511102708368653697528471643992564713583751986295298692288117852101998400888790637542666482911200786997172551989786407504985121666017591405928286239439121579060406518305978366171855478876673108586662054356791377021355854024375432310883784263557481811738753399368587964449000176274195263841307206649150066179956936374826489300565780986435776895868917695982548454971310987589661901965188373630170607832333916157116519700554493127799716707617537903190644090926816576044627447815459358597066360360880094070607225314456274154218608703072851105267637860333943762205255130968481649286378305034381520013697062024418167641366110261463285645990824321322942353893263417453841307912859279577265346874227646787170774565568335416772631032934686325854685856829757626729671185278412523813494115887686605527010526516007044442486682264420168270064372434765270258607989470407595626219646139437378190393583545233317273900888869212996958003839305812285185505746628542823219843619635061457595953269839773240077998999065080339500914827945582126476806368472188397323882515808118044163233212047744760142990837505866657003191355485490134205399556652532635896140841813507199748134745921910687617936481627728340735538994662868907480721497224306242875957302853203024979578426781347349633059601481500087375555051157872568678606979906839861060233444403392341049533189473885208826313963877066038659420342441736795540138344318055337842649808171689202585387069509411105370529923324187573683725863790119689846863218216441437528667623639970268218993782380748276092865341502582703617450179415422455124843063838575709824284072051226591238671241521569186466215976114493075712300453904195165489141733253442949443188384626165000709982854835742849695075879702043101839942439556738910133611240080521095111895054375842967353128901511593613991190782076031318635122767423129126237359609009075577967449451758104107416004655261512955625264183392164893628227523946177952055487558553165836748109823331128798872940481771179437522375239815925908405697637150967734270495960506717218943332677230123525507672844669473676113490096264577096844344654366578687470514240121509233752908546197644504787666151070954212053442951005356315545455021444939291707834493790358145416230304413722173116987435120838470329079066481725756651209204307157539996703414267468873139881532039111550031089111883719000508420896674869032298025974467098417495349542436775913849543220135470516086274972287773649614336395047860946894794346040061382132675094779902777349722644277978819237839197397813970804671205156382142312451987239480195233735564185058639899432447483888148140565107394711081719067652191303926846813881921188993188239072591866512850)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [116242881536,36749283289817326230576,5885393554064135842324072672948319191435229023304008506479,309513495017344054816709748,1399409255779554689429230941960204286827642,3477168186423909509,170156843362579415745483772752447839370,3098610698277526667,24341397401552581287024190825045156,2535534551182082530048612277416,228896806839349813519198598402515533188440018650412756888775445241761632754937,225988962712649822295285877308207537403,3525793482629385094389398904060,1005811286198826235658091190386980350112689777652669695,348189674241891351000784128,37549328860267394590399367218078567819934581828231386174799687253257231625,4583658306730346740050327504596317080533552057248587037835828973149453,2535602256783815497629397982479,23123155287662647065433649210891541,4060585991253355815747913456918,112485834007,3377247929994119442909709016345,112484326682,91546819867,15543226260447460521028044329325629999373788608914179365097170747327070640502871563582,766318296362252512344050342407452860357203584298130758,6964426073163739284338191649187106166113036669887982214474,249904681062567996982391918669844487499,15209767090494107580343505154443565971357867346,1399409256429334673214073232829960119033176,23123155287662647065433649210891612,1377628526490403041720671450340206392810850,848835325664611,15603934663329514554494269879413210638366487644963294303776722783351603457876279205264,103778035609664949464435867131539497991435289238933,25475914801686240834611530360069533,3367464096582587178375285710239,158551420534171826566767229710983248157686961870114195983972944316292723590724392520802397002438356185853350897724697262214034772945388477951]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2610511235301527054401836015027800176567628846296957412599420225096483928442690875892124142317707182385931471617910323604637572883340174254339273902309679150096246394022177274865206528969633552470336444764016728343013070463216103008571514963495763060276701798103409047896861451240040083758147409256267111183110126899614482598505277700949643884095939794724010412861320554283281632184332993324497869365356470481960099128867592038414296336814696444569594372863259597262106178873060347684284075713321565735768974100128046450915216008543207949669855873423825180821074069759605200530121193603837885235036590172433407184696895201493229341034139336769131118892741709636157249394708284236810799721517649147185229077110858694954070080748753348418962479161800849672046243772093724686460014370589095422035491610062952989706968341821214125569081385379475693985055910396933714292214004292403667378573098100892083392559693527283956435075464227140590159573092746957463175665879767646632556000208630394542434554924796255890279057520165018677477714900988215146795486548901098792509191249121150561028393381711449881406172933849688720020042542725698730904111415564072939644221339490584965022871345497824992784070762107151087491713354457246821662692601704079012941215931872190389076989178436959677442797489734000240475230903109238974917166079172992616564395648336256476846795497496097286291765584044321841358616990904257345603403242379359767718537869181252594066551995939080518194641550718684097543361393631049818680042422087228768935045169294701688926885791589025599173146734971221789520141259582669627978603128446505552202082160674059702533847548448129598220420677202150409192486000206886595127427499587431446183981958461524301307554297753220866836878497852708847370539878310759661114028162173245375371846328039300024034315044785508198385969605314800696280531630647021728247231848843600824643693371395131616179403225779711984509995995501134591744324774154781054968415889851787997031809918132003178471779296120019279721582185330649749185611874260358499616663629524137127051220711776323944175414833986651640194788055753795153443945246454852137066712499266718163140716934881552946583876647769108628113552117930566637429674950953444258693728267739166702130338972607446980937154936628975667566122072692163478751966356544709956796805744181111553068842911964329192055322209627916870686423504891271543198021167793933038479640235932875876936505881775185426599865380089037503262763148684727204875132939884552636968032313248170771835255767009872813077292419919828735151419532509397340438719134605280307302546466757860805983416210441095946831565464628230800683367492878865293571174268916592183218587083671382052340044612194769343939318801437102898617578878902922572698289535535117486357588306304155288501446029223644317645301801784583513522636822039830609630423797751477719096034777524658796351812917274785219422)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [154205377107749691160969843295613263419,20771693258129254581605861172223550,51428221676672232778313195903838631536278597751819397883665983,51428221676668944265650491650140809364026785383411240454233664,51428221676668944265536138829060426935716898663795221091753537,8519146871992133297895605837012550,263211482651220277404162781120223911497,309516889416123898327113295,394962075606166746097478049074713873879377422904791138797921410985,70000467994686491212189870237448334580537340889786407498699274891541776435384863450861689836662988766,8444703850890312800957328473832611395046328978007005373206996503019547292246148994873891186057199,169602038185498735106593869334777480279243545579914025258332254492846082573219398756376575]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 747955294330269723755068521662443956976961526235847513599036659676564148538039723740212646501190031608828788232449944495612392884953527195804330182801068703437505498602251449127412396354554257322129689455767967100423174728305025385975500171001083423283487395534781273639404733137159566695010387857258467349084811091445677272685599746035585512943570009753364406595254962152762394486020206527268627915236108849369871587147587878081210162620847705303408618331848230057014231435461056639795374666685234507802653433598794821022701768558279757509570241381983106892383231579638809495890685290988624489943391169560513270693712298716526718789634014590661143611487161038113988576133342242659391683741621348357700054277779014171674090986821837638713023630909191175074292991589940888654405246140192251633066699409240064794251861458506312708585141711320894992368996877336791603168927928054537937485197105906794311716282348596955707050759758619862981835331737829285868752588438671329829961872710606631728621529015090145222703601656797886862681949294237205156309974629801968304513914131966657432446205207337272139710867434045218974169681743938185855259672516780680913243694258171351801080381433114398608004783277443413117254481154010609388194404793275523968834438965261230345188666103629165938425940078666040263034695499735229544936447705871285718797192300036104625361582374897741180204743224613010148906892956969950572231839307930014913266986641365181289537043254577361721818868057840784295302354820759907064311189884460446159006087788023701914979519212780917833074530072609477517972760825140811935483822673541853166227017438021709596573608807999807172849348418517884768360724650040970292846370650623436537157235537347691219670052273937017112970507078057566351148225474260940781616952225807775686920050705834447423987723356832624605072217075822393530523677490445792319685671329903378882742658319411444451136632869018882565495911745823056661401475321382537509949845691195589933471640183292625946579667591248365157694261451461330586326617022497631828488438953174230202574286511937912464076108913181135801129597007101115829780718214358966721315610479836898064442637752198440407034313072413038557748439515993729950112005620349597010397348653263977950823742510354672076950858556286089522078630925399196728945192502952451396122165752354942521080159906734001177800875337082011913430462533806580824575011995017409034695363066544356709710450681408792700100070724450454841924100934968143125904828943455549882726548471715972433069050562315309337093661520546746639723216506952131150878349798552756817059610125468266297876084295482796198765517876210131298633122102021339211057956591683338092159179714386324923618301279410592689045701780793263579047067175593498335032781484143852140944773577059912391964)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [48213143994893401623227300912440658432537352378637584066322582,556420262862999,3050362845242548135563302150296,3464655950303772844314423706681989214160816835723923158201194372538562,309522350535433719812595919,20771713134087214172995318522618068,36306507316255201632471,297423793991242611088367832,3367453216250210653309783122137,23041728512204031320828364357771482,398071260979419,26505456217019997886720923904579350852256217870708421452950044463543263549,383167002414207952024024022901933364040995227887247705,232515309628015943621677259547045352450560963094614533619174781131531873329540,114094940592,2416735833167915194936870969777,19473450682441278790904453565653428,33264419554140552963847993113387446,1904774466705124632541079227434648246948231546183538993686906905414979371162313208,10102941021532810779353108031030372347836071999909248934399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 90724623458396987447328191319145384278955895378331099843788289515360684722115271552169096989409196225896297885661810937046385069641606078653942839235186481712468328921881990018329198628828399931773495736502292626274924802651829862592577152908622089298350264934007672085335152535389019774570432232034123015648604089992698174505248250705719128688782197962899215221475414608331420266312111540594801438851013473084584951562768604873974658973787037932140888576201897125133786575518220846832374927104553030496626785195733574440607642200068898349643389769234454152054853012884899498252264604917655600108830140436456788739283902652508730413398268794047496005634441219905179765230372023752918150646160866579138419485988696059556829355252843081345422030714053281816650973620397268821308141732715410516500706619459133546832803978519421982967534374499541968273192257826718747998057561683773431257041203591064195531244840162766115095011014057056250533275971245525705523764414850257093437419434280064406494844600283172944116150043026130059136153928640193657974399643546205917641453218694297586835752984820535651785618072851885957744991051389891229272728909308599416976873370269443353539991561852651628408308653458452776255408957711209726666993174344327082181608768779160430550398536588569510318591410978480336392102596530326842929759745864932340836128244013456554533351018567426585471615175562711977383262499735540075195153742436461021602994358650454828292378487736844547685264933382141722216711541397512338769485129971797475876511833569977316733232892004613348926496294499839297111215230291990009188925957564337003393058119632209003186222981847668262614595634485786482134727817234628394493128111328455962273695973286512306621669291589603233435477416977695070767039017445156631348982758920833239792807785964885712999878121777772249432134946464110337168700452913753040100653857525944171769430650280207209941011031921907426973135075581877112948735483849933793711009820717704671242227537876652500199373824558405780285237616708887420077182487952831662867026021865766321340441266989796486777552075450238328555870861342637466738897605280939351877325914068768821589612438034352413462730965807011011147971386989476570692526460311425706653658685583540563441451794931131711276005855247212025771050083149150015209694552398588123995002717258304036518948678528556403050743224367652405783069777113616757316554929766287792421458027645024553104047013965481198746716716473445137785653097471578043043165601364726412386907117342777720449216695260843945908310409724079321628616468939145609691213545555458201996991605538452533710542122635366687910555075435269411222313531593266400933103423455584548307781782978807644576210566007463461512274245720351205292223361372914113602201007039787024828905120857133015367726395933748893461181588063920)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2416735828444918131146063749654,9220451037643498783299617717658836124924667159243569537650,3367343199720872966578720350835,3109815400085126236027799642743,3235529323366698853019000786689639202400527970836739795551757292184381,3464762908099998722700585639555759090503608058867341895658173739869006,27586543299884011492598830340907855,226183924084608131158509204197374233671518581116281118464983300667413597692784,1030864546309604252561409876934552588492032230766932365020916245665188868887392179514501276565,4558058453864948644,69180148640713431002201716866099781944208103746250312611322265581373756404247151548262905516602467288,105699796056197162205307716365393670967250761997224160387777500727204420993863264175118410760857316546828386150744102465648474008335134532599,924977454482678501235640611673210989709420793526887423]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 589174789420940824768524223145156937029968032091683708600898153089493489097262822959121297074893706334114058824313805210842116568574843895332735340464061861953876622390955741758175058210928657910679269886716888312970308001856460287456352199305059926092475950398225771041195591530317430572854130075899396649597785655623805682898671302432342123615186208899070706759727937221776562213510245935662841708698112277256172254005910124373522292258787323271394821408209121465670347676775771858428822653088379938760091287204747703012867167664967625755513637440803032082172999884824415242544067086708826743377691487798685628541785894485174689228469089048263555882383315642175805157064634773747134835059934674105618560348939229358776885272198134275187380717482591553509466111767883914208163791819111622929967322355010759129466773685106856956036438177094627506855482334609596963786989633359275605175296911355480986780225422898265846815355426286735244088163025547398975298893157842985325185833826998437199134607217371249996360601341845745683439660190600132817701098615595909396193787311008384179661911201702553378222001503632330228084025060305026210017928506234647347018904609606860087975224933012718764084614833800742555076541255713316838526725425410697366726191309802561088460119759791863379534861817784989279242512760527584310091703078610509712273075742129717153654605596092896858262168102294148178551719495779746587170695859917229188347212398240791570250754923364255261835578592188222883281276659180374582827277611931506781335376886609101143119174445303256154257201500217725918142891477681141857925555914047424897015515009607073485387518995301709446656114125006770090550949196005019219242165006243935006286302180875164783194313527204399232236882217241944146443265275361326326836180724841864741242370182407880915524965316308342853241386861329916376080606533544654267839439333410190083667839490423847249394486704924115169870734241128068202112367153618043710021791071511407878786020877007811525049155590433984559609752187211363028401791798520132126729721171877760348289430897362573390264889153264236425258759338745174392913771597698742695324819977701038829342338509394822087174720912180816636643595460960601540026461388130333345666388434519873016039414758667432410363987064935364255998873883744912048154940749405882691988114405586305309544080715851599057535294722517681515621220212394448636664699461281856299678306866170125430042106942515086476972601790678301631216559337165954131861746761684337132259263902640166318902222139421685405066351146076769314199699586910483279151211819758723566667124467649044709164581271167455311527231674857279409387386380900451742402388898455854981639522013003553735961521000310959158293826343787842465367714961104760773069196001427010615548697561099921696688381311058621030880912147911953349743084)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25151356648453666738968737533436973,309521760131561170316043319,110874043501,86177981550,112484983991,3733781910583041524623105074360,696978715322273208258412699375977610355897,295012731618629172310713530,276875449492844469414929623,168165922263681650598400646269689275615,4060590826956706340654743364832,279289906678977981116523909,4486097662754628998,308312833230972658197931400,48213143994893401623227300912440638618243168894865410632099248,302266581756268709793834417,28884617533862893219297084610586037,50021832021115136462183905487999599167393559752522485505107388,168163650316854701795579124603403544012,36305462417371856414157,404842334245011579771745711554204648419092039968179217556882761210,210648891168732609956356814528296464920005887857674251683712247295]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1029971204681027528235983283584211506123216433537477520364646885124606662332577660951245181437925894546930930188178207610020128579438722784738356943427021406776708765155214850730354984780598612028384872936886758067083499606767292022705139329899954075764448186443355223476152482162803506146246292930443248954123093761184371854432554985739103027845951894060720116573984425847381433329460001951024662363374098754470891280366735708749137773088973488384136644484786956884979243203837386533321194732696375954497026475125105098456522025108314736688757815318150812114828209877948532599806368596944481641509503989375856769182049421126151266230712680381198600363581211425439285733547763230428326499426838412697425352813282692738228609628845691090883183953204815126087685775702837487542031769659468026126400685528352231187197956916989931379929481345971432490306152141711187733995070758995817915858966955058957465682957273040742972734918154518322007179163951504012387746831464214604514393823893630747010464281744283276121183156883867629271376082006320408904366192710955575132762706500315541274556403502935042287335829150603253510016220357509584715971768454642794446736241232576673640812067778502512387803843491936092883217075337829343348704632763317164339373663818667378904251597268097815744534796511153582767592115478135321986667425597917458916274605356746964585619274094297486886621417374642110921743436798215525237287425226245265084909290265775183035361182344406008300497979617536894013453649627263340326398564247027515475351723940341776737631300576643482027208731064767703180770979458382724163307971971249277784686631573338455107183375459947589127978007823516660778816233752786088472165984723897399277690766921523193809350277304889083527405830828182626615139942193147870003709025120252418680468624794761764654824840087118681353254243157125353853821123821722018589475220601571875781253549042009427123305270407179571741283442001425581596500495985058481014905369973880602259509765113515720624605284667777550385870653653783868939174327534400363304808177134801908709450651789889142338933501065242538984099558055419410024264532941751573028111109621197409331616020913657596467848081471138682353380878553071738036322602137515120123947227712656136078366653149098982138484657057534181986681008190119872963232724478222853571625602969220385254490657619728821968451552859181146146625832139176790864871754773213548769917844704196363148937546778876482164417198981247352675507234009705548060001815420075078948301035416000674867787012254131698675266090465950190437761920432866238721488643302174666612726451643552461897909439606202824539800928131706784495737419055888028203588378663241405258034525138347996059996691598813706664180048148865986283029017721094092576799743228063122856978672550700101099384590099937130995255478085359036117004526990463111009)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5885393554064135940335363880913163889991571033058506352185,3525954288801622707424866739771,2416681425749801515345052083778,398071261111884,25151356648453666738968737533634125,30992779772593399954101034591135310,547623098328655,295005647258153567937766992,57260711428554146195025,420058275718738,11285467572734236879361381311576828191057782373,424462761404029,20771099040865178006999031496320640,4558164052885710465,162184964378319173952458463128876820100,2505867513192053008590448141963,305894539626554149828208270,19797969280833650696543419292231313,23041728543638316726492927288288914,19797761285142696344666353101842071,2535609513881102505116381750943,309522350427380325113800353,3060334074553449714211733907160,80427868042682279378929997840485328604,3927587530310133471,57997752392816078759648,3621327334833530594,25477212286176588612781986572216038,116242753255,309522350427345136446744297,29045579300823467150449069700458218,1393955435828610857809000506719036569822955,28883300214535773545715035251451628,3343428348802285513266198574586748616324144938608811606243988272883611,295011993694757048844167069,27586345210141406494302869152999327,83086161675905019919774934559399487392,538822172092321,8113419456593764877274853830436772,28042438110221288941478,3367348039703904180576147089320,2069045076066631457016824010853709767419817,252568979012039972780265916377097742250,295012731618618168333969323,58588048203174784411565,138851130853304876067664985190708998646822844934067,2535609512847130060672430942136,2812750898414128418766790993850,2337507669620128715681066264515,37783526051405264529349,862029465200582,550807455389490901999745014548993350845514352188598239,30830530399284500837716260341852128,30830530399284500837716258462803937,763324044793562399015396237284578291565265694562592747,15165791795427345636568115881412524408654407662,30992789678532008598223669998594032,24989840239634091834669517110913012,85080896432399603654787806151915087866,1388510915442817433831269031899682734680063]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1875250486711934215526448966405449774838785376256543944010057708464503347097711481011895780938953167141033294071909315966710734360738863110041417664034542224511032221278663608984153773946251208950971680847073488204770946454738336590641324902964399574174941007821814392618096485728996142275718238134622438899061222736185294154916775921666359623404422725536278768708798256644547825959432050166543872980496757938159140246018863959726803811691572505184036327794580149957902695245723739587516304738764323879430338369645527376198214117859582739411559119254689626797356579289565592327674246529621121040478465577482214476483884680266393689387904706851658379801407240770990502402788891104881636017094807551077466462983793193320632112203044712142055870426786720970876433756809610239075363106727689531243691390014460591107922814986135226275009816054770729188040865956572770131618459437501630964823029028545277984465483253644796253403117428248796892296146044134766668498413201202201041960366854984812046477171520655006551475475071626558187722907255292005832756629620065268952052915485570101983647063837519195418306795131344892597710790887310032080636364837609050747439998730356739594803292787692780349744455238093111776780387342346564137726292404501084113753282335028672921230119396522621415469246862548457931529600824778313954341379760110579154753152062240341299079326269552798039321941224994532701160699638831183689681748939923483184695186910593477906028315627693376457672649062465266708669366133262149354191729803238695526257221220863323863194269072705873958116353209135897197418249426179494655634945602869208169234602020926673695473094770093549001478795200366997161633934446571817555753649695351019319321110071760060105059606341215991579318851422577630233474431918022631159649410023388361979852241477027597362394598996524271010861114144176963416602368173050586126842511489694452816528745659736468138133860539176533836771750515577933818697051679809167617839555973396930054024828000798997069130085201524749496441210828704392185510130470175523021508751164374164761083805709873814249653998619985041678248716519746739962032682812563707034229865395468185162136179898944191263610254986182051722187020156690077493192805806949889534628553794763402355168131304675115782673257737414802655629169551663151057760573462551390487429993162255821115112613097190410293693812561748535828476172537326841277607759431786828402001106090176718052320752554435997601740821274607106966676326125039154749951276457416387895935169959821641236409264171405948996457143135436017645518602061291259407978321642833738688293891983215478688198173996418801024069968613377860388785794460967683959583986608084901443891359244388714662382532533462740122173176199609106351747507425745300372586946625636618421441444334297906746923321166077645535791868856002983136530893031953875721437343555120851570988066182308068039501370394637741856971145409503921572869524129790959216098361712644611206387313298035956777943072022359831953150701262401269423187001866733308)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2535609505025602478228135159818,3723869935315031414004725884940,295005647204103766481152100,3733767402735228284338795325541,420060960073830,4558164052885710951,3369068582705440873,25475914801686240834611530360072304,1393964741722655566853817956724445484689522,101210368116,696978715322273226391857163640258417698935,3723878398533908723922275444859,1393964742534417457558871813326037928650880,83493169282,20771406056040140319319091126741126,670714441967751,658865096222746400382963514737704817698953,110875224202,81092319711976897402439021695725086862,1393964740424858685848497631381590712789135,2416732202847744537838707058833,3060335275214119078536250468502,4090355797825615492788354885787,691530872190513668201787695560615925524638,3060318349957280364977865238688,3451284597145644881976825841198097236306989464227561648505783528859821,15543233682906165127612784626159948846124845980589421623183862737501350455885031188709,295012731618618159744035054,309517922289964942516791535,111409932528,389273023883505,2535534551182082501458357332210,4161697735454435571,15543226267688441827821495657554120291301134483524312324011091614855506889619159296267,9087470332275108326302838331418894,9087519874057114649233279112325393,25477212286176588612781986572380438,3819318589715687703,309522350535418326652201244,3733774664850516185190281849118,408133343359653993318627755686858961953630973951270948027830610288,112486951281,16815458862395664036590734244197591403227163005,30830530399284500837716256315320702,418007978524351917470218450159810627844961666411830141904271157642,696981374102783335374034364892250561456525,1393961414839543386097941599314933655021968,2416744297419774144177620953489,33798272643169490905490,3733781919438559667069225150867,696981374102832885620882680437318565538199,204716771243065565530794877637966473626,37634835091749662828957,115708176798,3369068596664084896,3763488852275532119908618774947,152214456147527811946896760597333584299,1137476868565997187491367007862351731583047617800219057,295010370093067964573854130,297430878405752606573144499,658865096222726593342039800743729032374710,2535609512847130051867207084473,408133343359654006472321028295002368412296724079848565622264539644,31436801094388406168061,28485069869609223137790,3477185776999672319]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 413488690807443949182078390733952458626591290067536485240853350902964086374008165554566095076590473408491488030095645894613753689103597499247057379453580043692257085712036895190785435306730168756490316795802700941845676813884350542751312882061720959944704804293764067009658891449871488004314019102482534977770060680758844596752221932774552339717400971314058472716459851847451460783690454280576619590524952413137137089943266477117613069587421537967019491439920780412875922527107471758560919074888097706087453267320764580992267982125218271003973136037020793176166063696055277499659818300265221993785081983475410627383339460478551861666188461555744508381967240913017385327597106780331623152154262517733989618986315645658654659470449300124777669289736235515445772168163197290114176546916683213816130688871598847973260853462139622001331347348739384732417436381942574000133600548331758829150558002602348574638755833737261863872979378207451416530124741865123426557059267760249488566471069170110573823784331841207188089566921251751235976114020335623272355886240757614303474657808320760217916903092841202075457792169424138846693586934777765134554929768551628138466339513809778873604593670302824558965220705266594167431759564440871866712708396098029828578946581224636224878152490577351980396513853631572319249951557484451957163812592947425631564672847759030979562231192868663086484485694115963559077201210537121646435444492401904079253200466960927000057947419561723413623503759773476416170512406356729656281103397217751400986351092716379445108144701815902889941003598012038319527282639070319773599974078405180311424501399319295837804289663708219096577880033431783376562390050262387006756095366663200851619754889995004026660088230196215125583618475903233047374920628373591470112397686560183283252711783361204752806776354934710470250667469435033617992273159912911916193544096813723080209218965286142420943747044196102444822160813863532745900806043278763574413643272399926870321353565914603879786700742972867012729019778497594371903022908559263388195667304365776604131426235636461697381617736246186265103546950264859427034534299741106334351246675632184203376003752896981027468499144511134287172235741582796386636133485691846962951261918120458824984886659433490584669805662661612994368287208200793400523244114222643294985364152296589496451640117599360929789861160868852220259675398333707929452832361505242118470971641007431938277167691287512399575855028950229707660347515180809771266659887451855970819581883843624760272809923542692893992915495521979194407667296394782739539763003870281206103513698538094163445146208130493362515325545689214001157778454644159722421968991917424956300871840069442669229986138508538571033069553446551100090405041709524434821085175559291144287502119813591480432943405060909636111026099018154295285404681683105119216734856300288717165477834795625193043851924736341343427472780854651608553029000735491718768369899129040335731856023275769113243078495637293606869864735599749)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3733767402735228284338795850240,658863765939916729421681056273052638423554,49820964765582762856277790243599579346756540900856613724465723,276871759855834542973266492,525611391986237,92083563071,84415795319915859634588284894250314309,696982703249669319144240344297030652996168,85080896392779477768539481639159114314,309522645737445869861218892,295005647204097173703240269,1109316390876112628080234277454,309513052259448690256652937,1377628526490353527745139245815408738904722,280497946928769688545798803,309522350427276938000345768,691534861903029220467111759399973951253241,1350367385548844178613751991847155157150466,10304662514638166459300327476472579,28042438072833595484932,15361004710071053197514566511087689470281763810323498698554021936475455610764460469019,35126762484450406378269,231612119979373522416175084307288177851976442105845888757305050284745393351467,416360866146260036684523290708465944837681147332104278696986061686,3242655510092753783,113023495032,99600935801,416360866146260036684523290711125942312187897233430197207030475713,302266581576071948140882883,51428270755441290695998048164879517266362353969581080010763241,2149306929445652614441800969194,26861684331329453534187,393668919438316,309522645683396065987636206,261155133526670056931208175,766340952447721058943453419944988633738338269951306749,4070487100505266240110281763839]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 152244818264777941536239716046530110602386966970149997051955694759338524704045764068364771634607283806322202353585238222796039181609906295705446536646823119533116039242874379387305056790096521311328097985357317922083438835981626525697961493755453316998781881535432171583158012500691371486629201744975561402162946175351464438610182392395209775360452675556323620199738419441933439766827202900600839510289039836497995550320736869656825597528037380228227120723514564294940483742985690598330147121659918745622832423955892202682274767081337307228942547753743876273730672311258240603745016186193449527770642847528548446606536468055045558706019505995005049769865413630543311745893933933830195502695977236933970850299180613813694484861954814624151702781400506195560781858084255257483382456364089325444059686172635555596908245877007081562140145180241535965486564347794069404756018516199374498243576522507995863504192459466764290373536930088834115709460578946272054200682339965285512713858776974891391569783820928551175461460457376482081912417140820750808314267222490251913861538069699071783883714353179178322133889676083356086454792494636573729597765366104816527443832615764832840597038688862002955466533794360573404499696048689490638574456979078827247966306475721399192144659657703682905374206300596138541943520586318628415264783924587479434120028587042239161716521073900062187272004126140779988749890501062978278469591043259452369391638973351259529926808740706435345156998415181892933086044187759627271091367784785929342182768949796906600343707320641811181640467346958898501451647376890608824099387931053652007819580344630412381528780322755131977778666591955566519243210814439527309377271790173962701889404678810435377197100838264756737378364630684182047756402504487398469605739163819188336261572597222533665684054762961707513225663032816558097846900671366527866343876565229096858409843233614243892221858470270905580130427140465435456633509229258852131822819624851670642327890668689876953019303441243275875053250460380792152349607775706703444258135702632781694675496008950017834214102420664263856716125158101678129206599804140932089752696399394629497049222758080024004667535651967444514952477229628260654909555448773269604642253741713553361654441127578628488805259861144085785613894532278761017212250326404019419647096956103840742260564910199934174834656512172982846907615259867698447042356618390864418990330993474054333617726742941793553163545503846593295740329362534064113878297583429130771775399062130542557716987260108925284660386954851732634917290706320087911622382734638184634804790851967339802389682219974597722996035458125622335377662179936258103503733527276126554330042951855113798416389133779163907218624203539377222445888007363530325522655212191216146559300769571167992706915897288561226451320022231495009097830518643708638488486028961354583420126404935671577166515541225106776573485301012428274929482)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [50825301043244633384341222010310784256553843536879874558831722,20527660603183197319815554921049202,664311608097863135113612259754793737202824,80425920792703791749186790071731006609,28072063234584859884795290085928082,15433509642125725363961691489786819804125899926,227305210901715207918890137,2535607094700252676099551636747,1065656853148608214963592684147428872439877643762117909,19797899933220088300375869208898846,295005647204097169408273712,1393966072005841728276278274443048301473077,11419370059877689411143608228974113613646114116,421299992220602992512157717303072664634399343217544644823290031434,20771663547568311732479262788136295,112484789623,222465965343991384744144248,10304662514638166459300327476473232,83492646289,642511599809138600658772494793726065520019,327633950487478956175994260,123317222723173012349070741,4090360634119189770460926127511,50825301043244633384341208718030826407395114498809271755386351,2297546662587631699192984722728996530715395818829973448620691307647014257338658303]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 72384917127368133726995405521852344408668877371274888425090779635553881553149496415205679389693334938983141207384272391204238552011288337409718480860057903349478920728583239905016614537098204509069406279430463468000741272813165229653092346234570443555132655286686540652063381839977043661299248579018277832453403788931055613813478302879365605765717374796743084802996946208014435119673802821461735079329145741766824565727226618194093132031913688014660382473720315504311738811450943915863588032290719205676527096067875460521000912349704562253515684608841569808173172934671177598340289859358139384947324240479465403693590807920041205707836201835234313235317933295432239971548848607960787492795163005242109732327810980452692645005454769147127321290063818488268046934728444822053159017785043872407797395009176357126027788494558167784518542192586962954194211898285462253307091610380442969534058075518936745328976189252265008566215855639377951535012699467875981455391935958338509654917074469127649092755655824104113163386965271932576628256699580550608771621200270681414508771660792959536032801640979602666552798259813983827112033396030608490880095362199324792107164627106664316616488125563279705222376646357862521822197078667547207949100185532621715033256121603243156987711844330289236275598689948697326696699609788334278856203363527359264739048312656872476239682230973740671124600765982512782494877823044804364056313195099139129970990174547831247352770123250260064570342918815069473767746429230024976170715539645656059277933867226909023741843139085020090750301945715896756242311221498969337586053384395366719770466963896056199121376923529517831275001232170734952001730744225325142869394721785024530033068743267186247591830928164414332048973187864340661611775819742450666683089077226477654270778789015228463823649284235255916956237811651381414453757351199443571870988925628635761869332764240713708577965501415530239525424899597359231801584869599385102986197361696369193407707650809973144159274638453116630810760480584411238256665888069860632618405384321264080543102244557599161476145745253759499689932301963210498400249371079802206198697014663585369292679207592477944896007388290300703168478290003106260963052423272651833486217739224054794517434984213515320447070972233383381072167061873853871764539411735119144511338666102064288050196029681973928529593381868493683569661488490929760029712497220653719890726752178752805608388030948585875475158766193528495149216436799619008802598566961199419266491664733418891214599318955459910828127468198148987978641461414954987358671045070374108282856553939355629371116213984338179815324369044456082941063716887401335654347702824752140153043168136844863755683879670256981655081387160095136911905312499642508370590565018604444532421043893199236399510365076012415136973942295071824816175097201861333985637642767846532582995593807664)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3367459260879326734260854468191,20771693258129254581605860367642222,1393966072005901155444564480752176604130937,50825301043244633607370455390169945195862364497756773485031088,309522645683396070820261554,6277859095043292024867180384416011140341651400958694829757,297430878405752597983211198,2436553755013400604274502840000,6204260381255448411174463062223530110031564944484831506270,642530211922093228260602117121942337007459,25475914801686683592498096408276855,3332778084201672570,309513495017344050518044545,29045609021056702000208238735568775,44215688104092760496678749343361496799707040722883,5397422868256738511929983410149545717218881477,1393964742534417457558871813334837511860166,2416735832134789414016915222472,766340952314003715326676479235416849947726372592791503,419654487663278791851988289131500664102762441141385527047043854298,3424329589202270031898907328685426647932959533503975662579865808187360,3426885220092157369609918164962,642510937061211531882984864650832961646568,83493564393,642530209001119204771914347996292895092715,4485992062123257837,11106778429089888352184338267652246795430178808,7493714696319328122151184432969346323513520127]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8905416108546760602965222302308575718182349561524304777163064118706914410050648350209147239558678463156963557193228750158241682967598949645873028083271731460356193343911657732091328149652406951729499996671144792667556230301168638278553075280802935932804561323970070643671259412425822445346874336790839495635769614263327665501058533171235921698715002788734764455574963817985571991890490251143893176633207820950455233984941678899007221226602094361846568236177929544269874509350297868541884629862043076865808692866661879242760165493869801171394967176675024018722663114900967422636425831834220984041693947634575573904380169587504328462130883921021054757090118942720577781450621298251093629759748631985934964430096349026544807087803802803502191057869442179375260444714415997156509193059094160529103690497239563600650835275968041154654517107994734507534760532703854375579366421780487931475835531204600881943158027139198593292872848776603029091046382506880463723226086854988547283345771973534875042218553068215799187993289188070982204454232028316596983379286459696007010313717142353809357547659888132339643829919884033562569438878744672019451264712345555403275323697868502475360746395586995309793865852387981354201267577960077991522340643436040708340504154049610105147063656081306151236989370545291140219992140335790620905282819305149063704171795413374402589912304896243443933960707436178457664525698512030014997668316559283937976253808437191806228503742278725777812741674208698685302792477124272934747714098142116981546618708632828089833972933883356027406833121641595869920039296213673671869927089605436551502945789452991692872715193174673800277887432929724616720921813642707481553206011828848263617256280041860533324645549476154156708716920220516347317576539705673620143521786918175497176562626024484008622981640843917552313734752994885650668771196084433091896476950898022410287086319087749106228668057717319040288842903980135336117928126440589582832652101900119641990364475624069113836827518622236829740697346908175619589645210106481605673085491365804115141270192816354720954294947039309268103057662532727385766458411434216360870693320893564784683216688103475263674116293770745027246733321404065153187871929739471685693454672452238037785898836831224149417247858547648619503712110983537866269865437023807128160862600905446374589905305931871804868373588332575009881117485194241740393905502643810355210151403636308920456605941928530844507845879259484323559403043670022457099261718912757487927548741750813003034465647350798550235118486234192364862444122722816025277689534671547173208153345259216333595918248269363291362819456812034107166227989728674504402985530400579686583550229537092454411887878540855202485990177959269338173810937131203267064167722718645982716480177263252542051409602303104745559774378609435893596014354369116)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [24339961183164980600140794237693961,27747594231172838625596443376529419,4558164037853327662,34015216825199368506713963741162330710122159741977224188656040246544085300,3525793483219680904741930709301,24989127028991774663890339074191682,1677079670756774241360132660506202139963760,50825546371251102471147579376285332164795404822661893148553651,4485992089235239348,27747505066844438047993996780548534,305893209298920931505582519,112487018936,3783298311641361334880150958522,2505833662087791323005716836795,2505833662087791463744010498492,696978715322273208257969869420820796486078,421299991975271991424208827597953510310107425860508545242601533887,3793195786736214438385439814080,3053422941706883202919775362012166144682463498886941652199413005674283370288001517,3763492480381408776064148615663,2476106173970254769057214935539,36896965337597374444021,25962752021863695313050303571735031,30019174585550968207919423057211897,696976717179873870962226688604103273820667,30019174585551263409874401182167548,309521907741557939702280701,279289906697023172663095806,2297847644901972352304257708543]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 10974565261204399542737598099656821047066278623186331911532876562532874003360611726562427280280647839314441148439222871716894200987118032094877187313569751862128532724901724757108044401584037991421383439659247706042172757932215317968504725548989743643358858756363180774158460227249462286170235806115143196721325315578721545606771778238422329711323123449284839404868590876145520273429661078084420567936878259350237418411842951939625331645229011695331050458661216336399018186130547700327069964448420928607257618333922663694216394346936547564650265019246840472541351852362878794330087163250821279213405484595600014591205926684186192062532808009719264422264861310095827059213676146695136450776479156163282580309565924598555721246875938322650778963433880951206123440101110312806534795632462884528648503843428384441434233038727486683022660617339166308674311412756116000033732497277856535809193800127903040645476206153392436498703173900407100563692783851997106935709877261708816579006870928039724976319704200259251661474336897004978011292798235748034508364734565363438683906558362648115529917246391720718269189309301578604149923447448770308747380359616122629054157226776729605013798374098951149111201168832839514315193132963940065934239709488479395391240190720162286074481235889976350486460008096527043223664863808873951219774777500039749342863659169247375537242895350625574290915105115046091628904648426435825057046663360653348664093196281150145023806900354130223394852589111457627720898848495280007830229755306355253391937626573428035088873067778225367951520675384734278849561626004852974316994273824667746670172018176400761872947812421958868670346703422522697297707775867266029996735168941460020087883994425908729236637989224707449134975569335983456037803962352690253656659602786883317480224775397409769043107706081164639892810127220094989604225213716112889896274927368317552849871134968971198526995555897092153931009710624988066141202466384886003676267421525434395447941704365628217986994839148704684442575279448846746920046504439169497244044046466110599992449054508699321451489807580881631522345974868605986257607499388872395292962235631233911826035068458864576126299665477469617002786560575036256865406701511448863023987492757035282747422133966657077620174699065852583717212477164182806024767118620152895582416887993369235354399532031019428825110212344507359151571618500099252074893952761952240681510668011405622287985866982084780613624017521717065783266023889499447071636654511430020429660880625431620540922589874918737039706185535005149141921262352749012613692207987399885087490507245359028962216859767395396883352368631111673427145590704603158265871782980594888830875592863521292178777365837454384003901437316985114684568285371938846414630872531057960623072289141111595485228024884927868920655290186449056110973589591852635714300543194318768637)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [19960188889175517412317796097077761,1267804147238135603462945845768,92083696137,110339469865,102285161002,102285619755,2436545286334863663240039084617,90987442808994565575888077756482954084003866423887,308312390509119294735069786,30830500685095894941917244101145179,30992789678531565876365900969357916,609853135325396035231493667511648412381873,6106180665543013211978263900980987153390091934900069249950,302259202175828147773617104,20284687640629609219349619707818963,3783299521305050670673581519828,25962752021863695313052498299499477,125837957757882735566173858387103550590368368036021961934383689672218980281343658504926207]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 277256928024468125169546443595445972892460456426190600413787422773364050165085108047639484180416223094831094123688794890921827644284369154732493735044005360851864110382224423995658119460173801047812527224458594098569071044140561257442729801911061557607854070310712339379292051540837123497083969801721851103237399377371311257957329482407472111535419029736982137845235993348677144850379019037794333723110502590354576623986551444188948709041889738094155261323844306923093110525138731534202023934769662691992829595997530983658856453440778611221031526452561386561573455758367635462772864599706739990199259610219334400166632294152817308042640585393402186349289620002012926258687379367108160629345614614834588224289872771691572015694232935009983286751881390360571316514965099781303670955877976367862243504900430167684442239384950762581126418174774678292394206359022154318694113634286370004873278797579022273284851704170666927816981338096770577060803905502963887558541146360303350738738429372192933340674770251259800798459499387527701834272400256249976575072423749638437726223017830728489506771293831118166577337027196947428619540571880339347702495416597354360382467579386217238074827564267182414825505876125177525584464947974593427722909096315366466865963515337261356804912559892366669004945568929601488055206951934379256001400339152580939383691570943887018950262475978676894336258691390845502866788406329967560184429532737018906164640994669814767517360535800015212520942667231923542922927312274299037764682055651647522298154818945055784130686434497889499221444432447542294549738809798932888970627892301251607241888556229965098656291571672554444054893931410295063750892411898783575595040670876726809469950815054202811744872361873035509421496451425697400106983412190946896230855496414366327939582950508832672097795667414581557461715355372459976572240565101101279367202620477440698944593280120964751870298601629210359380022444751369240333079736057236864230791411792342963839252151925640932447087739397214880297381493863375069630691344053580765895739822334955551785091668122034174271571434085284141901927778073737282755004379858397435266974107584795451529270548758914280186047722480857860406652465666915164412949884913625936568352089944000204309356014667628876986434631882986745647999370722442455384581958822884739100734748948404134207872860703767355941702909565807351433670956744376212523560263508658227922878505997296488571246032361760308592507764253113636220157644851090934314792014405988254805493033316213975572950683356722778479721164377637415486017055487178787460703391295388916104330489061324218337007767864210974550563679809144205814622734797332223120730359943015399524674765805384030117345691077172007824863592241989502398522234829986512800115669430435080253501037957173650376438952229661547373674566775766993865001)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [102822163469,696982703330798928544627355298904002081807,5174273840196140836223299506832253498824471587,37635916100801136440364,499230627410989,6106180665543013211978263900980976271581975877340732765232,30830530401702795198825279295763561,35340352123783156753886464147641958980698915768465664365761487129627374698,3783433712218764044866278077568,3525799529029460675010841687209,220755175713135663318343814300229353810976909311768588182360091954453790242083,27585315147302701476153288563504460,3801394362704344397,220755175564851016720526418992363790789356211559882284574177543968174952592818,25962752021863695295038099790017971,26714002235161497482683,22828138234708841993534405120427170367939311374558413014028941143459185061454873900510,137752239000739293961364599258770003540021315810795,10053553918373387975802897573442929263933988501089994880506,1404807248723811261928132088386634217829887]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 169069928034861876764236827924082683808194387302110624006106085300928949856033839722053370447688833483232637810279138042827732906387546212858782220221939841213440569432372410129779929945768250246479508163055735375320827580244652704979439320873210067324079389157294399514369742564413198724424026507180427447296743044035454610786707617805098011293603454887557930112856245116312308411562059167640715295216801749468486474963260562448783216745083103277265482232363041486874366734251575874951366662602352228426587864397714941362737242708222723212001829823253190333317503515222275863383517196070798145544245218305546337166761508168899495307289298814022495037683491760813550794912117281381360218547195185931234729369028439133535890608666683826223097394385704552838889809498460736427225757042815876869891234184930249277791930020808714214315176636916853010100385141024487434524012586956633750233478248822110221056968329408021890402336013947811911682204350972028756332460465507101612927739508423740972607947568687515344765357795438614605071442584571088386273074391904569108364420749360066996692628405631477364176888778363975176986850532924073207328977535122845715316904412602131023367157784599291644611486735095545954717258116501399156863917912409361269695768531979436292874328905725039306837890306173446382353448588698177734904906230985632282746686806294623857551643812013034627150257605248374362477697065381659801152411702746885767325412145969685484553211016531230698732897161066180903296950340620733205196614690054097860391681162192273331057990777618776777750956897938656462513331079816649276525914566494586775110038856201886887329678421542568726100815903632277089460017073465220617591986811777083518743025719592035696351863241383414055616879312788360576394279228150426424247375260954317234541285885791010844377156377598097711620553602244657366432813049238294964309330605098474756149571224465884747183728037100157316165590699272620832388572913997936451307497274033510159811799535602132320915032844069745669937075328024803952176433968796990488660114888450799826248666068048099416361536100603353685410054513998394417798081461519124450287968386222226246707551702560239840945777148570528571348878992246614717804182414473995610788101973702210080295896397629303978346608507790766539535916325800105409938351502278227569508004083331102825572321901510839439524863778994759194693501525217860184147833902892551514115266499888546467755648410871178653190936723617709502043162439434997176372863100736057362612586015260556954135306151901014072820197383438874622955337110477527884013564793065776720531181318285467639217105849308645556109732145972779118672723773942174769751775608199086262526892970070958488503336528179875635799379508980459035090104062375173559894114482097774935218890832617328633035922840779110537126685619879585511875309570539011757927319425482816301827212)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1995245056755464442228138575913046995597598300214098416082205731993126,22828138234708841993536051830555898533859110220637002328646343338109345214943596557877,34788037117147807206667180381688987256052641862094306281710580153369671352,3723878398533872666537954621113,1875126264106525706398593822049771367872233966097913675163784952966391511940773582,19148615211296058764698471191426769,37783490022612003600082,309522645683371896060458707,308313424661819876920112862,696979380179679841139998367530663976449760,2535534551182082391479542331116,25071564147286255860358419297253132,3451289534261820508536235125627093408060035839280932967228576552105744,8544979008233289311069625260925798155427436406437515669860425535562299808757634714273667022239539,8544987157869346483452881048972263769711054485830336885918736042280806831282283471241297169135615]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 18584120882858167347248123736964280318052294686106029215555244563598460607844769528523393047260595741104527345966340486598031877784162246082509627737667249991977309946739200898324059324867855906752687843456710271588394842536060864277091723002876436028112534550613227181268334529884166361853088163409218187302043689013353745149789002125644236815715278313588385045558859445183308104607038771968997109151518614617696787329506275904073614459556350557907577050524181559978397599428925846738720096185154938912085198014943248132230397171478009966261571939095679351294563019110536096130812907691592226301878049646333064478369352355711292136839299986503212610796858048503080400166063764474431696964504282988154237607135091293423913872912622896591210313838078392534732790629993398782974060514620449825251584105013181591544137950534003152644800358124227341155277985189359199426475129012132785517534572412016458168509814943762833790741266832088568242392138780727500316656543145224522054852228906181418462253509179715896945967260575721309815801287164616827151383335868302577141136234000689068060779588282566147166152561364074073743609845450468646302358583469732531986918356384158272271967300036949331220280026144481649176892508588431519031609098086098767646132649514631548423567327388594997376018806090095238525491249099993055144171884154205873224958792063619043707621586694594023723271574947353472711398905615894162216071999519541251438541486239287280807952024800858251878803788883250942107617869268187658083905533142886385535624382639558647689750736070693820289376931303503291757471761091605347663045419993907239682576454704790027005926742298593776472448686470110762049224301438439180381393672965058067616977032086275285467790285337567768863355854291807800139037762971296056807195818536779701819239829995742994687901644403815333241707887158481393368893507246105642727368518254282719502967032184397211122505936995820208462682327301579611058421568770675428012898575691430477505403948717531422039282730156534264959646416543898055807661235841137567100427734747370575127355097538266594280165298757632156633659387146778791036893040108510372260301813384173240003421671006630244696117188510283486015228264142085323347838358194979105877910501407967830775819155548385089593305791447077911565801696869184926435831739969725193509196340802046788708230257636793081108033916251549427591987416202175535781485810684377860442350532553899214540352473670742881433784256271626301309091721177933099183188129983136832881519936542621446460242109216001297096836444366018046827594608641202399650997806348977145341377622315082893072196413297253567757737537694015478947745768098080699078108630104362614683629852425797580675731050243851826133503506351091162087431198614311537967578262973821620337)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3426731681347419504913536694303,51428221676678079186292287910322800428151271995952335468542028,295010370147111160102139985,170160656782407118145964350968360614214,763347065763720430155670863632540572642345950913673712,82763587138432677687232532763730452709783101332159423075760634,5709682305685905060330537908524863111183284731,2535607095586795450285386185214,556420264442367]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 5950652361949452252957500388111498795609188246729001273526262110291390515034573786887479675912172765952972126619501566513655759312592819961819731998373251414325259242221905275684366194518678021151177875130510212547172560413797861166546254484419550690869303026908378133382396315872693286331085228484049553515599201829269278240105030567339546621545231123473292650854581624643708957977607590345249915234120027760827882637777997682869571721560476912132398716645221900672955252962811770127820720345966173935126294240490459087612747242358061501913998012294221493828064924396382080431877587525114782933215989763774157577490381932130048252250674123851934541511676213245835887617354926516359758347132429577814963810076295501950985748953779839090193095015286163703198963595080657616900434647957140190961855487234033937201303368140468761706067543706906899134068262667788756990891553750456222808423841814683703166829480115985539619814905511656483254617745902060424255439090374663478579294047649927275211815320079268083563654171148299550231676425257418204346461088647912692750410649685620316983256248290105181076925250429793831884993277742951120933735235829982385720500088681873563610331602869356448554910097570728755400769261216338761525501771315228522668061492701615762993571312568489326896981355259970976657946035308759444653926756197467290746385199922926409271681724888394648465922414208930202952543568793255049801273543589004266887976611813314685573788912580854683058527105635785597617329812605549320293504499722241509706971518024859839995180146050116523522444281719599971599206031520618561264540784867166496924672779648632660321734307480556301725831518770464590992207669611057892061700546811487833435344383913764467027526011275086746411869167043691124376259825956382370104827756051369354017598563899686448097809252202797771204631029073940696718366759511203442269457573963324461647168613343214086018991021848122335057139310369977086838355696226392297034470882414997893008075632882635538227167484761677014834735094358989837726285228068837003232628741565546091202164425115315736590851437880023647441516263988376112091788181670738539048282950918098239995626532003828884038373560099938122582573029880002560814133993834991636186077148901211154302716587608627688632725729259012790030598845486731413704349159611712569170142757921181659985199644664317585175592471792618751535458771258065746490102816611005706077289009264731934897973295354515216445149364589245921531448191201596415667801021828362711399442109940176132532208071969695086455774662695712172149599685822681658085108199778857760705077838408533980412267673539584163944780636297501289311637883036385763176390241070774537386728718494599172354240607541005114227111721875578604075645159238092414992080743303405112529500771788)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3119749143249679667988830239236,20771663547568311732479262788467207,4486062439456848498,36749823435862002285268,309521760131561170315000580,25151445780136495340391726604139271,2505833662087791323005448403720,547623095974665,10385851574174806863568461122812731,6277859094680236339556689213574539318063466260059319614274,231612120114239083768534537766889357091525506025552581936929830860266188749698,27389365033388322924676700185051581551023431722440316900471537380499569544,10385792154261699374935314304482191,618759132439781916710779273487705216157492600479742341803054709657,231612120114239083768313849426615383030960517087945501757678374506214628178891,15543226260448343985013518964917424123217050891051252456353347276952293778203605908448,1043088257233723198996227945511550917540574792247415319488322463718104289677342079980491684863]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1223671771762220128434560216742992796116864540784022983000848977844697625671398253043647896982737081899596866326899443410890147078922392624149073612440419680727991399648882774965647557017966641538168463972253711027346662384087690455839952950523733325720445174403403416558241472682484880799171443027762169330504224047019725994747473017586539217167091117124640869136281528474066473076494276529209931075712445806480735628142624102917541052822866170106572907240566927444251543453948866660216664331810105111108607649672617645671396682208786629731916634444454031476309760394107538670276284119452169776289538437579621668297392084383044211721371385131737526146778254088123191891874455424859789657826016986761923638472704550845336260177481394681562239251715218441205836425513833011631305080572782369835009122470926560147932099105556864687929397913588496496395168565684059271411855818831535729047001046166428861642254003031326486649430869448513172471730152949722369243560036425160804289074314020448417797139986824348292696194242333701357805609116172036497582935637799198323747720998857502237826935849393952877771815673447307991731173109049137975802053545684276305641122249480270583118554376522271563407826383144756555759473230186909766220313109434322688041885469150228912104118760328793294693173058051356100808701820756719624930400103054535799812725444965446784178027572767912489172201456092813284018583743093847562128044345832643967006456316219534282125024779571843494882637649720152959961776737201922865177762611448738440031940079445988855682786414220160438157554150492477350495264335397567179723077782442778170628666077883734150275337283012963774231908559253113722890977462270741580110743178213933589318224499952649565406831586839200364138714580680400976605441328326432243360631826296437502351466213825653093698602751890267950240866157195386957807993453537627655570928981333428058740109182244891734132033616023842696882562162963256451729418913414646029108051981862125127615042896724457136523810681840709065100000010831461964632596900272397702886841079720590125579176965101064358292680602667667127347124125865993083025348171719731396115392600073776603175327796382632034256631548513246255075375206864952392637963756364610263281022368424926289124637001159927937843903706750536574452339647416709997410398830001288707845976869822373649852824363683328937805420188033565234996216374472342444617711944529160779266804947578356809840518458421568886271487591962085860760286314978219876301283611157036241924625958277393440296483866983357161396566889765825330710254422841439937059247138500743973696477247433840603739660538888816180968679684684106210618607385773950518567772601987806521616752900095154119226746426877305007890920602169225995058752925059055444488462867386842097805618547348475333987652343938774988247489575179713592771262268396303594964192786704377)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3451289536271081622962860009470811233385482129386260290568706675620955,538830815649816650001628061183011755472075297056046186,3451289536271081622962860009470808573631416344920807575821962032626822,279289906678977982727240844,33264409607090053692618271624182933,3451289536271081622968706149868165502277905303544429267806416473603390,3451289536271081622962860009470808572008407610640996013689081179323743,1203322864984468455927914150294027896700259,3451289536271081622962860009470808572008407625148696595289928299888061,2416744297272200191594118561214,1227285049213577089408396912880703525914395683557555652,315254081760190942855730883659958628392941548525294461951652610478589183212681933449786389959451645036940814906736092,418684347915638517220439931357061534453311503680994683222405198001888418872923024310762689541383887773475680828407295]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 73320951822131685637254933132378340480778829411638709998281514323304293621199346885004979597532851823081361434658844831391152542592691012899796753630792909064730351031875781746198858350559195424007372433802610101828972400660590262416331676962454322659757000495566196559128941856657168483932664759986485205976227135709071231035645165430362920743505052589133497771759591600987602583802262956701279137259704029513380662305922719166457695596051581359250983634753903696746560815250544318360271901335797680031784598001196175742676775878317606808571951072380807921693717042060038083901405278550056696350458095678513390539546983167551947411959938892261169685869249070797583407738334433359639967587880083855686148773753071701342881304544540565398139541081546291904380588656526501855776895503796340365456734212119681390214877816240240605342660927569090649709848747523715339520362348538890054321379403911293392467118343571129218949188030774984814797395450472433488235062229998046578158489743971650484525089110951648685343691615113826078504824337979832775489139075391697939472013962789167827503085835761712025014679921261159031047380967731581209009595003379976923203931030746270368252765792964336387977703414745838218857952015307408697819269856368274566139286812607913825404283248859198680598921482405798650724017453140311472462385602529512736350763357118860688509603065092387789498444544045454129294587677070127288579178926210387512062687723176993681368909612364839547084366753651300836686240875662931258543844506784598165903303584351688951379806056757524433343527666428629247807325181504717387229893531929241656503681175870512216435429958442088129154706317959520548234271464434286634963933970766047748062540131986777313343932855265864059640148871750603227717941360632745407144325784021893747036617897203782142136516789516626267862063165488216009745519265762371556418879431107060044577226617279818530874830345406145295516153603606094784938749460638622704783398994945837353879271222186356023152934177558483963457746271016272599707538586054189356205496579128455980085165189477112153228163814676241474487696122755153258444612695464905915087501253093714497141189672920514788962601972926195671438333777366902190767600230779433310223728793783640621779841774838704937765342031437425284177883318570537421893008493878056871067765366436400415674186206978258310372647922137346315276523407974514787903027210933052431660276498484118379620168692710217212849490346700026821025798644481346896786652570402373125991245658411429834800636062637839823245914623532811623478468374641093241051002514206461681687796250955360276050571726181635808894300099986525815731923732465303891529209325556578418848539517554513409832656446256708211821991041705565186400804817266631225099953093722535886996462247100413)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4305958076245032503,6277859091390251985568992188395126231542467136737998978711,3477185772704251544,51428221676668944265781160077821356589252590957508600011865850,20284568800803837126094873089163100,110875099070,8544983083797575939659501694783120707782707493088597317512636759944328878838749128074898046894079]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 19595101092635409743983617516183627605323368199916083310507595721925815297501022544222765705005230832566832985992764938276768829143932899857674651876141011311097685792524090108964752804385412362265101572056221902507201812416954379509874074063835588388735463922022348222166380653937164389738033418314251091355402171704536464780878113857509119668851436201545189031964343807179352160311181216258522578113834185560285990409218378196546938761108919966113339174545146302468802713800464947918834379972637769604716368931562799207518778392277646685693009193673531378569877331742284437374592955992493388873466386458568179538057990379755042695932239342466694473654988122577633090362453305888637401431449731767020898896036645159131207076560674692566182698938977086811612977823735431567765042091996968153261870530403912260787686167860052411761432497551633313702918627551801071460812734405552172809570846544586535058628881177171495893280681939699624976381191709388868168072482616047015121399107094228969012777041469556732946946428417145558126935027946545104317469814748096079406235035827223398740929219738099246198717746828685704238655241443592872278958560900690266638626494189695513619426303470030442731411557938890768136760952229306868076451335709112119539737493460526977997467412973628100200528145654210911652969835345371312309961238768846292118573364301962346329936324352759705910001961478062711798850941403290241942617684685739617929422531368922367966071760708523657462557648310325640105780282846356036230448863626972880202006508932715531785573458060359628083994187345307017810211151291737727110300669595707968477123119473214948174696702638532015370129134083577633109680936694960390177452712080842157498305888333871918318319392934734438644531017438154360793169345143741925462925179826949679782523953241995950598904768955453986793168049651539332379068520665025212323229701479186147164564584771463999404394754699189720275281057542585587592593495331684150164266899609866699852167818621152274922773569860123443197768357454481010822067473921108258341069257377222964883260723698459757433854933230316371974227927663004361509557972361056199355149354447088807356449540311818486129797527961019817394691596374681831577431283954597075947661083652684568877031474227447213057883280820873827832103262749693388554851743779944627022768564777412440267459934634616534882736048315270581390458789189967735908062025585587474001688343584013083304709865409763270711339467971907440562172372666130982480980388587310231929504366064292532694349533618946379025023241247780030903154953101843209176750710386556227638654132091412658763170575308885142995405503658074104811667204258216940212717696208919074438827184117667502205359585706052098207220435707471528412497516573974433853083763212)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3723869935610143290387059753007,766340221116974119332152010169943520266601300761690179,3733769820882015423174544146501,3410828215470162235486851861149280443094727122771860037600029170384979,15361034355560658586817280590403423428196312625633348941656160588189934105055026135124,27941504782269785764079446784349264897749725792428727259458597384155480197,3410828220491917207529229343808971754492041468932210055020393291235471,3410828220491917207529229343792634875294719212685839126187750460407962,228896807203355171671099322522193446344329850967477291474816982339731923583136,34236005308429998671297410330757953248404354186776416566544521034413818039,34236072708301688302883918306237659182027163495385132138257781507507372376,9367370101775883924019416874205675091705945061476937941343,41525085230386306853642901902017452023701490126808415771245716650970759535,3410828220491917207529229433033735272395350387084359129953636205904267,24989077562165530448401335712137613,416360866146260038511578596331698461492810059192730332952813027740,30992789678530975094157979703689632,3410828215470162235487584217686955670855447898186252972845988796350895,38772039634039336000657770226901527420170654221786348600115662,15057462665805926316555746139362603035748540337070433702858960584357276902875653390808,220755175713135663318441902995407358122169195187755193108076658835205307417049,41524316850507501907442978120747161785452308471864295893887737116415148520,5547416916766866083138776812881789546907158558848949403218445576055210598707330900724891619440049479427389747544574731177843338709577002342203572817979817837055]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 22264888729487883920101840918299483872232548042773803686892940985794227725942829541419319758367772733891041870340765353926232812650071315625511358268794531481254940091484153621387860560799457416664665480315286283071212617977525523488205820492325906726775057160040590715956576358604588160718440394991020221666931468097042365103760613494266904411630926794759893132859102491202597092526895322135607852086520757185226645927512912516473325307328713210216246603008695982083032108415687076046485702630867043952270346752495342360537684244019885723838287975504907534649988580238453893974530359934124525098845058516797073777421475298988646721427602838198210549926852311568448379065530454946105836199653468010869433615033932268042006300893174735760344200920750953152388069614425427707348825087459655446562329003656573595711064208396746139279116099992957155855759179413337962587217209489704872433847586792924505034269504681732940688775506028893135024188136822397318773963395559857134776459522635547228989846308854281458467952674177800966017836388115082516870784047863864203108278989514332503728363092574049120241738488245145380040830339284539824678366816331542085508603099321765544907573506540868101025381300539654864886413119346002779020101476157090431139819975101712359779052927851543212783484544848125034857758800556671389737118902780016458195902996719411035254663370423933924944109097210432483971311700217232197485739302920192266288546296609281748498278309246831985912178282444092415522122923799193442815305819297319764529361921322502167377417921166759600984451569142067206894332876636114430265112910475442198262742129652611571369574020544577879369468543114990282820519453839122740693240039957452771533513981928314291944215661877355432844772801348151090214698914219224043711580571708047022037865750415082666619213144064668895997344866413108350704238914525215363976652560564892454478570333421818654559097931970966390042370415587045158553539360054787637354332444985596038125305168046514592809173444498616260007821733578232921763717634824037181706237564587802728975848160706056789149224873172280580101262608886548120126047493400865335600564180513528576599183397621007736897643744846673298707584485311686360630983381078375899264527531023263539766953948061889620120672514407695333855290424889174122622164242961224059189630798449950925983244020958409983353706574941992761572304825806249332120951128447669187633762632530192171328572713242185719202934517776738954033342407059028513425615152770307193318333178871996891468256607259071059911153003433474827235804940769785776187513225027899873445625545849802420563159593128785108746714598849515928610546434770038694806700111172515087632104974157325852065765277700652923076443461911191631611140558740122671742190182371406378352107160019079360440366068811324)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [210650096372265810776712917793543717228013756534240188601105072888,5709682305020155098939007692800062241996718846,45278866863166590362779527685880899905948937850857750626517820265586246404,84415389671724999216816616271646442245,416360866146260038511578770570230626572332842093219606832517923596,5709682305019911610983721337243227632283468566,50825301043244633607370439439433767977770183101705112548983692,3410828220491917207529229343612937870717718363709556966242475628741595,416360866759267237247220378882930716310345419766480108322393342948,93912765704196873863431310085319476234913509065708,127827432791660772834108295194965549138317624374595297654831955210029616607165890740667391]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 688591502853955847139979043890790930629733241811655514090255650599866665641720951710958742314320996355296720190594209637885138327014800975462487483583702266637176951415341983226484178968275445576817190058925905774272688183409066748993536873446577114943891371585947122708328459929547240667453439742304579599329852842389719584479894083180096267082134074984962478462715862755055304478707227100726215680622993387669995840383762423797691706078773014164679587506518834753195011599096218655937383282348790730892805485745483655500775049475182668010138178619443099309495673448143854836221817813093093933947684368099592418527746903400913014930057557032772082807977484653150890859027817932666492616976296351945580826209104871901799707443823804952039187248742751680224428537320412673799178570407289070472674634975545766680524067953734341824519710009621750740944157190078942771271452296862785598702845719738501933046513200378308703168629171292356861176933785085705839529424342974811678527379025498969559282701764563886818345407169775405187435241769092425907460352112356898238311318775166396964465958142567650922618599680955156805109312540372493357499295692997495454306033391274565039216447107469675710383044637161112531593804101580453153356543097845057969407033807558697301774695088487771089411882111390188941868719928720711014673799864422496621205713932314358146916251185226292032364839320144975436273244742369889778376993934414493383793731197775975077712455959825036650910604072084964383536215908529512567485820693072727901738462135255190276258657551968378960137842404078594866408518973438465301860144805408468501729654089859625081380886845784526818826227200239739349037152016267423647599684428834845798500625464028696535132758833340109300804141440092133846404912917366056612045593831321690119578793624140843753972808371894630883840760206526225593548367648667759373723835123305474103655158321016269123895884712369980889951397859848694782569062629320069233069086660706115771265817574740905502735292768497910334002617041377441725791487224103548992187707069248811987207378156668530906758881543588670885507059011650500808241327842587423834015723070607263629380121971894410949605616496051306657559275508505890075182871060285651283901241962104023427498779844556948496970847582835149459907389552879327964475799313553497662980214333307929855941169140623242181258276946000421512766841011635594409856900460639444556753325758423637921468402213261126528803567787422334196673259497490200010602924334737543282001468238088144002361810827753737703788165182755029861037845172130553864352750167509967410522756850185402721188799353397482415693246350009003106432979365782574696242696771494025984359729920135445578918590678335346186116856133870014932753961947031341075126813927672300)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [10883939814322113406126487158761505081680086092,33264409607090053692618270818878714,255111390304730586752533836,757356003571221733199844104510901921642475147540481516,295012288680559031232382446,50825301043244633607348667349801743467876059848913128904377852,28383391806218268456167188341145084198364753665424250063227183466141238783]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 630639166772363401078221837708121821359743644497276010746036885977279799031804176932547579273493698826305825443059940026806469077580141663842234292952800831571177861332000746112481076275796423937962348522638652867660335276878311651911754388197508231105276470162922759652296302038729869675096129063198234905039153901123086536427811602412105732215083106627996715619239852490507007961906356887736111249459971913426266053647535830187586342283018277265624513328024928002921852833567682724105570021406863753563756697910552946544391735229941174322886544570535128467418987918179758374865801043857794390538626857854262693339875142458186696371490118216264861192459674861130378080120290116119551788392475655549246519444480575921394629622398885593738024418456103022258776494662408463690268388153804532265071130930490772414963896589777008074512773634769794773033856814838942901980273384287534382502776826924383122055143816988402955346629614246315541644184047717780131590806624652203018260131636308481782563790433845992331528632544530690104664420849684849076167690633772844782262513971104826789861573712691656242265703132167389352455753051901205098647558922180962577119885902594015300684050298667842520345244214320232583629010852592196166918906044756877653545851566215343911806389933891271001846192060327451354015008496122514260751339876140470752118122035549717733772587931763922980646076646120690014873273725967617188608937421502027150791932130168241805896725099527141180198433279276909911873081864396901906321133869890697032037651154130093716761991344620708290016687334764175251384067088606901442262640686883183300980028245005863226097717796156614419756577987729221985071374064179443336399810700963473474910837330756880461116792045202754836316137909767481685934321220644386425723518668294394787245199951124524113902008273954692453233632911398380868474231115076791826780494003970667466799792971536293917607207617137385466750618838837383959540567715321325188625482009924229499281259108872749145164047564891525045931699694556356139976705659473453492171547335595545510368558419160764235499918315735750440358158111784930555241683662611382822014704951644553381999466814933737154444369633089111305019991074426899661645644366382025688503613198099841248820545575567772646270923467647586158479880602939985314722484229555086561715694576217814456067203601091682688902192279522488546516031714435717881394776333975258026947982222048044387409340915698330209877150800755549405714859142773424281717645872522419131457326545214452656918657880005661258468914094090638630028296890439211264126558245195775614289637496351189110311480504549937851235584676183493446703699632986798665561235403402993977455566282250403341243087257335573137352552827796424067707357488181067340657825820615485081272840)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [285334240503034159461451353,20284519308590003088732653324486460,757356003571221733199844104510901921642461953400948731,2505823989944067415697272752127]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 890682575830277559236126378485639598185447998593810712126474688161823697284927877842441659952737365141639552489547092903330126652101388975322814876499500060289833943263297782298858653676863405066531383590832772703074089495835081721838855249086707937529384473194035647703587479216939040338875658334624082476753609482449571306824641476566279115908237476750898094697710922112112734273746992117781519333680651029473864562481910100822070411646225926960128497710192623523010975411260430677738212885577722510892078967679267812855815472839943416738225097084455939875527753504620208306117301156639951833568624220289821835139598447895334071016950456135770680787473167772144817850349243230910260467080099118153102411546990209461501625070345694211367017134734399685494699872226385023209854882790926461438467177083720899430972470506156480186496988712746995603924682498100637617119577633963992879784531393371332867604743095194215899402318804014575808921534158491357890253237951746108757970377995267344683654352823448203770024421551563205506897446968323854157171818473053179406996071491447939310848066701000867785417880981008858913847234092890441606574881616107353833031747675065139985893789699753122578531387081322558418224301299657267731570900590133977020198936819878018180829729977238779455704530913516487588213875655008802573540823314184730202580910153110355171036060231054114865458206627515775062040356809918129535291378211938201614210385659088204471748943499697160256058744370658762498177669369308458968621051080845101529779438707777219848109093909998320347305028235792965926942019529911866408765828392746975732305163056700686376958042855708707578988837404425179503712550810906211896114114859982191786384365812636735850373281020111516411427164656567634504822635122638198931494342031070876270538080509744125107536397121475826467988151215698301720500706650613534664782728384018586531603420151108401252352936308997342478550006134909644242589214517755888709361919325120057645159419125285216262592883791730879607511629183736116911642837835466421281794274631971030591660873224148745429006005646191419733841580744346718432095342509511515464880233007223566433623311953748323508355745872202520849051430638189658194649011578847002697507840498642984812779557899590631625666324204002307073143600083462508322872582069508319551600632910399115649471369851586159740970509857378101119455028895731278783769184718235212157658500131106674619963707305475235901036445567287548951915216840076979268724390903483296928476260752701990333808761053357398148317342195867544156395279648465831425050961203013899873219727808011451014708691390008545172868375241229138992078055907245089614326685447108274922044054210268575570253838602045102627924179894175178242537064757375174888205595704438663665503724140)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3367337155682124784364033820676,92450684029690152978496594788928457231739669891090,24989077512599129068293972283934739,3070215826380587320551079725077,23041718632864447039367595415980054,4485992062660528152,6204281346496569798229406653368074871548843758934545057817,36750111991717219190811,24989166711986083212767897655887901,18287275372408392755012758042987357603516860452,24177870319380635522144524471191589,102285101094,696981374102832883203326639481998398867497,139213740610850934896288347365232899535729847388212,85080734143412212908225375046047025206,4269898481625090103,4630221644776753208,538793986902074,270832001112411451891304509,223669134248026608568682562,223669134248022210522171463,228505427822291087000520780,228505427822304283287537745,223669134248026611790432342,228496573277049315358853211,551988126632028,3404994012746762335,393640733722720,3404862071351429219,551988125059172,302259497341730101502036070,420030623598695,3404994012746500200,302259202013680962824390761,393664624674922,4630186451814729835,4630221636186818668,228505427714204695943628913,309521907705524744099874930,309521907705489559727786099,309521168826841096689240181,309521317409670403855239286,37782823437078512814199,309521317409705596817262712,309521317409637418506406009,37783111678449780803706,309521317409705588227328123,309521316328595364502587518,309521907309106805178386560,24647768764693959985283,223660869926533203548227720,230928150518874904297457804,261155133346521670568659085,261151591571659518334748814,393664624478351,295005647204031198442178704,464033369704593,538793986377875,538787543926932,51427902809841752953283132289225158188519981530620351797446807,309521907705524752689809560,302267467199971058545215641,2416681425306701300229326784668,499230627219613,499206736464031,499205662722209,499206736529571,295011403236806095549384868,295005647095979992025811109,2416724952245134740109142935719,265995560072432523821074600,295010370038993982719674537,295009779743183624014022826,297431763849446150641567915,23319477062019666856109,2864630251074177198,2900667821904906416,2864621430015543474,35420937519715296004277,24647768764706844887224,230928298092827493973870781,35420937519720664713408,35422054412444897626307,25238064575053739509958,4305962458183715015,3080695257157224648,3080820601482791114,3080809606366513355,3080809619251415246,3080809619251874000,3080829409655310546,3080820614368151764,3080820614367693014,3585291941550213338,2436495720376169349639012370652,302259497341747719458080989,302259497161586142177216734,309521907597407567254341855,4629977527157016801,4629977526081439970,543192570939619,551988664092901,551988663503079,37783435950801519593705,309521907741557948292221162,420047266597100,543192570349806,543192568776943,420047266466033,420047266793715,309521317301597208548690164,302267762383909433500453109,199496669594856060234287352,199496669594856058086803707,3675383749734680828,3621327343691909373,3621327360334907646,3909588523349068031,3621327334833539329,3981646117386995970,295012731618479604097108228,295012731510465797989484805,295012731618552189046376710,3008628865952401673,3008752011254712588,3008763006370990350,3008752024140073233,3008752024139614483,3008763034288736533,3008763019256350999,4305953661016819992,4197722133886159129,4197744124655585562,261155133526665655663479067,285334240503047353600985372,285334240394947768404560157,290177175409486956194089248,229723652944902799149254945,309513052187373504032688418,309513052259448694551628067,280497946928765282983102756,30506893262559936794384230951700774,273246899831278692857989415,4305788717898090793,4305718349153913132,4305788723266930991,4305788723266799922,212689866983696452170703740038838634804,27747218096864454396213,297423793991231611942422838,295005056800169633320159543,15741011936716975845384022949906745,37044485240390422317370,2436488465935591700976024439101,297423793991231607647455550,28042366006442390669631,222468326815498380091083072,265994674376409847071131970,295010370147080373776566595,3332804472480745797,2535604668584400202544489122119,3332804476238842186,3404862071351167309,538792911587663,538793985329489,3332927621542070610,227305210361250248761035092,538783247911254,538787542878552,3332804475701971291,3332927621004282206,3332782485469415777,2972595670350055779,3332927621004806500,3332804475702495591,3404994011135887722,3404862069740554605,3404848875601021296,28632319499235529214322,4269685154086537587,4269685152475924854,2972595670350186873,229723652836662449083402620,2972734208815286654,3188895999034018176,4269645570057324931,2972595668202572165,2972490115086305672,3188689285479156107,551988126632333,4269685154088372624,551983293221266,302266286428166768788064659,4630177654647835028,4630243633935436181,3332927621541677464,543190958164377,3332927624226490780,3332782482248190367,393639659981216,3332804476239759779,3332782485469940134,26270001170362353863082,393664624544171,2720497445846665645,393640733788591,543186126326193,3332804476239366579,420030623467957,297423793883118828311497142,3441097576556480953,23319405004424555055547,3909478559836293564,538793987557822,538792913160640,4630239227298990529,36159041524852363839938,538792912636355,34977260665727725259204,2416744296533825959500933384645,393668919642566,3405114987748411847,24989701502078774816392750805174728,464046254606793,4630243625345501642,543190959737292,2972734221700450766,2972734208815155664,2972734221700057554,33060582938425235851732,33059466045701002938838,310729357425085795874425305,2972668251002391003,2972668238117489117,2972668251002784223,3621331758382008800,4197796888597252578,4197618762344843749,4197744116602522086,4197618762881714664,4630212847609858537,4197832090420267498,4197796888599218668,4197796888599284206,4197796883767380464,4197744124118714865,3405128181887945202,297429992853889096216693235,287752387290181798286281204,3909478556078197237,3188911411792464374,3621195377330113016,3909388381897640441,3909566502781340155,3332927617783056893,3909566512445016575]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 125705080962435109909535591003138370083037706075740830225586738937871230575445684007652877724503411498017939282299288383900069602784164362868674314040944258309106891200248053779227378432590286176069484296184124769726945359920897193119920956377105158380314123580791695226797011103332369450378471545722754291051872588646124682754703005018708102791515273216442734596852873089991587250459597277861385283225591457655127493352395811777843081396766650293765358133388446892843582884533469104127960742157746154846244051917200777673553604210686346984876100079630059829377411184282368290338478920158016455059521803281210655632240884269359236727390342550475704317627577751440376234125519314682321174484922042122864047645424747760710460524996395236343999066839771025468107541579310910187575905543560975252642341481519607924359521297600355158679139321058477337601138880656380157510181552670193822969550596358539840294689333791607575527220517506645965971862568795101761946235674910217833819015791755320107655679110383629557390954474909223811840769405254138096711407851062830244177123245381525775285022246155775883220239021015239371459294449558980339323381759131921237711115578411795094067320332919440298240011852253699471887902287636837764594209834547946525274189824547555438998539209450821198085437978293000724582509910609150173105247039844211379612115319438126764591496598128732144090263063204589888192857433021306901087043866909164361338246141416744913026740763139450094371891673812504873981668130201089045592602162036437808896955725252691707734874981413299224234333389297859371170955573590737820129512707919182527048493444782972915525378507003531548976906169642770014285088235943666784395431348948464421946596178094684285611219035074465770961728314082704751505280159568963315196551609215542057316740974041056930623109471143316597838858186128069251138473639356403747515992111879812644375015601737383535869000024125650074781037188837174229881319212574574578486904560552729620655648298086129222537545115595647012045673528975893902179618785071185313760050829439359934326694258948011564004765247503339560206231687028151969977384906723353659301521036757918119266628493557396460155611325831534712688907291483563105104953532190666993166130606425993037495386232722571100942159404994574741239284102291608111117422631880305981231017708550420137091413280698688230620368461640069325993451367911066990881507433349465534500496060547552869884973604480682182441622292325736565005975829767032189174325304230871487633769440456948055986057811267365481609990004701320907388851824832518369222782954141777215078452248475644794766399285960187677834195491747707127545193855179875165141376904248920605512811561637561251313584710063157257464890148994074807911404290413210128283572522070637248332014043113195284308347184862702668404145056845602540893781010892598324693011178431192409403119913783256508643503302710754476840506654935698014817952314220271127572889296067347786015077300447507648609086909355505660121639493451755330189036507609055929476377078837301369204278746523571637080224173326820299059647080421333394658669195489896883214023120575427239889435751827542711256475812643202329733974750290771976077818007510154413065690329247943068285471513471565996019080432738944649549961942338572926824627635265144216270002752296551161066527987529122162614722808336043816844696575837204994439430140944286345254127683478842037155330036153395604676963614152709180483525303574434695941907102716361664698435767402484217265314939703656080256089877858259090108146314171302918182569850243342060675529766122102506277886602300514136159350837681828654246272089748599688249880339477986075160252371800677264948440667125355819800610236395113965294034387919555686552856596242676645001309110638458883365509707790158653228654572)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3909566512446982657,4197618762883680771,3332927621541153286,3332927624225507849,3332927624226425356,4630212839019923981,3675247393647806990,24499978430414692043281,309513052259184775252429331,229723062036479717364353558,302259497341694917129947672,30507289400954952147174474691398170,222468621639041012047956507,4197796883228543517,295011402660274974500735518,22138362821424872442401,22138254743830445443621,309521907561374354469702183,302259201671372181002209833,295010370147042990381222442,26271226347392419580460,2069001871613449264028400753681441632471598,2535482557924872072731292912179,24989800474418070210788005243406901,2416744297419719823870529915451,2535530919975171037148501789249,48213143994893401489422829721256919583326879683542343561759299,138851130853265659298470146949904452882541411486277,297429107121780425292925512,27586226269958409709451942761744970,29074987313809031055947,394962075606286481081287124653574930675527505585455889566631971405,22138362843415642262097,146232118751194332373677924474948340307,227304324917462142935255638,37782318842584285465177,295007565881622818643397211,222464489172058329090509406,162184964378315537728825239904514787938,23319386809697280739942,2535598623363961233236098173546,4269685154088372844,20771406049994920456817099624204912,35340176824891053290518970477414387906774959906637128833571148764243872370,87699198038341640537014065398472045549237650246260,29665679396960923830903,5885393554065920326650235446069638114045482058629734386296,229723062540843293210856059,170160656782403490482611189653387397759,309521907741384206396115584,229719371822828707705014916,2436488465935465547409900456583,309521906732505310017309322,309521021180690185688599181,35126222004113118546574,287749434874240527056587413,1227285049213528019626406442711705702065825750274886294,32025709556336937323159,19960188889174779182181084745190042,297422908439403283810568860,5885384566195200120629628221029202806897015708797736241823,309521907741423790693763745,220755175564851016720452820287708057248342164677153068957617819438019569961635,19148615211295320786583016111524518,36896550735918774504105,297430878297611231344937642,255111390304446878120168109,295012288680532628724140718,20284499476161636622177381389355697,341070393287999877031357615945033784140955023144205034205400594513813364853443,27156453775780901243595,37782931336518767954639,3909566512446982865,6057140809332323080748134102180324463593530030683096795862,3370388297879916925914540962017006638361487032706613164660045493750523,2416744287382799546939723795199,2436495720376169354037059406596,154208622293269348842152407516241120015,490433462782736,490433462651665,420058275629842,525617834347283,3070233959825105641224507443988,265995560072326953523890965,3525793483219698923553519979287,30830530399284500567500282699631385,2416681425305836516741895047963,696982703573920440273200889880047455750944,5709682307680071592390371585572525759986027299,17710874126709763066666,102286084907,696981374102783336587683127520878750485293,3763492480381408725489834445616,2476167837747353129880640703281,295009779274642124650597170,420029012855605,3367337155829680722554127010615,85080734143377154059456550792464059194,3525939765605271714498201570109,85080409565402373894641550811883785026,229722176664830570510568259,302259201653357782492662598,2416686261895963906239368547143,116243090248,14274186590751499795348280106619195706655296331,3109852876785534289533557623628,10385851574174659253587074427439949,25963356212765635972201867777985360,2476177507087226326479492041553,4129922732009881355036944911187,696981374102832845722641212280020828736340,2270080311458843478,3763492480381300652298286811992,3763492480381300652289695861593,3733781919438559667073520126811,2476148488144612541583435975517,4100204916478988746560422628190,3367348040441701879324831828832,3050435390384140055416129866593,295012141214655422101900130,78433863403456934176259075675624459109,115168037734,31141526850896518728551,302263924560206647998696297,85080490744589824357909921782606416746,2436457025451485512928756681582,31141527145600532695920,85080896392779477768539481631105960817,394962075606166747559916481052121057013260797367760726107276233589,1197937503601701899850571788709811372968824,32470161110855148260218,85080896432393559025671657032464124801,17120235596810344966567393003064197,696982703574168035538302628741111670983561,36159041533649530735499,10385792185695836269889766020139921,252563705030938630862823896467777964946,523473735339212687660436371,455773889440793453876890516,3060342538067312797528396549015,2436561007091750057628170210200,302266286427966640489876378,921981742036880834194885165482206610022229408094964638,309521907741522747545570209,37782823236945384197026,59861433933177877938503104520613256460077342090579264932891560,5442024358653637598002861585449728943632731049,35422054482813641804714,1361288994354340428671622123066641222126507,37782823377703542737837,2535603459658580587915314547635,37783453952021460962229,1883916177877529545514623675055744482200506,111412497339,126431043286754875682499599056212092365425077996481,36159041533645235768259,19797969284462345914264404980550596,10142066510860137600106537113406410,111411973067,35420937537307482049484,25962128096456232308585561372675022,631625224633337783837866845523132459666385,516738854565390877122341778544104712117020918689830197212862139349,642530211029607760399231307950915949743063,28188912916191250205656,3070196483567473495281719102427,56964734724688343878620,24015403058947364315243420790770654,24989077512599129068293972283935711,2436553755899925141927996181472,696978715322273215515362268381656463920098,696982703006022882148513063877607265586148,2416739460830457217862635637733,9817587571284296297120094225222632,2416674169685748170642470751209,26505456217011961798785872547664878747023288009639532244385354827829169132,10385792183275918631361845849279474,28153192869368261330572568872012789,19797553278573622883063954887298038,24989077562165678022353925388422135,2416744297419719823872677399544,19797929541008758921864254892297211,2416681425306701300229326785532,37782931477288739359742,3733769819996553682239638686719]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 121580627452390465390705810633107975965634713121784151754085143994582509815133374969457208178212834678832348216395609365975438678013921118144787085481174376413823283548398340662655306552856482579737176071134792712462887574922682370036689192512318391718676672954184344529629719919744660879902660216134293000442317174731442298764021383305695569652276784712593505704575874994699340678628808397662990731022813787018139673803684276625915222600349630731266301888724969032367822484450458535301285057319566284963550105089059419432936202679900648202844711278358251688433262377368843247963801840789718281165314960410606362638998582811295870973856912023108150859703292142984112002626463322875370404920571121263527105745374159644955391317816741539357230811128986470346398270382959602638789436862137937751742045978064697989183057081478485357358362197960500815173864757959507809171157764571968716020542881613549578513826037276059078463008907734974636028433195060219423088908079358941407706518689294080310684209193446934409872382336647965698686691468188065692227622598358872660437506819501445802097868346205032126019993605423374619105535361060994057110178296607167249633715489758600210981395808036811756817960169100577701118793173396013657790319007111562209155867835147057257189915952786726143092961981382752700129128604929372209088833167978173538550130210026912476128162748343415388277016194758252765729312889184836285091775730924272372575289717425071709370741815837732040303512196086878481365500427368663010697281688398199468074274083436434458434325832919506921866309788043207854513924982299103110988380326119863945670986375037186133249683856690410516625678070115559053743229687570772123858429241341070528006925644845027005597423005691253208079122794943915584668115803311994247941934782127975620114060190865987176674727360862147352142984766248314378591402404802989830633160607669849924746903839123504225280278823625821001696777025930862766170187086591291290067406386230754125406726212680782874794369330976907357859799705520798508996474982326921843649312849712660833403066875984940908259202718449369362407518862220195389252790856097881122400164449474590181970610547065132089911276526964284774373605818158439871464688587835032171145854770125927864791000804873117815251685463639125833193144402527753932915591957769835142003435355409532717699322314787427924475421132146979952486198373303597596704714527740144162954081883071753422936185375501101080134022022161583064230066580175170279974000540081254327728067434078018245254781656152174075978894753175961382418519644745922475712157596268134721922897920843898215358797627716535008271841779970681976017392557183745743734031000600320392478500516247837664773116147505875850818331944027267283364514602398585828874908367850182780650941068292098435595949933977605523202699198502372396661272594219854337967637425861994232062688750373164634635384753616087161134415722459189504954565905710085316704769767595190271635598255003839306470882187606775456411380496538605138483450986885799809744458506127608520952261639621521543886613139651999917794987790548353652000083356605987905084435700775468051695654318837991462998471661952289185700107831543821673192303239063729884049666234399907521125196465593523215798890844151523912853781601857041588408893439120457977433376197537049976144580246812003663230543551987687908215512149890903846728504865993994242902066998045306538703757465758387358055760504893294882418864476367703179641317164165514712264885622026670078)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [80427705803212490794168719457880067073,1238086332150018865164924668937,4659349204212342068174686580419422842881592578655803853842,3060342538067312797524101581843,84416120086063570990265105936888646679,696982703574187872802667071093390208584729,3525804365470518820070296275995,1897354722761518368698729603580774832001918196366942131570034579454506908374715440,297429992853818712708566065,17039108837282380971061574783131665621480361011,1285056437782980032119824683212655041465398,23319477073014783134775,13793682705884182329864727951232060,3050435390384140055417203772480,309521316905196859664518209,459410555597603895490006090,131780146290430573385043023,2535528505667360333466458344528,309516889110017669915692115,658573108171346344691575324174526254298072066079116384,10304702164986902995967419068763235,26947653267193727627008394701708261607379250715456755096411787652945071204,163505185884777625321891858855469141119,25962742190879372964781219954838657,5397422868256738620907394854782036657358720132,3050435385071477768792365124741,2476169040031660489190756142215,3060328026086924428792954506376,309521316905056104458374281,24990355139255811107475573187595405,29731468211940891179861703156129226020504968038188490972482703,2786637968104106747906250235658195024839579868428264451437045266205345424088157333,37782246776193080773784,3070244840157428127491185921177,37782354875779351006362,3235529323365717975051074118258988525376459881744372041661150705536171,18644517419144028249815057044126975326549593267,1778751056525909024298059680037298698704530483349329793528715577230213320228359365,4659163627484135618354418036256620144371101229330077633746,34831073929591257713876,309503606049121927511755992,73446166947294522046476676377814185596773341646047,237941385572923511346893051401599700192,83086567334034467470168429595183434978,295005056259517751550954724,85080734143412217483360249268320095471,31141076592100663512311,3773387528916660481254734646525,170160980954326679041257039685319675135,170161143728586561350351380676416425220,2786637968104106747906250260166149229868440626634045213967579393556457706436349190,29665265120745282653448,87699956280047170679405546080327608336287280319755,127826643285970225292957336311940336033135245667642981308725911391158275618523084380491037,309512165698576534438825248,2476175089826243219730703011106,87699198038341640455884426983865363853448645102886,85080734143412213646149181190763695400,14929319335589664616330482062478640,19959772941321579456357981559213361,1881891328335020603547405012275,1881891320659878027793502326068,16308295393163787091421410987625783,30505942512520507732438192972647736,295012731510395413407616313,2535603468218860605868668308798,5397411960608316209544642996008855171534310727,5709671415985549354707040990286425612628938059,11463263677204340705106874959490401371073170765,2535530923518062800807100435794,1990805862649948913304943873366,1881891328040485209912439622999,309513052097268525870042456,1393930177250841719617660561489968872869214,93545070690637257385636060189421354612651146890602,309521317013296446472277355,67237015188385272128125764976655795277032852344180,1990830048988625307295875353976,1176149462908793439223527289410633111195006,229723062540966451398528384,222464192907110905883676034,26505456217019193534918506973557476336027662849783378004264064674801044867,2426592200061886076538619448709,28883785507585421141353158126357895,170161143342356528699699363933955280265,45677368190949369993752153367073519962155180805516,2786637968104106747906250260166149960619259292087208058030996675497327087420460437,1393922861709602211814303167871899021364630,30911660032862813945169569738182041,2367171069615529478855508905370,170156112561909234543367636710230609313,295010370039004977835953575,2416739460830547430605557747170,3235529323365717975051074118259001817818696819608646269651848094600684,1808408306375169316865128781563040425943204003533562818706520002677788963100184051,48213143994893401757113449841220137236900148499846923205660151,87699198038341639076551828171466095476446048734712,19039309931404299619833,994192926413971430166830092695350846626205883278579796047404067240706632138527746021097655807]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 725104419892462837597784640829376146137926785113875579027539116189246048490737985931222004009681719482737474230353789962344313982182259033438665543271953169391999220355341754349909815259972709437721053037157351409796501629167980549688476899784449266238504462978629949961836403123040226210246146770492015431790498164619659731221569456367226461860157128759029116294981869243686178332624447225530410651130591973549989158412364256954547398345128095919919727000202645578406242245736361600275741220230360456755024575004441755028897677713717085215372055369486265573813236862937607855529514015888991867216874383934982759141236724393285309084848302663640250120747846695425373371299397334546989884271428950364920323462806882499032726816824656267673813772999900551486271499489099007932112115580065260468844846567020073246572541000440926217269124190537558347583029680199387628160267869719624738508471070105878054187714651312170648233242582353566849098960900271288356040431899401802313321924677403375599684052860420440997585943679761924454769740398733185716623946552708558402866736145651992695673499690084786503731098110150144249543534520492996757023050698394960037779129624088830998665030088284768189087473056804295565520346148308061794732540383460912889498415776348858063465775380064778138616936737220304183712143712975687574189014929219161509275514575182604436787166344301829130707083214278271220934077606376724372555428383533336516171779618463936570129670340850860841971420365513195419000804594321410507116115624795493401298823352690751314365550296728643568218699871679310401157497535634539095987714157172400095003804906734423168267833789356496216681827138982383839495924715338295509989011772221918740975632461468438336043333103349105069221001799675997586473762197177736312977197104536478797283206354315763524607281061956386809131546220273711262970878449628571202297838914474093250235374802288342072205186111813352923348536412143094959484983311258339570657445786327160353172178961820304664719786302554602934279079836093291646498399918236387250979794971937521117085766753869700086630224776716258879772356468363023605936726449689085039275946133169331841812180500544659409603961701786654833707341631230034151562733081670010540268190299136263183204273196273308320038074251203993541774732662127874266039253430674939417780408233827471467621458000789328536513347008428373615546275723613264261993668062475920374725535528463624958110389579916902625559908236869449872199651911788106987949875837939948517479314988014746430436217627783439186172141145359562517729104092066707020742895792160542335957413239826048983895277813625949215511350633690832025400556718989468560255222183385234513618251882054787064390217364146653615965914895564796946978979421354552652643458939912590190916107643534175699802371633655161352841247336857033613613470874479506040723058952728819455381810138691806839861317445949945154587743461178979826479024448925077407349447348420904096929724132458473299304237585389807769615411176930082538488446788018093761958856530414297025278140572033234650646916388930172682271977985584569338597650610882036653081461113341905422019445584286667620496177429389909770680318859872312293854325292822)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [9342469999274031991482642699418528295271812796317491449407,2535530924109403459470811221837,309513050025372972871339855,114094821200,3733752895034952956850417586002,381782168697245878993182965440528141681068449965795550505236451175,48213143994893401489422829721256919583327470429763243881713557,48213143994893401757113449841220137236900148499846923205660570,48213143994893401489422829721256919583327470429714865101524893,3235529323365717996008642891218952961996226962410331027933827670396901,2535603459952683499661376475110,15879459189946867707707193136065737963343073256,3451284598551715667718691193293966357283031709069807110859446182236148,26505631461612458429366874914588536013477330322793034244286137330048094207]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1241971630960346801017409670952292430784731638288595466123403070167026313439124587298770631309290824967205115294113692589689324599343498789439618516826413274133788985432197644296515152726610974623551564288066721043791676401792206727957379325651457177581236655724699628689339327873737911213573394444650659164249660971269513752802508587757950956906184329656657563382196876204978096165491416548302288888940865824002859202804884609866595014685680585762131931830314297510133090502153696670608486864553186952643413662789291592232867218506977134361748057564037606299322347528690590048249584838806046578659215144670219303902027665691734321064250220502500938601302162448734972385788677806189592740161655187927150086477801341977199265436058733786121040232795955715726608842346280720818696296313610892608747177031118946523341861284810335098192329056925502182027387537454413906166739434490343868656796854715384274555713962365456196384136160655622072347290305660060567088674978999311942822669037723214631854637562697528857669973732989979332491941978187722270603285316752301738506587951024625711235336528463143603419139945148603169708773808732070963143762506338267224462267728380946491484997584538951165452688339607113136907519583544089798289982695363041833475672133895192263164053067641807735668368166169338103775778662044329503688476621258549561837995456078461045783830367560211749758843363509806138246291505548309912924931942804686449992895844649918615375670451801413464716851283695476059872727520988501146853448714683454527936211595328140221036619092571020060249740686600239815825658831556178090143052792737021116768264962160854568935268335147703448298109711234977379570329463189989088643042541145026172785415109244859800608371445561687990626371731536666719388680821889982655001604004324552048690764280414991528395174814420327855747678955409613617162681941730889668670704929267242822631135528475901439652720545384964724440757425184935766338545688185732649078972821061484820300371252407983533805708099938809622497719291125213548486277023579020119961000388833842271938051560948746465236524349827553709857125382322632689470839903948051868912067536130621770414220580287593126201678753719571855815185379696757985751698138649742152745594675041082612867408441319840554316479581681948760472889651034850729140490877425920634138687638614924483926209976424834440760588322570346637107350401359543237907144073313246100121708314403359372108420921539741248155652857260426473948262452366780888019614500746976921847917378694955508709815526615178952112505059914774699545417752803455639464094022879289675335423687097917396119500877836339105110984788834149594085971987498993418074795345910696341785058131935363279101207238737264176561891397541107765336853644141232856371857871478320325501731512281417358476852975621745810363084747641574873121372)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [309513051142384443018301632,295012731240249820347257155,362051380558359946737775708051595120280720310766708414972896792913,49017005099412220117898102602114214356354035881981236835832147,163513380423963068159845985589371523412,696981373615856914605422396938591485219159,5885393554064135924001810268708120066324154105189802889562,295012141214585055775707483,3426771580769407234130739908958,3535711513152898823089660252519,3451268135470888060464572204519612001589997244926136561674955606905247,3451268135470888060464572204519612001589997244926136561626576826716578,696978715322273223973710376501420252352933,309512757039222006694498726,146231388059503993455656396414325117381,3451268135470888060464572204519617983440526565445745780960632519971280,5395012920553382287027770612129103406055847326581731414482,3451268135470888060464572204519612001589997244926136561683751699927547,70000034040838380723927704597737638193256967357550363964155734632271810503451707529854388412907016703]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 70168402850128603608609596406836055005188441871429958778947283390594614175459405962338608456835356641097845320781770741628623252450917594012522546521394227663689465602713303379731130142384924783578570516291672195953231063023164958009088448573351791334591121991482542206331487626738597749991009184862232382570614157435296159658844975048564939937902532926040758660329951729511640197546442119054229800589450928837665757061318050628944349567144871862640051605968408928742968639765919902903388268998674797607626758371589111735197522331331018291312275686859454033708745810851467473166848826114039891656002020386105323458616712164526194515418349408938169439347777749739677924959354709111789146873507760170530887777497091011628476229421562392652748051640208782659007029471894735119621128643922507038657786606503514815162307649955520174916469063907436630392054447853127986415655733851859402022391109554687381239831701289570623194117141597891482745253758827544549961968647669910497879346607153340591774993063843118319793491044157673752375303249949050614060194095890993479526395622227924552623684175995524132237819558007105627535250933929463851159452188975757178492076966875577210820700261085611893845768633375965454470901829826192176059355557026383568794444675988679598913472312146439671196450375666159814036332556876671877896279182843465253027108765650156090268795785903413201084219210094848592882427169081284921226921076294927247099722297048052805665782137921486907631396347564588282936466019980710470300936545150681230306023936344465475246857964792435362510102693063267289693817078584089370297328423732462443586993770746443725383112545482088423556623504614340122424708119265863997582752614818267191016452472905928693376786114855848106122645114374608147930774552240937423280276654387130578841616222547053616645680590950165818981842959908450401678330079886746227693344640397033883020188168816360115300806561288037337495406135542312027861708556709387749383663409090672667225671399315752219992561618537839562308334251590291575968961443196774840419260186338823113892936216734663861873520100569903900928348240875733972605356722363966409304705301827120079916221701516802469146223356873016058565473933619672190329197421547994317581680866973912734090341560124534415827856310070106886565701733302080892169551462012704726583590175130241641504596147131707764189753813763077736975863072071501956491426846261010689098986510113244802494066743642161058860215344582952842444784367929356527675664722761525657460966463734022622059937190303057281098947296093910472704015735415184571934572766174601536288716184775530894923385397900825347770836866692956847693942017088530615067631338568100441529545724026856211264469545174999386854203546116807187181182027606793245453208828537417686812316607582875603593065328734276415463475182254431730819029030154955336673528733094960973823953)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2079954478262291212853502104075,296214868171344270060179984,303468423089032045108417043,2476177510334213595597859082785,309513052187263525489168947,93546810241304922229275094012591706419995981173365,265994674466481833176093390,5885393554064135956678887920070817533801287658666009219957,5885393554064135924001810268708120066324154050213952934852,1393930177738194092111698675546529465127878,5885393554064135924001810268708120066324154074403477312495,14571528655060799352069399248628729258384073286469482661081884330762440625299003298815]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 369500652072130585957975377501215493323500998586608456841266655680485244606601798696857284511005978928444537432726185631546436605988772279126548867884204590191483737318677222089335954756316833478139719023098199722596728460858375123968301164972345042535018774117529939320347505431435705445580337298576692809076878840482802847600779595083513512817440496234909137717891401932048453560395226188396680583101798569674023759794337153496020186989192946781853103052913999227096596009568167671945282846483745921399803262750763627245056868634511995675867193646025716924976776095247914881913573915073480883805545552580679676927641922338697167984489529576644230779777880182495825478068036293576159218290539181239246230077741474278671753028634840763294911974417719476235729543409300122931746186455821196756044389840269939626197465672680193742474549194313570246587460928999227524309043960543403797831308758161399721292374462235480434697789895086261153161906569400804237563536340053564116197712031261003483677208821889046857121369063379531622722277075269311346669838074314842308956202024742714529849030965618451773059514499569311496384566528444096231109526620143286889582141830532795749874048857589958887060888865617897651217123295129199144374650383241781068623488186429440763696622107894514133262987660481071291625866465967518183612548343442072595279550706818917818345985907736067848792204667027456083945206223103556322366961458821435325545055103064425586327160674404089260613778666346624720187807353258904963080476299127216984187502271037384874495019580674267565087772805885538211692321372459201730907018449847437365515111938591624329750333480554051937603592709112171885980610870730617418209431711420305658219449817229115824897597182001323509038241522793203077003728126095765715095717631304806743730817800098432284907627272169796730635642342672440776950872820510911008219361322610192870269783541856801639207074808056780560832970097249982084113337564039927257275475286494454769457949363605567489564848840912402250747605324732098616423436679799294770733288344038173958338764309022788616257933785555902006249400417491398256511844180588504407374946127336786635545802003760988368539069213416218383485290203845296348945854923958906787649934509877418022683818621569966021746556279639705131938858533489144493896255623348291836636057404814161090019288057663697409515119842564401295978838642267420140988403570945001569774267118880472358933582954796633141234986435301346405488124329594576453685260524237417038734012007204712700740915952572257218672210820671230940158563782133669261714568256410480006791005680644378134644198872698268290010231076561565469193958431956275661962338576744463709072970360768607450210049251306069382644529995892564361165265771055039052844042675032420134902948434858565166913064848811907975404077972057478638047155636232911375953973063059323683555309)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [87699198038341640293625150154652000461870634816531,19797771187456002873088247761359895,21842098019137737741336,310729357010754630154507390,29665265136148109251713,267202714842330344339723394,267202714842255575938421894,32912612669068350837896,2238438614045159419119593084043,26947653267193727627008400914026862457072206704124746564120421961753875597,3289508455467984329468798181360871777433092499061480804820441933730958,28272788565777516021282519426946430144300490772471224923706832239236928699,718431830330094707314950277461934194468300020823938351,718431830330094717285377230066908892545691257865688368,718431830330094717285377230066908892545722044191266097,718431830330094717285377230066908892545717646144754994,718431830330094717285377230066908892545667068341310771,718431830330094722603830973465033210362186655582836020,718431830330094722603993232741862423725578233593124149,718431830330094722603506375683212269371065906018309430,718431830330094722603506306347689737013238849094997303,769328624984236459996353933454785224842565726600353080,718431830330094720609664312663061781993659167067264313,718431830330296182391172368733643789752639160807347514,718431830330296182391172368733643789752687539587568955,718431830330296182391172368733643789752691937634080060,769328624984236459996272952387309810410863887534445889,769328624984236459996435211664139023774255465544734022,2666397092625667401,28041753415712228660554,27156814204506832852299,22138362966560944575820,48213143994906921583890059031499693263684056569783990218446157,227299897428562918662493518,48213143994906921583890059031499693263684056785980961856607567,48213143994906921583890059031499693263683761421878810865620304,51427902809841754737473406630145608139850459561403008836097361,37782246789375407641938,5983581023370760197738301744272268987042133967795443914067,37782823236932497724756,36159041238945516770645,37044484954483575248214,454574999821000794426856791,243023017191882102515324250,618757926696768365252070127588449428339018425243058727329182176603,413471373839685868417930588,454574999821002981101983069,513445635028211178553170703761230312761653160652008786253325292894,32470161073471752918367,411053227052551430178755936,618757926696768365251757889926434262453274154383853582780384335201,618757926696768365252070127588449428220172554694203407837667710306,411052636774753270959330659,618757926696768365251757900815469841664028155998477629018956813668,430395450176852902573921637,63078473457689316054973361638684657240847280113504654961071462,459410703171490512589706599,295012730393408147817813352,295005055845179983930512747,222468621837166408423986540,297419070489683290152424813,285340734207171717782721902,309508622806799680625988975,33502674305455872431473,33503250836576921081202,170157492340253512894636853843637065075,3070244840157482172887079802229,20771623943155361581677992729105783,718430733178032439311977359841973552119658677544080760,3050500671640475441447750489465,506863616798926354385353735528576396173300893178364489072659551610,3763492480381300652287548380539,394962075606166747559648790432666032539862113870504448732558939516,418320949718212758110819709,2089872509966198230130103342462,3050435385071423718998961739135,1267796895158452968055236777344,394962075606166747194451868738601204969798833757937385749504382337,3050406367162404153156858860930,404842334245011592926330926858003348043174994778057249171096655235,3050580461334937879327292577156,48213143994893401489422829721257127557254069923238885588784517,9411969097029155306791018624079238,10385851615278727452317024485561735,10385851615278727452317024485561736,10385802092843223898330745412343177,143572932483940045710621586268489536906,26505456217011961823302806950485715367802166353649190828601319622186030475,24989077512598686292373216516953484,85080409585209414523171599816181044621,41634569493164047489179396477665256853143923723657841089256199592820397454,85080409565404791746280773473163498895,35340176824891053290518970477414387906774959906633501760604089736944735632,16949600934236530676075526579168256189679981969,5575850609245694561698136528190170769770599826,85080896432363334994287215801495639443,112546599326177628046681643148717228979767884731796,7307303946921127678039929751021711137560342171572425938326,87699198038341639076532016291444848055802315855256,87699198038341639076532016291444848038210129810842,718431830330094707314950277459516195273165556924994972,17039108837282381347396556389648739557519087005,243012685898154169305159074,1990843345548895288146057254311,285336157973496149828752810,3235529323365717996008643426529407159579108856350639830018938576491958,870825558234551,4139818997736120915357194606008,4199240119621819168552352568761,4238854200878951337349124543930,4278468282136083506145896519099,111410468284,4149729768505872310988493051326,116242306495,855432395445696,57407456582457373119937,890616767534531,899412860556741,31878135707108065433031,28041825482103433352648,27155408843908717106633,26270433493932590257610,18595290918178687571403,418307077136165380696135116,280504144097781209816552912,618757926696768365251936323118587472477108256257471326927935428050,459410703171490503998756307,372364058473490014717531605,461828554846748568495019478,459410555597559907776648664,413466503827186209398773210,274453317326148218807145948,285340734099217268121163230,518382148700174796680572405955406629206796279676272357240829040096,48213143994893401757113456488577100379585163687135196243252706,49419230254518015108861124191669350814263814411980141350245860,3235529323365717993015487537965263783973597485671228618094068934464997,7059120419886824217007519836198375,3235529323365717996008643337315535335061816553551626885073346094880233,10385851615278727452303823903479275,10385851575384175405040860400637421,10385831779219156290539107523155439,15334650573902816555840999462163953,76335442495856102224205323457421472287001672515955916385736179,41524141551615398345980796749266907934908275513373987375078512496573601269,2786637968104106688663867812582081854647294346153391333001691778360389563736577526,9367331177602642797008156409028968195572757195539690214904,217132697329761991055629303079005724002809533256652428839051498876672662066682,430396040382586855653430780,3387266303131188287137970443774,26947653267193727725106079211443592852499787482944658329385071762373268991]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 178047099573543690492877213057268809261943632840863546583683595720215729598067803042223464257213787883054902537120306840745715044941339570391454134115397213282351012027151715144411214757951644852280662076200030543809119472678376146791622547348004528031406873323214732148755505499399031276351000620673901589700198447592672104072076510614242180283660066479206094163694786565850153126168343006541615057117219919483892623205235121874414338100529850988293264840581371044322762210925595989438257108798975715878716669770305260359133437175421097278639818510227329300187874796329105594703694744696682358876036127325324276330443537062223278928697530099295574304859092188813869669455929776320087878222365174168127335525129083220309784773106239455235670109079807887065230078849902629621233506178605649944813161728802937785275167427000445666287065999472210535902987658759745740145532694301269972601766759847931368458291487480354851458840316161121255265809795963810161318486060376171976356917927603246577784630167569973493287573930509060979998827258272062242719285130405818272436465308312920716998640775402157264576787877489918569867371690291838153005659144665556155214353015090110875107938928326849565349142367922819526916819294126896427671271050219244013801234668027814488834709765268137364861183148790053026675524838698519430033318761734467325604583485127877403799224374034521133308776622550039301703145129409172526114702137775095220372710635618627294194322162821142573485153032698290240614634680729686966941847430400172445135206174118245877655926869445001955567437011283455811205110200115894129391988665418357194339523350862460581566521986979757843299020997263602394703864190647044741628240220850795425261461767366955521994994126636000716814902006700361991215162420135378335390162202946242885030804089454759122219954516820385401236203761754912700778448751901234185640865762309621899726990404854696061759825463614975719135475752027162570014174507286236527365652822100411995857301585946339902537850266624831214176120250774259451594282038036087509476279159791920575916196407341021177142574257342234291162560906771878284935370201261325173631674613185701359130611483416463954732702588978397063002095567440964483774466427209703798884113978508479664738409350948383177640148185697057692692620799304593220339628735124605147092752396498265333509714483851704757510848839481424792396480220459683032530649308513837699260081798243957614416183571427737552306221120122152145647240975807192732257660083584459617323517487687780632002582281076599444676387241569536731857216177101768671993613708271229833197920502638857418133284639581956390648273373177399448597959445725145418165458932067526559997693559676889950244251001540503368871111865318423578851927575250014571573053483430660268514657106695299586235093914068157818474734995318584796528554825385629980076329847032360281328297279724947764828633948031254031960416965572084710853917953317501732813307510059783169834320725618142756544453686640843214191251637610371933265630436899132747331567736755148127327204636055642404504328977782368680112736546739269521087862123338096699967196511827301861472814189033581704808669061337290425909128116347529998309292779372214889004590968536153319872560686901897934607445105900620968638073727209806761844503843839448900554873265874769321947594401755051696462678834684272148047883181181624269714733884040227358894509743264126633873779331926241690006206365350767257217345213)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [48213143994893401757031772103624397281755794499568818793141765,2416732203586190856101421012486,2416744297419720045986912556557,61873000097525189744262319776049793237675184663095021004445200,4152226748816804695121894798175436031615273547253795634022539078850066,3451274724720412262892009105506013435361347771065542432341214914074184,506863616798926354384550827031000748423019429354134709780838241948,1140481351538145740030682645361366135895017697120507610,87699198038341639076532016291740013924802374719301,2416740668280789730301299021638,84416119838469518061333089045850281810,295009779274642124652566363,3235529323365717996010835143723952635909528113473549566584997918201699,6277820167217010858543104373485128350296931861662509487982,12576361758416291366882000853981060,11017602711427384940244944265905061651131848581,5885477363512517281289956415568737594015879155717183035376,5885393554064135956668918223324600177114418889198433916915,718431830330094734565341175270815535533188800712726522,718431830330094707314950277461934194576434790661019644,89890825980935572459016600994846297079776736466943]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2316879147885547180609428335208098047360734654627588435897450142156842426235163456295891682185461695278515987421279648705671151299087631759721850307364155699555350498666302161396245840384223989512187195962869360845404176714161815999431359649434635052647299076353467718033166725113817773364702851501588866092083292032985865983099631474347142807602270999543058678555708987610209925581106987889355566428309095775212959003006195841208343211508532758039154399276103028401690522694941930749084347747791480288487031416410050557314835248422470647000518866395001877801967091090269360679476045647025078284231553982908203638284195330707792846945940404855374165179882963004289496424497843558953831058739224641335739127874672117256958647265307173992717657129550085497868957917859758993490010596043165609709036517889132183348579313870298070202739035307292138764854847994453704694419911390063935498096670204577678065617791624617090926997483887784372656637953012958024266204029706341936955737591171692765857562161294607213315739364654812037312678301400645249017812592952213457886922414553191337935560818329395144220003176193890399477731859134635389692317263535772078829240446814022485405477848828969563356456399955085965533305332046786259239070532793104085208879401743162109829362781206166287054006179155601690097793780456341812451212241690396611883333094684447263452409258898181123877399893091970273176625397427446975220643176267180471442636258886807320558888033296972551470133891544837891676611478459824098793705332783200482970889943249975108987217772227704968835880979852389169656504920957645241057736303299350270108637796270096494579276202638667878038662474238755381300944475060743057927939063140483245486966199663861996645829674631940474162873422882217170313790793412039837601116453372906253236035091129589600208320312950066362129090772471533302905276339965867720466142650589446784297178456923301791911317902126594150991991057740790399624873717820890657818921575183535691952686436279612525474144617605049044073599015619522630970505006755945658788196914428821168495228553576971756326524917583886362850823784863583782799302437381094624572928395444464513254478807543514266658593454034889513136799863132651132712656374554602235016765383180050647771429787791090376841626375853875667155289349833083869419364571931411291834608764007821825125404519029924998268601062449061776379464967045297596671474741301997511963054032749741449108649272534711183703307015926806364416925852595766053141682895645642930254786026204371737448658160644927493391078593490685887415217885152100831792214509389147124561715940313239850546255443235216142406254675712566878025432659382845048891306038218643947901771081072266743336308865349108981256362186565108083329705220076631091581738555446864056679489293698799215539930975357307882491383813811834043714890246983475622960913401755687602713198889431734016590747778181514950943126566184493452)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [696981374102783328121069743014836098226307,3235550715528864554364246720925569769812314740376529208194103163934860,33507749037381269220240975587793037,718431830330094721273061217421656806495089610606958935,3109912123005168592740819753317,730414678998536768080819000676699746796266520883157377,5885393554064135956668917493118212558808026337850910759318,5885393554064135962127393474793187696833992787760025360848,5885393554064135956668918223324600177114418919984759495151,76536309751388476008642613565240987157678725605227966529198585,5885429473026865222278421029824460517584451685072333887999]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 78399064834441478635202740110529088047197079242162399295370691569451317441997356450976675503277743978977640570872143623174526819993717862715140661893351098119274526768364836902551962279572142222295467146920834503215134910982197115424571087452311209759746585488054920199081423133403042328955973197242216718450346794669762169479345430747315754920666288273248448980402737230143919464000936949175463803992627464002573219685145397430554855994098524107512448867338512810770561130000842391906109208857075605753608688717749459152218639192081681594265809615334113405326907865282193825689421110395315632247376744927676432565693150967923452810664106791927953188538552412676475799144757533395079947747525467087386355040681807042930348806807180458956136431476001382977170159270042625624426064886047818932911088231778915927797070570866369065680771186276470516254248282700932653420067313235412030651413934524468702310218788736799053830944058386948388179611553069009596308999499858508126206569991921915856847552670606520736779100735454214397894348563854115722331869400561145147925546789302361937530786565157929857975250134992610890662686572833819240831202859221549303270317528222952701459290019915672359527770239389247508762451783875409487112835272796557994433066847370424675293474092615631925618796530754505540317379095277289751768630675777909132629287680180140155023444709182669899102772764549604429015885547757006667672655079164303115044612454377742180561903800561977255188885533737508750292853053107249884189699374970182473623386445134502128987043459008377133657065231233882195028987210329884320538434509570172347286945211229851692533530507526375624830938270866536553050355291337916873995477592453589973310474364292213178536425703648207323886838898116391222528411834851200688783417753924836964420908666609400705746244863463386556751854615786015187983459748302002537862866135023450501580125736633850338859410201084865169609441109820827907211139604606887010265474005466348331427384713781236829224655283282130542251019659459502957455449682597938511595931022219402078804226256257059080185576871818116495009702374425347953213312644247312814961946847743996055626029448085835115001506300648078469895082380120296215105230531239490830218342458262011824384214517915738901799028052056229432342245803666767564026134259450014507737085711692045903279657313988746828322036877477261994093629237976061259240060126009995259046691540093895630311383743523541865921154724462074149453696959818016615965047082362276013839760544873963864186868551032348298053037294500773709814976662137545875641997556510076214783330517114534192102940704565733668093130777006142732919123813204014610069386957375370745603215911016757223110007478917876049450362340399247419861880539911067280591094647676466302106609746723274581900950634639191522223804)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2436495720376169118737812445771,309521316328595360207100585,33507749037381269130138197520112304,10705468510539750863834474644987794668555000654,5885393554064135956681547593274381606708482611236224031570,5885393554064135956681547593155521228459045699693682023251,394962075606166747194451787060863609210004007335483574678289439584,26505631461612459336685057976132739886599722974655590630880790404205042547,4248750463800889492696113765242,1143473044140947607056578528839507476806174196546591665,2535454752336935986158445943731,28272788585524173580676676657472850761953872128735419721382666067560553418,26505456217019394402174038982189517206530632704899183228366897350467050450,28272788565777515898625994147504557637782892452408997368932546182946675673,14814629083229155906508961171187087563622398782052030641169503089145511983616290118625,26505617981639125761365160642580594886387324909800307923941166738331065342,217132697329822878942609730329770979411651530211480376167490663637597729774591]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1513388046611194228665972660816209904420742665666817118763949314456317690620846003227190482431911772050248054231004103343726401264392501024163254126821829710735680100438071532436372125049002050567461023501539271339636993917447192994617942706770094056285980655941288608958998188246238291565366413929166565567027298676126897359778480555846939676296015114458071304235796029108613918932048960223230273288935413372895661444820054203994300231492004983407466109298903452804942483287404923453949789119145049106601289228204039144846054365484560376752505949420325897787000334818757993606722530112405812323211518959858796285212759868022267905259730333689703994061574218441090148703502868980145205419362901964692503785886042669102079775732268647252622807352599769260707761150930313037565560163631173517308461917523235381430212755356468362065262858188599408949558819999677855928839260533800699430519720016238466322054652371572473121868493978073402704975714171369089419916768637449358375752956716473718826458684009516431162562207395057071638736490590144635212809566906000045224995302847050701537386352259470302176493286212525347763720341360613505376926844590101709756814427355551859797878332169004841727459217741881554632194019886712582301774807964157211844722163440474418865415251837292030074700608764980477424222268945923814966759571189985800562558037064246202858847289466391748459073055361595052157189009860181834849163921072672140319430225635320721568130689381932560083458089809865740295596030381911771539528887324088730321773170098821921613034445332702692941836810902815164199920537690101783908398119697117458767966624292167925112653587560542263400025619385799402379933350652551873828218286247132002852940535671642104312169392953647458632178759850006166788906185558507141221335288958766050333804527010231995670255575303621614881231772520686177379096678185299881240957017261852045676472312386098553678875034094427500944236292578674476787641439637270993596743361148933972425693250312104501621240333458424972677441598622973734903092816789274825874287807692067278221570595933961746221854121548139128911838612107684786078843676194637282007814027041986230651465844031123506631327445366285311338477128514831667087930109900501521183501061048195669534849578960649935031760988344124150067507679812051138662497631261368397542851766555166970080075652210048507386261089038049433329819883182670994182353151483043321005380491698464985596147962612114304122801154162309822112803507292658453850521017220558818523609041359196725747802642654198937350728925412192945982213433312741976381961300982557222500351686869399927310921339481569335964554865452130067897546925845696763195653700196921334014119925294809208550611862650371556786049970428121986049440819249273005207406308487967872440128669640918313749301908899646292879880245186037031332954074141517633)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [3235529323366600773305481763721322566072886970162825623812352605346988,253892933046530587659153431943856250029,5885393554064135956668918223324600176819144883229514718663,48213143994893401757113457817805096164504431368371946354826699,10618087030104005717689111415827050538953965968881645575634,49419034160911528705139482704686942792175619705298478001610196,287759176592580082392260053,287759174430843465161399766,217136452351665874917514861869229056670393275914875017441545594276220167446015]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 55163033113467557310885445417519901933540673010671756321689119471678138434292046454595182839301676200819227249672344495168822118321549690670860318493208745602683444354767523028014465359798681109852226956477672378057873813882364199478316370296465514244666688997002886093735713662028281423679938989365959811280844886856156195401099226713242533073114165460286558780505040487722329307399945058612156747224725641559191710186153018048333739530845706843205596672684009687493341375098469293339158270857439955008191091354545406175065779770425012905210727721932514402201012668366093328172083870447769099603211678106937458276746735867537315262567656952349086208153051526922120345486685004302988625694853749320967563762829952751488983098110384157608494620634981188388303406779136867068433739408414078757569546279596168978191442825270511853325233709227635962711992291782270850089889355161986612754688075484035350860582621868450893629512161448803359758111470719496318675460453234086524124346371756919932526984637937982894496325542656196551513897428407981413556077153772748226562218414308326979891240199517022994207018798302401005819238392331735786952647230023793578544581067323249467401568517716986894404446791198263756252401444265158740177158444684283183206367707008497278605482958742977033677507928947406446269964910993735790383760470915249760146137199954884758772680291017281131404893434534033657213605850752230698643061876936777682846406234929340654765446277585088642876063917504425933495849489191891183768102687248925118872194416933518184929888401064839415514694627737894102529190186629943837856398531794861984225267849805459004483971048642916969235119505543807884547968078618253725284003145386733892010093825633331892843792756827706917076213121959885850338248953641641873308480207701705028440804873576490898057366780577434150453175715338358597358769318992862769647886736700855262161748647360703395543327039693324910272329450106002426123996448605025072243079687346822406714616291185179541118917995976412972770731923668330986395484872812852764994040074277212972185077850161173428814189229488217219925858034365604949947291934956421832189891802467492634256742256397116324231711242781249536144517480441529490855400006539659413523093114725961912195387887915654308928488624485624862212175914152237716564509813913628761746286657911021805944028207537427081439764998707693643366130101245425607880749537081168061226379878637914075101223838444664357357802501579030108526100829813056741126808997043129319946947431920998718129017508142282057459944928608847487807536203953434985873267212836271018141375330173981239517308306193190592717824648622795549420102645909015638296554125631094053199164414574504381667701847185107645382293808071498598208847485219944479391023772020259180561031202660357695940883651241800715361158780265460025211828500979039169849)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [42188609936386093671848859091063043865888115123925530864817485422384832100,252563705030938630862013098992948076133,182566099571367946927136420,2436561009454392650077930544807,2436561009454392509322188578472,33588878675793662202545141379063528,25232525919089173987878873849224937,2535603467922793871795249635213,37781165881482762674064,5885393554064135956668917493118210139923315375279065456562,28272869511445534618963672882123283762000336310499749646946595086896390084,1778751056525410232372215471866759064263771152687890576583278751191342158449663942,14571528655056160610113215812226931485983523437166297022222801119302769982660640956415]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 10462090914036849029779505535971838039787643424398482331095047849943021447281146158603885466617066122691223216376023357499973575216438993523989816178944672591853677967289916469476868733643216359182118679207140668773013327288962095152027759897464169885340735983462433398124447059851685469135456157517266727984372360633799619238020047896730796961566397144465962456315105971250319798907272172284981114129412691933244279863392646925087273770294162766232579648713408248528692780724635950770992359061023967268510070424395057207428861059101483132266667644032973634228670390589149818846119760586409073084869666207786843535078785417390583631649415178961135008734075758160900105014039259604434093048445018718937927472352949787388812541166575221583279010217172004867778187420544481796513714769164802670596406039572476325492616596662094701697326103191684131342293956285637190330966060570736861329136631342506095534394239179673397221939629079876190847432187734158793213501835795026741554504530168886808519115681534238167646532628806845921810295808786154935503294254202088843000092536644095955157668151618041335242145584647649819205164865609503380577809484377006769506769398852043762734507317748862529846250288147967836335829295044362784707071493624080886153985455609299561231560523713306488024841664131193606546670062705083227672971109790039431826570245361606256037013861522735736995562698750486798511551893384341083917677911980617697781493247530833203472901294615123071471397188838174195409219083887885060915114446462582973190153792243859756121953331993782457510728597163770211842997642635208812898304901836912311555051704693629773007025777525258230659538208529710754593285445921565373673176318777039549566879995573650794858468177589049637813139899007891770665579805967673445125230631563345695598441840806109778377065064309044124147889283458254004503296623284775476136701242567953978741855946742988640182609729741140917800552343829646797209936435534974380646913444735713090712017494972473303387920296734581316597754383234753279487496430408457015014655569015978683217594244117240196189828174009052209888094436038637899598223960153745226081640038528924834915049092568672800089513299085948495110651616214077644758182702739323946842808243101911386281693425042238965149134249126326579260058125495772825133459364419533613442845389692119309229018280763353139646481384583336564467791719527638609452512891450409639121345770241786583016066475689735636714927076028091912803189867800493664781814062042628210782032983542342532288820480419143751039956134242889429287885883185047571927371232848497577741096454161073001275785695760145074830525796889711453746888987928374285213324140377654171624275260031409199708458712710017675740510832191701973232685573875718737817369832112395244437411762051206560941798477180248109586829902501947066742213780320217648114594748366)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [718431830330094721273061217421656511221083641687760975,23041728512206244876067418248208464,217132697329761991256594686227442776526041171576684021456084274632794523492448,3235529323365717996010105061960318223286251653741525894576617087230108,297425416980336559898452178,19960248361078190906855340584952067,309514674455893717126701321,20771663611648464424212892707152185,7699976029140555719110285455631112705329578993226651459921,5885393554064135842324072672948349417975262611755670364500,2476169044754063022817587913085,19148833116551218069452987064541569,1611739474701883421101460301639597820174725,2535598632220308216141518102918,26505456217011961749743017334722914717436788777476925425841137609658524113,394962075606166746462853523750960838968810486644149783797494112730,51427902809841752953288566836668851460019591128986833212334566,2436561009454086264556117320167,4110115682525761090597178860008,68359796327534088927199765799199823377170933486892439026640384835085352830234723058450618566400991743]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 42798686410405717320915051951384064964581487140525675769411012221614529184385781121658140126464658174170483903626823940271840340702292283164526556150631661340845302323005050328844782774582744936547972100874253376629632110589162393765993035092305594595439605273785131952698608538360194132311095624952412506182944394765537060756037761416163585915740564387238713463739973993468519658471423186285388430108787433892749580944969549309229497879882037842235748838717126071575384980836243327219778112303734024487151853945123200397552217003844674826179564993947374824184622319006488645278198004387516651010058163721713747246689276366618632452197672358306606322239771917588925517262359137652941877057817722289099395092156503013009307175863587441696723620217946723410843215686758717021709844716069646244462548866947962898885958394966970223682282944883119067138119303810610352117517974872475627711325677151660876138056264399795594611986112582536570428333008684863202095162307736357050283654841725773849877482652256918124261895478823178878946909999553688152325311912142660964059210537955265840167858375079858165510705372438986725702519110324467564312245958816011882252564763205173179654600890705699268840776882733253961558138968943133624046649396470807723833859329922928395655530969397714398333940364526304900956366698311797510214773974733719879809565954360816054370093247850527731975630389326014627407498040648973732832143694548079648404409799722711559208918083236683315510760764959646636844529458432961789326741702794810701109683228576251573176462313577007299963522875076520350275692644174428381023345629024174119975591989560660570273962021286434907536004719221577782539262345461739541714447125203610635570761787558472588073175437268297458990119447797520068641955945319696390247003838007833543749965295752996525916324598966174670733054858472269697160585318096163403639802413776134198396467725494133251099924041550913329271332284949286337554382256605210412064402319206090230556985558971832949476892743196099418959600161719683537042639500976224382649695979455582692319462547572021073945044719529451215921469617569630070463041813704520429962689788946528840607821902700644377837773195535456691156014378985620912698957945652665962767745242379592842281654750724563300299904673474377994466858813415289693763783036261983201316003097803062242627758486037729131761857526834788091493074492371037828845488351375970093762458220516494356531107734690259088512343761896189451489416694074974861680029512316586611036399830121868102886280416410864813299953433244842062234015113402706995059631299207731704989919502217925206434128981481015398673286164039943334117730992741186321763661321273198904114296860916106872020004817377943705687995133611581378807385683005770433051614018547238030885864353403106639961605175263253717143057561828406786285311372749466256956)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2535603468217941781359764333147,2535598625872718559214879073083,26505456217011961823302806950039673241242118838512558487342836883485811528,2436509010442680892453385626441,243012686294616089767928656,718431830330094707314950277459515309811426824264016740,18699996514074403692670159615015209556386379647763415999496022574001364924275580920755,421297380504790641333240514284876672857908741110000172034276910007,394962075606166743174474845194300679000460318841635942550595363802,5885393554064135945779882481854569345991157445412931953628,14006229272341383121496802403646021176999371757,284080079131207777519315301646680318457716084927636592413154668977081971303423]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1552082098906731412813213992078997606163335054293025427869795604470465152814309046654222194104751023602684520250728269897637338666239057356169943222967016151988066497814200975748796896791524927215532737696033924119853644533131877658406580905107627683771956006867250771219041859663307719928900296751979250171497877852982577283997892520514752522969590986845605896021172673166284766161483749907973055196633016959990664759942628104752302896097869597152111498456989295410687496567086159945371531962933312926248828398011459386231458369912283240474005433814906023260552736905148466572840909427199199999936221429614477799866409540763675449377402342713844321131116964836520337527198198996317246812337127198121840009396807746607012745136583663033453959323445201435567006798716216899644660067430118178479673800382851841919160801575787753822528905380709658129956977471215852692806254311623792166719513103297724831828254714408829917677615845139292927026553004287278977858954475051447965327676361896930456965990626560462012245468916983084383002015145866412545070087760313779414001735207449701595070794422976546228697039720750687137515637200100775311575933673487512317399104645571439626940377175651301553949512133763949440264437164766164049276784504208510785267561824699506196348007122717451207526668294733854075861773284938383593957946286179459382793995264742687132691845062373348726267512361586130582511734997510178015593740904124838525016905623813064964997147908186649416946603818943286614405465926326826064587257113075944690558809664745748001453683825366199272843251088690043443886812182531248992639257584166120894319025468293598181927183058987883074309412138297411850385317480653319097477413723552731483958055015474762909909707288051601319914785799896625436859468437860117174318268955729669587829422109074185928576086939793423780277657367188393820170761841042986917355294827912765739389055419807278686532142324718495751987158016757067949477512640279364495556570661071115323037114850217804726478221585445545145377614553864007971705616111867837245619401521755867354724735478144113684682243789847331279156797244353874571644299277626786793332152625634366570377181985528318095179954463207821690825990150502341462934038051045905002294440074040937762508362334185814457333048132001853524131753217458091865473459502416753749685041514620720765650691938464077423285356834131929740603972086219522313469865807611996112903553526702614598208191588343426817458788070265533462011427516253628357160312836460099126311824700702630855288190185553931166942644303570549652906675824527561454400320146444474171496204144308628460581235741427597612719590193267496723016626362753255494752005434986529645594523364845055689769836908949496607612832853219317228534527778033707760701980209773775902685920985361114636904472988602961349644612506240884)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [939938480119696743054156544760816998828200260503790643,87699198038341639076532016291444739943022979900559,3545749223199817133236352672912,618757926696768365251936323118587472477107043642194753990920299665,309521315283769035771765907,20771178194060565474104391215375509,135597563855540179963028906445051454616,340165767806517856517072132428554978197177034382901338759085919470076132517020,27610301855564390284726234884091241735472062685941165689465292321870242980,3235529323365717996008643337315535335061816553552364718807497457984681,3451284597747756190125338496708782816710439864680788498118953499813042,5885393554064135940344669693957015351548881302302523057400,246650828335091789369042250,18421112516689625494037260256168221386678560093,1236219934611221810150358181034235354762361511324444035,1236264515272755527728561633639090366117269122737333642,10385851574174659253587075501319563,3235581985739810530620401864757269823859767649510107155087585679697353,217135789352652489188829597101032451742415959649501894164802262776820821583359]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 18207827775754542318321776223197983414688466049886630678914795064899056991156019733686292965815675173108171650209707145275585906511659468424715991138342170794582610197941522523941778211735191267377073060740114434556884687211904919760581428994849341945271101745015305349623688176638481304875273783387943719738134034775859240132839966188049475488134868720496416514574183441980486311695003135238938984223259660264521936985575313710507363511221083851981103333386861767520457377282035470337313209851889080744754064523694550241338679572387368487790362922637177594821027546912480487651252191756624669929945515308401026879240597870514084383808115466904188089582396374262495839424375478097370445025030487062701426302582460604381217981042004693295399475812843082046480793143361399035024080371556477799791018051650814924199068931940059760883619413259352820725337932386311045304147894062615604972246178823195413338567849764574771807610121800896207802601479734293523931441154573899953979369621084090249019185685821125248115550075293779070637950966547100403200588404611525618592529633087855746033635084265838988524305384038394733931174819410227221755426973387813304910253549072961001475745677398112825096922262275185343154649871988322853683760137305034747918140548129406143467112718254642785168114221299251554306799390170052709212620520299278686705998883511545090188217583176230758100721735426140402217280034940362535116848461411040244130687728690448004922784230289911002566332559042843222773648706393585941265750454898852581363875706065587760869759888949150752287824575886356108461048677304871585388543996440110627267328407802324750283306853454371673462695577219968343311335995840462302053407517782340336154332810290850954023190711777957533781955051930057615783052753129128546168770340287836626915262481832756020453720992482030368125079247974726526906934174094926771406277076795979065377321155389645449935023847620288537804578754963417349460468093833990826728832234602268547548183210862652910258160528492194535290338064285176150621104992346880175113453464813689540372480066937991220885482393733341415508810242270511019191493777573895605483852647375548144038773090363779654405449818935172381105298659698943753322606910750965140499975028468313495006056544165524184647696664945025922200855574824575863629847579192393084364212191089286713249758924579826484859001092288476516060636632870427894007194048898334044981800327089727133009555283834596366154466794756261487008260377996359931249147516138382241503450068052647194857532724243849479494282037851600880241671587774272486181083928585194596926643922531197167924824325443422615683920958599863551178312178209952425537021604727393119179398829603194279592692092839244532145877535727447049459110271177732247566806315472503371830228018245138980443624519382606931718272157136779947491538123918106822527593641278791688651017789156365423462359720991352727181144351337085477788)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2436561009452933263874862114313,85080896402682999115912317731725731455,718431830330094719280355187239731302408118934386435774,26505456217020197871199161632011437844386969693931596238886566190817896279,5885393554064135940344669693867878829327634618045418104676,26505456217020197871187182433172010947974837041495287763816908957416056685,4044386962148202135940303734552695703084357204306870689621269581588334,3451268142100292298393569193061162010780519486617365636380415113488257,2476109802223597346412715403139,3235529323365717996006816014172289331563580686285023194407576584251376,39315582774950496568335728209200279922883147051999417890534035598143842292,5885393554064135956680882898027990355916326446933417584637,2416744297419269477116966234111]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1499628420153823710633273144587954434446198315780046770502532033024192994424007936727043514634965292050807848439258775269049210324628942558743692474057386004176501413683322091247489963252502960412447580636255363811116715952072325365477393577338816713282444613507273849822160885874292158469033113817158140400975616985737549463007931787047892940477349378033059411536124441586865904008722601105962547871362958244676102178868339173000460226906223904119707311989376544063052115370272216093610610424091545898902900126122331646328159381186817525185360625829455045854847541956928175349403356425472290825604508522677041647351753631151549456136987470221425911608368806464062222662400199778178887118370695846940782962856997888388149063276193684374576197398946759492803754264428780930320467500111063302707168381052377226213204177168164175032544180183973496393290373475562668326740539790067195896547355348272451755282972785518021271680028983415925045300887460174169587161355906635224512073375587159199827244969780077031745766821019653946062610614093350578141718054917071042477276914883800005121730586322523667418516529115444596841021884936869104452575068543717668345107787438088012044179110834859130642256159584428999759049789507896595913320315512852153127327849329787669589808347098710743944399671334870501737928303372312465585491803057071185943538131807537273055962206733780449001546776254034994387556719823070089266759133680697980869909083163126869849508123534665253554721920972827398498585133327862206370601371677952636822371115164865218583405246119247282476775644018969480621182137445928947202495933409002128985987396304821802354955677603222042759082181016626903953638592093266180341434828615067357098428510819336797473027521256578283055496030406045153424254850244259107675069890911310278788948094293885683598656015010464516151092484016331927027770112053118637603994888625146409941139346150258749640191113842840944474501884091266795079180100855349928051979808486536512719455340170414668791656539077880907515294921492007744392983379418578556232326392368895228285760354626019723335396758896136148065816714163539159221219821161194159131076621009552980739072279191059291060535621813046018055852195212203088442336644864221929197378127506661742319871737279379454045159061078108290411854656935163686442806069900773927462449363511675433961267302360091316591484672390609228800672905053518635773222732364064682770837455636874889812358414595577293356706286621192816680818304781422616737719443998962003859722481039334151081570888232926029390350572106343713968548458952404367024841078309896467906377515118838185139891754214173081230829948101989228113458475665245999511833969936588753524300032310857796940769861446718351884479534003946394266411226933783193492526621070423362403944319287828934254145947906412567807358569281967355616678611973192459382494452289203513)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2436561009452933263878620211323,309512165590534122772392109,37781093775510749341870,265995559910197371234576656,57052186015632958413230363292504022825663197123591706828761363,170161468306544416701031583049782847876,4090267542404383332259467291070,87699198038341640537152732817350012500988396497404,61873000097525189744262319776049793237675184663095021004286463]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1523060801501123254778545088731992284127647628385246339130451407513505812344504524589679831331810990381085316534124890444669057539806861462831006894974730856768565670853305735346693024436823127207630910443629259357069007448261240847347814157581223267705786370795956980211431961863307041628141206582627622273368000890460976061733701718839627990643577097200678231097771487855028155916381044863314420145698722999957056956420532786845758256125859306084721357139838345233678779155560139586884851600295892502304992763270743498648882407614061386833849453594434558000911850905443684036192185309806340142077037750759793467266443565764868222997244547445307616933020821248009919775214362689781852250210433282229570754431962349448036568898668376945761848682329667368473507227303320325483336625847771943685709502274339080953681878092050001525857393501091445029525218338126760484328950106304657963217448894489681817146667954160386022378523169991783469974647400418837988977699712616897713459061833127425785125535859970180347363649805236640906316305404715192657459347940059232632456275042720593922657826571149281633706612929914818261495625586699746143688255834418003542778503985162739444519394613082966040893978220222163864803923542349704070163581650647265867855096910207461329084711433047609911810462846016800740080295311377882707995091806799695014909292938511469159470124317579837117555620851759752377195833109355399808601225826914576270315559221890764535140303548253908393528233830533641593702276221275604761858764405505188433446001556267121783536311512447397796958036893793047599392230315618407330998123785606885424943803159673714064092667009994041622409627324198864632809308787614374957737516628802140058545098229951096979166411539759034303202860025970812274505309935974595049826293912344945196974653681986094867004941506737280510835909294251711338543813157611475514813864918447586231175159761975424520264455114641239930815918818198152190644445260652175674118091550446170359993156623170280377765734676608510890342109639530189843902532712732960823937244806414205653083183741982547895985535357651643613409109325260228930506235069600437827541318740211611794806300331930722906363514869892633803690111311284393321878016813347304130412597816823089864691555069918775825848115916405025886420595247774233407523774664125715826003331644079353020622173353885708164624060364470283246438079695571640642783034016139540462737752114205310410521017399058830305844979430695039701054937243919231473095503691444789264444594774831031325162496236109130706315961589876667303700303143376924235474291687597444698023500189903253778109935292902336415762193166395394522226165898760212286200888051686212611094734427029428363884222812130903022120480316387850782840278029546318881224672072250915838499500520011153122378426616524098223052595620151599062656576)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2535598632219749591649122282017,421297379818223640193116932074005925146951043479001885553458080365,3302988428801559541593903576939513635823528782829372171316275352365709,5136264802167803047631260825864300506937086020128239664137366523538162,135406923749274460909169396,403196829687690373729724557731874223122989353520300045515860405063,6277820167217010858557063620388583521214119302576143788958,28272842544909617257554456947331501589785958838927532837873892932721765341,231610683930849402808769068491187296334001436860277362353223935006784208432110,93541725257612311062811929597428281940402464812016,116211446564142962597286798435508654186877215328694663307116237487256424186909057599146495255585778687]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 535109106220156140347009367189763985014800247908969013689189492867213498348299466277823968013994441381448642605682727542189741227607719237941970156027224303835061539146010579280709938208947054483936065971470617171138295109599036857180584769067134029286763233838322037123588546872526906759840885420711002908539824537460035437629697890797594245898682573924260651388239213429035574059441241895704016083775381336277014272955577836678699455369101451629685626004838492687804555519009566921367590571410998007495379132143153493534068669463346600007080037419255278894587665245368179507489989672436198764145608803897735085735299246354036419482133702632185505479847304509089843814548281208056259505030283501628119011437427632148032745896344389727219522403814680290649637697129357890553453168796510351693258462161694793619562374755919214947754626485063969293557360660363340971582954386626653648810579339904453389233875280851910343865927704803727828176398784703790498248283362101315914627596087091798596042912602187740598095397458609014974628260764915971666574470933935565051428003307776545343131534873092156194497955552407695406528774072015486025520088233790825514894555098317276131371646560150766214036387175175794790294278004289489149763814863761074838465367270030627771717568111847941340654829719136101100677648060921901204098001870128499196634530717946718298354792435148264158384711021100888093366955343550164479444034939837142959298659571175830892807108159621243123550201873147178430309573057653502814447129916358524498556468385569777273045809530805195832286386571473482384284495696852167005983690165607294205576550424827569301088195316943119071135472563003513928500281378754868311422402985918284158004784683055631951722452597660446654485300262910026954262984979932539695807662836179984675875691011405186531972969086526273069361067849636388580649285275315730683981918292681306632520334018216920802520214778874576914044829983051697827424535662004673564636236947757724556541512667912924502598340372600981448963256945271184856244313221848895382375567356137994023596651174690994955885958803257463109660623648550039165568092559227970838486096187155079133265703075500203133059121466821469558364880160061638387929277324839847736833147311969790742247093963962302441713132595113279774058554377418155955551379859857661514750929802122243136336515802360970408062245517903235366368133888215807562838300137329388867987001296255681443268867786698603052876547732408899113580869156116711042443747990961393742587196096026479916157867667260845346159040280298762334633111096072744840877438849311565602834872202023448823880843876237452871823758427233973229788272799941453367832053719730646893344089013368364810463849994758784871164292302788719867548678445098577914097540384506185817394399173640916385939527514215526547159789119400400508373522438658996341487998)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2416739460830547430605557755029,20771623891165499599078517833133227,2416739460830547430605557755068,766335469630982770819386009086894637092087054493216038,82967494856094449565397930636747843243666048261524813457747248,297431763290788651957251384,5885393554064135918557292397973102232172987365094509702502,33508788911849972164056425696947564,33507749034961499083568468100476282,769328624984236459996435251278220280906424262316715394,87699198038350283277810339435950990085283797462403,718431830330094707314950277459515605013401587424357764,718431830330094707314950277459515605013351009620913541,718431830330094707314950277459515604761149430488165766,718431830330094707314950277459515604977346402126327175,718431830330094707314950277459515604977322212601949576,718431830330094722603993272355943680857747030365105545,718431830330094719943833221636740638425389360743378314,87699198038341640618143703813078691214030613179787,718431830330094707314950277459514424241610496639167884,87699198038341639076532016291444343602066246921613,506863616798926354384996923605399906203036321686254316867696618894,718431830330094707314950277459514424277639293658131855,718431830330094707314950277459516195381269540167937424,718431830330094719943833221636740638425402554882911633,87699198038341639076532016291444848068996455394706,718431830330094707314950277459516195381251947981893011,718431830330094707315437094934308385199506450964868500,87699198038341639076591442252723191552674127342997,64283407163913675157640597129010357326444195002206651979591062,526609671486780826891391771680852847218230845458365127791047798167,64283407163913675157640597129010357326444195002241836351679896,526609671486780826891347273646264864671771620512787083628974632345,87699198038341639076532016291444848055802315861402,87699198038341640618143703813078691214030613179803,340165767590833336018538551340586163897374797871018929460490871710376900095388,76335442495856102224199880932581385047212429609712532084157853,26505456217011961798782873911011440916317706339754936578466722594088054174,26505456217011961823293823098805901582521815304838322213490211182915317151,64283407163913675157640597129010357326444047428249663988100512,5885393554065964732110072289651139793105854471549983059361,5885393554065964732122701172595317017844118554143949254055,5885393554065964732122701172595317017844118571736135298472,5885393554065964732122701172595317017844010467752892362153,4313986428819708584785230888423382184925699623091864006238376725245354,76335442495856102224205325451750243794863122340143609536245163,35341174402156504848280460295920424320963593991266346162262893193098620332,7601896314525138832164716204942993066649107302219640532397,64283407163913676986410608388661093095279772901284288993750446,3235529323365717993016949485699169750744896883944832550728368867175855,394962075606166747194273381099275364224876557882966728654193520048,26505456217011961798782873911011440916317706339754936578466722594088054193,295012140764128321248980422,5885393554064135918557292397973130038352300231502095904218,34239318913358515432924,718431830330094721274197180917105111763858112109276638,31141076592100663127522,48213143994893401801736718309764323579214503810918717558943205,166173459355001781080987942753114254822,5885393554064135918557292397973102232468153284672372010490,3235529323365717996010104392856283863129538984413075336696114090667519]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2961870170337283308915880035280652755673656940159919221514666170469675068116421808478841656932691431620001064359254551404970449954443689547555575748847961260226144710582140419414505464749673951540019237921764662296132013849930195918683272221646266485680832605812350074658591758051638942361970867371006068106957522542126732223290343694309970031988336193162201643109578665350797150209083128902096805840504765626461216764507193761547147537761902304997274174472147411892185865700131568130762321956753463158174169893577230396639591903959706430735495324188426206116825492919504733859760815757562187866933380188172450856353374456434828161774070621280655356495279404654999791026089649063979531823219885290704466447085331871499680527882440824404059617341133723627709936618746792660703045201753753424586490829050355596393714436312092389493723382314434146018886388505874531998349227699241322485933792253180756618575545289415285966045070019005316872339152932827054649213256373218580833152512735632636813215132648041561897092309215221355705883011125770407009791399559546916107912809735368312842364850610905605198098626845428387692761474975864742585979305971169463855440227425730362144961397857245365653820907820807599386631585390581903231603496002238593166521283708891647674212424174362320949200757657081878418706176906671625444977822769738778469492824628059686803368836957773452346493050545481597936166370505666270145538333781916126859572075583146699214331224767877016379933899578570308873754300613089070736699176354069453930838703585772666157836312439740335814927339479165601787879294292746139901094459285683389805629601979145010805873737040301043030888237195154172845592010810274870168464377794489888272651209625636887991860375883912635416855040236950237764528285405326871846686728967594777289805745260464072912597216601966676492852527515284871813259021854010244434423809741069146462959793065610165992869394314982153968754656988624360249763398714759093270782759512638614803426109992590125352432564760003845742774282153906930258624923891746047627866932976496411001460135396487752277714306018511154442887050057183188410768682989107428807900737847445947422083178305496238763229321786384013797259295802224337059322040877661081684540859704407806978066997528108963791408580476713035198273160951646703896887892792488025768020660179582889497448431714812938597725914345554142803969148225708175698208463160605336043290874872490785211912753919336659455061302362223426387479017016917906130071008497056308699330221088972307511285986158897009448345363372521937685854250197892829215777883842249160757409057097619984685471459628024788869591663507926583437022183768245321044978818418760541797187844563313555005900601609480740892040306415183289880565604797621028234438464069997916466948151241094233512903804611923116974959515522125291546941079455450967429404417455192289379712694175318586552018246139398391324916893229465218412711749896530881081283055808003923267777638853745235176555018076588744368863498665701489199525304382360253711527578834960059429337468887411704157146667768969407442937527139183389988)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [297422906277429148981685785,3842701296540315992504983023149,2436561006207351234392226950925,10705468510539751002501893522954746419301248836,5885429473026865418293692772411717904740910895778501521223,8344701700136374318773494323906680785851379288277315215317959622987720443191530592290478362357596,87699198038341639076532016294839066979763382841284,5885393554064135967571246731530310654016314633767716057033,401551325130369182304860790315096558795751025409415637803698155468,5885393554064135951224399622383222530836298578146909679603,19797969246974133620809473922461686,8337494174140765484176722777975169281408244898032780242940,26505456217011961823302806950485715367802166353649190681027371430556135423]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 63503844669122100968423480972669562558004063611503183737936814738868092735089639593923364962986768141450674368704650083020329571837316777294672764089667162100758078337667579495737700372894774878454325321596523093200665972622816966405464256157394911429073109829045859757858722078800245869145597883832531864998056873883350669891448650448146530195973412194352770202386106903277983074743960672134624866708196321735357322833616754729875506955866985512369042647646134280208843656125895164249945434127367100025040650036574880796077456127820494725532762307160680154965603646387504971361133902192292785120944677040965758324999766273589339762537444622843519647345672275474647076262324637865694569176712233052858749730046896259203184212669029811241626383653230278072114750606483514406168633182100383246349302716214981713856856976742699027413830579739480413918651146846564513141254551626261014167615691663167813692336391335930170553972688797068586734688949847578384763804102724012124915957311745986309320169386434638880862949974192897960189468606122964205361756671163999003705515837894847480716216349858813628355408892568863386461185514739501043628316520936175765467972806546196780622701177081619159019336733990614109809288648790894641620714694018461512801506067583211603639856397888940276845968688815819246966110774836419529259203678324316039047938116569130244315017595124281956705717889124262398412892017667458137042907328478670596447962178279589509749171143269964953928797652994152383865183276650850260031410448412863754867896702881245079874387243668374081510546560065181380098319601786224215146376909344630653582313126760166371108200362469267683525670535745420501807126609887860079663486965360289124282997272943012286742455107490267302094121293031768660198978129451812104406438928181781260260892488780051887969618868415283021365449272046470775921651253798977414601115948261347553778741153027877332515099673441566212438728652019763777784936211972280773362012285833147643090508770253237130697100057060443022295761254782672328997086678541481772007556691567289828738495477686506334547111748945360624114836736372127270251634712591000052016050669346463473694594567623965918323036841767102888601512460897884529638430198561232787382149975939406534492690160260382480881607322439657644815593493763110585265065424933621039005401644628450157488905552345267721559450093294460742752215640880501830428059036542392210521272575785109882241993475089110527822546257160882335818069848174347101454354461844725031748480956489462845908939133452847159239289195562537954781976226096388380706839771624486185802170166751335261081258250640012770166766190629294708271783046122879305182499364577595805769049039984886101280808383112304672400596530033879264501701744777927731907177299909688404739101468328212269632963016644197065093359342840876447192223652963459120031246795257384)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [10705468510539750863834474645366097037254127809,9244731534333371688324864218048124510898063802044737450184,26505456217011961823293823098805901582521815304838322213778459151521738954,26505456217011961676168264865509357929058541526745169380696763997294096591,295005645690614989957918938,137757681030514551113789514374402315880849424478430,1778751056525949464217658745081638547138907576160991807930353459122546329579876590,689514622661580225064733720758018637134304460420411595242701910256,274503512661497167424969625784716783860,26505456217011961823293826753229039061088666953225196411162003507937997047,679641595317652988811759391290544849449957073991489187276213121273,26505456217011961823320767344196077814558012551895743197865533855643922684,421297379818223640193384639027680636226160147600623169459155038466,41634785248438428521996568679551678982161381758924906307125329993074143503,2535453543410810115759225073996,421297379818223640193384639027679500371578038114088970958349824339,3451268135470888060464206962914750467043967283394766267897873156567410,1897363772993936396025935405640626202869341993695911121386176205200615472603525508,5885393554064135967571248192012359761043530124009373889017,231610683930849402808867193105325264482269708050530580287421042152017794888191]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1210882488508445911935037436747180710817308697261925338765345976431976080443771899773455306052521773908833433493849157961994046211443138615555674289991787284606294123949080166455138458080308913452177969385239265256836292235530039572277953914507643729199804259173373983332710305417468081578377259809187871142766392001120134968780735395493686902369602976954029989837447207187029771648501453209828874709776899878227763653953087240621330524735642870982551535614815232119576275572122375208845782591202842427922696994736741067442930958127150091508765633355966760758727563207305924464621521974892405716378980447306912357372744086793126754553095071905167881128782759227131386761616255003812745857107873489744703949570791428386480236087581953247321128660783169153215925808257208450765071801466860782014157454923585256446712811141396768604271858723257759271463466275114591279706773723780847768731163166063081811061311568473798673519053326607410710561225475216716477756949452540739612115808314190514773050506745493378189611499928312358629965433152855606245270043514574927130968994013295611066556487057803389296975908720420527309924204521183898487951012633588695752576985934638239533792497849068064879801611224791117045808301783967508214719222147736694936328605304682885028777831130623447980246909501294406929958951265882349344997809656388905656643712529977701648316694545887108813407127885606017102090119176754149795426629468629578337022979008391434810538416685975513297366629886709913850347084007107967700796335570682070677087308248420737993699225640230346970038634348825991945917675463203348938620608650829586822386795384041233399620331191876208250847361635599643002335151318028002538558390147097279396973030435570493497269566411507305676811183310192997350789673148207979822595742624380490735583937548021191610413634461418835931272170624942950617367177341227703813641749091446325130301132946939855673492562748577755287808810870672067574642877985986521681234026331738848114086984130493327889541988284444796209837105576684483574416632993391198510198158481755372519856591599914127218457895880912266151468309497744939125635720595734070096492517721926585345074647082934370104009986131730021825529398385290141910017704113705091236932437776850727738029484785473289581944929432903811234990641689105550660999067983913927046339341121650708475523493257125827664316231664827893856892025166566806769414634381456622936479987829395754372994366905010036559139290274806232637744051087981986546425866980641894978263452688119350587900924614341458619752738242829034865305892237178428574765551574272942823252321562175763126279408983203031437549451679788099938480578824727314815703509265803231111021884969488371455980918353653599525669044651361048734953301262395860581562953538273267237872459480787229577553384624278499187176706588522129502197134)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [508509121356247560427687110672721991663420750788911895085363163825,394962075606166747559648844887149335860482873384195292997387874996,3235529323365717996008643337315535335061816553552364664764301929542345,48213683442322619156849452610528325890705174478838206200476501,718431830330094720609907701578305602038737737989682083,718431830330094719279219223744282701865399439546315705,48213143994893400820395035893932215581045232846414572629554118,394962075606166747194317982589672425471159628876646081007671243745,718437676470737089481421164617942320415686333282841598,19797969284462346977256853551608831]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 39906713726620212591625506066693937704067015851633605136201128673148807412428584299227968780628355431899814746471459325902867119637207732908793389008067544256088179260258513876833979004280391663515725158965943353794125670628813534748652305607849547885688181791855256345052187093180388258299011533381418315420607608699795699575613598592980212857216215166097481653310245992377473914098586888043750384138811060931576746638698105494034546225054363011716031751078664433371227220018191553317990916168317664328537814523965975158879096033811085657489037336786360718359962754242544609672318683259559366162635981753245158393971767842890278904811465714401413165903076502338553503903850547375549016499683733625134854172730997018769410097226386632566052224011132590943212027038010141458981248070593880650017229901359835695389226580066415962561064443718047405266072215867625963171754417000966047860800280305160921193275400447373606490561698230035140542011517902644769561315575305725801276754402879040136603175648051455423611195641374709460007879562564775789156768353990178333603312767468351787471203823333196733681237465330341090277105915627027574631217145762461030045368773753596678852948293361637171020958926935502847026489553212586728507911768253108262702924982234114445784994173006920025053831765920961089453202204221694178687458417115778022479687173490514858912055448216904339071323535835707433179983964699124519849599499250877470668571755443571871161144611948911068341763506243393881962090303541615193307422968890892015634415983374673295850170132756150090735285401945410570337280219183084310674473558902396523339977773045883309914690638575904358075013769115577769965819022374240638273803630524527801385193248349945275953345479876217549732164327838989727453509134407745259672507069756977527367591765602821975442143862725322637430675679753338784609138408479311945483423277153953987470707298556427213546947936721923866172824741494913400523344091492080052010068669742804166368601632233426570129030137219390836863328372895074822170824352596813667911161843812203884631921679993039523946513052247838309153172143885888026053833716151950828311957341050244665922176899426801467841644677077261276791611175629426264246719565871008056221676507467546718736878366923381525548406044346402824706829546475511417772992955757366747085428987569964903831709915933156460940052954319700758027136589110453968895078209822190516588044998213537257033336849137610014328658730403082836220214917883544349380825461103445188620964048282995918507036294287905780168610798220390322603791322452056820752008678824754430211391835798402095265942239776801361876488894447550967711956325715463239522169194284607737779942770041990503805246361444598668291720839287022849099332979979168483015692766962889962363563555807269838979153484722050934534891765283847511647419863612)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [87699198038341640537014065398472009500649421993089,5885393554064135940335363880913163894123839879351582356618,2416744296533825889122256581957,87699198038341640699451623727820508061363178763766,718431830330094719279219312880804923166124693156460026,48213143994893401757113456488577100379585164209554953115334143]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 193763773216158933795054498961355260925931935094052791192898858205993745541795324010689064943146958753079335851351580010886328389487184159783242237723952482812123167316710756874641836496601021001986796544840841111644255753816608518621135310202718157635836096302923165570643042641751801883650201759833337354325875561977766673447005021568286714953936412043977491398454333804577248686777588121768787943174105049211942849518936016912177751290051764488079485144156378733286302351976536824837604778518318111368079955207545207640910630710563103660889219968282885874528697536134891062471667929995815303636840402249596861667911343218003121139357214496320758854631302881025383515722905936250037467607432673180774082972070070101429820556102051013982981128124032642530097202218121415854456645899095092185994516989921967096637910376461705233377908409308211478524164193190877639621241675656998248387824079047561762767748790107203561357274810404704822254650840239895386453034677512436305871220133757615037604019375666681073453687895066183898213921395629821340292101244434024423885482829057578018610190098017685455590990697193197074050929619009299650660824246768470201090732571248990462092151949612465503316062866576876441904186109958853365273177664105990168796264805623834439986624714905626527315200134296135041955034265985893758721701601362349375370755943810247845740379301743230444631076692745927808990331194073154265454193203185525853430003677076982703523191187551054790395125538870472894908054261431315482486768683042931065085331573584721082638918387019667525802481671799033836320106172617576258250394286056191679596523969044408656673636009891151138675810684886969541850752734477295442235128888498666584392659081222872932280921360193096470398663345387111602610875907432301523253556873039535158353253207866628232385242330103652705788349073077772839052656987337594997421579219409821625165938510239260070525021904843404104341109384146736997092400412931705459317599009159392809815976917755620249378868237691373997937476077488541874479190224977727704774475474892237397835514726472178653951206127320670537663238746647134857882333536271678991494646585373143654213556895129050751009734621316091800149308593560454255450238022894071535478662729670693851886424117712774317076341232416660112144200709079092436538063114097485272122631612971240801160460582441868749204046791624295961264260192505095398122365250960471509674383762364101054988316060377953510861370591847679504896004090361137027835498259147933514294775911821897521565338838486926864232003662296039939508890532538879388065508431918815982763061656320885323151113757983981813902182861413741583805926937845948724985354920139178821984226247959961311429040178299098910145915323343746759254990240376188305598869396973191533358552621531645)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [10705468510539751042115974780086915216073225816,10705468510539750972791332580105619821722269274,10705468510539751091633576351502126212038194780,1125514112021425471995987630079799751477944774818592409,5885393554064135842324072672948354254269035014825154770589,87699198038341639076532016291444703912026937686009,5885393554065474202855905552597976411204071267359406192636,10705468510539751032212454465803873016880232445,10705468510539750863834474644951763672512788478,295011254653855862776559615]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 63217678014223306099077902460885035324143344736603529623996304447157544064155115632416098349547293756513994525663173678177330007907942947564512978635330326768540792450653828786059860577592346079682519669190008269999597595667204683503523340339084586243683345741854949418896552405270765633595122779883463295367747655381222663933828758373461874548208181053232958476225839572251844563045540892841327149060053002754781283530044840133014237069896403010360314055946529089589636392156263360924705133757997891380767353034920952189498587918307099765223055727326439694981745843940398614409089261452256884421488091365811655880871053492567559212581883811025119941793846221208411790704673955192291922520576719134073253351572118840003589412242689910919771897568261474498499325361511988732560492407500145753880502989054935606047000799264872235306108447878509352694249175487035742077920359578688914550535395822103680815762138674247114948531585881716849251950754519549076632230818885483862652997768894209078838726543980966167128669431040729951425570589820254099058884680736362831330677937519233597197490862569601021993886269928744059595133684401285385382238218645615946310355417452848887414535074954152000064420027588992995476837780569847751335854963990637149050872066754738006654264323447477079577050962474323018828907406195718201290526733111639916161777348845685048917594931998867988970946161176722447642880225035237778525299875403832291243948602175267788606972576441460194911837108954187484280274139723342921791038941656544233624238129270617049368269607587786549282232098992000652071996488726155961232315492647477538940292484722246052914439048687383693864901650619337622643386532214869547901151431007460931096535691153291594709279226625751733917641282300186922448670573386777102438122587477573430463813429194815289322730035721773112975520119733259886351416374251408185618687007537634543645756511176046642160742307264892761751177360056014272022385681924654482664893305935626819431156627188498399603586543919853037272168646780878085179918523443814826958796016876721688793567994250291141468835993171784944010544273037727691767909188699292677921929104641874197987768471632354826904536145733817538660775104311685414350822911418530529031706516904172813316937969001299180059963543613638073325630431595361930171783794743895807168613418188532459903991364463479886515679142031113894918520313051734897526039096048551275582872745297282286372271343672992839916222565810994880866962706215214703786038530322638324682717269732608320277777780118818401224037213312300829926794901848726016052804365986690438932162013092718811919090924196594618033990358031496244748269167034592690730164612012985412373264338101792174653223513554845348733077656234166365936225101286894151070086755413337826269147875318318337806246734381589074876707237137885351433914902840389583359651092343269548865477945989879971218135790238993)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [10705468510539750863834474644951717493024422147,10705468510539750863845355568074467855551101387,10705468510539750863834474644951699900838377961,10705468510539750863835684161517550822153452017,10705468510539750883659649751558240028985326071,10705468510539750863834474644951735085210466814,718431830330094711968708784412223176880891415489346047]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 1511470786352362802053904972002020430244102181460548473811750881439877457564422338033222708947184321472457424127564946780748149776635894401843716322387015927863799242805443932030380064572585376217984250270572539605003939191385183451186112151585894367992379531858508814244051495583956185092615545820862362226352798066459326458475891578858685925413644466455769964050754039153389217794184499693792923507611245479947169687514843426818738211418343024524837833591977905669421969286035824419871934434954244075987875135428964272205430075711192513541627701189666105157282283720560401473451189474918690464146528186915556044855116718873102099236218198135645680799915282292329816135406292825678676036744143712572154693874161755006787219914761320931171302100939791435521130892508861526072021407666606456795994770218273531385607108112887316629537855671872863359347077176383371446115645749031257675938432732382873783074617477905071309455146385083831600495260667801055862660521459090747536366205615377128047318889498800514737241371223196315517270996250717572425264898647141766355400547888728760673027050347119267530348500890131634041993398259196079955225356296296992187968972645944112329479640616625083382186130884358937069081599585465348236623467547821530862454297543814963633224148695535377145266663873678735076855147489124536039814803930957067973448238803269676742204890096179648067825434730937706863659750467124578373555350667063197531866307565664992216143770560893718738512073363158569075599215231913890378934410261512315180100102428644376217712232043268986163587549305335105321724573490164965964997965287265571352712873965671006040007797296468968824079956446865912860328009884003973987382648219384668958094677180257209628752263661463622454791932951411380064676317944207896538753900460142012722683548047053756555318328918910697603566228305481745046198140651250845409732634849861696051252845613787044583215824366420874139292195110358765235844607660755963429646277674137791801379909431898810493785178248046642448380154307355107007944174342667831553388944317985096243181126152215015967552798027294569775052835157183393923931582416799154088038250639905411084057796072749636008695049407212022409134061194109201863897743011224691840675727691196247765613065614039328439367901398824900616169562916702397170131697647373576518258367504203978746260012699543844849834978848068419505885410472630689969882285399282689083089313399279515600017816464504388630020377845261132893497713662385811775852621445929698917072109302681263537881233978548330423364168776084859338934787439055901927818937888142459433249120368195717946438945431090640552683644657729821106752578247112894613811045419236803948478952545906386280817704569135620048351600989995562184827136204231556862104654120107230963541954956114874643293063457336945818929450999905633233440169234673646885344610005796128390905902920392894814820635725)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [1306819886540496931620419268182580017429006]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 15 s53 31232 (Replay.Compact.unpack 15 31232 2962335875612926746661037035491974003089371792851406614191341872220084629686880817841839007533)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1766847064807309214379959326059485756666195926254627299146885149627514880 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31246
  rw [show get s54 31246 = 1766847064807309214379959326059485756666195926254627299146885149627514880 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit4 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 53 = false := by
    have eq : assign z 53 = true ↔ Seen z 52 0 := cell (x:=52) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 102 = false := by
    have eq : assign z 102 = true ↔ Seen z 37 1 := cell (x:=37) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 45 = true := by
    have eq : assign z 45 = true ↔ Seen z 44 0 := cell (x:=44) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 120 = false := by
    have eq : assign z 120 = true ↔ Seen z 55 1 := cell (x:=55) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 100 = true := by
    have eq : assign z 100 = true ↔ Seen z 35 1 := cell (x:=35) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (1766847064807309214379959326059485756666195926254627299146885149627514880 : Nat).testBit i → i=29 ∨ i=30 ∨ i=62 ∨ i=87 ∨ i=91 ∨ i=106 ∨ i=148 ∨ i=201 ∨ i=204 ∨ i=240 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1766847064807309214379959326059485756666195926254627299146885149627514880 : Nat) < 2^k := lt_of_lt_of_le (show (1766847064807309214379959326059485756666195926254627299146885149627514880 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1766847064807309214379959326059485756666195926254627299146885149627514880 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=62 ∨ i.val=87 ∨ i.val=91 ∨ i.val=106 ∨ i.val=148 ∨ i.val=201 ∨ i.val=204 ∨ i.val=240 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
