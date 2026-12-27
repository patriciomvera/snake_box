import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,39464374276,43759341573,52349276166,43759800327,52349734920,28589718409226,46181904453643,81366276542476,151735020720141,151736094461966,151742536912911,310099059052560,362875617185809,433244361363474,362876690927635,433245435105300,433251877556245,46981419031,249064399554955874580762648,50583172648985,182524567982106,59379802542107,182525104853020,340889143185437,393665701318686,354085430464543,354085430333472,490425409310753,349686310080546,490424872308771,490424872177700,85771840229413,217713235562534,367281180872743,376077273894952,393669459939369,376077810765866,499223113076779,107764757270572,138551619981357,244104736247854,103365637017647,138551082848304,244104199114801,389274098044978,389274097913907,525614076891188,384874977660981,525613539889206,525613539758135,156149175390264,164945268412473,182537454456890,217721826545723,182537991327804,437658516033597,446454609055806,464046795100223,446455145926720,464047331971137,464048405712962,499232777801795,20671926340,30335602757,55035859015,60404699208,64699666505,60404568138,64699535435,64700321868,283700041257038,213330221371471,213329147629648,494840100851793,494840100720722,565209381965907,494840098885716,494839563849813,565209381900374,494839562014807,565209381769304,494838488272985,565209379934298,248519425822811,248518890786908,283704336748637,248518888951902,283704336617567,248517815210080,283704334782561,530028768432226,530028768301155,565213677457508,530028766466149,530028231430246,565213677391975,530028229595240,565213677260905,530027155853418,565213675425899,31947657324,33021399149,31410196590,31408623727,33021464688,31947067505,31946543218,31945494643,33020809332,33020285045,33019236470,26577834103,26576785528,22281818233,3664450022650534889795930886266,66311590011,67385331836,65774129277,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,56645750921,302267762492004626020765834,274910391472267,266113224183948,266113223659661,266113222611086,274909317206159,274909316681872,274909315633297,257312835670162,257312834621587,257308539654292,556419732115605,547622564827286,547622564302999,547622563254424,556418657849497,556418657325210,556418656276635,538822176313500,538822175264925,538817880297630,279308438048927,266113761120416,266113759547553,279307900653730,279307899080867,261711418069156,560817778692261,547623101763750,547623101239463,547623100190888,560817241297065,560817240772778,560817239724203,543220759761068,543220758712493,543216463745198,279309511921839,274910927491248,279308974002353,560818852565170,556420268658867,556420268134580,556420267086005,560818315169974,560818314645687,560818313597112,552017926656185,552017925607610,552013630640315,3723878398533908730531425292476,3723878398533908728332402036925,35421874411419402932417,295012731618624758158037188,19798008903380193011783305884504263,24989077518643758166367118157287624,19798008894916531484673210390745289,2436495720376259463441191571658,36306615338876463255772,33797930334414243959008,1399409259918265690467661080921303589458151,20528215268028465947680331072147695,295009779833293012843761905,11151712112846070956213899546822663123199791348,169496529641609581827912319566822969595,4558164052883673340,20528215258356764188438848204869887,2416724952097614850520433430784,2436553755900015486631912182017,20852842766455126495980016861745418,27747218134252147839244,268413411801764570440962318,3723878398533872701722058199312,110876004625,305885979580635429050585365,227305210955804590183977238,295005647204103766481146136,15741011936721846200185857597640988,1938416529607403885466804317441263396819238,3819169040028045607,305890850151293329282339112,2476144861367694263810946142512,37339525026180752970042,305886274782447447846916428,37931064005943440937296,309521760167618547120083283,309522350535486500937535830,20771713134087657903742970188534105,302259497341767517918794075,309522645683402679970107740,309521760167585557207355742,38075268793209763008864,3495149591802810722,38960820573146229903716,38960820608330601992550,38960820608334628688232,3603213990211228010,3603249174583316844,39551188485080512336238,3675280381415919984,3675315565788008818,593748628017526,46712951162,336094069753274360757031291,336094070185633119124132220,26861305980577678692733,31584104822205691007358,340930363831959589640278399,27451601799733551108480,32173968282603196322177,348184804301455891679154562,33059466045735098388867,33060024498686499099012,355432160788891122726408581,355439244338615427194229126,26861594246142497984903,33945143970446965805448,33945288098829181194633,360275538129070279925764490,27451890065298370400651,34535439789602838221196,367522894778619702247952781,367529978328344006715773326,367529978598566581964640655,35420937552734740287888,35421207775309989286289,35421207775309989155218,120960507810195,116561923903892,116561923379605,120959969890710,402469848453527,411265941475736,398071264547225,398071264022938,411266478346651,402469311058332,402469310534045,411265404080542,411265403556255,48110657940855061549473,4143751515256983971,160547756872100,160547220001189,230921334985126,195732665831847,230917037920680,442057099481513,477242008506794,512426380595627,442057097515436,477242008441261,512426380530094,442056560644527,512430675628464,477242006475185,512426378564018,3927587530309964212,169343313154485,239718501880246,204529832726967,450854266245560,486039175401913,450854264410554,486039175205307,521223547294140,450852653797821,521227842523582,486039173370303,49586865893890972717505,4323948278252310979,200133935993284,186939259064773,200133398598086,472847183614407,481643276636616,468448599708105,468448598135242,481643813507531,472846646219212,472846644646349,481642739241422,481642737668559,33060583070399651058128,37487819673484642947537,226526510551506,222127926120915,222127925072340,226525972632021,226525971583446,508035851194839,516831944217048,503637266764249,503637265715674,516832481087963,508035313275356,516831406297565,516831405248990,442483380261475680100225503,442485446314837330269508064,35422054577399292957153,37488107939049462239714,37488107939048388497891,110337102308,551988661916134,37042233174465932136935,4630248007552471529,2476144861367694263810943947246,102284038640,10385831804612796554405292660101622,37783417923231691837944,295009779797257621170950650,37783417958417406104060,2416692306525116194132773704189,252574171863569390125571268562774790655]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 165701959663744367678429110127075204075998374255401741319618118559066877126276789827511288918269834449341771837380500052380472546156320204847193281268693320674553707239784628826160889401248439129780330589192868052762020870795063803171266887477103016586268764851724556552263926258537145124289276622271497128346128024251806949979876078110101596930698857430908457760587617835589069801462249945080121601710574767636047555084869885309702694262909688418786709632268752910153967657629338876653488409583751075758482195933798799876294587261106012918906965824186117450899120260410195946719024276455384269244609310051622799002217615863682528466090645048569497522312412908830954944574206665638427604477095117532319318966234263113954777988442731806826601494971211382699876280167672877070414508544106364258091726089385968705754627003200477174561631404006355605355890632110946849671810505369970728881444924706213799140216981661635765547907184014914631493579780334896128205063220601009192881177254320193601006029165773380819056257578204331221243403844841595231716498615411251767242557473057266901813091506918506078600187987037390112327293575360968806209035246652457918934247333525422153055718308091967776817354422357565915215129974543773128777524031640799588028242768231007619842980124646339217707151429433627724114856465926819220407603758629985164602856467531528664853617548765418875195616886516670034273554148017780141036117085963870179664061337770543678083125741865214365558974705867474572655579846654510643560526653712176478693230412802192730234244092428536945742044405382560233359090171697369380359136380042098364887262189909673178019503475546397879872546674505114204971873116181881635936254965966050597998260238378485290901549549973121638042545988908675709674794811208695868779788445795567181815170271746222065973422356030716861363495760452743614414929661225854623802848474962716711580181094103149924535084008946391635397440393833490426845472678645865808337129379710427931035931703214284008314378053422408614883655123828382911521384503648562196625960676194566028588745963303558716503631433271700968921574362579225647300981416746277550840033485240506191692310804494348212896687964897183040804393120920573510101126935183083547924284331583558299354561352731281346407521976447954836097702433954530802363867419564156791054675758425793910139552331763139432324444330248522503010285105697748293205650728053159580899730612507952330070352061325087265748453296655986370461908058138800440911108265163724963685848508537136308224309477762771288518095492465886696699846181604095190960105227883498643723732017238705760371169444166339523812964592187184087745029559082920390995756437864336710270335506844519600424435181074925999027899765013834605440901604943668458553346889572530973808874295397629473579296074574625232262353991450141504455180407323080468886450138598812063902562066391892741056237335337930087202702776373055475806213443969420949282287210282095670026866145942626395343933834717178969916534859588233237734802105697796167682708883234342631231675936319857761065960192822157908502322032425307322738593189897493753853943447585830025237783552494960682937023009416909889166429114274052485075727920385191061167064114517315657420098050794504773667207947996413091084334000791623748237320655499048162630284379756585861189280439468354335850703121366162779247446853388648618403474389641158123083012145761630622971906670343728820499513904312083058938671531549972826120253290681425681114858561049664833539200228595081077704842842120999444879326010908762906028247984128387497391204999595131973465715733834352367749283961733372348609224716937394239978298959178411137405838488343082660334625218215097943995363417621292015415733100331614521348018551973870296179523673893948525291098060800779214762018924536186800943460741954430843203777006345705290695064058387697696927953623517775560469616908032221945006894038562506052714439951571503545030010564784964788348024132287244736637812901536050177647772027598860073867190221544306392364388030403708245406484423645360299551766214384521269830027028506592738590253167304308897615152024049446235935938351168995367417953155998719535297030326953534881385578869182457438011394)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [459429742229202728121930242,20771653708129330985201923576828421,20771653708129330931158728048382471,20771693327047029373729149726495242,20528274632323753114790296106078742,39994558975562005877273,110875611674,295005647204108173386060315,696978715322273213097510593123601095463459,1377609913728114161294613526773420278813226,115708039723,19798008903380192885403207074452020,137392037979602913309452565247773716846504810680890,124238523243624787045550071064579196538841528406597,402469307617863,1377627865365445133047878256378329244537422,376077810602613,297428516934245598341304960,4233794912984699521,34683824423110789927554,166168915966490290139852170406265688711,302266581756268718383764104,2436547708761781862111352918666,19798008903380045401790921119666827,2476177510334501907366596383372,111413072623,101211869936,696978715322273232442242402471338898133748,302259497341747723753034485,95841587959,389271950136060,382673269658370,170160413096382637824875289554914743045,297430878387738208871060231,164844231745512195350458477219698381612,225989287270827243716491022666669101874,416362875799672371510746365923887974626700915649491058984546636600,33060546916242468639545,112483799867,3060299007143878265346250642237,631625222361400860412625312357990850499390,37044485240394988852042,3367337155682124784374502789969,4110107227867452187326191244160,92450728571283542302379373168574757936510788342679,275159607235239617199951386381386388379,163510703383648790865846549596322042786,3367337155829698736959615800247,275159607076763946997125635692680582074,20771673451088921181441041186231278,37340479534194119316464,295012141214655439283819505,93547390017166484225987533650350513761928881279999]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1383618878194176743560210509015667024996028420836380146472177819312402438743659071011551568627044284644897952931928788859841789846840432587344106443725951234574451968174572583344795421625907189710411827770287201844190930223936380200017105699595228389094641671637068575088729648951931314147193254853941928827732039685073659771347135907753250462374079154122010538971549167095079893064540021579298893320330233666520915878238337568348582027842988101529257602122333000113086364723591470500278282941916267677323788423646523806300507366018644991110283152975169721356791713903803078986583913338192693932317165042472513718856915726677560364195563279630544163969471779962192128588354588282865419369872444838459436104498532847087698305487952805445587437184899049280828951779435159753710795104916415634000421609176591583056927384335454560220580954752253400625408493262605448669557461340886611658884893800129678689938011510212904889609310055369735709830442570428984197030395952950710818016726063788752005201007601974993409108353405608100502521182114525233850237699553357707840659702942979862968937427070076553558101117138794718487929556091263986308464886657297928224605935655690384118380188184392934485459847705875576704758296828555335532938131647031894489484211631192356622590970351485873474995239507145185960200661471290542970464323948290682402135892507580817206108352547994571790027065603492283065056037975921468850661007891476290398039232219070068222690906982788905311053368247643030959766876403858041176011054054609308799766947689877639386231538441530203296076135821017230905172624235033063109006937290399675693518537341194117776743427513101096387742899213952871320387161627754241422193594544778881878480553855417721732216974368142796184723377146223124881472004459265676630122908435929694332544968936552597611026760433005095781347422614326919016662915548901054671166970651480846114456938778103743692853038141340114556828402275741096849833368431263139762648617156501104389453807541000742909992341878809489954564147067426588962534156997775496134104226079285941866883366047202117759791592105335996144872519520864484286349635768076371514113478797962308093637670848645173646291021237412172471418870768340278636100681762018793826921923933798859125712803655000428502633418812189751785200095004000333514980260987280938568731688482151944535124636797760169435606380268419650094073629652075365451638354771977806594254763112423510164503647144844590035301577009329755215995165190700005891542295429022690601301518748726232964189860340431738066547779255172317536330167722687355201512685574480240139136841242970674165738512490442632340704876758380550491724083978505498644122681777651668650461223337513129443397639301146239003235883023674971893412459245548531220388929697469988370184297351382184993061938499783192664608722066868127848624416677538269823211310761589579255030788758790614114872237220120245690295951780460392332612935003187683352559581453905437462658393676779362658058154101146286499134778635664696425318708)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3297006606999294976,28042366043830084113410,116242682883,30019174585553181907322048366580740,115706860549,113023030294,11285505692343544169766191274552645283064910891,297427483808464691270554668,4558164019866113070,11285467506272755901037916843954420189208646711,137392037979598261012378450374056088659063774942312,37044485240394989376618,4268572015819476077871829357675,3060342537476944929570284115052,295010370147111172987032685,295010370038758670050956399,3733767409819642805337719968886,556418653623429,20528254882109575451477268050908296,110339331209,36159041524856930899096,4558164037853320371,4161768112786183353,4143687735260189915,1328621886399743802755765945558942977004813,285334240503047360043422990,35421784286646000588047,11285227988697460951704356508400503949198529853,264782796933714012697695550,3773381483992360453135567820095,3525793483219680904740856796481,284125610047548079492994371,105504937284,80271086917,3723878398533872699523302987079,2436545287220325404174139561288,279290349526967332749219146,3909592909584471371,37340479921271341323597,111947715918,101210297679,295012731564508976067548497,4090301396164705704361229620577,309522645683343297752044898,302264220284781517201020259,302264220284744117965886820,111410910566,757337734086956996078702692033881844652360960916100459,560817235498348,3837530919917458798,32912918909462147306866,1328619227943752234133832572466012485129599,4125668937894860172,309522350157131351114192315,556420262860220,2436545287220307378778097259965,19797929666753426852461062468539839,2505867516882050368063757489603,34388856743289251206597,34535403758604379985350,110876399047,102821303752,3179184782133857213496648734153,295011402660312362194179530,2505867516881996362251624388049,111411238354,170161711527151805335215302708581570007,111413269976,170161711527160274309584880800893703646,25151445798270825302425736919586271,25151683493646522053589219925366240,406215605348744638285911522,308304126421806471120229859,909962346281909891463006439072816844404494893430347243,1233243223024890259723871662411971953713659210304722420,128154696943105799618729466,1005817132383672630500594270143247610335705749439649279]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2477953221259585268723321648273080735529621139044479486238632737495280854528893083240166950218293793531831095495637612654621755302107683497066458128362423573929323796337870130354612528176118624809717733014075023031586522038344518538287337316743811297791920331591714047842603181502807196533048889852843163258691438695636385128812276323767479829146253374850829142411082636847867502143167748024368487205656096833839716229273520046462627138073625903724185015747788633916209829768226732852603639496361338720064551997904243262370495972223604536450711194278491182125429834773766393968305629116514615451501116244814723517094898727680303982019349444471807710981338870894376136972004186262830305841568951973521873024960567496929209340229738744705169867970989351840457863192685411064399307797438933402522299341852106182645464361137759428930115618260969046243770584736554979077620953120949340330216789058738925943452566613933755566037000709322955790633917312509634379298022017753374483737401100609990696364714674257859895602724274595068201574145078514606112724713900138174328704027429571494926374449203082366751483422152857445352222393082310759391612060578786440555060344421311629008014367354878964475161280437198785223340471252076399651959742225043575640483124424924452139144466090251857763486350076035606607699799682074277241813270671400966544252058309952504313094919479076425140334062237819946527672117913770009448803802885611170560330819011445616099540966772326313131508970656659771311397403059217713199799725009836332989626521534023830531990035115044689755658087365802445204577514702446711438236176954464422223613575208449740137747616698547842899014162562689387583176771402934609282481811560819280541698504821578097420867563723928643630286174088279589744146574921627243590785653105983559779291042487750911758297696136112084511023552876860481825568508624132630946880360406256263950150681506205911865487802780430795474481725092659132946834945910396115439912593005237395267786593976636489875655384687729322472378111901763849329956362383318486652179635444474816143752820308937516753531879562309387839905097710032837956288613613257582002383184089193712435428639903704523817492416895460699420936610486788598512377777202817863746304088447658235321641381219889001163499815033264626295726463971449793179973046069292368587799911855681524439549592943136460750828639831185260055004012648058400961242807009167400322488638928924366797317658174904472692851733031753707104026244132795456492088687437390617291069638618739385752613522169113815542684795236145431172807758114817929095918209702417150003133124462766532631215936049326545628349225456323871626684922360358782992936931493821004458477774575845256558219715041619670569038937157678369707748578175780873234536313455248594282523395218460021067770768933656366693429220589147894280419898595051657780048547527948689107394711755817346510072502260316128412275864385024817085567053591575855436545027089871885726261024114725733904202503157552712198358601362975590618377259803633365700353255012760010063988069619930208887532547525424990329940329090483211343215948696405482)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [106040890885,233350725533622075967346187,2505892906980791633055864755724,309522350535468912777795085,302259497341767517918270992,229723504830265335642756630,305894539031988820267144732,2416692307115412004495775012382,2486010904538577139145221510694,259947093637232298174387767,86177912376,69426055999467064766223162254137708473614260672326,111950075719,102284433224,111947454293,86177650518,2080007879580807646696615268203131519113050,2476113429296366255859754145627,2476109802076077461208628729692,2535602259293131206185735329629,3909597298772547450,115708237711,309522645683343304463161232,309521907309161797939828625,696982703330798930958641621352487905662867,3333061792832952212,171890589009824565588567258421154434804168958666164748718674347176697385883597,94502768641741348865796828843099290002079994030292688654184036999174337998438173902247935]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 15117789357458185903896945182845419341519126217815142914205555567949719351345216715490178762835921788815887656401748962422194906782801468835672542950684089987980179878374320113116816407828806353739962377278334492217029390363153901848904025703496958603867758685665306258495655625161332824568873811848386395987669711546797021971196462990192076989698094236223245964491467636476268988854940771275617151860526231475137798594551684334822260151819780132969943775866988302950421078920557821483201643587420647768274432823191706999618664465367265042783432515461819686417752833757749262895459543461642583159202595466689006654397890811154027804594750352240262011939739918235005944198346569413762591302750647404195619232933668434365508804311978670045363122320694224481707162436039716644236382160667221151030622772304377655801887925235376471327864475401234472096510101560140102113593710490840124229748871503845165684525798603896090723339280575904132705655986402391562286548007139748401416965691901858947167241044934711336599840660553820919526680001470704364201289237432822327351763791184644734098339579916602377553192540412344889828469111818234405874126819647127365096274600115128188871976695642060647578075698043783232267135192299477678116340566836908315023521229823838152633708299765859174355575675768350787980878644779301822795453425703502290123882222658737018127824689351705917175047970282253562245891632155613355378431886791211389843064912502632031633981438382279262779125131293194405453962622021579850771730320014245291365079565238592956052149948635582663389518542019211938821800305455291590290965428185723084874781753564831629628492098332139309680626410341074306451262872687822734735284439079497040713545437314644184435432473392328396114881035392505815990280692491675921644148239425639475682416212661042018598406083882802639273836547555672535547456371922774166284736751860838976707363526368991349519170608552746554846544471966036952805399623542096479604884731760229034067101873894824754452115119109156069154649831061744908509404251160545703735302604174444437688723614392379513553676043880223800891294595617107762187522273540882799671661946271802830500816585263417890869418515771617814149186808669620209959155714124943168366143612691663197276033387118518851291228588796430082844752483253549165273138036457797059082152027226754149969750211492835331214352109246546182318477334647984595745134120806585075246061525868021640517493116341897458516320673211165930996135865424751286578155410505312491185984499527416348362896777486394784044165397622595857898180291426611238263375116505243270036897907662133912986163652008963502976800424290862410789549258331884023036353701564179795453971951306399960574834137615655224465314665672851278906861475663564691339449016746683276511719960204336622272621733615894483166147226241291815195871860725122321613500587505)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [308304126349755473883502633,15659902105347867922403093850658861,49587172167257499637833,11285227988697055283705242846425940605786822730,3763491271455589190032745699404,229722915021081259393620045,3327733957856566284404843780200,303468865919259913826801769,32322497081878637582442,20284737199339529108391023922518125,691536856232068149970167837660586129234031,3060342538362460707106332809340,113023686785,101210691714,568738251104598579530164287190179178589850746314987847,290174224128787087970539883,115168156012,38168407880761253318554352341486963290926735634539306218068424,2525699943919648548762325555669,4197858474404354518,302259940099654083966474711,3724023470665280180544914332123,30507289554499599320766981722610141,163514516813421121634368493584330201567,51227280711686628446570070879010553821165231308355672614509052,2525703575271990001528291858943]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 724430009266010901613017989453028861670909801302463173427928948131547681654926835170842398615762881302490901087858704569617912644754612450008701950624792603862397086066341451546137960328707955171835405959214309801362330695125351522044320891031890360939064660758017523934193952301054178313948341155174015249539750691441474181749738136426064085420737041272396150799798049620515747795916416387226098302775387126905849065661798957890850213811406786870201786022365821723692026437719842177910311171513191285239626341287857996973966888190675578660090897882157911601850467903973218618599931308428237426089114830501035212300619177473735615471340840968107908228809748347383103412130477085588400857764090278362440689186623493921138109393970834261275744217636955114923956577378318772751912017971959444758834839493877114597382085621015912780845314812873075918869140989299383407228730576043551044642790913394872516395030228864962910402106593419786350314608000025312147769903617794969369830814491721187100851507673241843799728716166246111883708547908330396572291990884080015772643795402391639556612809740426825832044779893627471854495906825286297694404509251012674961030829516137282956570002277928688213765922788931240097470363578252123708876982114122729122755475404540804424204907805388284470105845187219616079658757740930323483159623672768686444975436303510065770189019458217312384687571841746192169028911324060622536014981998180923070633343637874825792667559131769279102514586214173660128090902699737280640293538791419814405327490698434527540306393297630467950892099215292637006793858770518297951283808198791931864699219201350198197215402961673537941871756158700844196094834239601741620936609104844465791764337967764127885872172755316120951057602398138163167383705521048728047722897862723847552833613255275503143422688918018458895524101905677754729343214269160318601646366233323473894163858572616794811132756734362298262567552340246733685198246905378825371511430775897626712101972637701153530060571873762669334594384232413496632260440717247147450248638310712768077295441864928869096843801226111283032803555727280153517598075185822429261251768768026220336959468876709851811480397654131000764382695265849783786250495727827302995236942625074584847507516224659003204723930973002295949290531269358856216178856920011475710614123400954461738333854157542116868317582501721986225153807822594886274418444759334123598074061926358269271981687801129147724294996404043597489466719855574358255156196600761735137197016439856899790437519808718525105453475769552505020978763862224821153653450715850537971570356852559505160899109129820249716877496237832140786694433242771265450301091790307165141037468194046912944144337303526466095284767630558518153274446677796197771088283838703943511471281369972008203317798818904506885686870196231782128670313992811352112221685892037441881236964861)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [568753597407052010869242210820093724900553799445420706,3050435380791761079496077875876,3873533337514744485,3873559716936424104,3367453216250228667708292602537,3477168184817031850,2535534551182082530048075537069,4486097646648498869,543216461683388,3367337156862716405091914095295,168167626342667077481096016652961880768,3525928884092087371734522665665,3525934945249684307706268228290,30507289556917450959996240072022724,4594162059823225541,2535609513438380739713577196232,2535609513438380739717872163529,101210036938,102286269131,301050571450086497807178444,4017560546137807566,302266581756145547311454930,642496313524927797297463729718893442898653,302259497341767518455143134,30507289556926305397151620656798432,4630256836665088737,305886274674471025134770923,30505982130228837687531035611110125,538817878301422,409780054101398350593865513102706999626550682684877711342022826742,11419359166852073017717579523098617330851912442,2476175090564401294441648298747,116241898236,1125518863953649527792207782608148443378821927966350080,115169991442,3369075193469049619,309521907741522755330186054,2535534551182082530048075471711,3260977809441561441,37635663859645491682146,20771713134087214947693629200604003,301050571450086498612485032,568753597407052010869729265950359385883429919407643607,4558164037853322200,2047306887022579688490851536068315897928668,525612465724381,170161873994442462489728434451227778017,166170944227269789916996069408850877413,222469064901398921115245543,416350219323360655176015666875088518872826376488804148298593475580,92451130262393450290222926587952569775007791487999]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 985373958296741890045506912632895994017596312727780543641390695582857939373435718176529666727035596956488104669375021453411426126024009297980113915281443167010588489181406987654949720176016584264688773312276529310941127428640952115376478166672791543564846910172038067033233874988954431972588680930306362990330390890213530640203513834886361380737214834133987947205220488111751524210763491907572931109277337037652518545457120910737261290426646208413328522296021885775982747737621162494001343310111787213980210364296259416694342507901797890107780530616097603715218521416740131644065083568970467347097087394265662694006611785332227380613996507748792167814220458756004785727263346381707254761734446729124592734243207635595657464239207711333928987762126976456044576338565246290486068429609533254094547560169752796608796544931379038195199920692429261190201965200419012558463950057815922172855359182632127422977774699899934938196681550719371168694047294198978263387559379443695001803678725952839227204396300767951895679814179324565264952491774427342624790168036295503720561503332982067479924800377040978525215836805763638492997362424715519473933689192619869108540530567707363946471759114572222504409609746085996399890111125528155939453528687930086299320741403156935813843730599151231398541019990201069778489796578052131750337024794095446347911336639557779795556794992759855058672909351608012878761747519254445773748993974240137040808029183522676953749331220544541606303379483192832917273226101303406652251390633805486044728306585721860641421006249850425841020689290886619808428614519100719041269623516759558229045780115228691475965128415353359288901380156631586374768757728042061150229957250573013899756910054613056664154929128998175351562104283419895885569947626273798153217888537811844429780181870332807229285546184566258729611171052995628193837665839024612150724570115015404332696509838462306850654881701050591264097625632972227841798527317100149259932525182996444985838264143848563701833709833193093856301663671133661624680789291372016837567378235043779838618352718020445574583818434806941671003905280356027075063232482801784886688063282772693932645007500075885873569205779600658897655703079655611669915570400677690883458488338639490752157490859985310535934075679719202254205060539430756931832320551241514826434111896558969767152804843632454499393222235244832139085742272704858619291176656807050828058478924938120887708152654794210070094210194675075693038041478585126513754360790140496190005327875337004322329193918892730230308492886862637286459140878419019959089182050078953572414004618747805458926540911428693756589850442649194268503030206383679780480772890064034964923575829387648729878575475726870074208057163809101825482197455146790558045103618949458259662207098784201491801538582016759522476961417750425109205392526307056010936390482710181327584716962005383927629390938328611738004800766779510786869949756929607283478818643485367281917949)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [18555619414427173265759012032347780305296301080,372358007887384040822152229,297423794045288006176939046,114096774183,613539837320261,3367453216250156596920115141839,3367456857047645353179303517393,301050571504129690919705811,69427929370978028670561793312999686244700810026278,309513495017344054816709931,1399409255779554689429230941960204286827825,305895130246680856574729522,3477168186423909692,170156843362579415745483772752447839553,3098610698277526850,24341397401552581287024190825045338,2535534551182082530048612277598,3410750873943483162607652973094760354240397414782447868947560325848501,4486062457980919222,3525793482629385094389398904247,302264220284761710151933368,305893654146834010986519993,4558128864218127802,4060585991253355815747913457083,112484326844,249904681062567996982391918669844487613,20771693327046291197677449439485374,848835325664703,1399369375288560208784939822705194788232657,103778035609664949464435867131539497991435289238998,8730112367139599519031816450009139062842155981060442824157,479409889451486,27586582918801562721491446714211809,25864069763723895077532092824962072276939511063225609451684034901166686925136461078015]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31201104759171083606636765805593750144312941611326550730272386188866247042635331279406891659343733248493292609168522427820103206260689677534419208031070371349624879941038078590227650494061095501373902588410351635087716856314751264575601455034372677473992874901597864862451644741623723240217244265381235819620226594018347008869910459161107538611945688436744505785990661430548961775680918921965155297164488427944951822832452728227253612433765486437139848499508827593733770742674021649570414494497645112193078622757265792197421502503209820700882112328417851157347552243158238272757937647184728325100600843987532359627940249533245640315809143094467079602432758242234106804715173590563088177718341308300245121774680472499541022950134373284718311211350231958651598103807001413040206077359785151224665371736942609522097159467521788507164178450837835736466814079588482961703189572501377732631964377150407673715254025063442465727422665249913727917787800850058602637979936946275591767406248002318697461892997959783507941455707170396721696280027481293643928071955754522883794648129999161544030720134378258419722634039783923899968301754234597329686921595111479392418868120720107409061320020706037016101022279785604961995692254586726618444433414413730108159957463925127370050052310715827886492701162716977765023021206904279871436866773722474963493221629936090105098364374179068156217006912302208298316539133722552673577485644266643268624783328649587969344504087948207866459102846644262756672828194307154200274200672499752817853304185331711744467358588857571999533633505181910323953336991393915988700687358629554977680104765908357833628645452792410551134498617930030676622833065614116247409083559410455970376986258047898241348486505228792445237309292913898640551730769855107579850055760063369068178071629472421999372566597078504013558382699610696336912358418964059461107465988910851693072975066887217104697385246266022536804396824966102113138022253198283574725415135748904129103523033014597315946363874102843246234811079410539955253473132508887333387873645821953382158289853506152907095059498468285667670678062003086006225389619662022530299131092504207568332137665911947959137512384442274992263862516485467311363958305543436826937709392364945367573874280240780811189491950389995260566757131974906099192257930612219039225781451559045960321410612233805546624603956860324646063547326895247469318739149106146131353579115401283317856405835556642955303695140169356130402327405780635782706123768857908792527763562175961111729100526687030627299969753120180564438423489897027370374083033573360801086294698339799808091413772692025420340636051165642629380596800082066308658856656775956876366966308399320482261035804028119094898652456015520646868314605726588393163997735443036461599308005806367122974802599741334725051236444785302560911177470936232372507367651565545311544700252333916378570261663819278070077224)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [206039913258080851337445453150632058435,103974409429161972156931652,1911574070405485507191564213832,152214780576929233297872165124455013962,279293744178296237845061196,261159709220032413099564621,3477185772706831960,568753598209944177549977413870387006529406428118163127,556420262862520,3050362845242548135563302149817,28383391723939022067910957693184251544495371693373675376111851108540489426,297423793991170010300227302,297423793991242611088367335,23041728512204031320828364357770984,398071260978921,2505877187993333316507334778606,93547390000831600817661365807972285560879779127086,312683633447179138894192036106378153698457821366305346383717244807,383167002414207952024024022901933364040995227887247268,14273173895137364649031331936515431547562926037,3464665830362206313038990213831193985506333896330078269864377883729881,24339961183164980600138593871470556,1711297726342173576516699838226309206578168184077072676654781343509176844903681847007459450879]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6116124845922947424698459635142532352738426597848003351588657689109708047091489695647686155426963786893618498136508619882982094274816978534164568848266922955094664824941528505558655416096212476578565126448176976638388945688757051410448814974631823998828294871086302141915229221880200639539345284679360639328680110263059820132873412468501780846128481507505975378315679386777489446197351278317392616224132026265156352808803737903007973306194487412984147824756753626590075731175993662489563612847767047932045106164552349583275607888432583218206844078478775406794425634862579586382056710252776986721552963122573347443770310132719218422545978020445832481727950889425728578661312830449962598302588549409417012304161316771668066012143429670223456315112567706987380076023561020140671531136608822660096713713183715717523369493132876982835107823487559642714196312493998919158238428191858248441475613613840114205688933226138320974546821537207358634452244576563523575183547951977852015396794119738905584634395926600848245380608083730810399884711290534916980755706250101329529172232377219316603116669908567083274324394415426284621125308001304208959479729870697602278543571420878072447936980380771068896180701646791855709660989589167223803308958017968656729996851296281907502808959208146600652359960431070946603551715764297378740227368818066934390098889002984724577382113884651848570796281640601608671717602579296387471395772022394299394294736829891765076656261554302587128849414485721375953447094740844512484435445012632945792426253748555614350057101848017200775202670573175241821948698158625346792048965337236241135607070083713793743986123470156088194473475635193349882009484807657024265178877324560437142099683216913070021087084101640230878743052797886741171524550234145752894672034791852536856170919391663532942548525011816522463732487098517804176301421153618044032770694202665631546269074388722949869995702452532476689122533815594985968426647157934871265404712766802253805736474104801390852562389204262572151807007724224085187177166530057058360969866776384997998267728868556199539287756842344776760053984616579971838318464952732019527475973665264134189703682029912637788411586662720849618185233503990837393615045961441160299945262296930388126863188727108304067259872131967266791295773423499880163639917049773872202195482505070734054283852597685609152778831866459911370946974668090811308882186772988642812899453073754702010132043289446086155028748883456984619927765344662055587470508862459747587492937085963795526324220859655542263985938461665738761637875502265528810476045724290001202509351535369158695479359026429486616152594737358541833656571048975542447342426592390623435876195767014451489088869870988830391605141200661395214087427467177047649493601586436443207726884312432959884705569440634253664432692978933413369766757599889297111797712999602703368628043202583731948)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [114094940169,6977792708647046767179610213392395,3981525156077117452,2416735828444918131146063749179,9220451037643498783299617717658833706482263745265267941520,15879981803174877145328848730622668100157972627,290176290326257328072138900,163514516882748181833598999623725949077,38169388740770247733663845938852780008425198272921865440895316,28383391821024996153395308422231088719941110014266031188357539761867759979,205386253494550868069455249742026383726,886067531774980888815791674404066524096667711112454529,3370403102197010826424045772170646322943556731893887998923517953483151,125837957320599333676944158257266579725577964884606565115719550440302759942381451537064386,27585225975720745908779084602286538,20771693327045110443700620541338063,4558058453864948177,62534497259757739476018671251424244106883469971150252645493425071208379078624782426493134821670756563188474749439]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4458778203743644370336223960781486152783291113921001919314304662500741663828452360526447989760668388379610468868309559883348522708175939159910391168029263204213284056720694997127175930047547737807033321703338151845024579233858693961680055901659457549283144837707324064863465141621185221520604085690332891477173031040928164717195420935937300583932562316506751849741819574512918049425967213784821684613014649227222758448661117625220377214196363865039700753781910988187643348485002634770551631029208198887533767594042401371154152506715128823742691319757222640093487729928032189167520160037649071715187632168849587151957367138965014299189461753178584394201095227871666907911043197168278411676558385636387681501226164510324868813214032002166327224594759328717077085722232584589872303243284989948285041156389810324528355026601009902884767715262695398976448769716854921928449646065913810727620719915720068207682982423515942083637348621290446781669961176373707198213015349297180598012113118234387260421271250492578731210629851404809731353805206344570346991492817330162626913491624406292799670725151702754262218385471878435917198516026129580417695870092723417244155549507432430457485052539583183574396554651560534468920154873403569195060319674811955612324769557791715990521605985068646106955473869553347661349459168942726396892625993766860708930493829352579380950009320583555837606997531851789068066540586851385648262803849017531223901657531295700376735007039577983313415560797866426467337661194847840908519469624420653896002340866418738832686758959244319576568074083717761847195967192154683067481589017418657668180498158522404030023749284632711558398176676452249833938199180276623491140251948345818889825690336457130138966836127537927704917847979911670216486841793172485416754905743848707518150131138489535176594219293595684012782336209450543954970386538704611816014445797727763019466553286844153495736985193883542071805524735737424847281233767826716736422266650274248408850377015503409791599837114486789626561620956489359100172265566478593669216952345423537472294918557649417991103081829638256014827538647244486276518036339402406875263765167307793930255734808426405516864349660661737605064929507937369426351683730806632518167643329982233433366142837277092257448147704163976196174085881346339217034856406623418025782623784434695738618709997346828786541229068788287182489461996820442269043932151642990269813130431063155854682675714676304018017717966533121274616592651759591510562766569700970829371428887146204228271362574822981402294894756086028924737495564419431527204553362594492744859138976808268155396242119542640891497149120781634868072157676437609327215912435276307509699036793727933364986210647888073284772018146026291929073344567018508762727247045186708261315496977901500399047737625094961863564249739966762340373200255361371935182817004)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [25151356648453666738968737533436521,309521760131561170316042873,110874043048,86177981097,295012731618481804732932780,112484983469,696978715322273208258412699375977610355375,295012731618629172310713008,276875449492844469414929073,279289906678977981116523209,4486097662754628311,301050571450082092241330904,308312391139695820265956060,302266581756268709793833856,1377625206584855772932120388746023237395329,69427929468987326361081220021412969995101788087194,3525954288801622707424866739100,16949600929584232690835576054932435896554660776,558585465381801,135413860265539705246786474,398071261111211,745365110889539582972476109061618914419299808729801647,25151356648453666738968737533633456,547623098327985,2466199023188803830856066737079,2466199023188803830856066737080,9318423047626503409786186673727983656077586153819146167227,57260711428554146194364,103772192046643550156294642226539609622873756804030,295010222573165169913504704,1450528777407603909202631069096342606836072459367129700399787102437072485750021629581801595866,116925840445514799119525215883021491739610736829407,15879524543437557623730047240195738077207077857,745365112495421914993269075593897022889513041367573477,53515433238957592601182788925648318267729273918175223483651807895986930499814414275970374220702183189846050513912,4529758158447770365815856176704521872130232075841107405203561931482111]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 24472937794555747369233768284427786283084324565498923389817353117100236636011830459278023035275890164726611713447934650844545560993422617997877389119603068189400217927815699267336196271566571637568470030523795412292183873640890088448980654060698266393289937276861641579818386069172059135820928746277279130785538085114107414204371302005204012530342110604698373496480702991433850405702440659830742280263927320069715796586655816508195828169189254384713220829001822738467507429873715095315567891716639670504561217594370722958138338672755442320703385108037760941714201879683039234852785545078599121573971861694142825461978740528417076103044192708159096805836775699944394246236873389742960431587909168967636847969007286239043666805364065089124958631366466110872503099973313885125667543621605177998378838864750359533944799498011682813794844914826142124803776736418933717174533356529620675695654173986744982081854262630035652956507427723046816877800385818265412507723906367357507776503638006512555421728466416465671709850706537650142604286555530742418100339739600988371854358436755854398314284066080562460927672326386037124014424587980833626440424832884939573043732822841761769527631868932237216392003633614150746801910444296163839504731620507820718864762481622658736224435645127846310825969285653983697904862959818512502099653434133103606143338244575915179061773065797800022420990369565315221973351882067721329206026831642592039367480600453772529321660814124957400224193708547318447849563217027421036225495547885748979238264047905394813720874003353659381764890786621752951348509371222980989383969694601784493163542894166573959755847118823110515202427692028539159524237758536487552961412125023552187467524935981471495267701847317318073095259135543914467647540675945547127052829534045858497282814382768633878776500339171520166218287279015229922937123648983594231190183193829030106471748508485637452316845643978348647757805144373901175719247767317989009708021759540300083316071811959909942323298023842539661763107621420441217815782204089295876534986221140762470013792835294356792915046506492049176806095665022771924374002398095770173526084600480432621114751673271141908405898742629263864624006333941739659371168967612045367780655346946821254748024547380411858644760370634482342010001565686004088565233172665293689250839713991953594522312696820244405943055070846740185949940425341421185901556469851214573784703994905598397332780815049424241504528675172603233474010923911023067223482394245622693477114105917420501002961531074925681505690386693420821044759514406346973854358565050445103891144490503992947755318152113815345124893319811341156216639593247898453381310436292937341775801495106041173889084589763102544317458525347795219666994998047055715333977097214005004300616809905672004229528871410351307858117268441588145190684210825277032280524712497300243673814742656052335059772795470767034785642639538500164786657374794710915093155143281022599548)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [69427929447209254878141158359756995119468622554261,10385792149421420763507960182351002,27940871159344411392755513727099464406367559930282731044958550802966389934,4107661106390148272,37340479868448875390130,11463960657249459000459562330048433695021507771,4017692511426782396,15165884357547654417279522900866844684972598464,11285467572734236879361381311576828191057781953,2297850062753575552765051282626,1377629194593440903454132099538325043586245,416361670498068449426101235063283324226977749791826266885349057742,206040643979423720397431074007366608080,233348806819799306192463058,1393964737909532843534061934090182842033373,1377591307213649292423269420770458076095712,20527710128039209132660996386268393,1851306237761580915619839334568447720432883,309522350427347328756425985,2535570819399428864289484547330,37548951416073322155876458832458521141635099320352521987736062651815044358,20771099043283029519889975967917322,3367337155239348846026281329931,3367453216250156566133521130764,162184964378319173952458463128876819727,92451130262400761287717448157292766865372964529428,20528175640647991043404181798167835,2297850062753719676750562338077,305886717450398377432655137,305894539626554149828207908,170826325673629719019530603120256787752,162185288936486913341763872886028018987,170161711368671304890050039421673940271,2436538037355279008066840503601,170161711675737259902396982686874740020,309522350427382513128514870,15879524546095850801286869470182964060409177400,223330831507091576362619126708074456382,766337662775544841571904144853946974904534365144556867,2436534410873004098166425593178,297428516916231213524133211,766337662775544839578062151176573165548823774724040032,1350403945161003216425340221478259783312738,19797761285142696344666353101841767,20771713137713991721917798349022574,309522350427380325113800048,1904777175723238406190829632942290782056620589566513789725934923647602815840593305,28272963787328092682926602237683461324578410265040455421137710760648648100,3377243089567825904003596887462,4110103592824771026743878428071,112547045106939413021717044054139475566551395607976,28272963871253847008495518448530316114774245687722589185989865843491743158,3327738795773904433511942858167,80427868042682279378929997840485328316,168831915732862107413519435681663067584,1383075706306169596243650524668088471037386,130810061572923127296508200649235032119432618911186,130810061572918474917373493479268696228747631601109,305886717450398377432655321,22464747553783083074962651694831483634942804551776245116745851369236639999639490274796,48110657940855061652973,33798308702757936342510,309522350157071975607248369,57555030535047049520626,106577569267,39993838276458336888309,11062476457633725568531734333339169936258508282,1377625203744882609446167135377008159270399]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1437570660036487170808097696019686779440292070392471404580078267288676391393704806268790619985876213843964497984693180147635577270874997816973940836625814391807092961922386861959505298119278967369278219623067081015571200003709339174091470840449930419886939125410840598220380668260535456309239998060647317506232249635271037086413300974990476679256553134685177371773770617683096846506204268574493198172606265940912660762355524136700160359686634014533872978946700938079097464594682794544022118143868483314443530960745821285816158761310627675192387495258163569890475937133230141446311539747543189979395760971013528895065261056839181236738864136316990262877973806534481764543671289361500773810843826921605335803237425671739392490987214974789453536493760556010990747290497827583915174965266425693182290544190846304356611305423414500477565101162782222103739401925149700100922611562117750166850310952205786621192458620081211585743514850851853006019269238245071018018974984948592639433480656144919851492261136047477689112869222661522333393717548933509776830580027205618653121168511923760466100475125312680982161499424010604543934497825823691900518818604050801521386232959573658263134491093012714890783146179151278362421969348203172821610588376944173974443255968560240527280893628232806869114960639540579034160071436196861993178304319935473360658582671250127546312839113565632512301896033093494249172953433869607773156392470290190292087378994317730672079648784756760630319705518874844124370362052825976814495187260856830397163113908826217191554839758926022340897884564797178870962364658677578390137728357948531111844097438010184325995817203407870378392503352031281473077557642463738328108074164448354745962018031773889176447552061843657535755978531432710224129227379139576892177227047579751450205114512756505839862192151164010548194124956131538631396600987735892160227779452657282184910574388980136386019672228308158160005668900613885811341550365405079385117770754400732234173672842340961570762166347812538953145596408847032788569068968097581535123939472142639457057561307275855169684992163465662625619460684336290388855135662744280442634013127021234793522075538835344247471969971835216221986371680425444075409174965507378566514649606880566463645626973399365120406583474803110190529342732142006838190978801032499721306900901089078803413092860423344194126208432864140241005226864660806221728530746310199967859120673386333471356229385382281081218767190801725001690475182577625299027194416422215591400892945229139342017462138744694343349078017983050230969895566617271199747879798668365347883468756012793125143154106145815480092801076545535247522387703482962057304834447007739114984673136034817475586314294159684788147773936617915139377185232595122082494608829715773405922823466023453631473083175929131324009876037624514030028502959288580584592145726695122212155544716830412191934972136957583791024066751249776808858668273568016880898212)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [92968503021346803696551604646764553518764157447267875841679179660816032782496058085634298538209977915,232516745784361739101657758309819383272562861692676057326065938949623032981100,232516745528278447466712136991835619842576574139065064091508620498053701969550,19797969280831141705294171406476943,93912765736872621962517377654150092937662607009429,55620057737554459026795197073363302963555687212502264708981602712984615545462850329770995470431675936699257595569,475122753861261047038617267,35421784280022890718901,16771559798554946729451851602696545087358543550,237952743860952050345676086492501518017,1377625206584826056324924623715217712555718,12349938157962188010422777475331728356993240594137385252642985829058344979533640605423311016568538,151276838822915296236484174960888253208141614425822,309522645737371100116920033,2297546662588184429117735191256190362509727080219606566778335742432596207090149119,7601755623432095908502438599489557188140212823099854432015,4558067285123475216,2535573241236033247197529089809,4988100291665594147569417436036890764721543288716634760678352596641582,30020472107501782376681581764486962,116242753331,2555188038011349669471792015156,2535609513438380730917484177206,20771693252083591276742741719295802,309522350157060980490970940,1017766367496549173514978960913362285877699475059386182,309522350427345136446744392,29045579300823467150449069700458313,11419364617354472035496219675674420680334813008,20771693258128811751523142486763351,653698837713994273445478803293,472846642587486,28883300214535773545715035251451743,290176585600294088685791072,11676250147759730136785787123914544299545840521674994733557895000259999831899228019722671552896147879253437536339576452491391764900489215]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1642008420323645484954937002785145221240041324625854269563545267413176622201920301616548342657320391466670571799260164388989039936347297542866499867814636726475660314416316698316601458350270263843461523624973920538819200654046945222689700670872157612261959986100863610178633954878870651351684583145211748652551145389127786563501372482718134455675973676515394218548182269069388659857055995769441955290112460994980218738346710679048577094779183180130372809247663755955775080137268429234879074081419977113469242357191168560148840676496361756185607278117300351527250148426544119658963835517535552034980282215345719731019829604709723761659589591160757247501911507820758631458505957134504767932102550367417200897974612318310549263428556389051874401898458088455618670499826347851471288868509481813649233177218165218765100217098812300832089266194051279743895897978040546375664895801024608520884926415247614309312890290838121139427314629895746236140360986244078176929115301917152808726622954172862401271786144129762269344569674925335118720775399384792013308053154998310057366595260620215391468248275401059184404532584508349358091455395406722996730459854614826144980481153476103885131176412096935006792166236116139486789319726170665250009956248345173220292866449968277375178991219929321167854552928665133316836185491863963543675149663091265902874242141382988287142354741017420255414397492977348332724429518705219111051820381861187793655506424052823525000999764146931962157544544621921990579129786758282424223142730347073373207102754796609691532138796891734589718051748347277095745085530430182674732271442562001046942230925318193708178589749030151889745757830376822484386513396718294559824495947138668714890116150654159870683533888016362088201599631505039801261114296469011204451025242492083306142946170858099624430095032642054693797629587739353483413096480350902162190602044488010099099259195179455675542922827759072787205772676525931691967661522351101048237832219859166831668433799700524204747630826094956811551838008243618753073506188631288427098653091990326907695750619564000850755905742623163312000701115040153954493776747418462900277328889747163488220948847705118670358121934656711471699477256684327970214352362362467923089405605576160181009279016789291146635523078315085544434465964798412006737736460277814241395085469134230169171163265180469666862098092202712447019356605469320677219991592528754969192162491323754243248513270324267477462133561218801590074812549829999500987837352024545062201780218618997119296373771398389916086295454750046299951336533122045913518966470592612745423960649079484762467080264451293142737726589181454437984931449705205649662328321390873047971860836672095605341228438387053540927006109423530500252283575397419575679207590621325772251837715244514723734009312968666618811820163376345336628241148214947243314661133)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [416362472740974397724713628564170694987374800850164713708486699356,1377591307213649292423269420770458076096863,1071643163854957671052601966626811094614135387004742002,4135949824455287977080430842012616667419706449155219190687141601436631434758875643489133584639773180298018074377461049818,10347230293496288254431450744945783490957103342989383385732424930555440515342817562578222074440191]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2102750871825571680367122669808704623492649711103988457669170883478388068808260527016429853075783460170681857648346625433081655146960368360550798941402809970309575244342616344259512133034374131583352031288543506559430239522935951911031550335258487681313948277034919569021612418598185066052367439377095415085318592940335205719945209059099852761885432089392413340343144392447048054160762621097128764854190629608128365022081669629864015617434422993501737337246022068972964709379171154376232664986337750162963145778837773707502172413041741654546421724069435218808321347633831527025388693216320585339480517159694013788066643923937404463420166517427892652984694723232471890094822747318718064297032406571322278763070664133979369050814494260068696538399848685696799307934171866113863595787514558320328512076795066303360986863052665733382498674827006346582212044076620496249390454682563182647298512047626856544372095928378910192052945589337939797438223626684488067178991608584361724191869043538270682211057258976557155803872649551834274376350386920968317110834526606472056190130186207645472714726093801932100274933917834199951189276358328473216884397552676130842867649536755125667468041657806921997263979832054553908652151041247717779750167562570542096360337722544097681703635487280174697062135295972980772065922810623904407959006366035384462481624980180281273658647233039653267583444422263044636351436024903139643776722635398751651416744712829910342223550716966107070191411004265429743254867782593684849348501769165674362902685901737967215346717501062883107965817063666530563791888772405628607141546706752631501372073633423639656308572858832117758030689484655738554502891124650518814533853725495496372681466086420593091898968770077767019588774730523203706913061083579735219646832238090617005503416486710927302842257900049398107279967784027439826445776368714855208544463714569035759353776301028224874403007813758741371959553729659850619717211326825106350755491583155204165029521493828832172475707093363311664506358001519799654081356365808467282244257693586977679670279919151644943859221520908481731493111452513844973260590443164771889549657194995341560902319582102972999384008565129851474555681164189955461717237357969343462708784550726142570005696075651401266451010689806079857362659837046955261963002967342268585503273269015955088220788655923890690653722870770920467408766149848902405255433902361089926233955131414961955040248294583415786897188433860040772569402263322845316853277487854476545013441376579968346121389185949556254052967210550926417936887574695694758470670018117071046901118909059828401182091765411815531794529714237724740848366828601742772000599688002773273559502024431795588889416501597625300268750382081775967464934113183509397651326316)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [49819738613486625630234223081232423067185327522696077932538827,19798008897335121065679019956120527,309522645683363095672466384,538822172093393,28042438110221288942547,85080734133468793466562072449229925339,309522645683327904586738657,264782796933714012695505890,3367348039703904180576147090404,16949600929584232690835576054932433697531407333,138851264668665102992873865235846621974799605214185,138854029977405268731644859976481039351889454345201,295012731618618168333970418,58588048203174784412660,16949600934241317879353635887537719561377721340,89162305454598608440973556108632424302315385269247]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3368917742890760554018694069538640848760636595180275913990316079643942301806290231844131827116698793230418835174742006754717707403390199501743647482751761480055669099462411573793531746764274465943046417007810657248653450457102841824891275452569094491900218054092932815117405305256384702283424073505702076278647234595259026054855502606117362411006255015472221625317086017511100700356013951064005157129381195513002374869118485981478103357219418611264646550375901236485112038798609789105233159882165227444923907415249818709558545404911143355168071850069438819156244572561049117579482690233164586223135560458706760194863954521802246037756534960783531459377908249686498599496649316123980434673764488503126643002774000838249763774510009770482113675387025068952361469434560710849291506295210777418111887267136795485328817425293368774453175699824236944477277369719497689096010759780387651703513529339393584933845302538321979070377558510674887443010171666079584864126879847197554337460752796072987294659702012121209343162291565276692960967502181995880645193436000631086205630478911120701660157574658187556687021759856251911435240720447924063176294092033089159867036494607964387133087234864910380624775343934665749521205730757401653267400649385284436850098975434366902647747950179996987974818987391120209310066947212834998828978443810155859005089423621257733207344240950653382843461058674378102488417642633665232891505403482392994739600315064100815499430772574976548704409599596262964607338417599576351991897133933402805869647677485428880070693032501688478715492928075831539224630958433548052313583054570159457155194562011379556031882484933536837595304930352628942068993807245654686431628537828818653526239098960486644243464647989269602175038520168554301918795071358793432377327766317539814566176993465894140784997588111794960723830288628206496351592343974977247203326147064102737493429227725607536965370220921183805795202411842739339951576041121649115459913633983479193607687981129299378708088294546330413990438532258792789905156591576865097474702892060373724439882054692751177532555062665511863983757763102421822281246379020940248537289642936194628709420335438606298717269108374888760937273244124639867726623657305394957625026169585784578027115762376118994137009942760583383364058115234350161831156286884863167889699951848876798844317834230354457771779567018509423769224292736119144540066494912798563697812023628876570929294953376459070375225814982561626717204018474229801476390923910941543973061722797134256581904467992413209962125404758574633718375587680124619572116691351296222468740934822727074677274259101296425571702836547562847155919936784646879494914261785826231349051984252851410679985926221071958941169033280059193464747224613860327349899157078396918745629906998960957983357285147427214377)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10973273470857023499182122660570123731200519177,16949617269124158080184798002314574952357866507,37783526016220892441614,37783526051405264530449,37783526007418085780498,2535609508272337536990337215509,862029465201686,1388518230497081077013788591812261649787928,259947093583189098347965466,30830530399284500837716260341853212,30830530399284500837716258462805021,3773352469772257303688146201631,85639801903,24989840239634091834669517110914099,38167917482195119571246149147047088796704089379166070688590915,20771713065170178295593236398025810,3723869935315031414004725886036,2931641501136716885981953993813,6081511061216629007243903369260775778635997179188865182945,1377591307213995966410924782669693086248163,1882545093926984665081202812544242004189115177812294101964245944530925589094477162,1377625206584826056320939964848114458832238,4558164052885712239,264782796933714012693474672,25151445798276433112624144624102769,20528274693983397854542915517099380,3369068582705442178,13203059396030767723427983852436775149150416263,124238924657035037933445530778989215924212600548750,628642200743269333747660372425046994877803215668207685769495850392,3990539480856722476815301966210695603879922040902744090493001979407786,20771693254502477122755375505092017,92450862571773994210866135141348891605734812954046,170826325673616417588599586671452368324,170156843362579413532000584696868023749,3429867104878991077131480213626566228568892634944280610340139521344417629766261520976174610611521049025839060016582766056,6789553345427329994014786642481523033173505206806434933760004853960772492401583174609011422732349267407089147,2505892906980683546664805674492,126291913823762454094122073655216090623]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 15978991904340535487086395136639233335252330833050142424923502522804829222898829877067215183232525647632448266631997266421799800924640417762505640061808391101264211092320030206716333380612587601637295149301094072702066348986278325573977217539280479413670536903203024759123343988779861572717284178578485774477384528592876890327961282022201940382586135095306294707977075883611388826292367624187852806408388776760671287755145954405090576604082765942452251620644848572932754183087721191282859848131517328705776279834284934622259544892788941931176763557318161184732660348547368096268501101137678068211615763041644981747733636065481107889201999784098435635641794574060843406696325015937836548461211895213391908079183828686833270020574447328300832460993240248955009205799032989806392794347665606755208898076009065591458261268140693837674139204355499290267631074832925731636337153930923333643106286730935178341274593986727178950831794878900909234723882280674179230251385055450744348071089108359027504102771927865453016362948882030616481436728908236018833626588447573823299150340071874903389647315923079559722134289277325668132526389813776385517370993639769816966330741653135468209395482097026386609767146330257643243226617534893452808031697397045253020425595791157494893485840875267572007613370319283803001375026874264365130237761708000842951792186123764932491820655707278476300739671389437783331972240202556040882473749675874210490514769509883564937793327330082419512229553004468277589746438985424632378508150223519100098429075835909450911237538093106010113103708027224006526413055560972279851746612205442857191804304324528363269753894910385703098964196110404186674664818880345664386275461142140196695895481042180834750861796226907906638707694058624916051480191183970773707484398850612551260689938744889471099399961734305195560520839237810757123449995073973445005085088007784858289498319934861658837494947422862494609601068906263417565927857778479924875746424398444189262180946062989480733027616346405674316898123858465059868238289167624619305543761940323995480423143835206029509163536238833644478997813346497595915242861806285081441447123947677279021708097209092054475733878792503878970341601935689106641201409490530213372351313086005115721861906155558010575796497673298947124722292288130419528592364931832412168753056829637206038031314953966468779667961798401629805355061668537551607002598169074898954954422497875474206870304793459961815813393878437513140589486586782164174205745564729781493961951806753407918488234835592840375576974368921978288530002108471685754115038977454024815803046637903099251478155708672699617069390278044965803982432173700895127440838659101018267545985724604257733399086194646124563731573183037122924093681429813852220524578854913055880630811559323562881531242387899308046789263077056974988148353973466771664448662514012894546742044979893194501678868554183087749)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2505892902848324621792047935223,2535570819399428864287337066249,37931063907024174624523,170161711170597271531782439770377957132,101210369844,3733769820882015423174544666421,696978715322273226391857163640258417700663,4060598090105047969220530220856,3723878398533908723922275446585,6228813249234230794434108704442303990462557040818164215621,1399409260080673523728956750871271148498763,1393964742534258963756700154739577395621710,37487819673484642856783,543216461098832,3424321350026852936361336099336472134728035297297673545171132148756407,3242655510092754872,6228819215812746974374816572668963944684429974880790425599]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 19624736102644696694988583601777612334476031511097123099340324708356058727710538065820830450499504892213268743718040500262943893486470798410443134430504865401768383595117833318563341799778481536355393960767279943073362959978470689094312795643435526653699794809038940619267327378229141982166184732270609889151056312243259403889209509807998852032536800140655832131396029619519936861673019873225866777837187339216439377280020226871328625520740396864608401577714145425566944329997958357426106630923469165990138567770913707850898445385050717478346864037362549929223731863575809693010116833361474767606579076437149185216562303697106152902935309132133041025694875159156100785758929928026167444478466756559072295042939004227178989394187929396790287686998890579554630610077585753709509631939850995218733956021538472864535963897425883397259794235364660394361020971236441603250739147978570822980808161796708043272394129354535549619066723541157325278720516037230594684976568516903895326096286737908790615593438651426156524773382416694978279079016081589530411109531464901831910630631111870446792605833091117101237633966291174683436519366362043449338387308772556742544191879938905520892389022148092704909010010087921671903883938905013864518243880403620979547682204061078997071030488452119112471241115287547974223764052265267405345310846745078545266470422804829132571405494324456465803336839802208339462807631628644201724490608900331237418272010164076353069200155119116790577091553330698303706647260643504217922567078665540769695685445835487690735703748718212067115152421032840005939500856533778009466505124922900311804380624078553434305150223491702699939427316876026504040719166396810602905562327002250921190365329686734071089971416550391271660356056872609806407419335217813112355441097750221570723527572087932353648500247293124205731720843296254462237902003607595218636203752269358262382990970861575807465649013099169467532846005473738375513190172811584610049994653284033694952066754105384526475678855821512840184721823864861416528905460743187536169929758190092102903494380594402515099659587525347881962620124714724988253178660961711157272555265474052361502633638805418553319828224537226882443276025109848181107173054689752452259146371568108782877630067721946458374353536394863866357774849886767941411780800252259516524919297590767670369188206315248893197088283109024092685520850405761110568389635321286759960403891784963244041375683550840990123910295718744774194568886239766775914420092675323541951011781616355889386382793407306374399564435595795163166315993337054507265424769001580839757252133629910906291097625831021262634311889499255331074988100200289776229531980804519726951125006368498748251928612113923567150562972167661174837643679707956868959023999791911566449615373909187807139196312325)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [418007977298199821333170910563534196133793371252157415182022979588,170160656485297881644686187541478518789,170161792607284714860612410375059288078,170159358411083247937959205496339312656,99599298601,658865096222746400382963514737704817700907,110875226159,37045061771524626395190,2416732202847744537838707060795,51026487189544323374941491634312594282602446799046088120316084,4090355797825615492788354887862,3060318349957280364977865240761,28272923419817122873154158021890281733619099415010450552384434028984021189,231612230582627129414828960001079446618290559336903718449284539934909196579072,3424329589201485313352171673769684902662621354246812062033836273021190,295012731618618159744037127,556420262867208,111409934601,389273023885585,2535534551182082501458357334290,93547434945350553247176817913702450090009051279652,4161697735454437669,3410841381714959010760023418593669815791198919278563541635846803894599,28272963877837874596902648859901977887552124362953360292381781378510795102,231612120114245661769467703892499031255136070143012266228343424456260814713191,1043088755346368963930005756136217225732876607349128254839489170339661879459164354091267371507,3451289533458449596059120988625793209275826992863063313681409353822719]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5932375463577190020034282530966522405667397151512017960115584053382901738017527025689921464618825740611033429537184952178976569556046925045196210004212620280363921405174299451262351630420666024904466118495661595309530025046451142583996874051337968226362542918191571886938517678779171655177776694108149497818797605948954998202596374534415989222398958961857611761546713964604729132469069938344676098761960442730449068036910429961623391568308503625161569465849024596457540506974906352546516021073762583532753715354118372885307044743419826822821052623899382174750954119477556643962189868158447838285136275202278407153143000521841266450321366520087999789572168170937208679200479672847553094528423467147957825364448459530839939335734792349084661393625023499526239906409604426803698481863291853504521602738435921336665976123005247542407454075011408356285921920758972296403056898038957106657956058196135520137554626797179324083408211911652030790110249579791607351017032955382361608793699951960139765383118619581034873366912888606258572007652846308029951460286447673238797565216364158870536814860132379853825601241757454222471884322536728224919340810330589636829356986255486758073725805382765144749675447349283210566525155146824001566279509219783118614878011748763103154142556872808125723413351355530626629115257311892935027387085581943895255744814433074714981332173677365432878816967105123192651556177826696306034283995132774687897270386757037047146378833705911699645202051430952848448666927006607554894214118872669622662786983773918511818909847313883678464211836533330566842175630973209069073912090532460348500782751443056012777502021699614889680764637193301409290352963824347303307582005760133352958091212544398268013988241805310697392715009190896621088409972445807542372132091158610863008002557654563812596329753700237210904476089211094880552320235325615289905196744613762975031757641814843400442095392413882441807258558560297651756024359988343517492024863683277291152661864387683703969054791618340576874096120371433512424930188036376171615344197783313291218465312872710849076204838094831992754257116273124578107860036637681318158317684312810946803152053949116284337613812608360637580177436510984547176577416478191422512271601332784942543867606217098590196022187012553534656452058944355347641664608592010032691709677175616832931308836219996583204963649734303305142388495331240745623312779497428034100346037305069797951850407263832611125434092822340548540214335379749480537516020561730426770125864678740009386576562270805876618072920470760290902221379074079110410487773090182788231429636140727594495737267541472222308114864308470298734024445379766525289225206635571267729146411659080626337238637120556318268539818849161305411927255665426393603151085019820533230830108753456229138428059641725316345486047766643413330007763267770782710679218592624335667189909748053336101413326589)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [309522350535418326652203633,6081511061216629105253201059720754768943521426110361088634,112486953602,3763604910925408868345191477897,9087470327435567746765828206801546,167502525309418753515403900811660112527,259947536413133266758611614,30830530399284500837716256315323055,418007977298307576388281612503433970078507148506691633939070300963,696981374102783335374034364892250561458982,1393961414839543386097941599314933655024425,46408252830406273238386050738922649807508535391066,637614808112502318415340891687165712373933930312905590,112545216445833130751775983179709786915439358129109,33798272643169490908127,4017683700298626016,3733781919438559667069225153505,696981374102832885620882680437318565540837,3477194576314053606,3477194574166569959,15421772378597939228104746837130058403342270160348386779255924868718586152097621357567]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 248525335387642314008291160076489528467480431462748548874725795079071148656219110350622914901751387011782467764532943470399618044888530742878491871773874551480395689418692402004414293808147706240791215425709619093333295232529650371162121523312903169479392723513484710256758303230736092847279575848152046492678703843532276184940551841716928643841402436723495091288964648831753635423327419915914160386514331250750460413617473854887135570910488785607162471032541833124891154227816418929805566133940613192419921992774853622735808819760887988499018465200495838493305796213840125368054664383659621763975844111264771880549261160096663938354963212951388480407624535953421523101008326178356533890551825859790395876750981772205337065036396140901366675784159989868295985056175400992127535167086731454756042908235568476131941002046988259265519397257095673832084456953565709081795004747050454052303709370972827051799144448962898048179353804970563953589267181704345145199307647140540322170471994046704789319640397702454026897351179119884691037834685033275855694157091968830981195738171153501175937764246879892118794365910169147794117625908143667380610560136911246187149595332120701458481205020545345792634918929837302496784665794504409161683326967460579920497429782161256269509558773719822613629884806715610200621754803789317629114079298642909900427236681132400897816048410451672158507153706784635809014610904151409236295721112742059902890706438222160143586010881766106645616181372932995408579185436236929875662556922258963162356290557980794569074697040904379253523287956093494692963762738356893044525933702826298410956354991605665048456002637467122953460345167417874314864582529698448693699375456256355270954970408994767618837456060281154897697016204461523734606349851181611503047474481410670553452890322468323363414807527593412904113241193994355956726844289124734483667235035055098742896569622949637835175653019750807949471625726478293202880299893790312614399958606059539358076825424103138601595595748375867587296544983253991949887010076912927243543944056652498406635680358219456807561997769349072457540533440385045813510733799098595612052821002536648036706858209986479457217236515598282772572072777550963588266242899275055219038511703005566616888698942979839825775874635303396891036672433362672625238382370526191987691314620112345921228442245764770107574887734200923885071400632638259009287363833252855375051686237474479620119304788747329026494774004641574094563460509497000560139256582764784254633239505667030117894724497639400613681707035386212485306809460137208972912986217671960538874672638649497744968278935878181979648585192469482981848923297017170750629943943512719272898300332585485069493526479539976886647437721777428359122670577003392447606817147172728487767499275895171279190887696346546605679514694064901)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [308304569197718433746859071,115708179520,3369068596664087624,308312391085650408263988412,2525699947904505646831986750670,4288364540335078647493603505371,1306836503757139109440037721794332248945884,2525699943328902299274969953578,297430878405752606573147435,4341991255739348268,525614076343597,6081511074370322377861344466179420519072099043704795018580,31436801094388406170965,233350725533635270912193878,3477185776999675223,3733767402735228284338795853145,309522645611279106643572059,742371955714920533110828048005465793290526999412716921,276871759855834542973269370,525611391989115,309522645611279106643834238,295005647204097173703243135,2535607095586795566837645260163,20528264722758956965459529937270155,309513052259448690256655756,280497946928769688545801613,297428516934245611226215836,163514516882745764719829533313758606753,32765291012639431538083,28042438072833595487652,35126762484450406380966,11419359132954893093993832355261433954654139839,92448453868046714410643112788571653370887759902182,393668919440871,2535609513438380640742497039848,261155133526670056931210729,305890849899091750149600746,2436546502197433750092363544043,297428516934113639766013420,2535607094700252676099551639025,295005647204097169408275958,11419370059877445952894046080024330949236864506,308313423634821023812761084,170161467781682027711737359003116615166,268413411801766773490660863]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 859626517455021493201695382677854184985919302968583605077491240537230464009328394010260924817795574982843317675787721438366967772448731154715866702123000295507899981365770800360984017328140920256144588638438827560393802394036384016620607984735975973139138701168949127196954502420677560737276190018165511569889444081813690002567141172540927056671047293052671556417626146204181544763118448991438046307757327413720819652922995015819691753346421409949134533615236042238670658940902584140455292589909394849753871617968649669675925552505405365930162690890772491523317359695198152238482844735426463135335985094450891663157850233144608377060198909208160156842400774672441836932590493602458382062191786281930014401338199663468976840786728115892729394712891594247085563090416115256785091995565297632372072980141889032052662977905282374457230154061552187788780479904228891373509245821516416450349850174602368392711984039001187296488612932449688127293697575050708939972404203417478694912384116903092311516782078560780472179907834777510984402867331392418922571483146896075653312661436505339252792988579179099227557514841049633673942264814790078781140346783132601641629700882813538307837039937431090609527640520475878452172479597463340567813223327726129195597146515928421186054665227045647943427247357603489127985149427813476324896215690000171962166399372556811912752308855908491615944075042079216444703615920379831102266935758071272487435514708629656639840706040068116759126646045212938565633358100078208709823069927213076852253636287402373744134291229594440679105965974221924022854185355251700993404233131864390411395871206890121014400214979651380674803514666964373564059305618732277956307792482170196805522070723016679259464821245635993133588245633954388053489950659368790548991434369355307031593354712519518270038253341143693440694708484820335313880269207879821031289994078020572600620033208044764048633212410079652793324857344050975185109707907559384173469694650450254932491249008493278720838605002878714072127368183155348875464306972968408926723740355628170197517728696144985502315981003654865952200526634422839755926931435107632707241334095994049123494085046113465569166053024360012690718877212955865699042528590408636599428057646770069462559109208373946651646938277651001015634083742214451972297418734889610687561174104760635463299633149131447400810231885656742686939964030155216513678097879065853839634169970557668294902039566787020217559331486730904212030258186800933747889240980900791780295895212967475677054150175797683177203705251339289384126344332194903261025543199771278273395931851320718408650270035205503510028646603178954398156205117132158330861340672821107606151306932082372012973283131280789942062308807369789047979075823500758040983052188950641078607930843334473560314749104155056803373208077793004004524611484556702111623244063053928964632502208239977016647385880551405967228612499275242423360877668041371917396853668021105233771882792308282724847613)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [32765309057829366871552,305893210578196145835947523,222465965343991384744146436,642511599809138600658772494793726065522192,261158971188027715060708883,170161711170597271531782446370132571670,92448587683409600197491754738488492791938964960795,2535609513438380640747329664540,4558172851124188705,297430878405752597983213090,2436553755013400604274502841892,243023460274142208930821670,11285211653814295885673355376309602081949267510,3332778084201674297,309513495017344050518046266,29045609021056702000208238735570491,1393964742534258963756700154748376978830908,1393966071762383539171636484377970086590015,37487819673485448164942,24990394831933332597849496939837017,309513052259431098070611546,83493566043,3080135061992547499192058263132,4485992062123259486,24339961183164980600140794237695583,170159115022168004117968152529027839585,170159115022168004117679893565305271961,4558164037853329050,3525793483219680904741930710683,92451130278701080872940107063268847273139556497052,4485992089235240605,204721639615659040896094081534001755812,406215605402774638870771366,112487020199,20528274632318587540060897675622057,696978715322273208257969869420820796487339,4288364540335078647493602981548,3763492480381408776064148616878,302259940099654083967006383,25962752021863695313050303571736241,696976717179873870962226688604103273821875,30019174585551263409874401182168756,309521907741557939702281909,279289906697023172663097014,2971270090094052291684764628671,102285620928,751328767294899402035539216280997882082396237657224911,551988661925585,551983294265044,15416374529937101298387282804160234,90986952192594216051510979658381292915110219528005,50020605955831468240934489364273879972755875969813720545015663,499230627411888,3945617310974359473,2738375498203314120,6106031000467708487391744004285919973519251115501612349415,547623097022440,1548275169386329726069944531058539520740499763856661751513392790083945259621922902939743991799,301050276248127125393651705,126431266370467335080392118689754907514979157194751]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 113240041989927948615386901473052940088250064247990551863785766115038235699777940961079780496976883124702620766860021280108933646221170738562905695384326579836813047170229547874781685142127629164926096876934183854674339939232752197824065478106948938052201198586167670097931633935836367938473678052442547332053331960075486395350131577703409344917211359063830392025051694965336264949307207696882614617846271791495137404507445628799468596128240605826812530750132714963491171147053527534153689999311826031073412603989048477171665699456646754777215811283168382432579992794112567375640310499889711266376287541201654726576296688590292875073273101259889131130975460363213492208364722881726412472399908701084103534262108099118813197963877269103985678813311799925467192739427205523756086100295374953228050945155310288290333088070309145566083737397089311805225012349604644690352825281068614963932712900885683503002414880233930654417075117142177360096983660904805750299763787050468708772773564637446949630668161614506277233516398629334107724778833355475503488676542528213985350937214897329869397458510403565860669109363468521465379715954386468935056779345976782007400123532660186451682704424305355929473925384651441250391586021774744960412781721997798748829260758261282235671584439358137092772967480999818171270813899070866459357693026479154248553099038277435464474379370344155352784618776285209848915829258942766275783563380781338707950996943699276852245064242552486837974741520590697363717378630629682381380842810082749664166787867918212505800725793916404131768205972045231468573071046914593008548151397006795668750066492711901259584455882666778905876410449665926047456190953449375085776268163353130257269976709592252012172795564127064789358928185817943242369231629322911262770751610110368802680070523586371063856056278879984545964337685587797913744037663823198476351908654628870958940270509719882135003681013007422002510877709489458578151092258167074668042435771282355868707179727797118439789839178856987879479676383972413007219215099695507807885430233707634869311093393828823008378387036553246843639705780124335838536166185692686681896741084641167307502980160278488226473212150501680101184695692612407975882125013584050078389804787559629414544964698443048710039432552505872442987192103363263351545384673222239012172616922044350371642748987910886963679260338269008289232845094669069022113574198663241741822627404360339517802919376945648088339943532299502982164916776310245533412988271763018513264473158630342784387297500569312219783899477948267355978665257396434832353765784370923363397351363784401702462446401665238906696702987370750882905550130900989924844145319069912418211278445500670628341038602147199686955149107866113907012618161780964935434411333790897629356200361766293806400466949360139054635395327219720033886270392211293663176740566919438198251090600689780380484258968544321075681290405098479114447636729947733422199719159194410981615364976007504516587000516358453193284058858055888449898823858114443664431685)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2476109802223759500195539695697,5174273840196140836223299506832253498824472662,25962742176372263129407865928824920,745365112361780821214650072847820603813249651510786142,2476175090564203125058901194853,30830530401702795198825279295764586,4314007817566493435910667229038211694616560330875414434963115494652011,3783433712218764044866278078586,2476175091154787176792901367931,268413411801764535808571517,3525799529029460675010841688193,2416743088346128340199023392898,401546303105650985607657553740300108329911249322698499277842200726,807053883816089,3801394362704345242,49016269687150161593912808891321828557841093957475244809566363,3723878398533872666537954621596,37783490022612003600541,309522645683371896060459166,170161711527151802235675876574901844137,93547167260164314977869343948278128226771839924394,295010370147111160102140076,308313423688932382888114349,62074259806624462267864543576413251637934017759519338472290499,36750238127716932401349,4486062439456848237,36749823435862002284911,309521760131561170315000177,3367460469805146355487904250226,547623095974259,93547390322061478991054677128901519223720176957830,3343346063128022537215309218092292578084768869927960907545420906805644,279293596153924303213869484,18742768934307858792161014648584624,7552904365607324933355148136996356327542447240178083740085,4305958076245031350,93547390017166483901122306004268425079531408112065,3477185772704250306,51428221535985525489039798316660060339651211649111164382525930,47047911443313631718644277286097540740768994697397685748036352589246904831]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 125602838950991826723995742369661583783309920650425648883710425050137866604373015683352315128731287155820264600899589725888003563119855207485332479098400306725599945795163629226965875104439100283992253913026964908080278640377033167901988887789596017530086788702347103155099040021039002852380789057945199109268471398217754642310329301331047663160121718499703516146099642874827097774084982910084679979020426008601434778667340711619439510358974826519110228741357505884920707015134303487128657593179005197459783846993482687798557958097699541812807377303310115425994797004005871419301423368330551061678340356643387658288388976361385364944851082478066157281405290116373929097576049903134131241546317765931113839455001845943266170089946727901525745810679864430654896146950414010373915531241338984865737730062864364047382187890861229380731174072666056098606364701986850877387917321132498335943052058482738876087657006996077743197570802779008728364518565085822580410749042363456332233109778464017029952800772372264456685025107786205066866735521712219198038197247820393800139391186831247498937175496039393073258198440445778077948914188981352614545903489836502254017766948988461372783827615454330935593411068416587860956953692408277707582236155021665584808668530242979433850870788453815011401938692547014921556093321716111703865189743431780054805590971344570202322068188003213128098188397755044189895132403580643858108885504294467718740246882567600700566803747242702664436889685291677258383226925570424156423637904111641696150825572033401614434264194594954597151810962175699190495659351643117342165233351944589508509038009312416007393875599188378601085244384727775366504063486803886825863517556135785363259853377257812296655825871264552336982307080783132425017551063691883731182572362180026957936374426975210271765955758548676851065809547586767321476945510217184539220095030510461498772305671033572567850158772657063683937385988679079289380660843268095492496599828569327304887635317114342171300108858372115760536355367874982097299537815655144381956737263421751281111433012786905478388498411810757231595814452359284450099995718782935399849597822708930371460113795223301791339132182162487096623751180154293541765704545439850109270986543495074995740026775966644329765085068118598553346775921751000157407967336374914898312207106219940784828793359064347525721890513550461915866546135032811076179677605728902983058708012080434254171056372056707742152257185407995181064510117182046187506040754920323257059889471293597859241261060087980026420376188878218516030368650679284624541821205899464321334295413530264516685126842909729198139078417093469729582385108981910293759070719230856098953542834574799210225871499310474786084036528024928266664697286653855170980828263755140334353701959573430680996409088203508639101652120959864833710366461770512300062815979863666048992608302805382184768383197608827031593942165764791678476250420156620273251414218703644109129826490144653)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [20284568800803837126094873089161953,2416730997464618722010925251445,11419359132954892697758711025016731542695623559,302266581756215933235706760,416362875505457184965156284743661779491194588633694003312328620943,280504883805369090887072656,287758586387105641174186898,401546303105662959325330649969693697914382270431794759883402689427,6204119697838009915961805745394404554279699416445898111900,228897248712895434775621684396347587689927861966024635501821310381660354558885,10884048717309465636845983480311356788608646059,255111390304730586752531375,11330139849847424168029233195932877995197545399,508511733611342697545823809763519851378734412619546784653923761121,295012288680559031232379875,416361669345530024816208025348658532976745549833816738783847955440,3981525156077288433,2282726179791707350215099093324240056414406477771728576226476509543397329197644799]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2054878129843164710331373293711179766704460698702408415632889573998055404784441542280674913851162685363980420897214878294944583797440037633426162790697698379284864753698794327346788198781449427992014481726292645495131239144131047910936443303215057111468531706832953218673397316764005958336293083747156264518409013523740715915588471417228340313886011169298963697199787780367817571809132747003315601690108853899491987658826145188106022033448737544106252008430192199116679007967468075603992295962103706973390677592071278131203074647723166550542063227997762828355257265646265731654818085435437402417941457576461166086198179183936058324207740198464316179347610843058710418743641405079642281353013793614002707827736586828101558883043863898738269664539786576078444678627533286097661054158123483748413125938555258682654105807354157006609377805332210256045468054588405276613274658658626672044394150377329948334049582842698874519321334807263337845581512191915120581946448484183605052812044180567204387962430880272653511983844183613482406899449518669588528372417810504255622031580335020314284515123814866068100471929969952631545939698147906895275330808827610069990242483918166992396028966685807346785208887928559893433659698091027094360513797057923742625815808876063316224073342986657990324764207323484693743475493197272850112048914416765526283454456055178717988395044833640858085538762670785650710481067549712745605962928853438014043911569392968177900394875021598088198575318580672697794285724679797874237785150110471252417855030647717001955434837296791154485212480435711968690263269259581888399194183543567428399319807297739306440356931892921355845287294486626795754119353460215164241955026919156864437356291337231079442735584504674189834394908305051942498172944703277791412101502969871596345477524918081542198110265303138428819790879486501851592277893241503806846254661107914289352215637036473163785076462138096130413090273971067482859026042078834184585081891361055595675940996438820083497168004304672115914000392689424582897401860436323635067494789876621399426282439072937536371367398596605904263444542109915669191169735200217229207987056498752571518860980030458044638465729231698214054120193878423691404691790360331433091949055680765586112204242726311319743183853048559283654841905067627512510672318297601964264705279808888483159560011568095531995659974667855891933439762176702675870315721624933992696784298589794604091358658223883981912764048374691153758663643972672354520191450101915342762099378873028550339873723335178733218532807321042511643167172072740231601531007045851056288834425819035233859934290247224233655151382853192826299371948128386061212451648395547136430572739844639540879346419662294136161336848752619017810609716078536968408412766802502205379490434629472473888201383660)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [742390227875252927950864865723369371661131812645780648,476331826300078344664857769,757357464582182764088099499013035354509424588458212682,2129499888817248675023968484684,295010370129103371549588814,401546303105662960421590698772615682511041355520624071519262129504,6204272359723492423346918258645387470641905462280620785051,166171187616185033736987177361410178460,20284539115630631654817051710471583,285334240503034159461449120,156866835014797615268952427585772338596,127827432791667108306334798377931688248964886999974733672793708710429353648882849864924671]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 18826465339868933996796054409915976757494050696814799081012834132421517726193214240595819693115381957594107235799165857648638627279878700368502938563827975367302561478931801689404772839863466179540024657985783676921175177235284396639732302291299907401333077420498376927313309405103152785288470958318517984082269819856735918211791134504315149141124165874918635364265531983081063758339611158126493123108839037939504372461383775820296893838369734715441042990765750660481086352458719602637592252551460881998839847723026099018620238494515760056762617229125849195528677708329884505994310727909099471897622007466397641142245988297099930957073117551476089464063496653643012139533851387810387382587267664038486746338688415427635120289735025021108344541738772382841173795830566674314724298272583285343788705650266277492176317816996966373134151499215563365890532793548522122176850268167040390560038508295760805286651586007829604980654690612232946516944699972335745930457265836371569287609762857543184666904315111448147185836678639324256175107830552726942928737646916606143256096155351873835265413557155166102538928059305121492580988512873434045415773757794984204028675886213208864813599393047442354885624725022496130691063403423205104851879992876317529708306786558625391470914128052645756100470411288862004372052606076655158352547399237485254697138982272816598361614540875170814394460790594774757109282511102767134382573002336013948440427455950740702342374683053338480761528685852767692451045420542419229583879076256814697390003945031511125948833624926885069092467436101458146566326132858170992311040741989229879860521644017850872589011921696369231543062026880037974600452902055947752097504562895456471109639088076539865478891249639778459838647582018682535960801255577078044140037236113498760531032733553854384750767959198782250646086025209041916555403919456567948378645942779281141932095940974849124531114833027900391223675924878546346281273942131487723085305792590129238507474354985484592269953885657228691878374840710226889533345779108742248854857619636161767490120470308214750375267637140323875744475572891820734786928043165603802212579575033442699568294934644953309313554865563370913421074664596359250664261330440372398664734394430870335842202814385848389630157393870555456282490197710729892924835647921809769305644363998717632115899024628226791722153306887373560758759113762542971099807008176097253473077029042848757667106520637091509839265214612167028261397032237186283800986298778906403241814665220910409466635708371082158664705842489751903189159969964685958822971618250814416787740994879302255377192253674791123845170183673944660208619835743276433324406801207643300201343990897708921536754535585620426580997497574108792637802258792551036334173530407765020484)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [20284519308590003088732653324484164,11285227988695919141900491326086384716648201889,757351984263269553491766185448255714190342854596804308,92450906977245127301416332520907490209814182543117,295009779833255616561430387,11285227988694621067685857619179252092565897195,24989077542822274594695097619365869,844464704522691549544295981895536645922831972631390437416721711689727705333545707448165112841592445517823]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 92986562503652269831598133034799141897242319929358978373570319042315269482864362131707354287020772756167783985136554565679021268505089182759763075346202967175803369986468227617062962484974453882409148293685623956474779037213154731092507479057296658917780741335281945570041129067366932572545351841803395259552571571750937727059347790294294083036663233832731781903422237339213828019363943485646734329295548779228415676417795173187551465126169505386964106987190809547025853139746502986917886606894143730452141832166700193797283846098278503204039726695373601830814137502293939195162459984718638439349594325043895292568891745644504181695302762207456586968756010869821046527361652520910517261854301144896212291756491900006823377670902211611383995234206787240819729390016488914890863737247454644777464817140177105883379360573154038403857787699523440856824767567857639682774815841512240536626514605550320402188564203997504171680971290698815208685134195970042895918802815421752613604392024998564044217442882597730468899015011677775879715395144238265461393988976304058222863056195399956050823393627892720274210887554729956855424092338205316141547830742282914613166272139365335799378758955878796777294068982584932240070419180327468039804061291416329096789162930234831594401795954045019361689829187386765947411638445342196942296251788358689445555688077933808725401631395120317082329189575433923526276613531036236282912092665050059919714041556696732917022982927871143297041213201499796792673064007855770103182470602169835202504117964709771066258199015724218259362889528889097724260705941099876274532739103628171102461264962877312048634464659978739231363445829118121492613181731182902579828439456483404718582516437698720381015727599558567448717568838205368786826054671493620331231230939288557503282234196832363530435409772635895378931434389932269645439041953936548636789384889334139623367537136693734326019888887126989166286734765607233808374694902035608344929980119676070592545743834491014928091855763898210083343674023255534649700937130258400671020065318966099999401648346174205213980532801741499905945166586954130936103507526400248624208836228086914033101353445505052410069472475753156678135557209451706950981458355455361695836449372762316371820710391395248517818430880315570053687936117585889516973081703412584916068190373728252676155450001931687803486428105966039261099173852792056019891131163397713375999319690173403039199755144345147931647105963979352138790332925021015718388065691132759658903259782078658420534328134019030920735795363031333649768787608464680036251998681778371196737056961858167029074289819403416015351919961681880562835835678071518924915677487282442706440653771383339781159835508802999848355576349512437757)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1377591307213649292423269420770451633651914,24989077512599129068293972283932875,3070215826380587320551079723213,23041718632864447039367595415978190,4485992062660526288,11285521992662480295890608273582170070859038929,20771693327047029139418804737720539,228897801176155453139850609622452877480910206335808430870022073300353490534642,20771653705707346338470061759676660,24989166711986083212767897655886070,102285099255,270832001112411450280689914,267202713473161289217786110,270831999689199201240924418,3981659311526527235,4414013677215826180,3981454773641167111,4269898481625088264,4630221644776751369,4053725682061689099,3981632903651672333,538793986900239,270832001112411451891302674,223669134248026608568680727,310729355677684741332582683,228505427822291087000518944,223669134248026611790430501,23762252784846697709865,3404994012746760492,393640733720877,3404862071351427376,551988125057329,229714207040803217268785459,302259497341730101502034229,3404994012746498358,393664624673079,4630186451814727992,4630221636186816825,309521907705524744099873082,309521907705456574378950971,309521907561374371651928380,309521907705489559727784253,309521317409670403855237438,37782823437078512812351,309521317409705596817260864,309521317193497621741453633,309521317409637418506404162,37783111678449780801859,309521317409705588227326276,309521316328595364502585671,309521907309106805178384713,24647768764693959983436,223660869926533203548225873,223669134248026611789906262,23319405004415965118808,261155133346521670568657241,261151591571659518334746970,261155133526670053709988187,2436547708023749857408210190685,297428516826132819005358430,297427631382417280946880863,32765309020433084531040,297428516934219210062250337,393664624476514,295005647204031198442176867,464033369702756,464033369899365,538793986376039,538787543925096,170153191875137408160489486813913956715,309521907705524752689807724,302267467199971058545213805,1328619227538074325445190980894776087560560,499230627217777,499206736462195,4089714909279240564,499205662720374,499222037283191,499230627283320,499206736527738,4197854075820392827,4089706112112345468,499222037479805,4269911670932193662,4197854083873390975,295005647095979992025809280,19798008888871312018718887296778626,265995560072432523821072771,295010370038993982719672708,295009779743183624014020997,295009779743203415223320966,297431763849446150641566087,296219590646142252268994957,268413411711419864377475470,302264220284761723036844431,302264220104600132871078288,33060546916242464489873,23319477062019666854291,3405114985064251796,4017696893364421013,2864630251074175382,2864630235773354392,32911783980348633694618,2900667821904904604,2864621438606459294,2864621430015541664,2864621438605476258,4053730089504817571,4053593750060941732,4053593750059631013,4053730089503506854,4017560546137948584,35420937519715296002475,24647768764706844885422,35420937519720664711601,4269788524017238450,3080695257157222835,3080820601482789301,3080809606366511542,3080809619251872184,3080820628326793658,3080829409655308732,3080820614368149950,4305887691393024447,2436495720376169349639012368833,302259497341747719458079170,302259497161586142177214915,4629977527157014981,4629977526081438150,543192570937799,4630230415368405449,4630230415368274379,4630230415366439373,4630195230994350543,543192569823697,4630195230996185555,20771663609228988823114350293959125,4053730080645267927,551988664091097,4630195230996316635,297423792513778224679109091,551988663501285,551988662976999,4053730080645136873,309521907309106805176222187,309521907741557948292219372,543192570348014,543192568775151,309521317301597208548688368,302267762383909433500451313,199496669594856060234285556,3675247393647804917,246650385541165439238980086,246650385541165439238455799,3675383749734679032,3621327334833537530,4269845698623717883,3621327360335430140,3621327343691907581,3549265342749098495]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 11084816221929193189081871080781764814538524994002782225208261350824407826317390036435160413730960590014161780779585191184965405422114339286474634901289946505954892643599300693763885553299058836877298506833799909190192013925692640362411222465404724017272992129106276048492368556507696908681741171170541353781430566320445462016980935898114040607083795789895959919998953676078930955021836927502892336642891828214818158302601722748796846340147428338539950287747707752296557608212030606982771393585015443339062204941350908755120803414471801727868571489275675537894578898950110239470573392744362998259266086802580192255533603951619738240788002371193683956486095533544205793704578319665715391076250700993487575460505305979925257398922995030104359972724426743836703741526060624101736228238515096439885876698119067964478181365708295601436699787026165575541989547959998317441159083020398020408274463321076906972163217278842853677505950980797347074732911527838719154049458808537682207705475157382947994686929358261565666879173233951397337829791058898986049797222806706511589374853411054942852244262586694333880057890070347374565736696269580531967999937480571357206552323779280232076817876554086814525202558521417705558205953332173915029814085072191132318270576252250268508652655106324351544001036713896428197605066374353438816090561447326294282957556964557220771567957604062180665783290174356830787160962530983007085122113205192440662030037475620936304898577175400882643443450486521173654100426489146000135116683293535150254656910965894426438376751695487119438081903962725674616548290427236630299125403122793041393854918949332654743787547422392891593801373933884196854265223532892410492014655971767728430528026348289425947543520317207080405258861886266773346106057939187212587547740548700797390962289814876753197766536325249508981060016120261175064113516084635222400337279151144728674698533777247480464753457810712859148125619399060746858957737066431168398657589076875050383660475363889500346385448880106494754744933248297608693257480316391843412053309705578916074745909086081776932127122712049856244186982710532373363112630628038432094947425022931274705193315903287128412412556103722359679265925586335411196583987456039533563549171833746773855791390389226002822602855547941332653700749040776663964072139063663109817057350428331781568041222145565016790560901093225212327336437650556945146325457503457861569581772292502702776914452210086886010609314216819376313715119384536263013783202456487549850279281860137494238601064530825153745135416289710053271119075485679768995442657438719719854450314277783621327497098321154151156768626146536791061357515166399660007963403156953759849326708938853767526849851401481219241701685870085935970479282567592193322712595487614302053966451485217912835000618590163913315032555836192148918553286833071474195148590474941231721272192779584731722535300651757114361492113098344436171050395994849918393897194591855884658686644567306851512894143089676331321363529006695366550643599456797032315799928586869140070229215237641080041660040829250619493550238242389356317440613540333338008298029311876423262279721805011698626879027695239086692318789967092442649996567523121561426680259452509074016968690056539395644773727840140769852808325770121506746956836412914404380351577712470381363884190578194711485343909913424356056694864632611779054313924635861551776503833891832888215210396)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3621327360334905856,3549129003307254274,3693384928871465476,3693384937730359813,29074536852686927872522,4269924872050852363,20852743715534617953216578630992399,295012731618479604097106449,4630230413755826707,4630230414831403541,4341991236141728278,4341982445419250200,4341982440048575002,4341982445417284124,4341991242584179229,4341991237754176031,4341991242586014241,4341991242586210851,4341982445419315749,4341982440587412007,295012731510465797989483048,295012731618552189046374953,285340734657738405886181930,3008628865952399917,3008752011254710832,3333031001673384497,3008752024140071476,3008752024139612726,3008763034288734776,3008763019256349242,4197792503169237563,3188915817355166268,3008767426697642557,261155133526665655663477310,3603181003516723775,285334240503047353600983616,285334240394947768404558401,290177175409486956194087492,229723652944902799149253189,309513052187373504032686662,309513052259448694551626311,280497946928765282983101000,280496766157000580476977737,3909313615106949707,137392037979594937616959302094109279056584875229772,290176585041610207894225487,3603317359604122192,4305940475467219537,4305788717898089043,4341995635800752725,4341995641169592919,4341995649759527513,4305718349153911388,4305878894226129501,4305788723266929248,4305788723266798179,4630226043360199268,27747218096864454394469,297423793991231611942421094,295005056800169633320157799,15741011936716975845384022949905001,37044485240390422315626,37044485240386127348331,297423793991231607647453804,28042366006442390667885,222468326815498380091081326,551988126106224,551978998252146,229723652836627264711311988,3981632903651869302,3981632894524867192,464018068882042,4053725682061886076,4053725672934883966,4053730070981460608,3693398124621808258,4017560536474141315,2545494895878692849612030165641,4017487968706708108,295010370147080373776564877,3603181003517248142,4053593724558262928,3332927624226030227,4630116081994842772,4341859285082587798,3332804472480744088,20771673447461848502621154183955098,3332804476238840477,3188895999033885344,3404862071351165603,538792911585957,4413943299880665766,538793985327784,3332927621542068905,227305210361250248761033387,538783247909549,538787542876847,3332804475701969586,3332927621004280501,3332782485469414072,2972595670350054074,3332927621004804795,3332804475702493886,3404994011135886017,3404862069740552900,3404848875601019591,28632319499235529212617,3188895993665176268,4269685154086535885,4269863279802073807,4269685152475923154,2972595670350185173,229723652836662449083400920,3188895999034016474,2972668251002520284,4269645570057323231,4269863273359622881,2972734221700186851,2972595668202570469,2972490115086303976,3188689285479154411,285332469507516692287603436,551988126630638,4269685154088370929,4269863274972070643,4269863279804105461,551983293219575,302266286428166768788062968,4630195229383738106,4630195230459314940,4630177654647833341,163510459875816336738876555599126676223,2720363305428075266,3332927621541675781,543190958162694,3332927624226489097,543181831357195,3332782482248188686,393639659979535,3332804476239758098,3332782485469938453,229722175727949905548034841,393664624542490,2720497445846663964,2720497454437581598,393640733786912,543186126324514,3332804476239364900,297423793883118828311495461,3332995813542216486,2900650249314648871,2720497454436598569,3909478559836291882,538793987556140,538792913158958,4630239227298988847,36159041524852363838256,538792912634673,34977260665727725257522,4053716875229283124,4053716884894991158,4053716884894925624,4053716884892959546,4053716875766154044,4053716875768120126,393668919640895,393640733786944,464016995140417,464046254670658,464046254605123,1399404606646546504401513669888231539950424,464018068947802,464046254801755,4630243625345499996,543186127373149,543190959735647,543190959211360,2972734221700449122,2972734208815154020,2972734221700055910,4017674914942894951,4017648513778926440,33060582938434899657578,33059466045701002937196,42414359405,3909388382434509680,3909566512447046514,3909388382436475763,3909313615106950006,295009779490876475122008951,3621331733416985464,3909566503320175482,310729357425085795874423677,2468265076630242175,2972668251002389377,2972668238117487491,2972668238117618565,2972668251002782599,3657351735416800137,3693384954373358474,3693384954372834187,3585294140304999308,3621331758381482893,4197796888597250959,4197618762344842130,290176585041570624938754965,4197722126369964950,4197618762881713048,4630212847609856921,4197832090420265882,4197796888599217052,4197796888599282590,4197796883767378848,3333057393710482337,3405128181887943586,297429992853889096216691619,287752387290181798286279588,297430878405691025332061093,3188911411792462758,3621195377330111400,3909388381897638825,3909566502781338539,3332927617783055277,3909566512445014959,3909566512446981041,3405128180814594994,4630107283754337203,3333052994590622644,4197618762883679158,3332927621541151673,3332927624225506236,3332927624226423743,4630212839019922368,551988125057985,3332925425202250691,3981492168308999108,229720405705209957886215111,229720405705258337472037834,148890087796595600361562812088629609422,309521907309106805177271247,309513052259184775252427729,229723062036479717364351956,302259497341694917129946070,30507289400954952147174474691396568,2476109800747425248427363681242,34388766627288317182940,295011402660274974500733917,229718044089600968066614240,229718043981523373639615460,302259496729007455714558951,229722176953126935613752297,16949600894359447383902245629159830416675226602,229723652836662457673794540,20771069284356492705409569872200689,37782354875779350479859,24989800474418070210788005243405301,31141076592101200380920,309521021757150937992020987,2416686261008466443715965371391]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 90539246375681695339534535473249686551584336799552078942778943190101808623904317353052694200687103182189839483697935620700289873481012493186590250039272903586783268551449195153691312045789405817107745026503803265265075397155238734311282759469816285563665465492897079966597748677181594815371049095449464087200309340824210533321548390888614308074771774440439229708684110718448826019857351556541300800043312679658544884432104612405637265024039168905641575982145002845021046233612780160690029110819473504275599151080391781026839238726729348101375073352943175164860772153804594418901185230952288824852034192343985546719919967623761636988945323194844735420414926708672707956284304049623814778671726958023380895006072954548680184556881960817875537067784592064540430791963061054559718620745207017066840693499655686836620612638199620675320564956874556043996087207488210361066938907140835737978691921729222873975686656730919208015646970312113930631490120244412661698650404256835627335188002084548412272940112378942883987964817086350910046231483296916056264776301062212004985838001704558530900388115576696373568151493690858518337751361619321203070819506031053436513302995963456201671560024542919120322239708355617241542663510838503629653086985334246669694873282954978649397327741501310348634265211496192443147289975454470294942710552342859532910686828021812989246305702380207362888451554116780560515014821467409313164286021567843440379172299359371080821388503868937450475639126886838668860546224373764499867229537426141071030730270244464580241574234749152283458679607690184251225051034747089763844390357569772924863999274723991725890204650269676733128832875436908472351482975050783708219170573315081703875592450417443949117571005880558106474841895755876104168404382637419527018490880981046755776667375386495350923792968002382417292283811518537410305241306255408513967454740915945224576527479149028165188433553595956310209001830117494922958943647132786746412795744208918440900232348471515970729850622177128701700801542308752211884224173693626509624652158889272338008706837209877186397623877662513934096437777221323895287196359208745693978653621488856194129344925022536007969183298876536544438690983836803088592381168338461797569771371299271116740495488827173045342643248249632093194361579803007721659974942456038498137107570220430600717290405039872159604593841329045273937618218739961173736983970584705755573182657632406782613943322737709528775210613261579153563865186067581104792225023243829321826752674317217781256598834037466313983897790182793957651473772750738287786314254421477320821822785340375263220672954383612254769868301570642722260438682991617155680097782740939438099791559045472170249239628645323278724679419608395404703007264214174442168323765955386279919897691601700554541477671777881981894606982016294906025080775988901177959769170615797775777385212900284825885708996812775702752932906663089155913102898921312543702474549117311703482922666447540180305269275900911197769972344804841963330407309201393737105749157545283923130344493357753768709054938047584939352952686720775554429019350380998114041208893926435678218382954159263613190442080959917959079760533641650507265986169438541291403431295288616041769779281797135725966410094239813196547862610353061560192484751553580656611718051792021397559850386623205738921090650333106783696164514971030872839099284033575848964249114118906687596929949866792477370087488812690845075748262670185285198271420824449851158756583866952458357104598972853146143555098731944804529738776681734052942977361357784185520005369156031500379780002280646584819567003425566697019369208308474256033417039193651665967707866020357979806937561900747687533586247442911719308219401010287408015602462268031450001085310604193608083018198165414874832765267182928444029404158)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3404862071351165953,2535530919975171037148501787655,568753598076139706358793675021176533834311187613598729,16949600934236530676082781610095685839134573579,297429107121780425292923918,2476177507677305785915333559314,3909388382434509844,29074987313809031054357,309521906732505308943041560,229718043369047018457154588,229718044089622958836433952,2476141237542020718676136313890,309521316436785116633449508,37782354875775055512615,37782354875779350479914,1306833180362531979692373342414268229403692,309521316436767524447405102,227304324917462142935254065,37782318842584285463604,19798008888867769306870518056895543,229723062036479717364352057,162184964378315537728825239904514786365,3525934929311697362043001783359,19797721643255554416823441644864578,229719225113589240474911814,2535530914958052987860703396939,34978719988140865668172,170159358381370268552706420794781910096,37045061771507175998545,297427630301395024597435475,229713764318989437295608926,3801394362704544863,62074259797644260015892093118297193617762730231605436919989344,4313904150376666768990970922707520539608880420393633299387560909128802,1034556768372466062919515777812897807123556,8475306867102319053083335859143933260326683749,229723062540843293210854504,261155133526670056931214441,2535603468217977882749517644906,2476175087464789762311795197036,1393962747637560176325302601899714329527407,287758586296978642708415601,309521906732505310017307764,309521021180690185688597623,229710959819300719997764732,2416712857377254680257644807296,7552904353546724987398181754443205344266001710160785884289,14929596688559682801506912696452227,3801394362704413828,280504145485138401050707078,163514516793612871341950770053024269448,32025709556336937321609,267202861029015902468359306,297423793991231611942421643,568764561301113952634344160107736007003504468185498766,2476109802223597368404826997904,15416374519055588330234902820504721,2535603468217977922333815293075,2416730997463645801534766859413,49016269687149064887751075419123262447369268698603699705922711,302259497017237831866270874,163514516952075234504828303810550351006,10884048717306301521517017722195604377315329186,255111390304446878120166565,295012288680532628724139174,295010369786550493846979753,5983431359756332738633074895328752433494792549061008213165,20284499476161636622177381389354160,229723062180555324095415479,309517774661832786191271099,13827855963235447167829853820093166147714368710,35421658194631855850696,11017602711429007552819070316020898409151907017,50222110756450892919459301793822190135558113012868074829694296,3451284596341342083482528254236244448587011892453515961628443634746768,2416744287382799546939723793812,1361287664152759255295745901274572127028635,2436495720376169354037059405216,1263277034962425999964769902309172545766827,3733705746928078047307618731436,30830530399284500837703066202326446,3603242577510581679,126291589216062616503136240227219981745,268414002007379775994021298,265995560072326953523889587,3370358678798032230846784138106744898611301248228932233361723635975608,2198842667266157769249843267001,3603317360409429434,2476109800747425380368759014843,1742368682610666580389324516650974104798655,2436561008569111050928561931712,2436561006207351190410150888897,2436561001483687657650998887874,1137488927470830603736974280037787591385835481043224007,2416681425305836516741895046601,17710874126709763065296,281709234346018479101199825,696981374102783336587683127520878750483923,3763492480381408725489834444246,2476167837747353129880640701911,20284766926823070213097807129495003,295009779274642124650595804,1005789360686440149050305073475118237010150534979798496,268413409549692043239638497,2436534406887480372786665178595,2436495719489068078540102845925,3525939765605271714498201568744,229719371534620325544871401,658847813743574403891619203296090447824363,2139353838155034593885720167916,44597827511739170470575663618161562138696626879814399265752566,49418788931716091377814528154487062387774119613368753116038655]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1783775843094089563932184341001579485836586534570758533568345783395250151724733443007404012968802139620790710672189913531190020702682931876228733596748308353029228641922807199600687246830144892794237203156394147987893215886975282672770431025175715094917160307747081714822882327277954938970053419793385015217180719917927781846600075663961367355155279803560708387940612623391236493250995938967078604576948845232395988759912684628070219235196899235376894373594198984574505020039403771004785956570310759811506546262875053409246844574157620439009404906638531768775636683481217861139590929779175209875263934187626824489451024285736492972540756973612349460037306036596779198574560148526001214995374051245726385384924825361251079235531927945084957470751965699871887641544455364497692599945704949684173479150242839290121148528410029251769465678036135662065222664451300217192248149359910188140943188826986543326531526639424849408158569993335303910273508057325719937818090234726247612721769097658536939915753033156160320283696557899886878414838337627612814337401275687059427852901316434738933225817759569759361413555565336233933735146270999353299045869933867249945624603197485093193818758828900945487474608908758964888726255437317891480846839284793060428916831596966639752734225529254730921325875748104576081162678311825012517487054999583473311212750110175255135742606303517986374687790376884476740312174862535385212682060220261936159682651658759129808377121721045896700936942076868913756158915057066324308137586854737440240404840974292284579876615228657245623523233637206725467331918378891346321960235387322268290041362268539234561271631585924184921353988121320210889381001765001941746127068263603423520023007476892476443240012028210719298003475372601068236645090854164304515205577883186174725012477105691048281190768117062550767303186551521575362101710775668854581843855613643880315128967075060431372043196344249212026077458253035187133473463960625248901533081097620261379653535218917877307534719645983094982642053311700622553494510611936670337743898334562024211688222976647768893129812003200947596709887312339852647320574326511241311602948185473194781540200302737877702749278786296212949556965650159005199121471811935025144684071954233422413575840551152535644239507472031063070003276439397170101604553031133885408787524441942756318598514077489382635502066447309194124743867582811011133747200313584102744032816602285084374046973234622645462800782929905344516225157634066841775688800004457128734126635203791257582688885089712631301434380696479980195114126910649881960874433866133194312068826735056882869071890185655735203753619096733375197959349629901243044092435084793930865883921729572916795843505397333404915047690612619889554482933170682697418689764618239950017318969834139142106761953040395177464060376216847438093450098812031167753038712747034550918074618298957570620105056119403264959440710337901152466352226859097693919522474930876746312414786195419953702605832625095999063984243252365701371061873611461492362443256552881309030272081133958030311380770965588169920954998598394077880276800560434354033233499017320099301849706044581650547879494439465493287801342)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [31878676196247619716608,229722176664830570510566913,5983431359754726970636593839635185035407373664519923189253,4313904142341486146129787107363799385097802711497302210886227068896780,143572851354316145296964711159952066110,401543290096817998904184750834551802587917899838605808591694644811,163510459935306366953174599948062443092,2436534410724475250495827166895,2014626477132469098090548464515938180679344,4129922732009881355036944910092,696981374102832845722641212280020828735245,1881896156216825645969767548690,1208826539342597481766718036113398109488930,28041321072349977298724,249914254756056245860970384532396361522,11463808174854323509157002088931780118893742047,3763492480381300652298286811105,7847305094166175437166934367721691134232312930348850300901,1725642299276078537165395734785100274737355424349828884956582012471295]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2870074969366139109011739755460223181788734162074554125367981063702939683447862132922999687240175305967945379101242273869474098232960946704799551477065125999641174986236334149599842714960848407407493079296203618431496011644749854589451911589216808186596859700847592168045491431655479755342400571849653474678821158287934669860105826554814621348956943698673601799791630319784511174871655975891838470608514662482309536154979828358353406688762629356398406226447010044401295011126047978082772343701178146458387534848814660125656083962940170673059993314940716331569930215284642324447503289600292352420062410979963168731560628546058265988067986073050916856836064105417883883438985465702822369087118255370302211484345717689650278055886939109781085624633366017580882430073124013500342459437619498356209339027084756115847006664248786301673921003254390854866842597065454980441172140116785404046219014622520063954292399581202467456954820644009191382002208351383804266608110214640104621923863476656573070305757575045194870459038800249136411070648114815161135858706834708991038713861465756687145798347172257977720669715867796339794761048698187030322507866319162968431370622589062035433309301745276370169409230152124707879849766110442238673494149581686696567036444159384179822970246961244520623697647921973465828263776234510023115434870410354618797096614946618048373278242500905362051669241440833664921718987649139262288131077168560739025772376241034921260676392837185037452321952943359145776005482947595298625116489408094765310939912174400944013673940831858633573700739091355123241940760928085993174612210303827459913072795278965503664972111738979418758771697669940953987004639816317228304491835564377931492009040343236556365720404099245304972702971306759072479944115076394945961882390168617605223096748859064607897348480236415997195568723951081406786917935209638253971787295939921918403395790440674685688112697851532024898691738624223562007379738243015113834289383092759822477229431335299028459112818040188730205527857259179891393697246878300337866640809068652240386900314876473297020207620898662028732632226886281698057589342088074511128219455198977479284151362866655499555413192265938803569647404843584409152237597060150677955144422183113202692882138632778065259713423275655242147153072044417610315760676436768778197043356349613985099210773670488656919647721251336489931902204980640714670587372101953976010427617070683712391488822096195332494739433705333518696440875372366178667673375454662278723083987116250238374730986647327603125594425867895181833545521634495090486458808232739363141735671706252693984818025257719640706663964410010503025348257242871880796770011832539621136191205088920627079233270733998199654047947914428618966890994465030069620386575497838619420162438735616784519402140089203678893794928246201563710136507415368250012384606094192810029108891982)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [696981374021406102911221369877220146759687,2198847496917679060544667863123,3763492480381300652289695860820,295010370147042990381221973,1125516303649335386193019708279028689604110037181745328,2436534410724421066549924415666,3733781919438559667073520126136,2436562216904274523253745469626,2436534406887480372791229106364,18012919142322848644386268525578429,93911516568406619809874348636978085926069785774312,78433863403456934176259075675624458549,115168037174,5983569022977292408959065474598891323562458306596987095399,31141526850896518728040,769323143728446933800576702837768636265599671875848676,81122975882820742438744842039577964229189786421739,4583717551119922013173420222034510652563243127231463209957604075391476,9902707016945891212864453712127305926802360822,696982703330828641519584434439292543715839]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 845848365869820325946449012187501222622792486172771455231876517057065062926816277658635791482298665746743426149351140731274194213225809316804900544131165090270681001275880927331410715140971059431884600945034558441412192018764076253722629318261772188750450493677726840014010142713125874053985738810828352040184909322426279657865054049335440345753599410431280712383603693671741893298979001003463011697642292069952462315694913345466755913272767850839442455816752971458351594408580521719092333485558017060904222246410184423074157280567756087343881997077383751030801666677042435532429956316828385796199966136577478693921280944092723774200344221513635315999599969216621663974818000663449764754989194577507401794451849223415916791578926947064566964009502811747600067565375237780584306902447224115525614472654846935173126297050910695845654560777086027401694764560081031261611507670898649352892425851082749375068346998720624275784071033330434010082160515989906955912044887267298003940462748039336551857209353510381619005230350420402568554762530077875859431159972773110613055217007751517800196981622208186232589047925808124864588821237498514773819362596822265799387782627113217571294256015773555089749198345522279628524277799986954528805642101389279822826797719261253476999329846055981762763272614287616127703118722421329808280077877223033743452997454903271423246143870732353852671151376061739014503545324419201942059651667502852130981006880326844933521984256507183106984709003103357126076941759070841368150654212111466238263355292345232721415841526008185005218480974062995441646599824907010835344142521539266484249234647830878425564908892195143399136995129831392281382475192495024159004543133992548635204290486522656701049394073847886035358228072257411462166421056483340442874503608987849308703040813001029647800616335974186242694175772785040476021011553124577714168162393488324597721834760333483985966287747083609288316826994890195969469778292876310923363572943151562087075132114203568299857450389817837925566152221606564793916606587870102440630404565238989685658703175679415108714140198848468901577616565609407583228005502348252017351988488335185021725171258277091394279469524064611489520231129425125514938611999808461141608986281687570383873435988914453614171582749502541271756604549293406359472971775844754775439095790040424020058648470029635221538756398446365483570826566974855977518507010259423441903971960991236792786220501128137466127723674634552754245182452173439638707184011966434110502603166464592559679314061940787441067119640874490492002493596326768188494444605663095692679985388967612759411545724915981543426522823041434731629003685726761784042201433009295082963582278050476047713966556856793001399620842994783204410486636835316248184783275744814845024413625062199577515265924811308704994785886070055576357574473085520018877032657317529231166543652)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [302263924560206647998695937,2436457025451485512928756681305,927968051762046518825544611312100973184228161343801948,30830530399284500837703066202327647,13827104533359080702827835054973967748399975040,510168282777976669737678575592614057744405408187876824057100651140,31141527145600532695721,2198847505330727555587858123452,2426592200061399793344328714973,32470161110855148260097,1197937504413057736552367654319810304297735,17120235596810344966567393003064075,268414001088504703246748441,36159041533649530735405,10385792185695836269889766020139827,252563705030938630862823896467777964852,166168915867436953552791589935794539391,523473735339212687660436352,455773889440793453876890497,11463808174854323657724315094108825726701456263,295010370146974805091044232,11463808174854323509157002089400167674279807888,76740364944891704875199877772013595594881570566053606526208926,2436495710929778837135500790688,35339853180456428622709626491291470795989673445435202112405613662527703983,2519925376041892609440585270699647846399499836787422266152348098357785743756020669,3464723427641904631783063036087952435188785708204202201836905915403263]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1799001611979620577831905746019247475028627586047970664091627376905750036744471468061453930715243524202625098378424843489558639210391366036298945673605597085878955138369828843165828680318621218191957511309840487485710351970307459541185107888995780404906379670704801619936576961455394338576501665062360957518591594884298688195981034409892753342083716298694598123829981247860543524789472931456965064946962332916740214297561468571077194086780650876714927908929936288886336677507747182327862999265658018600922352863275786476398241023513249946849721794224017578766025034922771985788196570058028117638948957963759972646851721246559623220246582107214417604885253399521940275669361504733183662751453684002127879585305999017116799386834724173440816076552639999445370654640015408210137194295128520675959154484626517042741534903469276583949758666530429519784737959220405385884584206592479770706875256226460461503738362304738810280254805615285607172595617222771973405797919836788420875346512692298876416673292250411231887829658480619809487186764973127451696393704039257342291050066601823045038706189279254520619899506024043731343579758007598167371167115551794556740656495631549605044349678800314929753963175344121712743837142609598782971043408466594434756599920618223651141628077171539972320598244133726578591808858524990545232833088248669193024276233413581563826222775286585193295148875330063891974525929914988002116649548199178155763309509951518293230364807547737627633865140635685185246596675921409443403762549425496464263474391875841874124470029978481456155696437832136577814666415156497716373740546052973411031829021398908493499150927505784888234020196589250132068078622513300148195223189021864657886767001575091144980849328348821713233521731889404066169540241621853820750024254970227131238238938758461947883457200569074049967339020163703659776056703218590633569051599305383272811945460960664278735118221278081596366654384418567535391756754382513459196440391988658499900473756043197361245193878983439941624097198721947051506681899000378626129533340742518800989969213381234772766175092873301952065022641208998366434358843988884200940560450354386288797970407050366414415787750556366236915245655568004318864497032317929908386005021309819225981398743579450699091731094479903559336003923230613433475895006379193023954298128402504781908576665484750302449563886894955767490445832926583583397943585857365285847228100325409508848558152894228179670034555452946121085314056409842633168400011174912201615657637509095839154731766345688322076208610941928603889748788222321018082330539891380929826626332833620336007465778599916748564825988003658812277251642639919292898837009984143272524558896090620671065836118802499295133827754746720082370813590173384240811852529207257478440759784523450167487682016455828589813595428902343785497246526821376813952154807827052800750606966994568630)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2992916129224249164732432294447778452693486787128700111588091711376463,1399390646344521912738891856559049284701308,921981742036880834194885165482206610022229408094964864,37782823236945384197249,3675370541366037637,2179035618962503090717745663115,37782823377703542738061,20771663543941534219578954991094930,37783453952021460962465,10299043573502818909166660729538030551085556892642722106611,15433150248773234081083427085327572213164854544,111412497681,10299043573502818713148730855339093197919212862381073812816,10036369896107315277694614642618870976926895441,2436534410725159797631402855805,20284608451153164012571522609532302,2816267174888389216465656635036584783532178044363202745562693566320713776583593412,84369764954135090898114403166937851483401920027851249568108031]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1589028718482552405679469807374485693926603398178334359854961754412145488758758673003768902238300390798996989192438831613104867550031500243943169042987703754893227432155278374299571452015768670515812764329309952310960726951845417103214741008050444767957817002419853357018236871388261055043095386441285287679693045886642350249174302559673881205648346718317909397371312269248391330956464446619753277285177228867394848402722013976649874247950612512847093503646928847734555053853990577049034619276339924845505212907475216975138121486752286638997992941818404031737462429109952020562593626053893293707948894200164407017949829157559216744117918009653301925432886587050437275989080443964337437216977534568952686747065208053322866204353345495773614234926987570599073173779562132177968881274692518484086780788959572219427483890239979946123296460168713692552390371334816613361016718599480820414571109039064286992626893229351256738997130088243029392315271869814268238416578553504754295944338257035103720337039460311104706345456222562551213127130513536580195089707503180370092683575576650092603549807010916624871616905078131900996579312152168496576845037936049716411663146298577385728890363475238649715678356821493311294113209110936311788199120148551129005397671017921292098840844874498399082118901697635107241160621891549354618367638581369473033303835945116383385288279382262686158823528837830143831932936978173442748490044957701735579525867320790157989261476489097153943199548777323010217399680961728442325351754323292552939095792661047776216988450410796894475544423282731669986264482350680666248894598605296882955906306386312043316294900621970934299090950729385617894411172125163524298034020423379697241232031361332841267523116459476705040038009822423369444592085387800228005171722421408800186172591423217641288425462104605099133702204132350625009976176730278602490474815940605369417621116983994683697073708600276447811596017474014587755051823320885010870820459348008081114635747753995505411474436978153956078631683594568040332032227052272460284220347327574847849536565508704083331822735410268108986889001639436040104092501845627250614901473427011594090589245746680636589712347776857217864680166296725166664774058798643922092423000545015415429483176399058381497286852913990223124986880555543184260686253081184290260185844002615326034831990867631694759082355612321274026190203905765403891420157474345762152192802588778407024819227518215925165032361925066789080254219311247126145984056467778831922329541277214577639284621465333756681487434846314228613083676003452980643820643212077942474512946868818738990915974489580045158741783296723887096776060226750543950748151742744239902261076950480616120627724433858922319654076703409944909516836963856068548151218819794814664898639723792175378071485582284232593789023966624077211050201311269809110773229673792068)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1257207467468605799944913434489635400136607263185882633,2198847501493588624271323516426,153467708289640913645534963635245654239060838764043,35420937537307482050060,3535696996449567440354935983658,25962128096456232308585561372675772,49016269699123879133041198988923370556953253545687271171084113,280458814969972988274807475590977109656446172084447403113908302126632674447198,24989760928043004729057394794876853,272040925490715853989793718,10036369896107153018417785429255479398916607982,2282725271742366503759492524153076989213194487145443037055700068847217598347759615]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 242814652157309609546320479054763277670293821162818606431006817702159931744893599607264995904543585834102582164766641911110869924024334409490324404256403745782659590196087938666999758016768605580003341997866523018067341151930827844697882564395586699085354879007024908151009328679345267425116511478944778150067690731994095637794784964837053440945206825482936208308849696162967971833076012668126641872276611810946594295002845062572954867436023394515445459846365672889080042776798434029867142947144318141707292238977834061237924264735052316297907387024170769855908754635573796385114591698708819625488485056706880485449800444337566142597597167231112700815842406321899875952175771545545177939079249783955797734886751380891782459996967312987879656160184657044711709023147192540331912483238588048785343412327279164726488268184107113786662733059088812414052293919196059519094441731236486440396788886188395932845406754989871098528223545193275828044469482558604445044755449821092392712555374344253183339010007946184383661934412729443737828024919375331174216642541713214080901907201147741610302714250164927333049756494596960283555566385641054298320166552220051471052468446647629230640432542184317210619646005220644475996791225449291223457850608146200795644870774592815704369306760255729304077732214965081644938283665968983655780509474045333223202914972340490993019897531034884469568612402166936343557784759101771340648922562584492961731437066703971286731891031959553212969392122466930445341576200283750793890670388179906597641871962276236774527698268825827778547421226473639147410206637826556237885758756957001691568545333016668762171979781957365193152621645332809073696597139979231319716042308675273975720277498362377510699894499029161580154858586733865149857400238720047947923316006794873002313305190370357664003368468141562721810113314013543003953374482583719512854073650520559913938986420059773930498089533631026074198029740643015079634525154845929491006349425303904493850468701486036967525160538434249619420295456014373525998067038321090783722485478636504175399190358518364447904442512019218083569422075096261178535691247292098016226723548167485225131470729207442926121083654140456820136408694840137950808949311459651057085228953187746512417307508309867033494177878761159998769071920365309789116650858252622661841646996236209921041904299249539647205825758873100978885135811723406290924287118134896884208102264108902961269311184209007429773644096537933884429802305016972847417079321081518263596212729880150348450380868749090320667285167460120815893004330971334536810896798090448302498116428803989006521514987669265243228859202850094982987495024920880053358287841329988244063660879882786863532378096711109803304096613275030530012755091360943958635622193064451395249355135392504837196565567336400952702272)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2198835402051006174304541560956,3060342529211794655077980983432,4090308651047897095818109210805,5517648507996687411239044386560535686044263599885786206482,272041074794264021135151428,229722176736945350964367686,10036369896107152879753992738361478189325144517,170161468217475607461584790270959768007,739391590195850138382536585467796760647251416262300125,163513056400674890975383109014775583200,91354825508645648797527482381847883878072331457013,44597827511739170559887539422240446089459089607377673817870839,302939000377648757567278201600922973575248039982627348036593387396307031398587085134018377421762195627619038861906431]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 35849542767801313510221506602827742126090168137279677528248157314453457895209036395870306542190575946592566814225818439565576106338636531497376749218010249303468208506541313125193198977160339606422030246900339523755978066342089002605006026692243456750654614771517755821480789613643891198178971089876640516730760792061328567263388275586363236788055218642952566088417925300499093434949207775569794527547417852864842728903063321504005197281616947377727067803487951251145639421417217693144795460597491462242613691565674973641384743750330199933867977432935497291738532552285474261925379534537509330538323786243685102850489023373424657060994750307533433690542253279900037229504100173013454987248892516871427422578537113469835954409706412990946871161505971208411553524516759565476003002976684614741629382299222481885569063088703105158802605811502276411396518759756718580763329116094045283714115356617893825501875957779601967481539298630314338797313755447371357839716159942194721160332185700633480738023911107826754892285805816772303924418441654777245353521578484752788483082585694845453672903910002641137109032935866032956783150593358924196677587924580800162494434951872294416790695659778009485297557383939857352685329537617267794421004225215836597341268092316960010604032822562606200792074368767019867842574429995970991501323029945516329401979001668648459931348285471251028599181278292762545449489597133533443519757996029596086825202332519351531966852389117061513522672574187972458131946444588227830373766977794789451869410597011394250549436905234505758071288594280367813665192408094118536732861127713990673766513773462850506258458718961206616345989436740521174870920293640801799328326202526210077941675765699608614183684825460255017914790568345759890725127105263780872416301210804083667151019852119497660257161253016396561199544705222235361896028562837952062273062889561368028848035507598400768164756317135898237573375399656238750028699113498304759912338145119986801103488440317730327830940415154963181331639666423270635902639253665945522336330071948263047137635465490017668081847850045436305428665622180771310527089220748012631490874823957247213747477735861409276164738195386501975106601642343343742150903229528416823744037630182701891291323593397893109049732469384885816581456729998391581688002668821138422346130262250783633121403112090836089451033015958756452113835167152167058952436970930880809913400541625281216277437323346850869012303008949837330809211188984539121158564506813145178390958323155317275344997136520923166091511564032992248084920026016575117006597661675903106957362333166436538439990789006843067002912009815119442105106335482322349489637487022866524299644063871604868226077439011474430705073798261457459992032359708119726514124584142674014798935756409729144013327726479835574160903747252036715560570994984)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1328595298188538749766103072198950656954928,33205760817673542586930,9817587571284296297120094225224246,2416674169685748170642470752823,1225142809583392685516844816694510206505528,2535569613867810075644411990586,24989077562165678022353925388423740,696981374102832883206425746529584380891709,19797929541008758921864254892298817,2416681425306701300229326787138,3733769819996553682239638688323,10201218300473376920909326763647431034658673347777375392326,82219102056347153925925669971110230423729576268360,11151597742074894983260416609706959661582701131,84416120086063570990229068343508226726,3525804365470518820070296277835,297429992853818712708567916,9367540713824520818099693546549743730491072566711944958831,39847255166376565756873,27260796579135541762663286320321482,152334099139443677098628044,1225142809583214407642896790528901889577934,23319477073014783136719,126290453282272892108191535454583968723,6032575978230550073772417034975722405899640834708615386072,82217942188911125618940498268365572389808706081755,1225142809583412492557473382778908592493532,30506398122813768730704140189881311,736398434842596442558455007662436054645710404004533218,33207003811178750890980,309521316905196859664520165,748358267090504727222439714501073431575507910286693355,51428049992275421893732765670570709269328018095792663919645689,766337663667672660141102221499118522976291149939627007]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 105453190845894695416309637263227034064626357713311730160660639740481401705322653962454440940482908325139475125356189469192418310984701429292035132711297465892794356975757451965343525246955040234487975824675237145213240765683590612158210342446800132947859861761577811107224434651187748880451055783028976239488464792669959642425271570635780424955550839119295865586469202892313442665566527970176292744206385906398320145137065723239879733920866906632224283499861322468860882882498681444050253723888822205497661492643034837039885745740085189713417242260151827357621941263807933684966730400278914098868034751379874015491005130136325418177581377556414000522216348368315848208514514870131140597629700295929439785090467951311483181736720519845970246690707105591835430090900580634906479379774504556307247687701200075154219423310295230096928918851068590821614563279715780940690259277857435124340855594452608844366030642587452940913206014048909017302227393934658491633638901235825104928604197989652502558120774408313747219903630580998300049446530778461663673910799459279443356589039749659420407239086219229136970167032122958753654595492699048860321556844298932117151601849892200128125787517882166637919852825961075460954600791033727260702656231131498247168507830280470556590536369344040974683597596730299337039935635370165887125661353201711327840176166183202174709281314325499551680103119856420916234008093226280437453949918095770569101381909604955779429028945383376773259710248031346647370448989233855831744087143639875501832496346536709673498347611372209455565273564510640672875621946123668698752137231911243918943979660247332085442629724776287847954837543972649655195282192790652533943988727668322442302330584857934516700390341274882507414966571209753254021283490334117024928829758251065913777922386315730691522089819662769046743506966721146012120917925706124577179374881287146386910158761529044397702446389196280371599017496256804124157078754998123883008166171556518844904585726607465818193826637597472018247980818929830862822530747042849918569644777284905476156186813827594430788900958171573427998719368060697060615423460172636278479095477866683616349396877116182571000298647559174520719314096427151745563809870166761423552542271410190785954373418444435199714414249740241389664297616235314692228567126685562287304115749673230256692319948342619356777536702146913194474840000559593478720468962647890380114023062474523716888318667962880969453118837663650460765079196716861943483027626218483446546442715157206624697107728810932549663282104656144061196391538796426690384929056629885005064503217597031292777464038039151899698408861543112476865067280461667004273063845257564041343045702024379360476026125921577517626558914421861455486423964299797414652930754903803679944338810872957697241531679330029422946561258608040578863704443045591303243485329910900253346510296606471089702478184106200248381271966768669137172787687551892341547205413357410599048)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [19797929663118384279347273222738990,459410555597603895490008111,957922261156701426131118185571023944499441613318968373,20771069330304235193670305037636662,309513050025386169696146489,30506398122813768730704140727702587,309516889110017669915694204,658573108171346344691575324174526254298072066079118521,10304702164986902995967419068765378,33502890555191722136773,15416453692805814288304268227958094,5983431358294563492359789609647369172159237749067003909512,1822462948467096125061457401227,149553565622950977495470799618399196572,309521316905056104458376606,24990355139255811107475573187597730,3773396000105323967916474652068,288955556824775949546182053,37782246776193080776102,3070244840600149985260215162279,50219952808150139804999263729712057922800231385044834094732741,5419472999619953610088790606967174825582763863118766331345,37782354875779351008722,38168407862802321689735746535353646471279959503107312023688675,25377750339908072215227973262259431436283139988722917172955712335309410924638998681087]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 119981020274295618442158977826772729223269385324578007620976938295141760768466794072086824194551173951102376897003158646530443301965811935740462551024220542029225838509258444868518170152060591290357936245155155769509579108711109870032353663189827446446195529273742809330450339961656757484395759236486198231474430566640467446681943208586099312062647003586397560440328479006766015953218601709911970527329113269058289598951020226173673676317270773752358881692771948360965335977174544585019148482075729107165885148758450034561846692634697045331921484296720764100207174060018954040952073203699403099313991993999015465993165782977157238154471119040525466632112761418621698170166423425184027121149531232061988909136255056559047626166975255236081840504701983383268577261083136440742537186836867046401160673457369064730249632898516951571309270889513112066325575957093010751900214123552968459977102609375805132627927043147513917447306903881949932672601169555560168266542551024784380136842471086607239898315437309659429604319956381558399207573361702928566061519704138183105689693292794785775321482614069297020588659449585233682031685946986746301521144974410172395130099390863833798572705170265828979278135553754633593662964850343286126084066565712873356310011973807334102751065545054589990079671181652242933227566522480769563123717792377346912769059237651819821543072029429799748015164275104571928392598717975912459854452057944559783906431354025901234601089188282913490157681456935995097231055163632463515752765879943058294081568640708272035951107233736107138322652533554350921586805308509239547283239513179761837946958769817011084104367873869079440915699490662869116102251047111478618454523548288193135143573816529967602644902251527432789151067897369190685439441783348666664373797091493435234110093767108820533679922631533680078628875394834990863473630294905273908999760348839276374608249516945402919744096385034492696851090676699000851170649829613080921753001361942205291549342826322798007193256576192728488587835218736672175930211331034700623676940793050284145915961882451178419462058784901586045711465816530014965086599186316200558769252998830565367008186640335780318258224002984544417085601496101336778966796143580392849480717572476447988247554841772956060358920008794734540446724893235646131979086570894505700283005902566250169957025102223601051977708354924231702241870541943929435389877596868380745658541401842344944594271261687476333705486352251279333788493116816031488515734588882663141547287430593702538578001957795761002690412969344674135768474841387466137640649742260468574567019699358134568594064544848410488572187418421493785474395703354338134495164176221799445788840343563716752552386525505143238608153652000032883826731423144404640278995085458374988656623735418471403211193299163007916120112875464798746746523784330967944466011302082955702172365008272693496046996150687952)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2535592586410618467304263210547,46161441005829058380649390528010778879724420170344007986827965630203450941,2561499381453858895623402562157096571169804288270081036664765923776091,5885489336133439679652294828794190397774049269474596410979,2561438493567001124891339500777957722928595327358572477584002339755631,171895227509152753378474192397977367300006333793668137161718675612058920965759,163513056143124121159578590861119477376,163510459608427337900207176386997933697,661556762648920118419041822139547708201020973479024303,2476167837745191388865363334832,50222600969423856611624452290571692315461348326704903156455101,171895227522632726912990327613646221951478562228663753598615994430804569544388,295005056259517751550957254,85080734143412217483360249268320098005,31141076592100663514849,16771194958691391695587539958399477018539120354,8475159843187547049398769823174603492196931300,2535530923518062814002314630913,5983431358293225333305690921431500203576642473184338040598,5983431358293225333305690921431500202691126700052241635095,363694675575867302050733145146591747446009710229376907981978621725,229708598239742521187784478,8475089045842627989544215315391403684453603127,85080734143412213646149181190763697977,14929319335589664616330482062481236,19959772941321579456357981559215957,1881891328335020603547405014871,39315717586193726538425520626289321986126730072271494323034476067106510690,769332280611831998551412647743728927135714664342378341,20852614950425801941496534542276466,4659229476901371981632865033628875931273046868027786581898,295012731510395413407618955,5419472986099859142861473881678516867956951406606656919439,363694675575867302050733145146591666316373714360066411555057489828,24647570445781389563813,229723060883421873315272617,363694675575867302050733145146591666316373714360066387365533112263,2297877869818151944528931215306,421295772536849506639637276173075573399226960043808246654833547217,5983569058057747769727101967263168380690091967366430480347,199946134070675987798784747666337497339806281341423094676484447082403441956839,1263089634161852629244183726037397518553101374644374155821675322269837075968038934766120785912,510154827467331423356501431593184297843999717589175064333076060159]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 69048371579926132555484382802251107876809705837217280659181042009919122451976507681191796357066076878797439110438405538217885397290331148087514514676282964165056250561514394739382994912680001893357829105558552397951195498561675451631061378217163637395713563742929751913440443858228216913958798598856914974831371096862047467021682591907684972475672071858367608820314996263231128140290602399987068303912446178659957991227808224004710167147069023054891368258563034711340513155360736770895850242592080115182902793182638482864923367108133393418090654130836564396149713194334489146160373996114997849058796395530208204099416129418068158909682995109520641198033347780086818351303427120465227277577840650325223060583664363692603539920034266741291596880332242659722437685049502796643955502508231781829807254628230981943317343957115515671941806376733327971187045934684008303740917425443691869544301969269554920011013082582825767539894470824076679853148862407767763508279090737056954289116636020569245932736566476202339686399315565502012237841162257092641705547525456896676971827109306645863715399461234785533738387061537548439853868535384412408934614971248409579481145204889642891469941630067157759999247388064917795031786511988609276258695842409808765946881630538745643257308774541242227224515009102672520676396574909073123388776639399348917387623766804044268708147717041990154148794389472838318734518183537112407218939309427300087623809068613917094468750953036610462457507269162078112648005480677442344186199088845919132180095036659133670145355101488258040923977785415842910459665877284828985403246460171124375317890792402626837093664867415585000832991789133268681388754353007743234474900043023521725379677495567975187041698078544983899809702175272106666303286468557095218457816774389799404751568119430280844573838734454147712245501301217052621506236716219926171233240812078819271480427131918091918911907167633342704163890814602445606296194425232758604562273114876094839513674067274532821771139405705070064680133020804573565189872889801687702648115607847157866735459470996601365154813654014980894766764101631178006344943960166166794844236875025697874829475847352131294854156486657344650338814424822205542298538861456839005022221845302365868152455013146030164325526993408402702387835770358573551159100864928649116583393927775021232838557263930032069614288521445228402374325306285350066984574276374052785704658556918494179141588607942146871535453705293323084551062646034346471011373842539337524745737548223016376796842250004831358263029727462637164467556950442349192665805089517981633813356315113720337425107723311253169926683962685663519126552866525704056449956933721604549064512378561163054919875021688436978938619311384894043802287669967698000152417181127388118240643702705457739659092177673208244245379000157069674668187985408647523457905135139405537825978041662004448574249059544038188941122282171873757564)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [20771663611648906497642487428896875,5397411960608316209544642996008855171534313629,5709671415985549354707040990286425612628940961,28383351284015606549492519280758085298394131649005931936849581767937120421,3525804365470518820072444057856,661556760998517961775082260947084578608026288846199206,661556760998517961775082260947084578607969113972988329,162181231939498490639283175493399763376,1176142151667682206936470973597905098398138,229723062540966451398531516,340178577043305379057423611111465415028105733249861619375864713325060343749068,222464192907110905883679182,4659337238898526410376211961390314951180258298687315171791,1531972415402120057819508215484459136007650066951742015058335007460982464490676408462504384985,12550374327011695474685121293756568260372620996070242150467819294497357529039265353921768440224230,2426592200061886076538619451880,3451274714676558929040718500135811982634459807306379863028168200575471,220754734082269052568861333574799719515566491174984608301254875184160249240048,1450496943498913661962181736716802502013160505061506038080166860505052052122243381698264586751]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 51540931481138788403182207205470856695871394344920817796645913213550634866005219776975746395945853911609348220205644155166175565046582561535579032807979027747600531963614861027370826219138881337491350954703951713182473155897273888686105185333877528678685866708246652822293949267816178577514132580554107369720970186996752052133073540618620927408995891875223078362818384975577480514345100850917647195427114162092208951308254508046338828312893876364040356552600123320639967441297906154132676468110881764897088784527332141760340226407259340726867487960884793779647936455864028333585058694335037436620648255749352726651979574795479496415251624658813444243272419009160821409081147148630166458431216250160943951506522712619562892563574381899741120892231496777544287370980731351876654913060902513660185705651571353840192370251401665826691022360209744274458407511408502113702607566743905112985890750137495340644994473434376849224545309339027924447234013480050074376404881370022865837530487194414239463583622346893291347212799998675142818045566412473473172425922006007096958261295289388296378565197621618226198824808766271787019909228100924205792163814906753759540724698235145678922322950742771281306871701174483287360222252664839461753812898780383188427102907530926120318451666378063660901654119394904167877305472975655559910478012186018511041432955046456225644688009404635007406351795309611609058195045668049844607890994579586506908929494358050071641964878259930582889951069459562882987925401225111664828386578454362813170987050393055433244959382457247851674455795152994272063338544908228672810819119669449287633288188341619330627579239039083789761113670377258135816534991980243756593990066246924471939225681157068249699813407151449072540919073833093970661399998475556528792242310072077118969091154115074779399468380278452897244877939284010022232816776114078235135428611079601331860883101870391443808865217014982210483696173251198712661256879230194229080574332075728376083346994145497926118122164863232904477462044389749150829891440595802659966181672798011830383885667276978044548046363023120174945686762772643573682005188618684640797592806112868367741487521362297278430605911983747986769112192335085382373331786030599378368317830840592747076693353419354654812255344801087709391706656394205787288295710030877673117142179795151563834893992270395303227707957574141761157280181578442308953163916625077245038332155863812157100103776012469766688607663471022430473238062130052830590511422034989481416237838573878864317719451557553123847462660088594776205588071987809790958750398436541459213392705654441723333129188285404539760131833796547040400784383356977431482436450382052433213255933003379955690899133745701041891067657219036242479973378674184682894838064755700118746553012616055118719231167314871907205873773033687613737565494195624545781)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [166173459562975708271173596099074939474,80756440551576899630747346307017160474605604756076,295010368921859365391850177,568753598076139706358793675023594681071856166930144048,2535530924109403459470811224883,114094824244,3733752895034952956850417589046,166172323431078098971824816510219344700,1361292980740095095535101652621376889772862,85080409565415667355714291141016509287,1881884064154129832964378745760,5983569050748856653727429082722093723906786393305251765178,84416120135572709342965149794418219967,568753598343830324485239407652349513833170673991605188,91354780874484156827269689073189273003585742592996,568753598076139706358793873098836965213113639439883261,437658513038334,1851306232649245003940206353034801203272703]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 36767236839817605305620483110286825267612679495643443305990632308456972068691028984466513812651673234343811855376738945154730706434034232762786190754971125317348724140040403997343512831833611091565636571828455303774555528551000722052071048491172346578370116237633036443619641090802699763381789636315684741147430379829148471999895514136561703010618909459256756852672552295155063186125107273241169058444833532574823747205449785530913277807100136844003280625258975907667901995684749405133936393932044224216337933305871748466834562529896943523145106398285493207872291121394236722601310929846876135164288996073580496854516548825189563722710262663631623591055474318800842718362912976439072513337960032381766583344020099592373930301238459698833478217376507238061320547560287206446797560051652455275063157431733621899438890977593634103775449192484672421468333002914300023671713815474378026866950680728586203437826711896488491944923980312861712006908748777861360274495817664353011655213163148071211230991383198133163184802996132906985379759837059390423770669768837083017930438111020717973457870395018893994117145343550169654103189573518617808815264625322917135900535324475500726618541522787769974404732218704762983167398999569393919625661834754861136919068418325807513159711060265572096076387056053154414524661345634236358002243885505656399501922283406128186326794727564222984282405066391254259898929385269739260530702723201926939865767170454366075708016355668280574470767644182136033014988184562648844157398507503284944878682452906014929396814253915075500537328365737241358831832688434109430370904469056915878223125395414924256734879849198251041967241356936574796861422070681915136267878983139257682392088743996583894542612455820187082459854833102009416371425671514532528816106377028656546488612900246691423133027402621575784991614124774434013305086099532883686076995800771266631965070737056453961727988348207336415820846055937339602465115512350556928380450000452554580365699714492976480090891033245242129689770361062189487168205441796122210084970290926413278675858517934706521769059350304524777067577859345144940245821005473104521863323402255261991477159264897678053055078278736733611728848894633370286330925983004024649475130773488749813569501325489502622208318699133812216858718126635590837457816343383127773562912235710670072666399321187657668019600980956194566403916903229072267902635362452719644329227354081884999621526679749868630544619526207672348406159692600976078723330314788369131359408566168230758202535772496561392435033309181791000439443828077786513234956294775068699059119152673297419855483346804846169427631447720316214252512165256946194281797735963251044920041329139693697366288410564665117237452651870896855192433245023385441326781720829516198985517153374920576912147423289051731139951546168638797346443880506935652613405167995294573649645462165443302229541457949)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2535562356475411121396685495316,1339498958034229636611298579079385974594581,2535530923518801615474279865392,696978715322273223973710376501420252355673,2535530924109403459474570304613,285340733216375397418687651,2079954478262291212853502106805,229723651539590572028943545,296214868171344270060182811,2476177510334213595597859085612,20983304140946377772431059232483397374342240408925159408051205636369308977,309513052187263525489171775,3773381491076774974134491962707,20284826350367532187106053782134167,11151712090245868227358754838207489259605384651,1034556768129077147675695732725530791697873,49017495779374422031167960103536593556928793883948036362526170,309521021180690181393112540,166173459780838647189238670690522652129,80757065201130155178591034914752715178540224404962,769328624359527021033372444298363529272536443304992230,8475159847839845034645975378464090565664234985,86602893344492178525291010800000511697373870611948,87698885768019163069812005370686573957260055076333,10705468509878544726721418309763082179207683566,41524195530750713335798490991102702146189468421560315499149978475049049583,85141570113122862391679538413488427335979591720432,81488574245137010843054608721931357957366563659250,80757065201130155178591034915490602955887115951603,81487191424705476078983697867702674698105600794100,80757065201130153637009059166676907608271286623736,6277670503602583453897012314432271503063620237068006645241,8475159847839845034645975378337928203178139130,49017495719504006298192520568182275814435202752741920505519611,3525804363552057436403429170684,49016269687149064887751075419853429193100728833865800752225789,5983431358294563492359790339814114903619373011168050208254,5983431358294563492355137311662121966604074424356022705663]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 4745335081249022181342379639007591475193806027292154839270129742563451752866953477148886824583283137919286607866311931305423999019718610881291771098186049640512583466573411106339689003656365888687724625730823906075357537037161775938670569616523026987419450262174379292229334301184550594243088739401503297262815685311079807070950578268934336508608268141880046201951258396031215487030609077807182799424681856090429559929184779151267332717994825874843460977165078536842659684809972612764586075432443988269390192850845817940156668624459732837324495639389214812694600332124445126962854655595866357155623938310891652513155249764175193928115510458246835497005462316390570070088804573381616041597016736591017300114133222461732399924371572980182861471690471565946748685196090569471395139346745894016660996248967476774318329387092551163366909550774553867330259973777244396619232285875495705278546597766234773512517954004432003440086334782577988732541347348405687082832746263916096052246415497082383047996814258742923983528142898802247902931611718022364379049566926152404227767307969462736934541270684671256338699554757358874748212541856609013771187777683467416340717137392950643677441700008017854753870574312162443370706672600660441037750376068536462124597254063289791526159539807101129955241908784058607941012605963248197378108054887452629814795040845365376338046113399162676139190729785113470273759052421006267046717300440588305140115178877414020743225294261130924144807104879248564813256127003632510537799938210316954152163816972977251278989414091400347800162334709834281369684250412492451520728914157014558090076059795915224804701548674518835196051467227816506187300088048474453363077388954551544152781284083999590474843644967888427047422438711345620674245178649977304448715121697106537839321941993692333150465013130114363536204970218958275265882525911975098613084601151529496222588563469564803006006231171057011704297518202486165310571638297463221763744501425853912450628998303511186359471281378729968651170769025026573782163397669391752903772258549617634613481311356338226682884285291819344678090733003589765069165872725583752966032642325166089144462749483079281748395810032652093059417018187173891830849532859335217894765346664021846906929213753427251560579741755485222581139399878785107192923620590678450585984274369576163137647228326804067211305376898773840119360760793332591570006396540761085753790384354723432329928347380477265597885215381292925609528534195025914836459530302630605449091517697057628812459764863084704561087347113952434351036685274230634992282836881757765805532310778030483430129776068956021037893081942491183646505471321091279268302496282093676242193470533229097271623031781285753741103233352791034694372024114067088755247598206604324162085044708752753122982890474051299812743259772716990394490842568527584774476746958314089595024593892497438979564815775543429386426195685164410050939365459394019212301339929229165773692439458144926250043636956110813681117402140737036801871712)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1034556766912013719538170818808713923452419,8475089044513399993759298557025842498349489668,8475089044513399993759298557025873284675067397,8475089044513399993759298557025868886628556294,8475089044513399993759298557025818308825112071,8475089049831853707448071890812470860794748424,8475089049832015966724901104175862438805036553,11463617588813275020089107921282462289891352074,8475089047837687046649726649552942501662219787,8475290509619195132426034044456543165958872588,8475290509619195132426034044456591544739094029,8475290509619195132426034044456565156460027406,11463895287140255269403648712939382236752305679,8475290509619195132426034044456595942785605136,93912185590762575647438956293919583681125960048149,93912185590762575809698233123132947072703970336282,309517774661832793707601435,28041753415712228662812,229723062540984050027027997,28041753415712228662814,229720405867387924057382431,229713616150456134024322592,568767118170606933675518963674298013808583200677355041,568767118170606933675518963674298014024755982791138850,568767118170606933675518963674298014024780172315516451,93544580096020959572373301574128551010647342505508,37782246776188785286693,10883798213649856106788968687871209128841895462,37782823236932497727015,36159041238945516772904,454574999821000794426859049,5885441450033184791123785793286992216637259102875210931755,5885369604802894162688715153316869704658883240273009106480,9220061927447575803705345129693177141199735304029800947249,454574999821002981101985330,229718634817915230876294709,411053227052551430178758198,9220061927447575803705345129604038204816270267248341343799,2089870091524083050924389719608,459410703171490512589708857,295012730393408147817815610,268413410792685548447948347,297419070489683290152427068,5885489346363951140968615256219984226788030407066124213822,2436534406887480370592205856319,33502674305455872433729,302267466461288337593032258,229722176160273475784433219,69429267644376973477130735602782332904364015803972,7552706778985310238167484127151170507536665343846058188357,48213536340705608307685993229815083606411165459388070625992263,3763492480381300652287548382792,3070244846207960183667919674953,2089872509966198230130103344714,3050435385071423718998961741387,1267796895158452968055236779596,2357323171399789150555843485261,4659229477632836505820413550728135216723216783015674699342,3050406367162404153156858863183,3050580461334937879327292579408,4659229475439736474494562640882385464520943367540530011729,2545485223440379283344898874962,394967700502445596052149011378788424777527844731833362453046943318,312675597383761021208901550718948337034444327355876153129253428823,143572039641911601036169980231834951256,20284846084862131555655709886144089,84416120105892372283584253660419350106,2561438493767770291733286097894802909927404063060160432725860312604251,170824621624359677418255067632196345436,85080409585209414523171599816181046877,158196469005401442247471547499281210974,4313904150376666768990970922707520539608850707414543338845362224684639,1361269052039596652557357858184139780709984,2069043082792545248544375803048555644378721,112546599326177628046681643148717228979767884734050,1143498622293032326428185247381558152072130437067791971,1034556766912013719537728096953143917469285,1034556766912013719537728096935551731424871,8475089034543216390453068570240187957328666217,17039108837282381347396556389648739557519089258,38168407883759890373503611902270566178412579499244651780431478,870825558236791,60212190480347674467960,111410470521,116242308730,855432395447931,106580205180,890616767536766,899412860558976,28041825482103433354881,27155408843908717108866,280504144097781209816555142,9220061927447441999235483173860973906379538186338609061512,459410703171490503998758537,459410555597559907776650891,4659229476901907199517630174252304544056318475145514507917,769327528233299020860800275306365770396361496359526036,2476109798533888076549882568342,38168407874780789823010793467879779792506973652443004790431386,312675597383761021208901550718948337074062036128499082538041400988,9318141642062992696084797210076677034759430226852034043550,312675597089476971993468565810241242697227705027868435656884248223,24297059160536962246205193415761548764674206517807159038774941048854470305,430396040382586855653432995,166173459780877334734936629973856968357,69427929485320879973286273525342353880667401412268,49017495809300860307985082741766445473349552944617331006299824,297431763182829821968080562,49017029900729998800878780626482793738133823358227145198329524,20983843432032595966611664184404418342020993717080432611687139444261543658,568753598343748648741161152719605005730299519710322596,198281545200860515043532712,312683632883220781317358871114450743684174823622830943883976564661,49017495839245568961053164390549846236064840414389846177406918,568753598343748648741161350797265289282890626780422143]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1196490812956113116417343742280845801947223981696813720094822542540755318977826710131229856276411373669618873579201075796266172396279071988586267941633963782618172889477755313404222114335082452613629326793624122617158194296567907106371519700407098227607694826839229981074070072070960571303518607946384637185079057254781127754990907393922861912583867547612204501987101172561373225357885251674504107024405789891335408493619487394029562345939862204156764361785939835471534275735893431802832748312742733378879100367672315756313138069324370513438197756694866417844629963570829636743739636256564672505480431955312956263576443321733931028365648909938912564512432399902681505003522497984959959112668745386214782650803959122613093930380089720038376367871041944466799412393869076190924967705271110615809666005572682254332274158216561274911676577239087690316580915194281545201787099741031200336232367324937396730457917799463411199270803158882368243080913021802274043566452155529207620096644219817934826175171015627994962269464652820311941873493823478692766316287713644936081403137883850977440058858998039921308083777850793103365064476277726540132811683794273336503035173802326108392416727525933196774002248378411470499018555333813198677459378613189352414588397947936629759043964293839759979660741030984693852166132875152536849158548100444865823091573231418508073947315957317692690549129535606625245666957629752115216814176430086441860320625988147363125679824127709900338083244960423630042205142838129959654444174219048663873307607485224619721503692020121887327114900208692740633879815882195233510772754820574047971709740223837575511426627181685348468151596545905203333659917778031625131889139501952960468708359985376862202697468406510912630403474144161732016737049931104715391975382130478650602980653601810323020032774772831400084023161933122065894102234475678828098043930830919908684801046313834220718726306136032315620079958558960408502776130750310671446590258460853546266568513734333679252897982578441780966705537832728500673298529317024753506321096792267441069923518554131231452056100506228404439301335707384320587264519078209993689534470972777647070201839319840218005602201043106908393986646736652495240790737826147632190184448056190299928294672961372931672133460886884775472993535606539585069334062233333096682992970669248887430210769700030833078131896250894189338320430383312442409293566526209069422259084476793290025256175007555831363675103059159407955685863881834009925220545359531040040977577278386666311064859451066058462149407068963768035333791901808108652353157267912065021811812948157979586689654392627782826216138768717120653817519453670969488317169051980503215889824891366753030886547336703850084024049857881662662389097113587219572233923211262705424063453342131466205049337552488699431183184649609552268925358184052322030725216835286502584783302664590708193321173342334726164055034134410767753735776093123922384459661174063862893380851389439686902503995351475583461431418518788392365147587799651297915738942599827144335021053253489237523221528464286141356969139503278184458370034825753745513997819324843059514232127108665645714263647119149433960651805854110216412401606739994937808333501739014270431172849109652)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [245441459721550810063757329,295012140457883555179683914,921961276731561697539588334616809659072067293315653709,61871773933444738467793368163785981428076996236326220692643919,7552706778984507346000803392265064295645696188588306882729,2436562212181799795644039454926,2337504041660600870256363593971,5983581033967316428359244005914745107982001930332795756865,295009779274642124652568951,295012731618618142563164653,2436495720376169118737812447740,126288667835939174748311867524454998525,5983584001907841044106188803660423714120482211180223717887]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 72737105382837365668143430573666029743450497147667892601846956706607025108933299963234845364985576723690528370706331199978297062330853582974461233004986801945510026960207235981156351326716989108431323888402342756068895075479455905645181943115231891944906198829041106498627766623327762497842837923157271957429893845957895965676087730076371726985409539663908845979030987946614005979749984092873661224428084326465299387169938887946806808725998427915062538075685150504756845858406703666959391864113294026647575020019120795903398314588038029542519816249310602171441062760514789888940060794956747180238877936575702232971108596165134239613931073778205737057095890842561375004474296345744220084405576734485380458833034450914980218694232109326589760588704007849576320515680637155912232174230225536730817446163953790367838911142822559564157335529829131911772581765191366887217783008441423485328921383962686778657908887692999287463674366752933890899297453539798466865696098871285848654770836457292749154822286969012251757025352825835050970578507567881574787412204112698927327886251357565308947838435868752027065199271795647668928286130642358924441417914281604321417412343620784947996334626434745883016280086592912900358193144611714479777368881078918030725949165285558939766444710733075621031910940364024088205217593379376600926920720795993971160607002832722577731525802526189933941059876623854637080155508921047907897234970338792140587960366288917277501646446210867940222825469952390725979462814335906812834294933864778817639299226572020910734935558202145862035353896798385592982915238819625498791085285352110113363952703325314523618698492082080671284610143888922015515655913491074253464832958750798337998925136215626568198725662184388599756958329465077711202968173402715659228513246931568184542776240464973583142184417211418493966706484757773176758122039722279246013574560376252271761307000167696005293056482465852277083417759022896196973824141268423980539404859842444505238380796279409371326882977974925049211046169867564332852920996071595781326395413214523076134075604689732935785935854222932196253187571856900166792141536135905202577496605674743733070863531981888875875976388759208201778470856446545318131505962806682115090340471210871643605491374726859435627031691028288440988373104149151354165759410367119838313615032927099078116747936176273263936381408462493494085160769434053173919573027939073651982097614017671345948361108063160583637690942388827454521284219723610118058960640751791926967347540428031881152680390868784495691675712688875843292394143834393345995731339171965901866707628469559270016150461063944944655521000239167039922890914615510919145891443928565042021337424865871142088438719393613541448224898435760173292452831600091638540439477209541935028145286443841701827063159883645345314174130788157070960748079917353965233009779993246125253548859944645521037298435358)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [43592853680002744060576097650434028680574477949973821089702440,568753598343852102556722347706756876786377616777994857,309503310901212348501615210,14814629083229155717702118541382218900869740307613927876142347563509441175924803297986,7552706778985354839657881188397452370047553179716005323567,568767118170639600783230230859291018048702132578608122,204710522983212065327464264934603613179,4659229477631988963160018084324281485888754220970940490748,16949742465116609870778007966341308948270736383]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 47995135934163170861168071232299824565619248455578015202685635737596019239851969108855786896273536768169677900180921871579602696397317782517678171081031695673459803634414219513899452991218193675120269739945091365825254843614716429841106214420010036456064136967284098584214044203594347528301455540669783362951674274795095459659227658510146387445185289712603432718553758282177643306981566909976789426218776244598260539024400736541600159711930944844621711755148851093440361487867496417689373163070869882200682689003814122344680618058489079554886139292785140766041427004877051016288128513172461878513337199160518854597915539357045492667049010641560400075040262172463652765791330775190238216913590065929728908891208755273546858790456449492687056148597554653203388956119046728154274500621566655081708471834823540755646766232093062276923710099957418429813084490961877343043474814443764384333514641815069770221267977306655966091685381857543434986120742230731799566173473914108899977039992690138058845119443089682602212533979024304571081191732561537647312222913842373520742285698350790933849202950072758560179661458916936758468885039901933297805058315153717939758226995416177020743054606049725881475696757242089276628847142280780691253787753263034080086042823479592887233972470822468973343968345621113232420355392238419939192145202763713251937287496834111399737337427417839816211009063640904560614527530822409305317360186467241215614231723473826642024537180080313888637065623694957761110742422046100020500425477939741162202170102707352309360890493613050471888589584847820855607748994128234231841222729018525549790805272674567249558920788712941087494286464407458824415756316975675732723372573670850088857783273362173472644061931677600024623208118240447148640700609207488635967715236096516965371542962093588895503532590404653726553683863311097174886710652249156624428855581920186210710717313042599332614795993409292992378904941941797190089630881345629720815156554358967473623596233575696232537195348634460107730234441255127279107136064565445781538157130582957017407573105919787990589439040160638542312492975354834932913848304722061684514685022816720511745987612037451378219022486348462941030805170483492130709378141053931236573128358570278424515881753958373103849527497831793082735792882308634965521181817534383145267490766061274012099472507336951288747514843692533365665533465502972088537067317365813394629039816634123197891476522678528486376681915456622177167072129317903484055761539479616039881362568393023122643769907097272305954571536715339091634427794544496322671072713900645695613705724631937208208527929440441873588788043927037151364275018407993403823546614706775956459734433233875779201131054671355569433297604645712700977131913004042946235263961519529005677299803596651487973004123908165364706768765831868938165)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [43592853680002744060576097650434028680574477950024398893147281,69427929485320880460143358771864793960231371466072,287759176592580082392261977,287759174430843465161401690,4659229477632836435041681231172904592900606147293162169700,568753598343852102556722347706756876912478406344369518,86602893344492178525291003545264497954936820000112,1881851425813349385793595958644,268411197021341888339993974,2436561009454392509322188580216,667554400216124267244070864885293300895701410081858978,295012731132145826366580161,51427927425547358982098471646131735227711349004542541078390222,229714206806554462383400400,3289426168989737305017742970556662464357749576300052042403330374166015]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 36954327217859647146959502504104886285846687259014568020833878607129335658577409228620608154683900615035640706479167509483662981298269919068924805903396395189870346035571575170826411236897381704433179329942645530815912896591751631084447094169968334837087184229894283139886789759240977654849774699360384065074265345553646642039030868481191598783858029450428730586717576886058862474190137323775704682141232874067183777781461099092077842909858037950754735601478666532605443839908752519389487526767409047568773893438411582513442217926585167776646580938946507056146311262061380533617641521932584803306631234768200435606846829947517783910225624355355932576847385075696197201552382865868722698446543469962765067601141392585954136995540046561983694994622624892904615828522529533552508643418221226140469878803209623942638041667123639881582358739639004843184271435049670891217648640676533968402157739178542559208803526967214471362992682254442820523767415714922115071572918638595126206323468126825795438182129679197455902516292940363488182145914462763018928434318285428156519818960841832762982218444906543486885130540321693890863992938020763636428375353481825206405947120328264122556938216891831080412531724165324121645470287373343430980272291269599390355863366735943480817242788101511998631331759277180271934039728722147726037810663811006940583204239240157532460861902541718083606144386911255906019666325360483038274634162628544492310564888953471269317255025133522713116637393228717068725356719405352329903638426569720619284249189096686911918298947814675702591895243204203805514668164977514803500111945424534904988502768483836369906731190716262644862270991042257607849431946687511021754748126856527170877688274181127350037272568312079004141992203166916661681020424043209409239786838689965509439214296194731645284754186361449623259123221444087895806568977296784913164457450243777000658197877573219947502100060930554586674835000325616495821209215690709228012463422252985565487140961562339299478583334790352788818134366424410468820324825833593409461762773036302969823462689614006622857883453752112351097427953091977295577364263000006493952800588851010061232108435605715308810547701854152438753275197655794938174395392865335541330420136541662777221477210800245365336176881919531711505382733653666110702742520805699968174063235216539893371302060561694575230463049038097834025001592186339910719925130421134569699113803571865032822750769301122945723585825830762871933970472059647788324492290476025955361968410920349135870921165195195702763961139381518431792606473198684337657019313678955826532687176589393412933046510323770869064395252254572465283615422954356678760846517955910012058830408262931234052745023475642654410964397084599405098294120124653190757602883427154500659103484127544488168580944864374782593940290556736049318311449490280501232219379028157)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [3451278016533682485444299570468225562608616740080842459869055145666071,33507749037381269130146993613137432,8475089048501083981114046175701234882171561603,23041728512206244876067418248210052,696981374102832885623539588053488385713797,6277850114115820128933917031332557286350546103031739377295,2436561009454086264556117321390,158196469005401442246895086746977789631,4110115682525761090597178861252,20771663611641675337846611345303414,8475089034543216390449441350041463106172807098,28041375126551629359035,229714502278855168846161852,2476177510334501896353759455165,166173459780896679909233674676799891391,568753598254627343691603772171452867926632236179187687,568753598031538221279780523955032729486750876187944959]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 48810352366401319453150043233719668446964282848984645006661620982290058528031139097773740589190078689267165500938249613857643345127935804437350755813303388685905525414013164683819993288716096343585215441484860264039833134574038096009997802862786887584119804329091768442621584170699500369913856179991740631801580169450025113610782342810056577231571622062445998029111052994172050100119463452258584362340157062918187712569047310358950994654502273857916867884552351408775988367718406785225322178751034353596814832444407228446693025977148617779160878001203497751729679108940746284256208556869249740726236058112622243580524918838405646500451076089044578141532111224142180822943252231320248354659624620135928459700696026831793618502852416196468385229528129104047509487966359566307711615400889638361888209309155327669419593220265994609012574256686656366674554151175589013110169680406759073799408185511846260156688868357912663389169671263651512808767687174527578053574990849326295853798117123903401090304297215265181338132517112772426077172977318376823345703613085550333558752097777557601614580525586143863446280370808292120520378496062982789315612534211656845363375132233755869297976628597649737014620807129034347740222137321828852034861482872745891568331392824106774541222113008575134362935089243812055702482358100512411780601368986677093310620672299931814516397448322399145202926015353285980801532390418991126395624738598138186802965917478152222159625995713159867202162814173567742346934150000271206331636539364782910285056420690898699414482655752948496196464030170501478637798260454364038990772746499323854929104470407795432399766594452188070687482370276789761003967628219908045338381212062342451298878006759067454757129330940905444062597108343926481794055028279956274290769171539512322206990640673941624246754594474371934770882046765082275670380851412590406033503965527995768760490289352578606967092276773644940578624903121690045893728552590787263285726037867603078148043023734920919897025122251203651161543680811127839611884059350579821766948391336180257123100311295839858320687464665399126163232537588517519554723295689093087192115553763960339495558544448218667046864777397941222479437669300606690196555394621510136509740558873661451978904168849832792257885727636874561651558278763240994009075274258408018779357888915600308496027580038234755297884565777813750259693871784496685898659703838629238853938971663256165086695114170319690683928414772491705852477979253238061519901565178180205002330912466594528632817520680972191218045800558796530732051236538072547528095877365153567647547333716908926526204970086465290964354662733013132480384616009091717436530901244468292421252738463926348800444353501801577771690510696801885715436911804234586257835112772953020764350294934361449730331080374110870515939114671521680266959282201380725461065522222290807408358853784)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [506859800345558243228417808976547831198310248731235273167743150273,1034556766912013719537285321025791080720778,269615104894183317574478219,2535598624249405080715551992205,47610198790649854374027114674077295081214230552330220933671313,152333951475410298781788563,4830994698407491625727048140234017090288837709072480266648,6130718549108385309958129561976665629033183037286928804256,2561438493767892900356021428813543755653598384030081244431120587483564,19392192295843258204047840553757104,6277850093653414402193325895954634439105436861054097222072,11151712107529240201722459277768788300621638079,69427929468996631930746068221797609511398490958302,3370398174925292509828686836672235249374561464537578553227531426654691,2436561009452933268272908626405,15543174389213077243994860649798964260384040417734011275657810203394675184781000370687]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 38296547893388997630524136438470588091501814810824810164284329336296981081253948485093770566502903256503830952657822470572301071668824883188034986595570262899600381542055737348621209331248378972829045174556391928327121304650870518724201538655705375371682601719567287264646306436215564521239403198670864710563045714113065879377782183540350923297904383871910027337124447283695930197229762075571655116945286951104953253354802213817699799733829416961409886276475532754642942475597065896689242748443646846946590190331100953690456116954941453634412711719122742873609514205574846337834630517368274789820465617071106601265112502929352968482327486243263532977035642879423508011108633046367714041105096938097009650544863859646283400015967335878296433888162465127339968936403180314966578248561176866601380019102836964448203701839594783999290192989378411825512810716194629646576665030040095687825835651977169581033606526279700245777608357704101342537545522085016880917722742934137649912069231538042882407492587444400757424347755330297724986245097354547423352779311533476398552847081014787149508474152578166686219015515864840249793905482893538862357959806188480482930234208616577203068588886112339070193964260842492644193298708559627570614667086499603451288145325253102130845591125719960927028855598833708417244756650210113768410368763062669580808351940500072823578168074119078613290254254468643593872443661977027043670387290799146262942961393407368363872152827955874083131600493236509702720125622565802477476468702425203421964045858482475680438137662967037330333087698869343585362179380643401633958024125469659262131360551815649489309541861304594237417984091537378846245866041053353576071815833850216624398153226757445531268277365622845022692542727155129433561499654907177009691083284221647600405830327935341218077817748535639060227532181098196954989016109853865060173332037156086109381123929596986158005864608125615693277083017183860630969723489356656195043817877364703919910690496007882852475446676181127846159552670862274514652538297628501022975295279641504494903633463698224499931196891664106062897542284102742835524107957893496287962687675488612246904180374260568167553706962363377649342091456106736520628027857689766624629368191579641318357242725058963325302940129416313857681599662302340715206130314629155108444583801516586927763621777616767027921222856175975501178204309967308302686191481168836619920957397190932476077804284381788893088497546512006832185046863543047283442602428267429898919891778040873926872264411513637394660176335241458121546273751558412897434709929122268934871343720175966556497430120881872771631052919312118799749048296950107558708652526784053979684678782204916181078261875095634988160434884492391360059863036108415615295551356044814254422792767333495118687177693542665590970806522088689015279401472729473195932)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [19960307789447874679248118713346601,2416724942207871853121468295811,10127299287640182040524582451748978954227732105845049060048,8475089046508377921226396169967402268981390034,64282181122564286359002352328040753477815977211956270298098447,388385882257573146673139785614973504529535959913964618619449961284,47409674939839197733568230713182133492325037847083264060091272,69429535253322014625118567194161792036079198464909,38169413260700363357131852957690895793008317600210010243754898,47410361497841505651776775252650296830839299042210002313866210,3451261553653256311956488801817076031603030712474591985105924701219831,1904774467368083182957088232216818010201281298920455976318531739044079621519633407]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2392476855266004400042757547401016170885171061511799051040200181543550645645273153063930364795461137571247051413161841306747846144002989998834538750560923471399568233108343034048428599558534508460576387884952131681021131592688033159961704627146805813659361179680274216797635743586436703746143961994090335226094299066841631226126540774023025967182947561374196798899981301359480266964583377758306309709979758311148685687002898993732011359084531039206886697936612867673447920488660065000785642516421367928644128918873845191746918028366829647757356118107574269960141109937474899545080010346501195561024952812800505480006289102895578411504413949349854896238794058804972492060227003369677853205714207911513529328394046946435614476933699139873583257495446082874021231367655087861331343541444477462560038504277578759767921600901125611569391067741269298942387289947110053612711885743601939134228897153075711837600120294423883662602402437959164593209320537880494648146122507701363847693175352185737688497284668112776578692303262396244570517200855589360674278910268829533048777642618202728744396722356243003121980875527228026655701088437937081727830423506424875249805338869738872391443913630554022311926903743419347865069189480179102421879303347918572392965087260431564320952303514466618865813642615363051165259203701027683018355517141373666174217392562060805010562084780014644205427519822133398751075565294450727218890465105141724508515992571870625991504620688347318611058665053161193834858249842689687973862790443691043911099974460952240264318246620233818155447665802691243722064389262672332363060945139639625702547597727134355051643336391788853469123779615397326573394057971323616161652620188827377956424241619655659065684374374614557941063893279369904286786342195919952803674673876080340866357220880520001772640384045007212485505880215641707493050977007998459496867476912981334851910527829686028483403225320822382897346128910448080015734834479294656562970604993313636188383467081046571989308695884449668205590800176276362957305042348087346119543948691656862095463346517866661764622571689845278802237987265207043289077514362252763056634196351995723775196984647212582534840852978704316653635022164473205673244839189281790754686883850774861506225982525144385206758009427070341507209985233171707785357261219238035923495071626504288897022079258152832786328781748566447504941821833828147818274574713878927645711293340789261527290356959232449059817020985894935369286682719323171620019710604848083893363584127790610666810995444621943518267174635916680645003600634211646497354806668411423953141552791280413069609331265985496406908057770120163974734900372702946967069057518395991401998108991944628582179709249538882530632367651954198884063486595608138480560170186070609084882910697844100403912260951933650153)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2436561009452933263878620212507,309512165590534122772393255,1393962748367409985219038044984088160300430,2476109800747425380368758762895,1034556768372604726712206563716721225428433,921961276731561697539588334616809659072067293315493332,5983569045631727459006821887469317823086643369461349805549,229713616150456134024850926,150908519143464228524445362747935544925319785803253,28272869422569806161265599800147071188377226550691275039020949041063063039]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 50036435956548930113816785770897222655823950208113755416297497845177814249735037148208842881119101572806498419075781839297276523193794999459477271687475186001551352162848568397691811680567028593248828524530493659489107394058676417578075131678128171535160882332371439630845903915944303123472597923677561139956946087975136688645804727242621359031316565519947118589532024921590848745889102936889914479136623921465919229187064320436071223819483684153763680752780638269373770462145365192570071455855381901692981358238351855430619609462512320999539042283128219278867407792696199608840185626735967331658464417925393865746149369839296123595125164056531969144572715930950312615324522044740248692733605326919494167854555563101811003769192458969220628196684945307269363132655784293811129214562998306935133775943025473962549293570022419825582816513150716492425962427870210463007053576418338050871659941046867848776985685271151573032525124372773649333630947345066858564799317287813692129766894612803233267792710527450800499699397298448933375184427343531530092445185320353530491491032357809546311798598528942235433535634829585907398511603710158797654869646120522957714673096860341202579783667148806919437702125490717599375511158678877461585251071139654355397778731923491014820790825531480195532048017632518065393545722786192478032842144557976894395304338484566866259909144247425935795944361881997020055612093292879240399746006304359199158390459148363704873831475030654591157107456049757701527845200842214206872287227038834181484414316517147031204873942297778017738602105592898433940984450247491840234073940712418491805212053201383859490885480025101661666578720885959379370060090379233275531359266170044056157593647307015267708861158008877063775559234660900279679142235941344590208074212464909418634229280026725317927300078272803545468932872533706574477728516843593155828795502707835401315565602622462857730211780544182801362662858174408364472247202707899751557175274438019570093361515627929324663544397276191204521675086049891829577916164778397198617021617205004423111071041455970867289919645244044933125496761736060676220216131391318566943309637474918167760017315608525069588407555115508006298857660958673488414627594664273968676715331225230195297651805218854077440525819497363977799086428524916220778621902033724126708434883025490580896567474031882560529934558651254238360345702363617494792682845799444691134263364057182669009093211481945338531565056888060884207920521237033469496276231675538234628115877283703011670593997129437170981595077963430394658164676388031199600297122073991382393556407700996625353583191103563391873777421879393599200161365746220695934846477738764298156364415862740183430150084787231129852461092459196278330944951424760301197864197199870603164345430713335496404550039112342409206505385949)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [49017299649869436062029325994034877989325327515327790526164724,309521316436694951311273719,11419016098415726995975548844538893446675361528,163514354573912641961539791053739880202,69427929447209254878141158363594386327137791438699,93912185590762575809737847204390079241500742315884,1034565411113262333330807541301016626392941,8475089034543216390449441645243437869333147502,8475089034543216390449441644991185712396955503,8475089034543216390449441645207382684035116912,8475089034543216390449441645207358494510739313,8475089049832016006338982361308031235577016178,8475089047171855985329130745573355174727970675,1034556768453595701334122405465491283832692,8475089034543216390449440464471646778547957621,1034556766912013719537284924684834347741046,8475089034543216390449440464507675575566921591,8475089039196488010619635065266499069152259960,11196008646429284830770468596114340197318979449,8475089048501083981114046913625071812407652218,8475089034543216390455486421915450410743558011,1034556766912043439773766851767536339316604,7846945922831739304933875001388781074236285124827715399549,7846945922831739304933875001368971615460787790803551317886,7846945922831739304933875001388781074236285160012087488383,1034556766912013719537728096953143917473664,1034556768453595701334122405465491283832705,1137468462165887220571448634693398133350271910620884866,2561438493767696696021421144975960500894145686483153419523022704570243,1137468462165892665090617493441048826152751786017877892,289514458316609063523009834932217808655379620058749061699110949631958188650373,7601746636293152486106142415758829616017500992683454984070,312675597359253065176460294739930644595076005901346921140221570951,1881861097515036255182099541921,69427929447209254878141191004886681841703370813426,34239318913358515433460,150884416627468965434330388309931749375]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2603068684581857534699468223005256981901163509416621654147530425988336591819770531352173406960762773347190464979948166242420532535149324046460866553946249104695526914056971815475973344891840643649442383055056906008848813774686329299851075820083730858594896711925617999661672615597749262871213119174477360106216370348325092125995516162686224335918023517155754943354539357995659469694102713378728204523774840098471962000676107812032693338117600754208221867957412559453178292807335366280557070984446854624197685015887268111782942608315082604221849220561841955986686689786400101558482538016027241385564301559311555758405733581928021975433137040214162028680827153000379451505469748135831760478506633545490522007368826664711459742325479150912427172563950358855463600467938163468179074752759313640102970687460306452620699801001368776314114634712694841897865284729632906020513154163372183423851116765631811515017147458898738352814001598115709750407005779219941650968782267208587262796380424939323705921406422714205842125620559255568872274397446966019574347418936811214873754676094070551076463369096983510900637105659176000529692051831611734786953813684930974917217439056950084841280092622546715177609335167604889016806648654584351319175302060305668243503888477131511131659657893537267162414391666351081812021434442320693091014343797503120302420159400421846424572375018828996930852312211921867944210372288670107725054408346115552136442724560845682561076918907718317142056690710563922012905717867448200292437585862341125917497892230085152951085575739244098743981579299381364510290490177036256223207997331019996578018205361172979639418722490391608395922589664305645996249367104123717390562040846774974806056408797912964541080584624808743719523902043917192861881558685570482105471647945947428307728295397851280721205623695291218804130264255448639309990113828109023628607580645464314413818588918631339995938712772183429774198685786204237533441629385697620775750817369690835192413158674195764444695351231860651920705430325509584402856482256692985898901263644162198320156036393953760576132084551021783912164112904829427774062289625616121717542850329410917436139385251228176634091269169328577705811303933827844202576718006786264211346210300642464344574269072367860631199711997264582257980124506364687034828870725178345393327749975532088263195471542661792586415292115242128309644378297764481280233135180906340745107826792266793260704867776279188048628032532960939291816221714040497439820487349979545061075419901291750016760985942540145191214448118499050081648602049812746615946338243339893300850136349766101380264794006835359360712472675710051694860486081139394510348342501319151838223231551810644168284698069114839009829498523261963548481560925204986154501415490825857521998072077419462280781117703650186682836766694077809947928046232135475240515352463268034006272894478714929997650443240159449210996406087327213872623327427511807529452328)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [1339513580434866874238945270910020285591577,152333951475410299587096647,312675597383775990274046454156707630116607312686666641109293002830,2436561006207351234392226951283,1267801729386496369806013001873,126288667974602967439097771347873296576,75532071571396136831494358679069820239627730124047024722473196,343784933108890338472446578757928493751545099133738597977499631928697510719748,49017299649873091243599043623596280571494575864284457106075987,568766752795235712574884557893639172797565558416404878,568753598388464481989525064053300581350735286492918193,10681198283161212627174064657535395757873071766788592345383235376893614895973573453308823396315581,31479498157777538504389050226635198,22828212328979427672936996760117612452720009035779015779235736510700632360902978367999]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 8465487584688685716523425477877651500714977602477071100175660698269908820704401755238842380604237264226004332254489484253532247879085357366073302705098669578722177286094419535885773676641436913602017303147477371623988825345665233507031244550901441870501275251949262407926547964975257550110859378349635060167554284925206123943597050511967249456625925083566155074283513351907617165858205664908292153159620156282247442557096436948692299129801831450640267640805923898967603980466860234721631675343853188238218234940402475135096615522334463355854545688208838036041972486485707792169847252314096871200077691764591371816458589669035520329163655333237324027794274017186873641605357090903627458998607217073671463197255054756597312398727367372918556645141078164015153303505026065778968980642238202682455612552924666301045467696818292658992656854948779448433197062595853381518343747090447466359074939853765927551092903008875863754481991518805270339988584570188354727331714438761018323361729514498685555438156051585724200548009539034960720550771594532580750280410285671096612825311263376121808452045236396502812801139371437396084776201125376888755167016807875495490942495226567992222487795308445537529618289814837937304234484474710843576389551406027919887111973146578482396900677517295238499386052741672930792289307296055420226986761542527063540630111197202595726132918253228497613820479398750857909919132315102784693064407415278250023315075577413360600111214273570668211291489563170705492686346421176796922663195616288930499473372152450334381468569190435224018263494809218819274963235156798426504518808490304458309705501613379074156443212562358534195844286946239227889506820659856183912943176317772198729242336130402251314328881403387822268391491695340262529215333733145707472090695361562438694865462937948907140188529819963536067937312744747695419068844873562902280692879508587719212812523488841652850570183235179110698790410898851046544310535804553118180338873114854865500343201178072076206843605846563103750383919421838444785854069955983907909066555510068357983230424522936086267020728685912592225035222156016543213431347217637009720879067570738207729674756776118581806320877873929222942714975031592591059449998108687791182314159782412145895427017777358370577502948942260239874389213707449359434229508780603229839272193602053311412514401702209894344262722644270179017245871315201290782524177738743350291454922867180990615725560996885843586229457484712120501179629683191432203658910909350591150501511073820755791316159097462703724150729214332727529092402545410321889963700115414432892999797552820642846042783708999752720258687931719109198778103018000894285590684145070165209255913033866936333489961110027035293728282053561216314716193146254422136990343674560200815770161723306946010481726028096778747188016208075059350)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2535530914958052974665489216221,748378729139207192487767726171334624549487675532309223,1034556766912013719541269871815296151385051,8475089049831934688519173492317121041992184800,50222797404248593970260250795344328852672730029230469730464742,8475089049831934688519173492803522995887731687,20284291479260575588730234048705513,38168407883761717518229996645037366985008789223375608075973631]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 898181350940420433216475067212811664636737275158399296067035281811795343568788461691939923140517880562771163648866470779220146385763471892947778651787387797337054675132752794504487905710055994151277248651513094730250637231955832633819878758886377925903365777953251864954793616074529672113043362778715776686288689090257602759962001987944210879609472495423206106233665692653767445828715786186588482100952510317868263513415693898333538936774180405281086288117594612661831465378153794624647375536476912267091738770484836963493540956085743543449507445351857068706315072295316620498313418429092609189515055441039202363516820694519987174258502289216083778051724345149384871072629497489441145797573678184329382661518685522763830244687923118762818687935830186157390122682604724654771926393665370313489065640025129350168042801491066511447111282742104476572404779313335350927445013772875960362518861009930147415633108772298443275409155939021531624497203310801224917668538872814752068698050269663670781633745256421543464015430265483894344070554507021197196068008447653701029725154124171602845347285499402473695743830273126327668851157125040565648944080708806758638077734060951679721928009043583838046584333315799744060530042101016891270097421608860477710751587559913435592607924731868244817120152270167638061803541069643392843787825003677411673688712166480671509166857406864235087637210931236397193643363656704308286525687514863769894103545568153559310973274045687305463562278597040174956340675958729107990991499277692394155933763744982829272755563148666543182618890223768206366117195929522756471944041015085742946105274857411994452882907753315892531548110103517165897916982586256329125254496347650021770068021091899660695968062118400926233676846955691268275175798804360535471905129599246555935371370573453866125452262936735677694079723903290872194552028520463486196656849106042830579573262097271625727850754662136022565729456026968936030790877297767284417238033699801784445165605128000735010349872726199381628551011100687744462380955718378483960416902852471491567264814191918777989606266383242335436659512422175272216397128117371425675256984231225939224565839374340782272643236627710938769553161757490392261837802056385193132339891505926660383496593662478571637750665096465210058131672644661287668442594853705605609539119888237707122353910935701017162290483586579631706435816466038023700644908591389613462194975689493080058888454437020250441216974643386179819130595237709545460258232781803230668831716154870091521324665081085274837127527747299906635682551867698778249901932705468954418801844455003411967070472059393783945585026149401232402771280393425549133681967588399110111065922728648006359117590790472368773243221393861452629033955576222895019857431117231256959518779428493401937044742761761724)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [620393386517978432301095189866968499020711500378911758465999926312,150908519143464228686704639577148908316897796092971,7846945936351521594395519522383349810183065406453792568458,126288667835939174748690169893154124984,8475089047838011565203385667079941373677204665,6130658686001320247076263589944058183574460779850546214081,2561438493767892900356021428813543755653598384029638522573351558247676,8475089047837930435564970469598021072584635883,508499076620136421434557285453068664681885461958910475697879053815,69427929370985340641839781004841137616828083500540,8519562879090963569044314708014591]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 364439779907609625297996065462177568682229406455520220157590450919222367638622095830265702036418853492575154508008653810418801424003529249296645424964839703156203432527372649582825208715543602611237974101254462987688304963320999699267508473596243765653241919196039498764133719463347047405758077969164447573081886899201417274528239973294277799160405645641767782647420842910815028344507022735022722944858224268592022420411436065603996668690263204097253399976267415512563189556394861899666234887481475079330306375566113517955469707355900643324613489894286998148822627044553186405269122976650554575028519741817034699515095137111767142824101657899620383277838766989069178800852759622345915364337585043924481270042091024744616689992016547430092389624354940329503104914744162289999733360908233823799596687641393822973749019888107790265602126985886441006202954040256547968041933149246054674483827146059869252795857104280539807631923049478736789060374195026071389640066297818160885747940391071329692894280111358954482314541073269308899882022373340816110422541969171107874598185432823934855416061781111232529033044862397457147842324337585430640526460913633084380833902963298940850088896701577467525603567436875860784974065222864487520865142582736386542887760396270618177062097569456047841293490744825106721635387973495311998855248465177283486008467755880686995448441859911998221415732496189471860700603304649953346498136592480673198200526043788082518421378778385472682196993732064088541246699646087213772941489675199893957181323170851850982997207563274927210449461733484792719229813360791020059062224903611760375918098236921028187740168620542653719060717179439752097827999907446797156741186695607980835716908378391410526089598334353148930245213289305718634908412785749863914659129785441767817273711316989037803162637925950819474387662742554796410037052896485903386218497413144798832869349714832987939801869356661981655410839280770947737764796346475926686503608674283804419767671470826214887278766270887577590692639743702316624312523769318825138992106654958229565186996993434772340808670503580813400611053409332414884994655364675441165666310581892644664624451548601508470000847973778840661524643128830384560392792727629041907467041284896140812964504557708857429843781121684934796578960405140088990805853148369435560475649026938786282761996116435340173723441374090804815058291160853157523983086825018899981597916454246350218273204194336446035358594047651863871602420437553457116326595866067883351109322003363698397335206950050624688247783636072316412903325189475639551461676979148616363333101445438788197004684709164178612323544982086964066590919450222280094806270140171589665626746210452731517531486226922743133905774302189127413955582282032578996199166949576458380838775991729966057303277432043650859929040046751440905275705961908705835866009437327212)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [9220151737454832674268039979582501299013140135141037766378,229708598131656130131425003,126288668014217048696229940144645273434,126288667944892406496248644750294316892,126288668063734650267645151140610242398,8475089047836470062459426292195330272743323519,38168407817900606172307436270550286937550847891242270390417287,75532218738858544270719281975552898990115236245969161216259978,5068871520731762150169707750862366181652208733654383351049101064828818,1128488996106066250716787445697613045145686432828684231,89160074966232914480407996383932477499367874295792,1125495840752867006719013649314363942076527805918377980,1128488996106131598226031440636541739290576878757148671]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 2225845276447468619637505499292471413387650810460796098906680828387846479086472953309911247614666419539488240244110459639649884658901334194670388376765522911581797246115830545006733509239227221099958755037885019390327396471227290224493235535628253468653477258218209434415350924863164507483653126502346529001491591961014103721269702186961465217162049103625177635571446231542219474703183002656317571700322242066039912269946783269000461288236676754910830956482626758196250529206019163555605075681005196203447224082520290660150014512786256711299494072342845736296822755345455892987577797223652530665676753529434368671670739255237271592032365859705411270505825066612464125151292915501327149839748212873624138991814229577711611781063788272181662108338154155207653186989454772585571067659643349681470854546443026238454723853624462166170893647320511284312516772407757123582215899241431569797202592980699984939981495242909602039649996653257469832299558391256961071827303659427887411849581244182315075195499776163320579793986123898061209917019343346243265924484978331349822172602065120870108208036630262762662893697775796325140651123069837453218215460771601443053987843108490769967233779337661125667228917924997344607469847700787947318907073242542238705088489651097374731890659746258506640022649278729343883921572002116275579577440064696234718912067781498919972082775286908795935518303566721376413924311302018457645728260487887274189365256733897103804301282617804070083969979564463921657559532793663932333800470160855496289011618475375050883215662517011386860108403625281073227670894360826047530189494497951856855536942424414318521812086320049107754392599803886194528858890983097118129603029386470468487113994562969552418026280009420936360105159839756508741289206631522126302684356012440618612491228730236680032598928822229665554538151503690719269299232932177412899248918716295699738866289399936291188828328369838871930627782791288838523975555079609798211467355548159683005266226748558725609208715764130225702276277013466707001725868964165727051421424903947416596115659816389869068991217053456277728176517275386177903959546836152448645930097134872463293755891966630166117942495565534552668694609364316240986362802694751295174826818004861878176739563566500347785015431392154706743825931354772463231216195915291511871116005980782441560701510182427816217628202866651937902689203304407668383263647822956615067098032549580270851976076610038409368680480958787601908318811243807758767282720428940146038113828614463363521485786279945444621093485468106347952860561087941641352943560646864612489593097060582913753126536386416865353437801289085727078067682932218670760724384429139624463939525456883682887858719443709840956216551348314533646490055084336513337116548053584921123552997604989082957990975179456107032832287952817111216)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [126288667835939174748203741550979512612,126288667835939174748203774536328345893,126288667835939174748203778934374856999,126288668034024089324796024543031261585,126288667964699447124814729148680305043,126288668004313528381946897945452280213,126288667835939174748203770138281835006,1334033166997914715951176664900470647486975]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 1813292320333748440919150372099125046587474228788311663094203226222714967324571042529541283933384726237235923720804342164708153067560320420937227632209132241762171525679903509886080875638942156880411507664858236171158985760963537585788286104929288693398660729942906585200608183673030317351036685619771395896378133532331147511000584341388230717649831323028268943148289237335845193449344105845836913179304771958808222222422133947198487808243654718178793674499488612239310525527101728174905768788971737438555633121532225068213232311403089629071228177607803924914051015695926354051227234005282246092569690247120604689847309131385252570145682998444854706999100497442987367196125343315430248171926244013167037274812583988579968038894048373150035348109210070592847750717648589106425133736373336378973798974659918454902432988576408186528757411101870255904448654597221733390348739566989080573398725364774819500809582668833307179057103211713111926603529524528671812376450667274469964763144094722118402272198144013173238285182167627320155510843234514875322280987053554419213420780492443358886878199266176718665655879170358618244344072535501381576648522985457921560802785569436357622757267363880783666705259248477429892098544873917816990959692470793107503122095810225074100310914180733312658545580367783861312875943377035054561778385295508772194630625938207491395594000317829225451203285368046015668923796840811128018743206908422535438420456021138578312885222438299539099860168804924695904618810362224874092822380096476519744761242143722487371197014007026797810846542426540361965123062864672487833822178622744816177559380825748053480748594818637675536195576733032774305588622353754422413942481013423267524923939971425921925336290932453914429922340022539396140337713362571248224943864614164267601875846413278257049257359938777695288453613658634177160258812296259442002220193826278629622518681358917414345055680108746696804113785615284974594936828954841569573566167305119064930848202209033565002788648109493506278277024985417358193836962910311741441721727974656705961217554747171223488911613474399551644064331812416394668563564521326139091846069579712552942251183666294764315097766629467329789733564433026070002611021050032420133150275167368288176236184327282588731272818946644101624745417815073651806005625001044820912976084453922071363705258402611383366675711489146914453284478785062919942914294798846878402279373676627838848216848581543453458559968702652483563293627890499688700108491518528296845065885095158054061483466563903495484383753603500153452706194978943669794808200910375763013585182478388274290891809600681534874139838183536483756467589087796408991355318613759343946652928735743397796103391885739473968100803710945214983036997535557193046391180210579743095023695256510221016763398898514859890723079301881841)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [15416097147941793792505336860441154]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 67 s53 31232 (Replay.Compact.unpack 67 31232 289298651605974914500029316713957203838093356998064961752095986753688539748143266211507644539301470039987366687740362845972515060127244397410973284583702869437638218562375526843605697276539311544121777895236858553490194612946067618742954493886431774255642922725102888020405272351044879347376608337910074165846403186251711476598641569859699347265987587033765777035090663958520)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1569275433847027002882123926921704002005942581732438966272 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31298
  rw [show get s54 31298 = 1569275433847027002882123926921704002005942581732438966272 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have bit4 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 53 = false := by
    have eq : assign z 53 = true ↔ Seen z 52 0 := cell (x:=52) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 95 = false := by
    have eq : assign z 95 = true ↔ Seen z 30 1 := cell (x:=30) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (1569275433847027002882123926921704002005942581732438966272 : Nat).testBit i → i=29 ∨ i=30 ∨ i=58 ∨ i=86 ∨ i=94 ∨ i=106 ∨ i=148 ∨ i=190 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1569275433847027002882123926921704002005942581732438966272 : Nat) < 2^k := lt_of_lt_of_le (show (1569275433847027002882123926921704002005942581732438966272 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1569275433847027002882123926921704002005942581732438966272 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=58 ∨ i.val=86 ∨ i.val=94 ∨ i.val=106 ∨ i.val=148 ∨ i.val=190 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
