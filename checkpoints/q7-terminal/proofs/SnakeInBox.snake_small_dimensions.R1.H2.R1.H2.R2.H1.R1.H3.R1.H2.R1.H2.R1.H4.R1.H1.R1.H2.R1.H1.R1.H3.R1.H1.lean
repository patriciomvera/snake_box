import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,39464374276,43759341573,52349276166,43759800327,52349734920,28589718409226,46181904453643,81366276542476,151735020720141,151736094461966,81369497767951,151742536912912,310099059052561,362875617185810,433244361363475,362876690927636,433245435105301,433251877556246,46981419032,249064399554955874580762649,50583172648986,182524567982107,59379802542108,182525104853021,340889143185438,393665701318687,354085430464544,354085430333473,490425409310754,349686310080547,490424872308772,490424872177701,85771840229414,217713235562535,367281180872744,376077273894953,393669459939370,376077810765867,499223113076780,107764757270573,138551619981358,244104736247855,103365637017648,138551082848305,244104199114802,389274098044979,389274097913908,525614076891189,384874977660982,525613539889207,525613539758136,156149175390265,164945268412474,182537454456891,217721826545724,182537991327805,437658516033598,446454609055807,464046795100224,446455145926721,464047331971138,464048405712963,499232777801796,20671926341,26040635462,30335602759,55035859017,60404699210,64699666507,60404568140,64699535437,64700321870,213330760208464,213330760077393,283700041322578,213330758242387,283700041257044,213330221371477,213329147629654,494840100851799,494840100720728,565209381965913,494840098885722,494839563849819,565209381900380,494839562014813,565209381769310,494838488272991,565209379934304,248519425822817,248518890786914,283704336748643,248518888951908,283704336617573,248517815210086,283704334782567,530028768432232,530028768301161,565213677457514,530028766466155,530028231430252,565213677391981,530028229595246,565213677260911,530027155853424,565213675425905,31947657330,33021399155,31410196596,31408623733,33021464694,31947067511,31946543224,31945494649,33020809338,33020285051,33019236476,26577834109,26576785534,22281818239,3664450022650534889795930886272,66311590017,67385331842,65774129283,65773604996,65772556421,67385397382,66311000199,66310475912,66309427337,67384742026,67384217739,67383169164,60941766797,60940718222,56645750927,302267762492004626020765840,274910391472273,266113224183954,266113223659667,266113222611092,274909317206165,274909316681878,274909315633303,257312835670168,257312834621593,257308539654298,556419732115611,547622564827292,547622564303005,547622563254430,556418657849503,556418657325216,556418656276641,538822176313506,538822175264931,538817880297636,279308438048933,266113761120422,266113759547559,279307900653736,279307899080873,261711418069162,560817778692267,547623101763756,547623101239469,547623100190894,560817241297071,560817240772784,560817239724209,543220759761074,543220758712499,543216463745204,279309511921845,274910927491254,279308974002359,560818852565176,556420268658873,556420268134586,556420267086011,560818315169980,560818314645693,560818313597118,552017926656191,552017925607616,552013630640321,3723878398533908730531425292482,3723878398533908728332402036931,35421874411419402932423,295012731618624758158037194,19798008903380193011783305884504269,24989077518643758166367118157287630,19798008894916531484673210390745295,2436495720376259463441191571664,36306615338876463255778,33797930334414243959014,1399409259918265690467661080921303589458157,20528215268028465947680331072147701,295009779833293012843761911,11151712112846070956213899546822663123199791354,169496529641609581827912319566822969601,4558164052883673346,20528215258356764188438848204869893,2416724952097614850520433430790,2436553755900015486631912182023,20852842766455126495980016861745424,27747218134252147839250,268413411801764570440962324,3723878398533872701722058199318,110876004631,227305210955804590183977240,295005647204103766481146138,15741011936721846200185857597640990,1938416529607403885466804317441263396819240,3819169040028045609,305890850151293329282339114,2476144861367694263810946142514,37339525026180752970044,305886274782447447846916430,37931064005943440937298,309521760167618547120083285,309522350535486500937535832,20771713134087657903742970188534107,302259497341767517918794077,309522645683402679970107742,309521760167585557207355744,38075268793209763008866,3495149591802810724,38960820573146229903718,38960820608330601992552,38960820608334628688234,3603213990211228012,3603249174583316846,39551188485080512336240,3675280381415919986,3675315565788008820,593748628017528,46712951164,336094069753274360757031293,336094070185619924984598910,336094070185633119124132223,26861305980577678692736,31584104822205691007361,340930363831959589640278402,27451601799733551108483,32173968282603196322180,348184804301455891679154565,33059466045735098388870,33060024498686499099015,355432160788891122726408584,355439244338615427194229129,26861594246142497984906,33945143970446965805451,33945288098829181194636,360275538129070279925764493,27451890065298370400654,34535439789602838221199,367522894778619702247952784,367529978328344006715773329,367529978598566581964640658,35420937552734740287891,35421207775309989286292,35421207775309989155221,120960507810198,116561923903895,116561923379608,120959970415001,120959969890714,402469848453531,411265941475740,398071264547229,398071264022942,411266478346655,402469311058336,402469310534049,411265404080546,411265403556259,48110657940855061549477,4143751515256983975,160547758838184,160547756872105,195732667797930,160547220001195,230921334985132,195732665831853,230917037920686,442057099481519,477242008506800,512426380595633,442057097515442,477242008441267,512426380530100,442056560644533,512430675628470,477242006475191,512426378564024,3927587530309964218,169344925602235,169343313154492,239718501880253,204529832726974,239714204815807,450854266245568,486039175401921,450854264410562,486039175205315,521223547294148,450852653797829,521227842523590,486039173370311,49586865893890972717513,4323948278252310987,200133935993292,186939259064781,186939257491918,200133398598095,472847183614416,481643276636625,468448599708114,468448598135251,481643813507540,472846646219221,472846644646358,481642739241431,481642737668568,423138205676134613663027673,33060583070399651058138,37487819673484642947547,226526510551516,222127926120925,222127925072350,226525972632031,226525971583456,508035851194849,516831944217058,503637266764259,503637265715684,516832481087973,508035313275366,516831406297575,516831405249000,442483380261475680100225513,442485446314837330269508074,35422054577399292957163,37488107939049462239724,37488107939048388497901,110337102318,551988661916144,37042233174465932136945,4630248007552471539,2476144861367694263810943947256,102284038650,85080734143406170344586155410959503871]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 201187423251894564911978463869164601481440933842584006504600461185643024006984726641603645478339086579251834942933260141458174525428315720722725658800802124035799874530046665865234303802761124221476365134201727124395639979844464439995595255386871374730000335777132278129506511571136477392946477070886314090657448609234306499085915018693717063453534370225401596708682331412119992956507487571687377417537273851139647400763329693573237250928561303264439649465437688606028173736620091580154255827566723102422005759370115771263393063867718963748839450273154667498211728811291997536633425639563755145223625699604035330405260406255240472215388284692318025794163184413652169716918517710372177375169769741454675882771769947360649264753645167750035712719061890167059992813495612567845049336996570734343293160483238301988263546828415163398920435902747162463279789968302718593671372950379392911547657212530605448953117420324865669170673032799889825634878250704590008617391936020801877472854292347055931120616914141039477386240893818969056558095034588718322899607777738365652192358961533301779315802260669251755344727523045223477196084923007213603565792474735506676377801214824559645996390443880951478829416414300353691788076670328210549118532172240945115658843950632346611212291488303115382732764509481636253556109817956846753678070437187747247738049865986396636897523223001010064983031544580517665545700116946453966650293111902899764879852271656455251929410376498097873952841000992114959570236125553768776047145775710957820165537909677371094160693260285110407715904276779017876935375877962918912944157794194970225979871210333778587275133312379987426548961075467887757205405156883735205804823201807491112768806951183939421409773190928177112747498465101991747223545410991754521671436136316982782774995272998791561438181037833725480689069932838513893470928061632308918795467107635486305297739016670283989751328044582595786137735923954179130233230658053921770287849117702559512796155676210202986817684056455081633643900989471770402075964707865658417209107688041317845918566349724803790494083001578645495439164615362463693512099940172309948628749316993582330961994519231164402533578811040295444756596718642750527612007752107894937924811964039158194818906322123256799059062262506822554271399397327098181756125027148774880656662979120387627531897541643691503721738064051215147400708337644730536703213151629178835663171979938164359784520823410961927400139675743124547971522660461914797962195337330222419391067372718926569735162222472272787352314341372482904615287902223721529568444280578223028626411224985060747924594262012551159195973600973367147698569128300380120605968126875571738198007086925518789332351189708404413125812946766017247121287200606470334120400735591654103820381317040400471856482005299580786603832351020864238897435062782500609826993244747552534080900359692453241758054596748938075090270557979740006526575310949649320888885278598080496203415108282451547039166386523504160701611223151447163399230838805144737212523253056339130833118450442134387825082205617109994206108229287652049237049254313454821693185640465717310432628484055324855064318767154395448684257674539391778697557577802805981229900916516408189920344825744957769818658296753317102299716841118127000248642736298499340516321547657977408782269005512325008849181036928625337860038750745463853189938591529778784648368660266756068243007913514644585517926140678837174366592487866415348875756831393912506668347832643729835806420493825231247402888942265507180823888739281668392323685804107955079150233186102627522994548748283005583430309801624731119612951929303666256040851367590968511361756301619993813259945530144012753764646776284144856354760256827913360112003091073607219881141137723671064132730262672803480002622472413059609773177437693235381281813332014556202651101924863286062459450875657920673959659403132470728006550026027584023260881968589547809716128926977730546920239052486660490440424098660883480131806827409154845219133834712360056399858879957633240691833855433626543210380941119367516560205253589152875944349554267336326795417049575105162053228273534828935601539677132814476923153022991745483374355095950019863142780949839347608368081176637932144951298)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [10385831804612796554405292660101632,37783417923231691837954,295009779797257621170950660,37783417958417406104070,2416692306525116194132773704199,459429742229202728121930252,20771653708129330985201923576828431,20771653708129330931158728048382481,20771693327047029373729149726495252,20528274632323753114790296106078752,39994558975562005877283,110875611684,295005647204108173386060325,696978715322273213097510593123601095463469,1377609913728114161294613526773420278813236,115708039733,19798008903380192885403207074452030,137392037979602913309452565247773716846504810680900,124238523243624787045550071064579196538841528406607,402469307617873,1377627865365445133047878256378329244537432,376077810602623,297428516934245598341304970,4233794912984699531,34683824423110789927564,166168915966490290139852170406265688721,302266581756268718383764114,2436547708761781862111352918676,2476177510334501907366596383381,111413072635,101211869948,696978715322273232442242402471338898133760,302259497341747723753034497,95841587971,389271950136072,382673269658382,170160413096382637824875289554914743057,297430878387738208871060243,164844231745512195350458477219698381624,225989287270827243716491022666669101886,416362875799672371510746365923887974626702124575310673613721342788,33060546916242468639557,112483799879,3060299007143878265346250642249,631625222361400860412625312357990850499402,37044485240394988852054,3367337155682124784374502789981,4110107227867452187326191244172,92450728571283542302379373168574775950909297824675,275159607235239617199951386381386388391,163510703383648790865846549596322042798,3367337155829698736959615800259,275159607076763946997125635692680582086,51428221706596478178171798169912202364641057486538438832198645,20771673451088921181441041186231290,37340479534194119316476,295012141214655439283819517,2476109802223597333220723332095]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1198444618165469615561799096270955015923862489386453596754384520912724139334951091614647876578479716688218951621686220247226338712745049723388905285475843163572543698842749941522650624024552627482598646591138817507029993500089242831255507711030272384748600408266428425453287336928442612720620842409669002688199022947869718424706204008119121773707377892842949149738733419267421409294204434218381014228407990976476060909611284533016413449567767863914398534284249310464785730206625659638613235225110083751830640978806573395950077812235478428295943913768059185472800859726910169753338067145957909775700849534444658492316383913562685435336096987874175856145491117252719284122314791014478175385263404579323611201300276391273002137064392025343481737995369278163300928556565637438815654666908056996181706717820071286293987716599146047283146634504031528331859403725131359388431978475266536927734699258192727773361567553797757766840767479119872043191937752476656266376635452859115213684522442669148467709119798145539731750135627637759655204246907084899341816250161397216563905771056884807430995430830671581492567791075584413042115900480212950420192201121444943864468240604694560752400618340128157548064079545470212124259294040085436331712530991237274555420889075920874189983828461297872172137496607714310864367669864700643598669474972572411702890712303051740700242407066974144994956816187666677931061469096339684580941798265326320223880362314986994085828176806230635927173224406064917326838050565886199651807649988831535064579947502304527182757291296084884506439227967704097843081301826156119760125987533698005320523737590363148995778043019310538809993351586829574892967385385141925829531431268190882878019491797153964509942248602128634743511779152343364876271977384684086894028776316397722858486146677218347416884894748981499580189820614419529586376502973590024199612087124721681330324088620409430428381288498017054939732545059534663671854631183656323483906559243135763855992043264608535925065749756008560802857619784749339242819058772787675765660383684583067274233069407898814205958135310242896964567369384502802519364213458934250286415411624525738824644389789348589656693250097663411359165953130835241659782926674452563083044455083496431824139208931654441558571129522400871187339802068454846014201396800546064482381676197354683570837199179606939420103237144187022260015461051352548374570906028626970408049151739837164279092914494666715484759435752113158249780497067494259253421860252671109860386545955965095552764123411076718419289403739067158074854471267338913602109028157625098312042626199596846073226904295879652213440465711244448527472912502645115806591899012972682207385811004519977145950878205576501279227350968496924239897008285813073043418232920244053883957080744948287391692382684829635150446069551352081273839596903042969317217769435356844928177601434194126120294341854301163809601388677821538795367591892709875503714091943141558056353629440178632973816339423875992836191586155312400058530345638445660)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3297006606999294988,28042366043830084113422,116242682895,30019174585553181907322048366580752,115706860561,113023030306,11285505692343544169766191274552645283064910903,297427483808464691270554680,4558164019866113082,11285467506272755901037916843954420189208646723,137392037979598261012378450374056088659063774942324,37044485240394989376630,4268572015819476077871829357687,3060342537476944929570284115064,295010370147111172987032697,295010370038758670050956411,3733767409819642805337719968898,556418653623441,20528254882109575451477268050908308,110339331221,36159041524856930899108,4558164037853320383,4161768112786183365,4143687735260189927,1328621886399743802755765945558942977004825,285334240503047360043423002,35421784286646000588059,11285227988697460951704356508418518347708011849,264782796933714012697695562,3773381483992360453135567820107,3525793483219680904740856796493,284125610047548079492994383,105504937296,3723878398533872699523302987090,2436545287220325404174139561299,279290349526967332749219157,3909592909584471382,37340479921271341323608,111947715929,101210297690,295012731564508976067548508,4090301396164705704361229620588,309522645683343297752044909,302264220284781517201020270,302264220284744117965886831,111410910577,757337734086956996078702692035090770471975590090806646,560817235498359,3837530919917458809,32912918909462147306877,1328619227943752234133832572466012485129610,4125668937894860183,309522350157131351114192326,556420262860231,2436545287220307378778097259976,19797929666753426852461062468539850,2505867516882050368063757489614,34388856743289251206608,34535403758604379985361,110876399058,3179184782133857213496648734164,295011402660312362194179541,2505867516881996362251624388060,111411238365,170161711527151805335215302708581570018,111413269987,170161711527160274309584880800893703657,25151445798270825302425736919586282,25151683493646522053589219925366251,103894128108,406215605348744638285911534,308304126421806471120229871,17039674997348030052505816549367170410730165745,909962346281909891463006439072816844404494893430347257,14273418940984470479005667283697442225069757951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 257814070410289057801456249909784013888935591585241329396729149775951602849210706088486600481729560859371650340005018004657470519357768056965897442200139233772125928267380663451113208223735344777951577683748200046816689584693175430464420637994443458934103954208249470117396027389009061022403174320792689919496002395906495510203474906011020411549798132042684489836526335035391392674291633455605655933196639000860990111273002089226330532165883998409171854712472413398413921801850951104932835794088014968588985336545558379470380836582186051861494485350610044458481620863820776440159513156017193141156583553767721342603249563227532236491626521593344673744836657663141773281958475060165988064805825050554427305336546259456600653129713393583827251280932092539234632712911617145823079344688222326467988627373546382581253194099770711581966313713257717884350900043553904258158179285518844611868461051857739301898506311805079920901847054834311687924491330880243623741556771038935181033318443887392041061269350118443411428940480543878270403705433120439538145110814602906008343597431563162250523214693778418026494219004406133995263160278876490041881296574959037712932812337417196406552168052110136604196801954604254710221766078594123518740541991596883293212695591340413562752628218818337381059935182850279598126400072296536608949059372803856566256393676332559458204504846606077328677199986507997661840605584128115625906446532049440670723043216464522322865012383875436603026922807751936914819941447078858633091865906859715899546822152050536764329802538696525614295549515270735566782238492084952841727849348217847628666437071615134054729147831099805759231626541554153629340437302235818491601479117274188029719557006709324336798689347807240149740914482540527491552817866560533840837421310165453688509912416063805957695899886955232516358279893179954055373663276385414547030492364916443309470615285439817259661904586667970067877493097936446415160909868580510122197215050867948378681386865470899948633980409450767779364909760334565658781613775019032693975275713117420484432002212689056277391845263408755367410147679000697514113093772187968781443263958548575346280756603640877078456868562184953839571285786015277110207846576805271436149446658997815934399712699145169690994074829763827818487925536736010069242053685241957189480217519106868017351136963708191869407364067450793749950932975969886086591178422019168753437303807055167402498864095736033404607823656653132447159596900271777343922666819118789965232898575874336322228356651472384828235710949966867036085743760537595127551651697411329512886049190665330284992758288123456380215325804271278338362089296303615223970865024840470216465349085423659063121307946876552624534312473849212198493959007642930601440700826169690876234874201494976550504451931560542265021604950139798759052712853204947094231549203952435225933374598747474590688122677827208762644726584096510056425054019272015275543526316145429785637148671716260748911498546036458468711255054375632951764403361820763926531501459638057185444068276193878698156806909574107022163604897059365219521975698606929971529201)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [106040890899,106578548249,233350725533622075967346202,2505892906980791633055864755739,309522350535468912777795100,302259497341767517918271007,229723504830265335642756645,305894539031988820267144747,2416692307115412004495775012397,2486010904538577139145221510709,259947093637232298174387782,86177912391,69426055999467064766223162254137708473614260672341,111950075734,102284433239,111947454308,86177650533,2080007879580807646696615268203131519113065,2476113429296366255859754145642,2476109802076077461208628729707,2535602259293131206185735329644,3909597298772547465,124343862817267290951641571070823512378324317529373574197153672970082388942758648540960669,115708237726,309522645683343304463161247,309521907309161797939828640,3333061792832952225,171890589009824565588567258421154434804168958666164748718674347176697385883610,124342345084957731706841227931822591467575393802396801448489851398515714565748165974562815]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 14755254985536869389744367955520367039093597311726458546213768395959386893024400068004231247525150126958526067998245616511037784707982995161379227445897126311712090023362536819824097606135172137413867231950032416832555600012377737484971014961094740111335954291118390284635316134299714455451194519353286322528696617176762340756137950050763037383009219332163368803510607099194780210058039133899474610043089645048777725325857348871894657779237923532975674563128586760431150246474405226424692290577768892366666805566983624243070182344648372209824205197213984893294862062593291497361602447256851845449470361536734699041620962702516790751239758543701759510539571640934909929359151590800820333237883409531224133921758172368569278429660286330027628002268854007918584712377965902997069630823887051545269183589014573816776946151789510333363993131834500531161519495710288742584536129246611834084256226933363653415596695054895568967036564685272625999381289159908174910793063157761892016538771875129309721819381322399887693379654310112925049168873390800797530725528666959628181209401965191113586738223037331386303039564703050286274864256377256649378624994451345198114752366704667150714127611237410011538337960010544077920512943543082658809712876135559174550672593074963875849442850045524709057780703233344360550589892353322186080922787810630856722457406514492369828344455667903484795547238891413361627453932310683144072125332428851926674041432066988549660858756931393239141329688819282322766866416551157285149478678200869198121644886855336209672609928863939098076094826678881441653448555311408450327871946469795622190961716416359831222001900860760231044545979380957776652792985771155865288944560651410261864494867501427118797672515159729637268137618738771335510499486910585822953841920757916984076986086647784678749019897276448073217674595486342610024352730616317607558967178242765688080942985695727556632160801809998575311516038770335664552470270467179204900022903972353187541925064227560118475774597700774716129498517178761243729355666379207989596052794563469674042360662229828829524751232819399523230010340436679604993510793366266649110860743235725659146472816896462555604531943590759686375533154184179029209298453125329514433347238567748711100903516376228490237219336068954416556736757770416666052384290522851618556468120606225888712036479803538744454353313780945972613950402420477063988196669757129486682042913906555151290785919143427276391981303630645095052489264754195869405129643766192223079898656689811073908120529219799183472238630628219013360431209898725338567728063099925401438371938509226788201277016131032966407906365126230163733621438227020669355085905089108886063862354750713837168876585654008324718201982036535304686350589841554383100206457637866184591869560462116150287327138686965121330172662648831826372240048826704983335550588744)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [308304126349755473883502631,15659902105347867922403093850658859,49587172167257499637806,11285227988697055283705242846443955004296304687,3763491271455589190032745699377,229722915021081259393620018,3327733957856566284404843780149,303468865919259913826801718,32322497081878637582391,20284737199339529108391023922518074,691536856232068149970167837660586129233980,3060342538362460707106332809285,113023686730,101210691659,568738251149200069927225533473250615135147469326948605,115168155938,38168407880761253363155842738548209573998172179836029230029182,2525699943919648548762325555595,302259940099654083966474637,3724023470665280180544914332049,30507289554499599320766981722610067,163514516813421121634368493584330201493,51227280711686628446570070879010553821165231308355672614508978,51227280711686627777204653138160035640196669520602280881428929,1580866750239539890099012079166035132465106816573444063095833818390030876602136026454782515711]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 21397586963535446006673694150994983786414039906016258888037224866412205076378113835466325739861589705520610141722970564436768737076558486960027340261063143408272976264431472257847236013994778216686959244765003658046241693073814796740337954987785087423462128391851281692677255329755651547368768479931678885799006916477279157980351338290192203046942153522089967327965134186566749552782599102434594534329273310356887624464015844541817748666334530556243442973704553159830298620527256233835455390713487147136736350918294770817583062826286948487765656981089875795222966654898429286282183309692107409612002054902281420133220866466869662674675164973938971799835415156766234777388171867717736953488122582328934502164421757734385715992431325679686164391864803338978069370300511148814557801181342729046749457054354816140795948081303691075803299147781829213870419600385152040999289906812442396743963910332780929617734534475709167260607659010036842341639347974162974867763340910991056603170003899327996399971354054194208777752031324004608725306195443474377198934485816143906932195291876361766528492410544898055077433237796057187926219626968886401265161586928739912486781010626519077861476588828361762623742576358712736805043426640803743895145942405797590133162122071172139695434723473789037671154819152280381303870285246719332940758151084904778797879669236717428974752169319598581699630415541725375704750384374251575612589295019164324619970738399951188690314281111851928079475129234089939593784573913357293964498656034805406822402317173530804383712520617562859715915655406855553560100663221664691854459080641610380913706156152074117867264956296152176921257260195310163480480878683451669910600490264196938053603447355928937570802904320751253115359498851554676471449914540441077680756908647503810951119730760242650335556429018611742978125534236236881329112944994893760283377292715074273763827685636365548305774226737201024086059020820053035476917910549285929720755838525859938455161994434865539686934811443507478911296636629138385666488458154310912508742521102230751715926955756347786838944467345573788820758598518055294634336799734029544667768011464835374816241986913896948605524849060014793786132844449953609542632580467134580073225024841727400331526380524235482710625118545175216775942859417628649263677240824505689287488075493591045751231173392755054959943182106766661082148847439275869388149669852789995246470987381377885193650154994630123725295415909442350405741097038824820107579047421723696724328267604429546990357088407178248696176496597369613090211263153829127261620446702782382330444371808141914367542790739359312052791836523877386004758506981196564123153992289743710499374108298298913702375471042753063071378661086213430399374754483684328482110888706022901037261873964247975397082535178350115766423987889525928711480423466238648905375526506127766325757)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [568753597407057455387112945835509138894272707736803928,3050435380791761079496077875802,3873533337514744411,3873559716936424030,3367453216250228667708292602463,3477168184817031776,2535534551182082530048075536995,4486097646648498795,543216461683314,3367337156862716405091914095221,168167626342667077481096016652961880694,3525928884092087371734522665591,3525934945249684307706268228216,30507289556917450959996240072022650,4594162059823225467,2535609513438380739713577196158,2535609513438380739717872163455,101210036864,102286269057,301050571450086497807178370,4017560546137807492,302266581756145547311454856,642496313524927797297463729718893442898579,302259497341767518455143060,4630256836665088663,305886274674471025134770849,30505982130228837687531035611110051,538817878301348,409780054101398350593865513102706999626550682684877711342022826668,11419359166852073017717579523098617330851912368,2476175090564401294441648298673,116241898162,1125518863953649527792207782608148443378821927966350006,115169991368,3369075193469049545,309521907741522755330185980,2535534551182082530048075471637,3260977809441561367,37635663859645491682072,20771713134087214947693629200603929,301050571450086498612484958,568753597407057455387600000965774799877148827699026829,4558164037853322126,2047306887022579688490851536068315897928594,525612465724307,170161873994442462489728434451227777943,166170944227269789916996069408850877339,3410745933210642414891951165287651869505312908486413024279671381302216,18555619414427173265759012032347780305296301006,86177127375,2505811897879768211249217575897,372358007887384040822152155,297423794045288006176938972,114096774109,613539837320187,3410745936023298946764778522359934912370344267920432828477611557919741,4149647551956660516818740714495]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 103895047615239994667651316924675479966618596414187263872720863126139609378679924392675818612688532342211998957499527149735115221173639766296058307844334545645155069940414757620822341707603742939166696461476490750271757369737360559692808677900822239758010865456167989786349937613222052531437665294791172128197777290241273329190239305721552171156569369231550789682294619794508920412150631383070248651312836949117712600430355953404803316936317972578498155160200336227165616656071657953662585887541803408599130568461951068031559969338501896959674038781665768322499431463657288600794342604932899660311146918497521393521466564799405577764723720000336510315107034319982745423831577726134830736206474036936680162320796971327871216193401468498626116500010162282729847554544933147161283714010439147347680068817180944732039116008263776198856702373341448271223585138877155848294762492367735968778720291748444272650441501316098880868010738345961791148209833968598282025667387446797286588878064657814178963506476772590722880938362411037579364258826304222235687591293799078037765758592114305652270252534994541646527547612401306821115907224296127175688748680745594054596648791281930075424882993604909855578789050247476083248339165003337421282473403854336060349127960482797474291374244308341397053223762626463716838991846891678370008843937663613526043348781097444196198634052089514635450812402491759508660648526538516111033346068208443669283606985590144726207288093537497297362953677323503114584002240910030937813707652885582941285805450751614851062891310873711727717772909300376835812491085711910931056202524374638830230091342795349514933935734341136119641817448026208928628304948313434283688176699130114999710113506843610809488929762395136097250425363522968519074609246960072979069191141755441884594209114261096283955972863550197736304872372904015145147988895463094126876920000123552643536411843758361752294188912864607173193469453853248972589791469542101777414293130828933567029179089789076235265315762857514519747382294652380756047870854554116726082594317350154180284664071910813315129810349093869090076614853997327111258209791427327492937446824512799949684555661710946665943399309224693668943596427245229736140564197171786732586281447608155819737420965202652176682074204303742035116683710697043459593086119497829054637267076336735283502838613116178262493367579125130910849449764774723478122086033182486456109702853362050145319067247801796964877909460664766333164991569238377018834287983414493445255986781857664285409612787336795187958010109992511885144606256828032776060271631895238159612253610767175130875346532554881095818111623527292311391368128376679687780308060036279228196814237458255734588486387078949325523065824421283407398501449889204037578212191016170719982815392845725883785791338002276609940419120084154082565468418057852172565540660363721294084923865416857383184765022585145977533526025806452085136212760116869324518937432511668329477277570807086539724851741758484452609900)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3367453216250156596920115141765,3367456857047645353179303517319,301050571504129690919705737,69427929370978693284559685770936138148230950198492,309513495017344054816709857,1399409255779554689429230941960204286827751,305895130246680856574729448,3477168186423909618,170156843362579415745483772752447839479,3098610698277526776,24341397401552581287024190825045264,2535534551182082530048612277524,3410750873943483162607652973094761018854395307240384320851090466020715,4486062457980919148,3525793482629385094389398904173,302264220284761710151933294,305893654146834010986519919,4558128864218127728,4060585991253355815747913457009,112484326770,249904681062567996982391918669844487539,170826325168478843970102865678061706629,848835325664647,1399369375288560208784939822705194788232601,103778035609664949464435867131539497991435289238942,479409889451430,27586582918801562721491446714211753,1043088254198058444095293502122032658104679092040906652551402761110005336123729984113686650360,11419359170177658382528886135877913146030300671]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2419217078314895860918194941034750071087749572318021108772276007033563762294970295974383676838211173832311331623867559682367643090429068245901842272556505746708354068226185749099274958322334706489421003066572926923129349443892304227131301491658595037811223470090611975532138803277273182864533220446634243881855826782169424741539856716757331124740342299623861718648749495503551589663006500121859449957088550973406744295451788444008821839405206044161618844575167205322972016203541438403364137613686777782475498766636431826755329490598541392139438782949609215719721201390450584659201792180245440405674492900400950023890147050246629470647227089094487462239216452025904557706043968107436036124051985574381967895108391604867954941433144639885578635503842950863302717090151077252171056013661388323700196844746876036572942089482160736192744374140465331092577640890856521701269477955614337399726111213651852498213881354229064462464095947615709728477539160201787804907294215085214022072650254152259612665346081523391812687827496003273385664561058231309437459661925988022241437430557570023200281451216891121461917624851853261541020791852248190943820686227569841521311057576117777192628747385399168027499694921971340338354994894720104854047674586456543575125367532987794597301816328429390754202854918951640994929094655583609789238158395685149036285486074943499605082667431022925158764310008959803170702028125023759329020492640302934248385497797247810588836120507021736003261888903266001337245279290962733788753637557443927819843001760592072783774201756515188217307002699822069090147854495646346665142993794619131712855600865069934807619730101911466893176113200195498928702584822219103763669466595208596217335978062310172059477204310914329432670597615466313257266726873302084205713747583654134682684842566157312218756337190905648344721800749112860027920243014798353286349831231690378018138444915382297522386692138505807585985891117613466032851174247722482331382941627301678483805779334837308289434965224403134581025504954035944042348914033554554103072197823223490060177848334066540916350083806669033210601164141768730286159559429627014856936717168954895588836430084357440304546647694695694947706157712443476247254410101279461771472487537026618112832747228062673317957812409291098443273673182420023219756122375637709035334396530996806872833652726502612794428319016555037732100603950378636897479871278253201512795799382940883674173313535934399394411437603074190484629195788131971482529036155069727560242397389823965033409574938898582063183453840047993145731857077960923948339026005062397219525106418136231042445666461422990800165701410463720878726746715846019606193890319551032464675662560322311006772009129320364241369047332987373601247869606444111080808777040865617549471200623233821155894285245511001065657425599577152574266491706070709089483902951188355504298681568349)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [206039913258080851337445453150632058379,103974409429161972156931596,1911574070405485507191564213776,152214780576929233297872165124455013906,279293744178296237845061140,261159709220032413099564565,3477185772706831904,568753598209944178214591411762844942981309958258335440,556420262862545,3050362845242548135563302149842,28383391723939022067910957693184251544495371693373675376111851108540489451,297423793991170010300227327,297423793991242611088367360,23041728512204031320828364357771009,398071260978946,2505877187993333316507334778631,93547390000831600817661365807972285560879779127111,312683633447179138894192036107042767696350279302757249913857417120,383167002414207952024024022901933364040995227887247293,14273173895137364649031331936515431547562926062,3464665830362206313038990213831194650120331788788014721767908023902194,13381824748312967127710941687586333839958876147,24339961183164980600138593871470581,322082089311774510496216600659485939973788523324597874619555348312215626489855]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 133013026192864336909984791898020573203799704376065877821364426838033672752936696561499198933377639397702781355825547830790082545346715148000264005410428293880926770866275723173444186061078602435450445727397249784066401926065417835763130245220185754646933660822091735790653464431792629646270915624832709447140648735908122923413335855907084013777724597351189569037847494707436330580663978377894274287045760584800604492980354919647261070694328731930438864911072424473214476379654246295353828311277547916249099562760410263637323359143993719892303016901718954509793126583810601885025852639857647870079030723144977713857171023456768966665410760601558753902082724190243285509258072873153400956037845559317663529954131244911162632040725511708124154878205010314448763970418259579452409055946758016944479292128812071236452161939890613377624941386832661728438574022042715642536617569647769595813255554033025938230559405354094275089565533886520972547446156383886974452531474728062951180007620707713440970625014822446548808247647398801761637341651994463080977395946208318315474870834773822797394989398808418439503824617379560687626406989733469563857449605810420574360644334772498167231206951324318946010364069594396345365044294336196810062364683154808493208036765153090841973072522924228911323884171094053384075218735776266151817370455659211003732090281954946823140065777204360442277512019180808119159409783500474287125201899174728012270454821126604758645319603888402753204063943664430000972236041552604610210357276661699602062524923329338051947032189635465423236515454538691731519191788070991513457539442372872225731498020170743140000531309261205812520457592513010245047946508049237286958393063933068875349040596093465489648043875843111964794992710132702070971471663995317747700469969326968856504266133130664352705647680794337526225812014619233896937893297531113397811116461957357980675931870574221886024262488934872536049045683229573661738615165364704562707116706866558875566805963163230246361483333637140155958295889843494734846321652794483311212195269295719213203064355305513722636062316859538912582863168847151710109184193526463264984397197394335890729858346574028274450219752680364061367711732329991233974997365775564451274824171751328988178255041790128532984340821034647177368078820145652007563358690804151015950120351113060788798262647808597187399222501012354293962449013836436881612132665668966638065016871903663883169665335618945411947253612369880980718354710213034300848407780298413543607614006618186909999072012883441945477551022606746433220677531248650212285146689709268073116967111203207567729406864616909624014438722723636747470412508332675562617322807949195445571438716795960513179865934100838616944250255238100216874447772495945494053992887533438427329482478691255770516919299969148330416325237382003009658381092440038298639959560537137763612648801967101)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [114094940194,6977792708647046767179610213392420,3981525156077117477,2416735828444918131146063749206,9220451037643498783299617717658833706482263745265267941537,15879981803174877145328848730622668100157972644,290176290326257328072138917,163514516882748181833598999623725949094,38169388740770247733663846603466777900883134724825395581067621,28383391821024996153395308422231088719941110014266031188357539761867759996,205386253494550868069455249742026383743,886067531774980888815791674404066524096667711112454546,3370403102197010826424045772176090840814291747309301992642426244866464,125837957320599333676944158257266579725577964884606565115719550440302759942381451537064403,27585225975720745908779084602286555,20771693327045110443700620541338080,4558058453864948194,2190672408843823616670666120025886487514428670060087569508412486853292274804793040221641651406575002146202773624236603463527723049471]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4396312653568844995023156797212601602927979117365569273604715661675057435853720608724788439139059460175448700611719042118980306675420827728794170849188077683049680361694685063739955854189786442703912549242296768086060653305605142382341262547712018768195209899917310454334250273243932902545158936124195183649065170045683253655900692688141744239215692099069264194503576163008784918675566235542964854329733552369674098853917374109112463714558274506478179635295926748328191668962415689739867636863984239386905296144055175595790430785602465699581530007128978398412207082175116328990568907060119664687976138203290623130718447769649331569376304191834710427396632634752213205599878713147935046097951547201591347218930342177752862759994034605224869173230233048956233686474195111614586888802251973892922606118960373417392348407466638392833716502264963006346666479148340234828143886678214433445189451244040681327486438841563146801905665390314942108182079262348070094908435843070134392483218764390761691270428533611438610442939775342779854360134382404010316987756303775681056137172241085947662636312356225925750453892583683823805671226429881147453878527175224601479208789855504257792894748828511786450575590655723412108536183688437338551535423846626751457977965989228327972014101164199870887832566660770198758398706255754194330032945214527458711432723912019591869342771077393373019073499408151701356402274653469420175335419956299230097816065510225235772716748274243474755247286220962623531089596584649658755011714290597795494748208107817193093328954196014621645803071588865784702520645088757844323176656810447166232353997146108567807028474337390370181538431258138899007834131059342975610492822006122018334477974510924033335501680940127575074126607191230914152267112898905800090962018520317953981838337036222361617262075105700825012601405732961020091530620234218969833952917561589958703314684528574095959658738546992473326650367536225332212640350433068492399810381508889753771671633438361057174706452709277580006181699417568527213628205107780333967268407542167957523353431364696252263837543401256523546754586858746050410142174662653657164760293816583542417797463264702683874613507287002933830674629190639643555622483040368314994952541068668276384877618507140485141829409689809553089262242999054012843143865114675803504688379037314034118746096143571074689919775565436694168139322684042349017828922479900021581849984096770921933095259376561639811212151741564317771976956813791318167866700220487808407189536439663021352310432735629240032168877244856728215217271421810040155384378471672717906514426119278219138691447188114150436198422866976018890570942353160734111219280261227056110862018312769497948637768565902279903828163353219002205300530471096778484274625289478707152719816865726224427750920142842169032286593379383907182361993319811265068960637252015390670)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [25151356648453666738968737533436538,309521760131561170316042890,110874043065,86177981114,295012731618481804732932797,112484983486,696978715322273208258412699375977610355392,295012731618629172310713025,20528215248681076870153557364744903,276875449492844469414929096,279289906678977981116523232,4486097662754628334,301050571450082092241330927,308312391139695820265956083,302266581756268709793833879,1377625206584855772932120388746023237395352,69427929468987326442210858436019651690890793231281,3525954288801622707424866739123,16949600929584232690835576054932435896554660799,558585465381824,135413860265539705246786497,398071261111234,745365110889539583637090106954076850871203338869973958,25151356648453666738968737533633479,547623098328008,15879981803175201663877671454070992739479725004,2466199023188803830856066737102,2466199023188803830856066737103,9318423047626503409786186673727983656077586153819146167250,57260711428554146194387,103772192046643550156294642226539609622873756804053,1450528777407603909202631069096342606836072459367129700399787102437072485750021629581801595887,210649694637664936385968969947888870753071644383399337065921684466,116925840445514799119525215883021491739610736829428,15879524543437557623730047240195738077207077878,745365112495421914993350205232311629571208830372717562,679657662760772760509670207339178788363493709241205582500674708479]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 175526745207358789833024082551734909624688604775523403892713931051299174069878784824568371843328116904019594303569172303516881024646013804560976171894559534617111901154853603654935938910290784853400427238710661736183928141305604616523427924178303469351535568501765149260781722428653177543058502598085931048891947893977572546530458501798301985098887894017683675900282112319763008411206297936335689523652829371371214216579405747690248494462416963513292779575415920053627861212869823660193765933273217105293253781791473644657892470963501082281038925689332341063711843727769101435924441892419395401735065139713171140003841068818711762732088373296784273954145453061427517475928322016323627938285616659081648574253292853512566470352177687290816238220065518918493888714648391724453706072125550648756765000127256141466275553836042571935256062303642524937929784910437790740866236763237264037634421888608119218676109227633114614646772376774750438090013240903655795609338487482565340117564931201585753458494877792244386888308818124822119294131676821992712444189497344964474714696902239653302893924759532564952105483602784502932343520624865927669951383499221728764988119583378480873878503484764590514806195317259354987367420244848729670005860822869739996022449922509374900976269259949392291104220857875532101576427788296893220055012836656689054732330773073769585263318942270756346327348062784171984674911269415374002753497811783206387305899156959534487967242862979408357229760062616635908548831901611118300711217321547900559937068935300703422675368527960202635077514417052422860831923876712398270949622061985371864695789552053370969858286095204033009946476363879200159333631072791266564455025307618262744462334812743405647848019839196274518418752745231893087751139702808005428298609842811306717865415463283853618326831392084914093761755830647317584863447099186799180597808573995250145772279858098825899333047818869610182858628479035354428450234045705985641927612037419367207136876512518386774510162184418882207481452405214356367694142055464119304092923669842105484170353816429991943511005786638932623470595900623038418056280595457832289889265083614525839846977690047134824015033976726325752973764361413661080022053184868986594977210835727712629331275540387251966684641392463775546403104367587242711161794004267124358567098211582182018448739851282272264009550172492876122976423407914770026107681496112689004223321044460673501391626967856319713929809842566622215709604565627145204525259713305391025849409252696934485088194093845692066630515303882011651851951573606494133290717847151874240518407125747972195801399447938274471424817791420323902723845142558919283835538514662078414337465436123574698276066600885497073201659294080312803063945980251478956201826962053817305558939113929479251615450866827600458064093898115040061091452940379699570695244064280230369994635561390360081629045313419602122458734682534985775046840843907834389857773)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [69427929447209254959270796774363676815257627698346,10385792149421420763507960182351023,27940871159344411392755513727099464407032173928175188981410454333106562243,4107661106390148293,37340479868448875390151,11463960657249459000459562330048433695021507792,4017692511426782417,2505880814770864226801635992786,15165884357547654417279522900866844684972598485,11285467572734236879361381311576828191057781974,2297850062753575552765051282647,1377629194593440903454132099538325043586266,416361670498068449426101235063283324226977749791826266885349057763,206040643979423720397431074007366608101,233348806819799306192463079,1393964737909532843534061934090182842033394,1377591307213649292423416994723047752508661,20527710128039209132660996386268414,1851306237761580915619839334568447720432904,309522350427347328756426006,2535570819399428864289484547351,37548951416073322155876458832458521141635099320352521987736062651815044379,20771099043283029519889975967917343,3367337155239348846026281329952,3367453216250156566133521130785,162184964378319173952458463128876819748,92451130262400761287717448157292766865372964529449,20528175640647991043404181798167856,2297850062753719676750562338098,305886717450398377432655158,305894539626554149828207929,170826325673629719019530603120256787773,162185288936486913341763872886028019008,170161711368671304890050039421673940292,2436538037355279008066840503622,170161711675737259902396982686874740041,309522350427382513128514891,15879524546095850801286869470182964060409177421,223330831507091576362619126708074456403,766337662775544841571904144853946974904534365144556888,2436534410873004098166425593199,297428516916231213524133232,766337662775544839578062151176573165548823774724040053,1350403945161003216425340221478259783312759,19797761285142696344666353101841788,20771713137713991721917798349022595,309522350427380325113800069,1904777175723238406190829632942290782101222079963575036009006360192899538852554158,28272963787328092682926602237683461324578491394678870027819406549653792185,3377243089567825904003596887483,4110103592824771026743878428092,112547045106939413021717044054139475566551395607997,28272963871253847008495518448530316114774245687722589185989865843491743179,3327738795773904433511942858188,80427868042682279378929997840485328337,168831915732862107413519435681663067605,1383075706306169596243650524668088471037407,276875744892993014443091424,130810061572923127296508200649235032119432618911207,130810061572918474917373493479268696228747631601130,305886717450398377432655342,2742278747829397427980647132936798752628889906390270529987160493650025679834719743]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 205471344962751840414691731817852077983686187762547426868752487756838045702921821793084046919215652934175113491984432329994192190137997266696520814426320381351989342120156810993789080270482621265521915028085165170951058288689057625133336617582212154763989595502852220468034991627550041046638661773971164539988751447824507013613238963973063252963059477613041223256952097133753330781596077158011738272832920903179566455186712686087128524744250314570512272875437730585090432866672483415863972200632331996059088209614225977302079783197858419881987609516569529175881203751712304782601640708948082250920624556364737213410680390089557727081209144656058749600576817462944212187331051573267245208176340919515128998424351888367720252725258574130585369106479148435598232060082140149064355409453647563978551811041239857021718205774056803679214198007805627182596377358918513468748069004933449691746454369933632143786538843523229226315537471884728307448756188775212964572360196107149798260168702965660973991454358171310621581168768946741495494565718268546725242519542628793080197324123799491055106086224365104239348662491504208652910480353314508856650184798592471942617346911439114223884524450572728754036303909729575807812093018307337024447729235760097434896297298843691408601809461848386610706900910529603117164257330509527935041866801948679386879611118880728684912381437672245431342990800210213556765478078216042431048754716885315165889974982483475615078174160734184556167907837467723785305500628024711450713014755496781237940352703241241437058035693607891908308804504658060041089100376530703274762140191718645221441862349807447013002293448799259295640938134590476977597516409519713267838766311293636171239468355431876276106303526391836872300940864457414605745804163702659700803127790037407820663120886795072167055993305868026733647563362462606028678818831231515672065886056157663891059555739666988446438756536004406863695015483033394625329863232990136655646011176545246752589993358475209071635032681060286684318909538086897398263531659808608014792161243583456331476380118745492512569851864791158053972122966841027014082257859370273309542638957368082210636504576664887658270420792199493160725549455960764488177144510129304758431392837884093461977174252119567556032472775800804312414474832424630942757026999001464444710158634627991047552096862345810057350770596133713997053801030109850729036526278396780184563683727170072768343305431606506868026757447799262683669055279612215495654574960184749799207191380202628638929493298623533497951676006864769902618850594382849705795284640801770172286927930610205166000721700583889004340100836630795697634240897193669860471073711023432866895792294653667051241598907222614096822916986530510640359482477424136650467966738219277348614419717766581472195452230342991377086975814564647129369271531742589764462859522725202177451162601766805534059422742768051258861617633552865466778717)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [22464747553783083074962651694831483634942804551776245116745851369236639999639490274817,48110657940855061652994,33798308702757936342531,309522350157071975607248390,106577569288,39993838276458336888330,11062476457633725568531734333339169936258508303,92968503021346803696551604646764553518764157447267875841679179660816032782496058085634298538209977936,1904777181465491366720780356074060849104131365272117260659301266149025733924759178,232516745528278447466712136991835619842576574139065064091508620498053701969580,19797969280831141705294171406476973,93912765736872621962517377654150092937662607009459,55620057737554459026795197073363302963555687212502264708981602712984615545462850329770995470431675936699257595599,475122753861261047038617297,35421784280022890718931,16771559798554946729451851602696545087358543580,237952743860952050345676086492501518047,1377625206584826056324924623715217712555748,559497062475306666801768594696487548192706981134310475413623809782,12349938157962188010422777475331728356993240594137385252642985829058344979533640605423311016568581,151276838822915296236484174960888253208141614425865,309522645737371100116920076,2297546662588184429117735191256190362509727080219606566778335742432596207090149162,7601755623432095908502438599489557188140212823099854432058,4558067285123475259,2535573241236033247197529089852,4988100291665594147569417436036890764721543288716634760678352596641625,30020472107501782376681581764487005,116242753374,2555188038011349669471792015199,2535609513438380730917484177249,20771693252083591276742741719295845,309522350157060980490970983,1017766367496549173514978960913362285877699475059386225,309522350427345136446744435,29045579300823467150449069700458356,11419364617354472035496219675674420680334813051,20771693258128811751523142486763394,653698837713994273445478803336,472846642587529,28883300214535773545715035251451786,290176585600294088685791115,11494512734572194517037254677772814274352395783535203134938259451615688687699748968926419341477142290857237879399671934230591724127922145,20528215243843602776183006163019748,51109002601036319313718984264740025309199124472651275568775768339486843636777511020518923326413051087020423260159]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 693923842155240827171541340122402127429090208120092554960340910484412521208976989868887808723800158020307817104562230899167114134256159251898075506873662153896376726333834812564341767771882178970843394121942593691620039262824243484526300384398373625073304273416975550206495692143023435915960303759499859950385550404781467137034213331736097102084127551601358004951590363609399116994251362370993715193582265486049637295412395592007804045551524810852492363444772793444612752750542546417797972865997953281079858359408518104675701875378107747724828373725551599600746294360135975262316339462600131408967230524592595176955384201585111824666066043270397986150506160216339578368614505051448702257141470772170520858135347857441090352591770663647516920859144996166449178292688353462855064814364501835462857043209151722551474274489895624693940794218772289286409922448592068679992515117456479919857051677796997555775274496638456222835942833359596729077921580581856873081260474527406952163710550867438527154578534647128543945404832448755895107217247112330797256079238706202969490376855331082764007410869470577234619737004084170451616067089508653515008331810133724740596564099172006503196097075670138499894946614182460068041776636147845635497107627522143252203106600793582192174120970426875512197872852546506122923991965054404783101274150267023333349020842905976799234441220702833468686406022720846216077369231898294944797679039129341171595722046957277876682945069573605389399420229793409492101790199584476486493341745419231915358091182156793216384619689072999936807457168714372760508572391520468227863381665694753664338898204955859442861504903434516261743912223070056367299331776483409121668943343502348071893996693235133687674274911319641399960973596873816589968029687001338147950707521659588498348819390460329205984444516320665024878239101853052123509285760646350181773761191862374308221712677382621232238263758078354782563515435559386970371371264571210937388719156417353937716857088984040075562211339133419607544885477958039780401265041939200062323676209858111026852430246273723098429872547049201989065483550983076483710909634978699583331432976827764947070800817046880630817165818188657478253098361299268831934037435247008905552182839059429818081846366392815619197965398356320319900868431290878809277283740359141182025226002096379165854591404445266737013417563762948454409489673270624293135296938954630072450751471909937864035159722824533443294541640350966564352447064280092903030808247094417917895797483995084183930857030730204884999288284361890442562853958558884644186705531922330472261819416897323432001087607018799406992625615649550435658687328113486170127101494523398437377553786998425963097622401027103093123018870506166486642828559023723407209430006255656539630076415142379746141650064389712855312022406883677571642837683951702129761156702937390625849999859137719607579775024)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [416362472740974397724713628564835308985267258786616617238626871687,1377591307213649292423416994723047752509834,1071643163854957671052601966626811094614135387004742045,33882709760429570309278018009717317331485576437351950642280987123390670810485088530764753485380072584591168581761893987920383]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 73841235352343596010752481324632128727428061512837512035356370058336087779381588707730517848613879816113811554774157582017223464947866883928372708899324401684707554926689388817284907252525964257546072322177860140692905490759768387140052179101538124011953652604761503406607410158256615406085141955186065057400268303768995708988110931989247454110081533429751612235469334516429506280972407631493056594151915388096742319082658758544949512547458408969825591094858096861187031937455972760756667194540479732680135714545098278253415919803294252662591222669634970529218172993203560050565939785185003589001504046515756999960706748181484889509717614349366167639008951056267419909382651269529294493374301311485815279564483897517929328611102452187249254863490573548067143371417097476345258766435653858149297841361114419830247798348667714602694590240797001356856993290925963585835675656489663468939790525076123782446780213483676922276227004770138891935721381990220691744421979209064175871800727135642841533073306970337486920903069218602180104452180434963559802985837779508057660871172855979357874651175165875993411916999250512984952287305109977544464966246604061806217643399010523069306783545817338019703603739411527068028851650512638126242415851349305107309228369609040321367652729703654278419169308735170114944705008498069788845706723155078581661700703124441759510155935883006049167974790238235304588127793780149478708101689710591662191743019903221853102479666239429997468821467608549901868953563092313632311006672987422128055918941474220835830791413648316555296972466098034648325074502873759983572168214810563973664019400913600929610076520013296932323976208606234280602179471632171477627452698581014833122005282602697113638244221475627874198895668165788772554234252178337239858342728601383213330542951012077581102643316286524765662038925066531485274809760489381542609040969226094872480308493925602084764400356167016296093234005837766233286553582129296030274517660619507661838939686284914483656421280598949341413900321283892726105756886293844771701785847558135186349655125958367933150724584749906629490653003640004414891091110722080680037903913598893982146731710922529501455669071817020969232354619115167024137807233675898890252293854170168231464661952954308942481441426156079029445204866530005982141416770219621938510293474895843399189035539562591870733960744456042719303284943543271775719507514914186863065612863974787659392803889832846583403815950932654072909328357006332415247873392170719305251542056900466444184116372523043355645229817337722312334729420706327573873910758741073218745646017905662151502003289604579481703221703775052018362761226634758476891848434476640779782454759012518206413007272589596095973978932648971386476085927636077330338573)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1030863551906009542153183295216119600820913158631401900969419843747668931266979893164405566463]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 153072721046527980267937851072043507337018063734862421758679466145145819712832196622485646197642537892692978198939920352982126730572039560904253585597994003490433250891901939624282277820086065950564581826327457954710828742245225215483489052288230776779459839467579546188491286954256761221188865102123814263909386014981468273592963619057891809189445283615422139731133602288539481276766584114070153800246788538659818931070199123160618993604767575802949893284324500383444309827066250969451474100255471544772668891367448143036669139647551402094254549745619750835700962765132551120439818386964906714808485870320299274016390091750062331099653772370868026934600182610587916464312834303474945477937854472229588566388274546091986785676627725309554975321669561149266832981392913789759242912055502179104781085276974711433413314437673610238473412273216483254374438007312960844093208627547431313608471351766359252977045232260864417178407799504720516365506365142735850174938440091188012200934602029831053970194329812084191623977937390094082122383397692781185023301053463434776530304023946404926110047401512479019213537923079982025187877217780494752533434476928952630311253653949180695551964908959191573646123944156103611832586396650718930857086686356991505924750736930134513646762473624370362468857893024949259448705357760833888109868731693920934719092664856273844305401458664017280345412808934926424989562742214612680491668172701970152816580043747060603148883504864120664736077950426695010454060232369260640059558072363926742267348351424713278916214061502839035842997446168784165941193413064622839537991131600948962353795628727819425833038261605728184180749890438163599968081943060033864950368436731978320446378327957994946448438832594978995753566745207223136622185312304138907124142868693243425733730284336948637802720950755707401276448614749974541195309492018764723641967744026114208092933077248725338178113662758033479547656290668991642324518970930684433046603501592639744493970027213408198560412368830003181326678721451072063777895830070374674521988984252038766170246880497114565531199865214984910371605003251468345481727152411453540573180684458019115689694069402379574197445837029463463161460073627997294452730430871615555398456700175668171835228631970861747280963512510065121290382186368749077957504772061823801933262934486342082546946127862953738356211369271085798106265830478929683861242454961900661066343494719616606192557835031872551189787634178044245406178327862877884063714555654448152320557034822136982024507286596581220296303506562707220810360686376594027358806773220203751002317876664123367973506699970367551563064843185082009032823892500756663098387332708188712398661090181683067361733556110179196730049189626663532872271709129413820)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [19798008897335121065679019956120589,309522645683363095672466446,538822172093455,8113419456593764877274853830437906,28042438110221288942612,264782796933714012695505955,3367348039703904180576147090469,16949600929584232690835576054932433697531407398,138854029977405268731644859976481039351889454345266,295012731618618168333970483,58588048203174784412725,16949600934241317879353635887537719561377721405,10973273470857023499182122660570123731200519242,16949617269124158080184798002314574952357866572,37783526016220892441679,37783526051405264530514,37783526007418085780563,2535609508272337536990337215574,862029465201751,1388518230497081077013788591812261649787993,259947093583189098347965531,30830530399284500837716260341853277,30830530399284500837716258462805086,3773352469772257303688146201696,85639801968,24989840239634091834669517110914164,38167917482195119571246149147047088796704089379166070688590980,20771713065170178295593236398025875,3723869935315031414004725886101,2931641501136716885981953993878,6081511061216629007244567983258668236572449082719005355298,1377591307213995966410924800684091595730212,1882545093926984665081202812544242004233716668209355348247317381076222312106438059,1377625206584826056320939964848114458832303,4558164052885712304,264782796933714012693474737,25151445798276433112624144624102834,20528274693983397854542915517099445,6302379023699644523596025469567800123086658912274129006012,92816639454424613038332756377514075104291562106305,3369068582705442243,13203059396030767723427983852436775149150416328,124238924657035037933445530778989215924212600548815,628642200743269333747660372425046994877803215668207685769495850457,3990539480856722476815301966210695603879922040902744090493001979407851,20771693254502477122755375505092082,1399409260405192093103419132644614761754102,92450862571773994210866135141348891605734812954111]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 179292292103053416852348373102715895777453848099820618341942796308412036918649197867584862328341352643364306148162183448263012749715101532306072293490219727607914952267148688185055787423359833306295041366364031160367276720900416406349193384439903268001104771165790755752645821880213230889148448005184793548894581907518504410323148597686981410602043042898139103376200250903341770994323271906263250154660060623313327608432645598910319838180286342883214377168019809188635758836078210665488903258569060889375226662093549786791464477168344757881292262131445734334601294420480177117052712627468833094028725450109856172788745062322508606496325588470636533062655145166695277375893644006428963450846801775587286625478244963189536018128603688689089696845295817670905856869330461962707357661136849439667864400447390769655433577299672836896389981881278057140064476638365842716878808942831590787125953336643404010941152246941003463342345672507763793934131769268796914108790356492971970890599420446890683302211507497525116480695845880259855291781454014241447624704355783261569980663360721217636433570340380892955946575178435279409068057041997127338254891257427596545750055354748010724222369178661555558749201598879306985099437960056748869098716510463912552820026740015957704552821856739877221542259835610514041545258341438337034780884678064003801762692099041880080398374608092793752099421737348904009837797621190490813818490600301396038675378064459235305205411341116419799997639470262151817384784226674176219411292405659656037689625505300747885115105400331718002954910528150621413627058655594861709809265476728088950077684862656581333187746805220663976555831437482153029685057339116196384831063291701878686041313369567848663106120080216253072339916937419988107425462111699068649521031576638898280112502159683306886105337996894743712987156155075269654757336735462991174752825654967315282758751045669338396746590728545882633095501050688175051226463692377100919564432965592183645711701567074854399584488624368611960701255534284035759298843957323743093721173314177055225496250558369489821011484436097131440510314411214254175262620098916245998727924213990373129951709928546805603758157372345762541086309198803624084053446300546741637788308985928920675824859493502621139590773574971385283534884227179392786796595694036357767999835620043177604643159150050543227481187864420450520958785876509781650689798003638242455996853036105260455818011888608658310426202624845753732331196668294471296762605638712108713142122465786136743839557042139657234537878546020458933069813614575472639219504738254502255401738112460391962228057608958777907405317663178447411427139581418320455443041132567751429069594856142707539661511041372596349207692703239215262102924135553102827086799482402675018046425616636665221456060371753575137765740621530559193563112114442218841525823173978483838225659237447808092451834421320334683610099290667663924500669503901693)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [170826325673616417588599586671452368389,2505892902848324621792047935288,2535570819399428864287337066314,37931063907024174624588,170161711170597271531782439770377957197,101210369909,696978715322273226391857163640258417700728,149813552919054237663275061709567453638979065524094,3723878398533908723922275446655,6228813249234230794434108704442303990462557040818164215691,1399409260080673523728956750871271148498833,1393964742534258963756700154739577395621780,543216461098901,3424321350026852936361336099336472799342033189755609997074662288928764,3242655510092754941,3819116262396178430,93547390327526602411188909570937902202549624975359]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 20993856004352751973314427400696860160211355202151610271662580035173165393141177339677544563266927776176513740524514229026209335287464228227312309515139704851540287094518444556445278624375621854085180623529799697270308162361878834180570201677776211810307815012057017579680813345243725522573332318990874602751560750648122219509476964588477917279875870276486760437721959957405178384716358763360002676446254838394194211590912232404246537723800449394880493416793448896276098875084546918712821848524336861609942275902872746627982637332908590986669352823138000449290508621731770624830423211495752377845397120862162148786153220475102862790417842809052382649402747436107062152764130474190745732020287039071500918902166273845263768739483850422092486313866601755550524910352456587281784177005641443691174245814174532897227805113158666861418793253810983255167886941053686020485778044169054129629781717547396048932776885778722997246848286217482281679327249530091009490420502291436372052427242049617009265650155507999651013897125861932686871571205751804870734087256464879560281911058115955702412734425414680725071530155916125695921714151024388811670305426491910469890773366079585760241684296319969298959144230534108703370460562527526919866288269739263187849396050402101731088097079361277085170636839840199335071173790128287944998668266680557103041740593576531204053806960191725737923992230576014116765555855756485246273917839997776144694121248071250643387649933844140236714151076398895314212889466253803906633946017315224124835825771345343770982870715629100133789958115396799051884083254964105388219509287649840065707019733388627564332541012964061024139834055186576254519378212805458090064134021655924786731865383071199450796910886687675044013611167275252913171909478150949554325112005229139002263410482906844859908354283819803072925920736113540760408127664422588682975145765268657595261986867007519392626673838596231661595537535395056113987958090260165241865696739820366186316976589158240399066941001518226375555735233372444495301674607649797005093905532595491958816520921948785105250185547068661489745283080092912754038214314897015934403280702988748039036619741730260592002589878533010467329117889505557106908651837338643854739901485474821843190020218306085296261792113114045120818311410656227234138201238366323427467333021862107435703386974724065040647950488845021887636447644161438001989031757061931654515765825713514301556426795766698766154405796458277332066945821966138216074029373137992347706205208110337035476786806180496701588152745799504394218651004510874132031657580345558938989678553034081515901421929507150427568152047898384248933217950866346953319294023253020838723279494822058447154882969306456921894000929656959306190388786703514544142584696170958564319420110192125610467723905468055559814)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [418007977298199821333170910563534277263431785858839110971028123721,170160656485297881644686187541478518858,170161792607284714860612410375059288147,170159358411083247937959205496339312725,99599298670,110875226226,37045061771524626395257,2416732202847744537838707060862,51026487189544323374941491634312594282602446799046088120316151,4090355797825615492788354887929,3060318349957280364977865240828,28272923419817122873154158021890281733619099415010450552384434028984021256,231612230582627129414828960001079446618290559336903718449432113887498872992067,3424329589201485313352171673769684902662631257767126345076035466015049,295012731618618159744037194,556420262867275,111409934668,389273023885652,2535534551182082501458357334357,766339124277214840911923969803796258054496365463744860,418008982958817060704001091760635578645152278936570574002090291554,93547434945350553247176817913702450090009051279719,4161697735454437736,3410841381714959010760023418593669815791198919278563541635846803894666,28272963877837874596902648859901977887552124362954569218201396007685501345,231612120114245661769467703892499031255136070143012266228343424456260814713258,70000468010992726701932482688286617809621525250675913673416940450590749026701139831068787622910636517,4697654129892261733268316532774467723354496125518728257229258994035043946178443890850367579818270113399058943]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 439095759055932814461525600016732842873448645203748254606420373265202292466724049476255290052246521752164898060091559988877093809127237396572520014711071281945610752263866349887511884168070569180602847274089873207110056818878554254473853209353940050733946341971672995171612818482803564669443327007916700650094444737977483268711998168072453244290675887578106774387843164948746604850093078131740487511150463643536516154236267815997124514253023050962065311564535617334980300370198624936697545888711295945115678134564499168039107894697105858454052917783915580093740383936460368093580908299461081165904518641018182656853186882381428241085983724880465011703560650098473231323554745259253936010878546766968825024093623896254612900354046477982967499018659682838204001657574714105847024185647258405877703585400538628119141917712201138576503488155855718833542211861833965608349355899497123421985258004016866476978771207037760624505600361167154155639665075051834428528703151256218059090671660516356903008474257276854060208076088220603505230984144934905151812242143117303854149057854743690197242826593198510848225275830696717855485751311909469199775079166466394751528631777333364061695209405372917417700831295181571027588529666717055559083442498382094833684194037489484722841062210873907447325256359694366156019939458819885073351804692321639268814158504789635066626496725545491662446608533178581471991343299013759902107676266848323419546690636264656054385502465264772728660110513926308706169109360590663396192694559138531934812841353757929542000906067611030162283348812814319804859772146145726033724575806101582242363686796103770437059588341672955999987901497862929457852158340238928762196603445032580483144551467827679210512896481442605476998036941708945223548675060667200851195479903531501281743960061361868673094070751480098464561186753908414684620569374332459496514645587167458928800312601573966002967234837867373340295923352288772624867472291222531335121219707607998135393233035241252810028827974585472429745496654163246112838009589578214837446506820820103258723034057481086025018355445156272739608238054426915070544656035122694309780140823831014337213939681741958462843707468546534316374439127149340897418728739864213778970925008630649081705154401800763823050224535590256440912634240766614597144200161851202472849246944267638304030771574678210443305401248827964588755155781458402794019195948708345706935365698062836361014123169021631026024646741929357832323639855359347230913999006879387645502880396675529825714523797450504758849681419444482044702152363726139657419704151033735534850786435746536760892238268241920524979977997603153519883707904068235597349671325148695558327798542372019011699982084868215069775553017420227535617215166815437937424326569800972393160459531585290922289757160732768495705664502599479045534152520500157244275117755365101650353873604553658475548110645411372)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [309522350535418326652203700,6081511061216629105253201140850393183550203121899366232765,112486953662,3763604910925408868345191477957,9087470327435567746765828206801606,167502525309418753515403900811660112586,259947536413133266758611660,30830530399284500837716256315323085,696981374102783335374034364892250561458962,1393961414839543386097941599314933655024405,355472175990954002489755981530410880542552183814244419352394347341,637614808112502318415340891687165712373933930312905577,112545216445833130751775983179709786915439358129101,33798272643169490908119,4017683700298626008,3733781919438559667069225153497,696981374102832885620882680437318565540829,3477194576314053598,3477194574166569951,51026364416297311570835157776379221689013623833343166320980991]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 67339393139207351029709205260272190707443002543710268541062460646709471428138773700680516789187315293909227989003530825002347105545393736097832190868750812775119447742256655990714926601442010005999901770182965414501049120022754761518782197272736826037583706690607475196937762866612078231895381869920690052674443087079841306440621103856549102379802259180304068952702155934948072990875764991384063157428637290039329599419172532666073261828227930135500517075449421702799397707035981993507924690440988439876701732963592036735111549313456167026850424534783925623192952938161188946618001613633091147867057928687445084652139050562597482687696747105125849870604588266209289257325694323178980650294715446775868786883948666174458405867046786218941649562933378850591714244954420448961990588103398474513388994191719597475177103221416789679233377679585612111212960663611380680086005264818186655601864029618673410676229791867192426016838826340287004676563355221449871369330430917390065263828693106364001254191237931103827379361621067147027991050097386702012831863717942607215276396842502582841681154436414871401419935642640693647313506385414746793993017154397499256408309555404723437133920470308452727535888556571550311917433347857624134238399136415823775530274900432191534462868991102490882538778443980694930599707437573576805461823965122757970252744193962151376681568141464966745728013913573511301919229453440101592151866967850062545014823276339057028581850516220894182333321592755082472226489095599125194386239344234554777367245104478834832789335844061664065984802334126408912954672224470866380322782141366870156748697542864566645873292149511269085100406399633024211700936074625049690405834476471498903203085151040460678821777793539361600852629102358696343857382285072053623630926422588662697016732155451630244675959403646533061365865169509708260181998698252644407631639820825912676457105220194109689865861990522913898898028632217572304881146951449920220407384239462099565651127347634112778902427812741315861161546621826298279432080148477224729847224696536749392252298737628274702993924756650719946101954041180910819538695010960667492054760114299585764002713990115991047736661627413251285099937170152475234298483679179631501820822530261564879582441109248911181749971900675718865457949862374511860738210062584388892402339649087568974166476202012572220509177408683272682327033089328488318245266157207473126405981457592948104537618911655662010059596627679920915951406472766026048500442902612356847893885619164824331577672431770400300505895437292505014884836433535093040244519472137061798453446568732533249819911718060526770423743290262087390705292297304020185490145522844616718268119583100866007501991681390649908296882870812366794329581189913419781176759821612695341926866605948405362730329603444733)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [308304569197718433746859065,115708179514,3369068596664087618,308312391085650408263988406,2525699947904505646831986750664,4288364540335078647493603505365,1306836503757139109440037721794332248945878,2525699943328902299274969953572,297430878405752606573147429,4341991255739348262,525614076343591,6081511074370322377861344547309058933678780739493800162638,31436801094388406170959,233350725533635270912193872,3477185776999675217,3733767402735228284338795853139,309522645611279106643572053,742371955714920533110909177643880399972222788417860979,276871759855834542973269364,525611391989109,309522645611279106643834232,295005647204097173703243129,2535607095586795566837645260157,20528264722758956965459529937270149,309513052259448690256655750,280497946928769688545801607,297428516934245611226215830,163514516882745764719829533313758606747,32765291012639431538077,28042438072833595487646,35126762484450406380960,11419359132954893093993832355261433954654139833,92448453868046714410643112788571671385286269384152,393668919440857,2535609513438380640742497039834,261155133526670056931210715,305890849899091750149600732,2436546502197433750092363544029,297428516934113639766013406,2535607094700252676099551639010,295005647204097169408275943,11419370059877445952894046080024330949236864491,170161467781682027711737359003116615151,32765309057829366871537,305893210578196145835947508,222465965343991384744146421,757359656700823410185329471543817649761808275764852222,83492648447]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 63618162773129358098348424537005431199696078914805358990022074403907659030218328643709043647616719115196169817531151465279230607753816717626288531913268013989912050641720976289670077922169166543707878322949994978938212224867195977020438425291052537386308247935230469488262313095426718704293057270031212507941285639251425131496813834233565900064891068742057262644399311497614006357219850358251926969478501981068732211936442828237301265988231157499794406944795674606196217558532036202120886008424323702082294948930626811934436896093277570787831410248739307255636468877043991273684250240933252320948813422968139188999399674651872283503898689490803801121420198032526715907864086773733479780948572602633028037545188223350084511076270790195189277013222760396416614037748292337418203154622747452836264094814806417205454019485057411788316537965762384970466375052038149967372515182404344671048022200054602395547763693278025221165520926195673843352485298324632789296936640266627483529139695370721652847955534079122119895857800455149119161382067590180724322701431178205601102646606929770524780442786375099456952665032821134591151692299402410184259674712234826569817735721605706486109608900564470851278715473208673028279188823024434359630624713359180815290301642096066011296099450545670807880763173460718693268350718010479639622485888635528132810595084927502515020256189208129609451905518344620791570332208378329124505643103972440430160089834672782279938888522530440432918354480307275679455659694921388802503209054445057659435524900560009288546916807066572569363598933494723321436394988768681364751450016087936335139416831240167645145015759707996415197320110329390138976905488664497472905718692244719821574426027148453996785664259734111711450550721093337240436514708444821012059381441574108751076089832085464022256417760142455238429450038808224632259877029684515901163321224974897201662544547734621200360824528411359934058661000577786474125089392824742906910077657379532747954902838298254893099884979896133769930665021305117654229746889619409426045424398259481498908107136134952650562484955645175109641072835521564841576269407935815374430086460169458043983263529403434646303632816127782384958533555724124572892299695537428453825001154628215483482002524176791567821382591457463186278458980586287627092960288739386990680133060103058670398624892654944026998467128077902800076015802801592383593874034181898144343022528006465051312435141773086693380144052539145888590662717595201820972641503887750676529644403556757355089574305566741848246944433035360836686920935175866215978398349189763574574496428237380770609304051307640750115909033036960084647576209116098816078059985710605713494455504865504510592134468899672675106145434201913774983890257082627008760534426536407399596313126914789011306867861340009650436567269520532516579221117885346302084000480471080788591407644459786349567583966422310544413140336051547253464930029578588846662003051085762656234407591998667249931943760974759382838)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [642511599809138600658772494793726065522177,261158971188027715060708868,170161711170597271531782446370132571655,2535609513438380640747329664525,4558172851124188688,297430878405752597983213073,2436553755013400604274502841875,243023460274142208930821653,11285211653814295885673355376327616480458749476,3332778084201674279,309513495017344050518046248,29045609021056702000208238735570473,1393964742534258963756700154748376978830890,1393966071762383539171636484377970086589997,37487819673485448164924,24990394831933332597849496939836999,309513052259431098070611528,83493566025,3080135061992547499192058263114,4485992062123259468,24339961183164980600140794237695565,170159115022168004117968152529027839567,170159115022168004117679893565305271943,4558164037853329032,3525793483219680904741930710665,92451130278701080872940107063268865287538065979018,4485992089235240587,204721639615659040896094081534001755794,116070899829985414233405078,406215605402774638870771352,112487020185,20528274632318587540060897675622043,696978715322273208257969869420820796487325,4288364540335078647493602981534,3763492480381408776064148616864,302259940099654083967006369,25962752021863695313050303571736227,696976717179873870962226688604103273821861,30019174585551263409874401182168742,309521907741557939702281895,279289906697023172663097000,2971270090094052291684764628657,102285620914,751328767294899402035539216280997882082396237657224897,551988661925571,551983294265030,15416374529937101298387282804160220,499230627411874,3945617310974359459,2738375498203314106,2476109802223759500195539695601,25962752021863695313052498299500530,5174273840196140836223299506832253498824472566,25962742176372263129407865928824824,745365112361780821214650072847820603831264050020268030,92448587683406941498111269662922658104849898321919]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 11179220378379285008767166616623914796491113159934453945437497533182110711519651148462114385969625855481447023521841303166584797522170363002697580169650489914640345570540875150814715945680711742567514793858584031635955707565842593111890203575041459574420576185016747399697045137460887606911565676434547248737966156039925649200206666921392837989170866668918014570238421422511575904027923128852120826389210184814285669210952276407754589987275911439544624438578601493401400676428347550342811924955444351858374717110363910716964653231901283429795969528083893241717826830781468920091982435706566613727887891561216672277953910069330500629330036162823471478327220900224719449738728689725056044392979153267499605474120546023746620552444250938230098184240730660244649890145914591491749841575256913904245433014961151280758525721467352104539138225452332681681247477040531090357292198126497995615774591560537136357356654546227691415387893904385667652772651457157591617398841176557415873092519289971896726050108895061710693243040394968954529404317207234176906214090645206233153064257922905895868551452736186530243547154504255637031412293762721500157248637006519827139003113520124431597802128302678944134501201013686028091319906108174860649251814446817281927962139097010253851496965027105260802258952597797089007331517884312644726464119684195104833236835728825379344228067709007029368067733432036919073387668544101783848430389899278656999882417011021460165895520142744258706712224514309580052075696900387943202322533683549184777920296179011658102239722574171572477129623888062832262386180816406849329750009553984918454498603593545354828097905746977067061453330507777885271039786655967916951167460695479517078554052542529555361152485858827443034592205910003948124479241099782206117345867546655153120364150709496520338833835153462783977522832049820715031531225699618965521545175296784406874014737105119104084794091227460191724780474095014569654490131282911963411764404567683609440998618004889303706392474151373040370744158054398831734477329644620075026319436032790138465714250734470392639194367280086589725740489648954917854710267395798430639150106471056953117560512562897456061223527344720051995480530360162705926797398417762448327307048068284231627034990995284352483725711425519769112108401138154757315862624271904942394066723993742334575775720916492839427110658019838054598461650203748023657597189418631552466902351873437184230347434275267552665479183142144732307186395375298803318306728678090939492335780670313714781414504946651123532999420466126949585960850692394601214626567572847326205647510998536229782511519090570465621128724784663914111197517918227618454648427634133258283760852790831677524771861716616378543434632362486894781080116274922014040653802673888292176657378300672457903374439801812427448534712455616934390261356490896496398433571708514555813441796289483743086867866866866998032490873272376283388796898266116104201507033547612500617902113051928637820980962384668185412540887659645856357843354123112626756576742441)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2476175090564203125058901194757,30830530401702795198825279295764490,4314007817566493435910667229038211694697689969290021116658904499795979,3783433712218764044866278078490,2476175091154787176792901367835,268413411801764535808571421,3525799529029460675010841688097,2416743088346128340199023392802,401546303105650985607657553740300108329911249322716513676351682614,807053883815993,3801394362704345146,49016269687150161593912808891321828557841093975489643319048251,3723878398533872666537954621500,37783490022612003600445,309522645683371896060459070,170161711527151802235675876574901844042,93547167260164314977869343948278128226771839924299,295010370147111160102139980,308313423688932379935324240,36750238127716932401244,4486062439456848132,36749823435862002284806,309521760131561170315000072,3367460469805146355487904250121,547623095974154,93547390322061478991054677129049093176309853370653,3343346063128022537215309218097737095955503885343374901264329198188835,279293596153924303213869379,18742768934307858792161014648584519,7552904365607324933355148136996356327542447240178083739980,4305958076245031245,93547390017166483901122306004415999032121084524888,3477185772704250201,6277859074216983059254034417496243389207947662726871824858,20771693327044076849694904331549150,2476109802223759500195539106272,127330170330369112209964642068186002171548738001815774381124910410755488291701181326998015]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2618832082495361412678156730304416723802296804964832348105282404460788400884497615680533616161664956113199600009474271372903764853179364355692971439970631723581505434349537747620638937271681216900264620468142704312965713825168433709837663347726879657840642714758964665142790901007491854419979436660403898154866761181208686363310590929509251601294440952401417259775916542948285501034688140642052354840095943457776769718761237812556506922012170310837054803658306152296368437071477986195941068485720907214711571289786517992818972373893579399397357559590689970289417201355743456097099373938497395688355165835067316223103948623030880341106346083554293656237040338887597270467277599909468252827026555806369325595482987486968035230649187607817327801151179114104286686740346130332009985498451336165748789709803560378687895649261324828516829434784128303408914866476622980747306919892854396092403152806791447757271552275372206070898850180996090023318110912968498958737572114056710941032905726937830900948508025928406781889622656812515421272809195738840098862407087905542781173945120801741201992258460746795817601792727579867134531100214703090063991438487865830947188870542556262219465474270018632267671363983808790765466197041305400263084713090876508826285053604488863918001915369470810066370419961300114157551857054083700945833840061190287801851211490773629306298601614545312319220740888135241179855690748873499734229723864582975951410851338312233553952907690587042085857659980680304975268698923043371335717884883066588294967387956041120906263399232022254975651551923136233032613938407479258478757780252437011631047568301577014314342943921976026003167468681355477889795544631421786038009617692514340715891280867564678757931577187278122375967739862416108373455583370860793746712830005432309082859551500707166025793670646089567442711490330560146080980708440114631961774333231628273851109632601092105413911838455900975933684051428207720491240187891073348508171157784098721927516299091578359359807622260344031367128843742755453734687017799254375047871057013622390517342922264329827610891985645840264842609665905001920173304429153133892971710252300490290841634479653425668667261681443780506390483714270044808246223511567825286768322620489101864689451585270546567064425949491646056516241336691047192801535678131870000002946375530218545619027856099595396928665452165549770388757656224731549134971147056374240050800692174417208706892313428706640868804189005423563999996969145078965359723438548535830258937201609228047356505354609396133125155048797160610757209715380752223404661292023465017371317008233309843560407726190408305902278530297310155934305056906187583897154940292802596203883093511790485590249391211245630669584244173398857618081544437910345656336838872940074099193210137432544413418064547143401890473631794335805622437590932875723346252605287624678200245911483008849496772905339052297104819925352197253464181430897129394112664579299393697941692413)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [20284568800803837126094873089161848,2416730997464618722010925251340,11419359132954892697758711172590684132372036382,302266581756215933235706655,416362875505457184965156284743661779491194588781267955902005033766,280504883805369090887072551,287758586387105641174186793,401546303105662959325330649969693697914382270431812774281912171306,6204119697838009915961805745394404554427273369035574524723,228897248712895434775621684396347587689927861966024635501968884334250030971708,10884048717309465636845983480311356788608645954,255111390304730586752531270,11330139849847424168029233195932877995197545294,508511733611342697545823809763519851378735621545366399283098467192,295012288680559031232379770,416361669345530024816208025348658532986649070148099780983040949127,416361669345530024816208107019088457557213154210857165051470461875,278652655975928541403073987761283498311065315131045324234507168325500010281927,1328608592821483914468721776705605403425736,49016269699124975526992493033849402403824579385569153033092045,5651756273378424781404198843733832464356228918562259960732816544056439682704391845984500174730984582523173869,379282943111295039855669238889546126836165805480588689344333252337287986910309610957401716045324555786827054224980988,730414683102369396222893386276753551634809899761974271]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1814957046618534430133705654570700674662766287834807222315843228363226874360075248564668639571057161400840552439400359438211173180246841914763934182542388642152520629626742909842873155519960317137371240376938609665089282425589452335839264371829834794610632332045959038502696825453426608793727068472035160733402883856304925032017050468065300375249686037062241775575542057484654214076082611556299302573690208525054882505162519938892526258390532280571253677173144237248631731451212149740452237927664940793719649776388215280950164576709959583454911544597569901402800704416309049860543701568731437690007146414193314780676127111902257315619149486849398545185825049053076619747267170734777588863556629504328214558582880937034315843813167275301403710495991449823549417967422105591517300262670243518256475625169505069713224743263395154927558922540825110850894473361786075453368312422193867668890946452534315800558252026257337956971581613964099360674818975997462712229648785833243042806898383363728675510657152257601292974582553626129615021551720267834017480308967511898361020343919456720091506661639423734406380156253487562299771274115993167914273629974840505471274506996935312488541882009831172254168429250189903828951801185043054792088320408644058378180531713996320184275501160112664592785361534358806215266748198667062610694336384704424322259268016166652502793524268519140036699706052311281025892634882758726274168501833323369964905852761098806608661498285219550109904022930042396045343181942336535003194781979910527760831943875436078068393533826191376326555378539385931491502579053605117038726712355453831714625733326574168814294928892607264955477952832372846954817597586581827373026743377187148922821075524744918727691911248904871113108755401711682649844532242440354951892005646994015739628545699249592850900827579179005917452341156474348901728307412617753502980466896974069919431564286055552283357164379643654275442336725546290168738052466550125445130268179757689563411363457832331164696682352816261828458990675176144175106791249033665819741308030402116046338122136377273567106903166954656154137198434361934393351979200993154467215273960864788559023293632874357548716815970431282534409629514353069094254787163141130394686571797389463153858443829685310305067848770943233685363405415021274250127882356832337655570720555559938823639938398394660374200507024613125531198316066777530827958067694896165505332313022190626741517147948268154608363076424079803522299668976512991396166459755589246115353722164191576540732669726321855658436401174368871002433697132481213735945025571006801636734588756695178848593836090911946803906679312130216466353447886207157444677945837581102537046984368401020063771273710710286563611345884109795592527492897083054025385136222892121184903990746487012228253904199254804384)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [476331826300078344664857664,295010370129103371549588709,401546303105662960421590698772615682511041355520642085917771611383,20284539115630631654817051710471478,285334240503034159461449015,156866835014797615268952427585772338491,92450862375754731944308418517849653660036950310360,20284519308590003088732653324484059,233350282595573929147186654,316485544815619935368667652219956708638496967076061729034926733734153430053974078909550898027794215297667546794081791]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4609082690612429074263904781339008009613988174410306088565567068886266113418607705498486725778196204968835342092019192601243059314317532750866645662475952147812403146447081369918710776620341844112917010959071789507789809190037924491791112480843278387969248618046749782221441228503113493500849766650096082986822752806546275089286026578026674714247029023473547061636038142976902871986239797077611061426926014472549600122752302455509456037773491385221971334855315589090646496239250696016774595787947043353005763740341739190768420834388645769530932061428060463001162865055416188996108563513175527057593724341045405427803949468709876789107643597543352663871068126407486502040843463071054972743830799943558505485169737297436391844676052275584373308170554066069861731995929454199665491215242413019653328649836372860548520106121287930164693065158698661696070293318777213040908065135233985914750615497366275389783080150784120916791357300736954671434615397515447714480339415599290848318855807489019569296011753025100859445203155887903152801745788560620772418717747631307708232575911465248845058197288667350109825986513262802509273053384975159545149745764370731910711912999999261929915117589174443118033196424294846442389886461347384338621926375582726842112378160392131709170690423989896307522568958178147475645310265961520076880462043038796337274433693563140523992726007225423675385695043031390966199136075769971446637565887292139311853272610958687076464490194755168685652928316439909879879977607258371533248189459926388790943386161933785131286616417327301402826688767576231041067359988366340054954599911897751704836406991870073476928183496949621364516715381048516676006328882895090683874789597532533237269209125505257657941140003932124466382558278320405244873361929014473997954574606751769610100226569756280065535249939137360930475406139032233229496660264706892647828471771910954501235161424784041576970967781837586549576988861070118053938026701233030666005268140894590129996565632504728327696900271797450106691915897511271036464823934483282882436958536077176784750456346679033991571330670091823476605239662388601268430861701612696512504637743581152683739669107544342007460383419897465575928319151955533476709829250177090696690818614819625322574060280443117165740390078895236299786017574358850680058615597269229026236808674585728324276151670296535475047812758818280952938959297586526834044855623948398062574870148744899223618953867310710487134454911717923988108393343970331400954739636095596697306640881121833749373068231519920812063779628985595699476269247463608177675601958044045351682496702617254237266448713886802561155757082440420551256389512408123315356018255558757089775741090526747349119853569266427865059224506342605650648764691767641820)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [11285227988695919141900491473660337306324614712,757351984263269553491766185449464640009957483771510379,92450906977245127301416333729833309824443357249188,295009779833255616561430282,11285227988694621067685857766753204682242310018,24989077542822274594695097619365764,757357466143371056885830369984666659761859896397447145,844454041675408234352218192323374139038433130397552794549212967234116427039410895299986603703372926828543]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 92986562487287740131967251732252231365628763300967086437997375444146569762312768082718480942342305828650943206427168983769424476125746144020440867453515173967402720089129049753912178476794153787785008721809543645681747416095918273258130070863421527290430250071458600996647231882138593159847103659831634637744412564908260243106574850338504119248509387835276163302182530729025891395873967508549100504641252930593362208406377329199648519636350995092661603981487167410917605280773479082423193027720911479614386476524710547566885426775362924959865743958741419408939076907929585334584999444151102134280883083707150213298290817601789596266745939061750382271101511149438911176631826808730098907084737770837981552619183590420366742071526303746409515309133378360634287763559692117779043310739509628439829885430194945819396388013501138339468172183479961062198504824605111890711829208228902156907788052965256879184371277765281624286681944910410686056736176135282160690588244599896920661969716098300464923964542669716104437243659263256774495461264580264552651854185886514965336662309699741388130411936117285031070084579328742667694893407915329097696602584074708784832222693227842748688209071758093425953140785341996848696595209782891864808284944172175009230480707129249281818649311231736700464897063117384951835339828208713350168312638018392023588415966737572784026589097305124340677863589423515613644707635966700728514725277100681549498087959198926977907671969045554998728013162076656347839135986291155835450188386291757369289910461179434371645389975590850284824211408645103173959368897616934853316032214884086243461594791031741740724528276408857754439487446113790495043521232643205061827580185645253888067823207819792419510473616271899012488278993984628216575194812828250549963394567722300432223027359368728088475423946441565177899595744817369396603305140405218789942187829010755926705208457866978458683372081435805037976597415248655670308842098287784898672483970373877028632458422923570418139048606367794057656767955149256961442549599130631516542423929299997645865904969502477773956714492516816713340726152049099129584153053312134654296894609997357096981308250293960680527196383686432094574376086570655365912011843332972129413898301779076957924883445234663268157687559718691960212766149979149179853301691761692962556055375943116855639837466588367911490506576893933274004299629983683711955023589941574911570011614288830048026163720139042586898698414001700067750867968831146409501615914880759811667085656121765346195295874930235657498217502180222853283723744839282883724051655096840496598642645862347873668604876243374650572086379614518823206645146658571905149679822179247302836786388374754952312240202064345324324177759207743808)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1377591307213649292423416994723041310064737,24989077512599129068293972283932770,3070215826380587320551079723108,23041718632864447039367595415978085,4485992062660526183,11285521992662480295890608273600184469368520808,20771693327047029139418804737720434,228897801176155453139850609622452877480910206335808432078947892914982665240713,20771653705707346338470061759676555,24989166711986083212767897655885965,102285099150,270832001112411450280689809,267202713473161289217786005,270831999689199201240924313,3981659311526527130,4414013677215826075,3981454773641167006,4269898481625088159,4630221644776751264,4053725682061688994,3981632903651672228,538793986900134,270832001112411451891302569,223669134248026608568680622,310729355677684741332582578,228505427822291087000518839,223669134248026611790430396,23762252784846697709760,3404994012746760387,393640733720772,3404862071351427271,551988125057224,229714207040803217268785354,302259497341730101502034124,3404994012746498253,393664624672974,4630186451814727887,4630221636186816720,309521907705524744099872977,309521907705456574378950866,309521907705489559727784147,309521317409670403855237332,37782823437078512812245,309521317409705596817260758,309521317193497621741453527,309521317409637418506404056,37783111678449780801753,309521317409705588227326170,309521316328595364502585565,309521907309106805178384607,24647768764693959983330,223660869926533203548225767,223669134248026611789906156,23319405004415965118702,261155133346521670568657135,261151591571659518334746864,261155133526670053709988081,2436547708023749857408210190579,297428516826132819005358324,297427631382417280946880757,32765309020433084530934,297428516934219210062250231,393664624476408,295005647204031198442176761,464033369702650,464033369899259,538793986375933,538787543924990,170153191875137408160489486813913956609,309521907705524752689807618,302267467199971058545213699,1328619227538074325445190980894776087560454,499230627217671,499206736462089,4089714909279240458,499205662720268,499222037283085,499230627283214,499206736527632,4197854075820392721,4089706112112345362,499222037479699,4269911670932193556,4197854083873390869,295005647095979992025809174,19798008888871312018718887296778520,265995560072432523821072665,295010370038993982719672602,295009779743183624014020891,295009779743203415223320860,297431763849446150641565981,296219590646142252268994851,268413411711419864377475364,302264220284761723036844325,302264220104600132871078182,33060546916242464489767,23319477062019666854185,3405114985064251690,4017696893364420907,2864630251074175276,2864630235773354286,32911783980348633694512,2900667821904904498,2864621438606459188,2864621430015541558,2864621438605476152,4053730089504817465,4053593750060941626,4053593750059630907,4053730089503506748,4017560546137948478,35420937519715296002369,24647768764706844885316,35420937519720664711495,4269788524017238344,3080695257157222729,3080820601482789195,3080809606366511436,3080809619251872078,3080820628326793552,3080829409655308626,3080820614368149844,4305887691393024341,2436495720376169349639012368727,302259497341747719458079064,302259497161586142177214809,4629977527157014875,4629977526081438044,543192570937693,4630230415368405343,4630230415368274273,4630230415366439267,4630195230994350437,543192569823591,4630195230996185449,20771663609228988823114350293959019,4053730080645267821,551988664090991,4630195230996316529,297423792513778224679108985,551988663501179,551988662976893,4053730080645136767,309521907309106805176222081,543192570347907,543192568775044,309521317301597208548688261,302267762383909433500451206,199496669594856060234285449,3675247393647804810,246650385541165439238979979,246650385541165439238455692,3675383749734678925,3621327334833537423,4269845698623717776,3621327360335430033,3621327343691907474,3549265342749098388,3621327360334905749,3549129003307254167,3693384928871465369,3693384937730359706,29074536852686927872415,4269924872050852256,20852743715534617953216578630992292,295012731618479604097106342,4630230413755826600,4630230414831403434,4341991236141728171,4341982445419250093,4341982440048574895,4341982445417284017,4341991242584179122,4341991237754175924,4341991242586014134,4341991242586210744,4341982445419315642,4341982440587411900,295012731510465797989482941,295012731618552189046374846,285340734657738405886181823,3008628865952399810,3008752011254710725,3333031001673384390,3008752024140071369,3008752024139612619,3008763034288734669,3008763019256349135,4197792503169237456,3188915817355166161,3008767426697642450,261155133526665655663477203,3603181003516723668,285334240503047353600983509,285334240394947768404558294,290177175409486956194087385,229723652944902799149253082,309513052187373504032686555,309513052259448694551626204,280497946928765282983100893,280496766157000580476977630,3909313615106949600,137392037979594937616959302094109279056584875229665,290176585041610207894225380,3603317359604122085,4305940475467219430,4305788717898088936,4341995635800752618,4341995641169592812,4341995649759527406,4305718349153911281,4305878894226129394,4305788723266929141,4305788723266798072,4630226043360199161,27747218096864454394362,297423793991231611942420987,295005056800169633320157692,15741011936716975845384022949904894,37044485240390422315519]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 237649696163711138807907307157156731918254146765229156830026664605531805168082391760446950331016205937606133684902032235714517516170840473430445003565285864232536832542328923693406858068978642935145485237611964266205645408442783519727758550188242931211167832484714453383014605551538152615163134507594092945182639457901483891307714927350908672961762728379758082901283304532411993073343220507752960573518516899138114322969948468355474449008635240586344958520781313996342029695765421658713233940883103658531471253979111402043312113423790571582192699052049993597087292805787237650222460153383157937523313621969034964587778721853643189182717301456986171506239142757912000820084496016523459000200929631040198273190848178952922685826874111035993100303733213218339188250744607564058325488118262861311958032366381388414522640451027179305634005014755062860362220008006053697859670188198395794265689294394813078611396924007365284280977068485734183516982766782513883073675649600256529765385777383535752226578258390774624808443216337999651592185014243324479520240082368100938612884528878462133291731882231852035988408865046541410177532360884810143952164225465981969760116783446129198147224310717845357247864774700172915527713769749623469998824029133149701492880003375114000747425304230011458093886892871659415692558157551053796296057512059211506153700793233362139396431825482259862008200129718178875893256481357027287930053331752649388560831847150866392422560675389428782906713964874473736927677520477687988694388475790909878563587109354951504244658800834340226817190841324107600399700680047867115410250150241297420288814711963501140966408338742774340398461604016835573413354953810575235721562969049531223402761651990264604756424279038271187655951439164562139655447072465670816072090354397978875404054017208401989067827425172397379529479538216587610271685589162657492617011855306748253282604202003135393477092548473276614971499325133889974128682548667007862148755965473612042450595132403583364353922760041809741706377634257399019995826514629053443485304475541042235754802581129719218583077106780188572735242682385738629751895529672193154955202652477069496084273669574181938473688197388845271257558698711840114637582156211029388882789907897522092221619534315674709165523026991687401159352589009234145373770222987235101752876844972734215622976735892749373319148839569187046687687777598123902248163461276653964342615860460547893531271337711538985380577001392052111004927118325871243258228372645294153173573435494450569237673600047135792954192447272019513568651504074146280326524806505754846892745386181698594343484755427274837801595446614236485337971294177003798316368839253497904892478397787243606322288776473364080541856214164326734870108095985643559119910670468792887221823991937307127131627363744668558052452331390646869360921108563583706176516400637003083313809051857426975503828240663992807253783444856360929420823508593355920753067514899744469494658490240579166462624072630263251022678992813963746840704344817081725665698907853081631779747380427225527729103448775747151759554676895785625391295422004432714128150421180564502808440215531984987290955350610642603595021131937752577693164360515613287517188056544409093063304839322990046024413906626183087188977340234434386546246484787162417910386807521826241030086940378835455063885109865431158433011899322411367519932058450649709307188826503988080638841468574348885772406760283297756242817772652425878642109172528876079559691685265422475276952827689437321637961465106373820360255383066574942136157146476187957118338048713207028240684006712751520224430197358147440287848975811115294039317366556792788875778929)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [37044485240386127348224,297423793991231607647453697,28042366006442390667778,222468326815498380091081219,551988126106117,551978998252039,229723652836627264711311881,3981632903651869195,3981632894524867085,464018068881935,4053725682061885969,4053725672934883859,4053730070981460501,3693398124621808151,4017560536474141208,2545494895878692849612030165534,4017487968706708001,295010370147080373776564770,3603181003517248035,4053593724558262821,3332927624226030120,4630116081994842665,4341859285082587691,3332804472480743981,20771673447461848502621154183954991,3332804476238840370,3188895999033885237,3404862071351165496,538792911585850,4413943299880665659,538793985327677,3332927621542068798,227305210361250248761033280,538783247909442,538787542876740,3332804475701969479,3332927621004280394,3332782485469413965,2972595670350053967,3332927621004804688,3332804475702493779,3404994011135885910,3404862069740552793,3404848875601019484,28632319499235529212510,3188895993665176161,4269685154086535778,4269863279802073700,4269685152475923047,2972595670350185066,229723652836662449083400813,3188895999034016367,2972668251002520177,4269645570057323124,4269863273359622774,2972734221700186744,2972595668202570362,2972490115086303869,3188689285479154304,285332469507516692287603329,551988126630531,4269685154088370822,4269863274972070536,4269863279804105354,551983293219468,302266286428166768788062861,4630195229383737999,4630195230459314833,4630177654647833234,163510459875816336738876555599126676116,2720363305428075159,3332927621541675674,543190958162587,3332927624226488990,543181831357088,3332782482248188579,393639659979428,3332804476239757991,3332782485469938346,229722175727949905548034734,393664624542383,2720497445846663857,2720497454437581491,393640733786805,543186126324407,3332804476239364793,297423793883118828311495354,3332995813542216379,2900650249314648764,2720497454436598462,3909478559836291775,538793987556033,538792913158851,4630239227298988740,36159041524852363838149,538792912634566,34977260665727725257415,4053716875229283017,4053716884894991051,4053716884894925517,4053716884892959439,4053716875766153937,4053716875768120019,393668919640788,393640733786837,464016995140310,464046254670551,464046254605016,1399404606646546504401513669888231539950317,464018068947695,464046254801648,4630243625345499889,543186127373042,543190959735540,543190959211253,2972734221700449015,2972734208815153913,2972734221700055803,4017648513778926332,33060582938434899657470,33059466045701002937088,42414359297,3909388382434509572,3909566512447046406,3909388382436475655,3909313615106949898,295009779490876475122008843,3621331733416985356,3909566503320175374,310729357425085795874423569,2468265076630242067,2972668251002389269,2972668238117487383,2972668238117618457,2972668251002782491,3657351735416800029,3693384954373358366,3693384954372834079,3585294140304999200,3621331758381482785,4197796888597250851,4197618762344842022,290176585041570624938754857,4197722126369964842,4197618762881712940,4630212847609856813,4197832090420265774,4197796888599216944,4197796888599282482,4197796883767378740,3333057393710482229,3405128181887943478,297429992853889096216691511,287752387290181798286279480,297430878405691025332060985,3188911411792462650,3621195377330111292,3909388381897638717,3909566502781338431,3332927617783055169,3909566512445014851,3909566512446980933,3405128180814594886,4630107283754337095,3333052994590622536,4197618762883679050,3332927621541151565,3332927624225506128,3332927624226423635,4630212839019922260,551988125057877,3332925425202250583,3981492168308999000,229720405705209957886215003,229720405705258337472037726,148890087796595600361562812088629609314,309521907309106805177271139,309513052259184775252427621,229723062036479717364351848,302259497341694917129945962,30507289400954952147174474691396460,2476109800747425248427363681134,34388766627288317182832,295011402660274974500733809,229718044089600968066614132,229718043981523373639615352,302259496729007455714558843,229722176953126935613752189,16949600894359447383902245629159830416675226494,229723652836662457673794432,20771069284356492705409569872200581,37782354875779350479751,24989800474418070210788005243405193,37782354875779350479755,31141076592101200380814,309521021757150937992020881,2416686261008466443715965371285,3404862071351165847,2535530919975171037148501787549,568753598076139707023407672913634470286214717753770911,16949600934236530676082781610095685839134573473,297429107121780425292923812,2476177507677305785915333559208,3909388382434509738,29074987313809031054251,309521906732505308943041454,229718043369047018457154482,229718044089622958836433846,2476141237542020718676136313784,309521316436785116633449402,37782354875775055512509,37782354875779350479808,1306833180362531979692373342414268229403586,309521316436767524447404996,227304324917462142935253959,37782318842584285463498,19798008888867769306870518056895437,229723062036479717364351951,162184964378315537728825239904514786259,3525934929311697362043001783253,19797721643255554416823441644864472,229719225113589240474911708,2535530914958052987860703396833,34978719988140865668066,170159358381370268552706420794781909990,37045061771507175998439,297427630301395024597435369,229713764318989437295608820,3801394362704544757,4313904150376666768990970922707521204222878312851569751291091049300983,1034556768372466064128441597427526981829625,8475306867102319053083335859161947658836165626,229723062540843293210854397,261155133526670056931214334,2535603468217977882749517644799]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 831398528214800740733712096841191033994377749218890023605334619971671600115633107787988975321389455631849739842671561368967958261048216116991344947050943398875745801965959751028984968522092590669103072320097914421992933336315764188566232303675384441909041695770559556855941016558423244200606910995719761686840325099358578804687947603317683554593966432871880417884847444795797701784647893398499903129469936570561709401970027087965812681211601367545260559477290672943976473215995876699338928032700032027763828246771236872002506226830761375089929303026133986548566406882541682888929785699029232763196809832140036850520423003619896079418116937422899549823957423878672317651202607038505391178308884265243493334552588839749453402381555703763436376439377697013202112471897117315521444712881782184474454916040602206484461412722560230816639571487376086738992486463377645431690454185852618723559228788168820430620482520859063635760453794867943355018586115831574605351359237667530873510589801496076438445276898108072377572316180292326213007752235334551780083801290215224133370900583182035069080931690421011359962713199413350256646388282997103690634705862328983424683347243127196360603372694877240075087927047560086949239611983140530139978369104569338699313019375480741239657770732983730805699962575416036490311712009500917902193106012928124979859761408828586739036091346355703484233618533676823439688198593479555652330818900048907337769799846721191131792627882546244978813222912424541321904321731757192694819355336103764381925818224563086526249367361193376759240247157709358306371425336519009147358877441984652981254783134408450291581077405890694863649270337127387616478357701740476685733944569899884831466140455456131621219225952118190139179106478200911393044738493409754750599275670971886491868226673509696228489609934648364544760699580289747235015550493064749877551957000854424923249456137245015723335448169183148852420452564450694578681229359932963607048026824034028387149797576348778277595090065851049653374607049912302759386760669828447407893473470535322325662546766090214229015081939675385352324433894721247211084512924042943021786298233535049800338388893167114778593946108209675500299505046219915608546367237034045637378916328904149339878560632902524740138905663153037250080186841502122663534458797265011361044985557057506226071747299782800173848944956832866925086266603116409270502895109843151502711923893985938955184731104450083175544348038934412406606667185146590456448141521216208540777328345275617663961987599026855160762201505995151021249367689424996435632171613295935192883576962842372289546958407341197577907090545886216874277442431339302736693335345882015893479376601020938813847311159561802896324276325733539175084347504893376082492102318681084508552745163985645840584098826499879266029894640403791290855176955467895396812212211749916404356482286257224542658742004623666848806188675576458465412149750088416272031406200168309263724670502815959875723871671350590744971472428730731671945199961704800994269506825564839643339595743500875882734177180622741618532899853239251140931462933886224560076031705653946800009374701560633398704761681569326965666333539155551472794305920968643968146667233426898949848319227441882497680332697731303893101019205169462003784551092447130242081126513066325410980802810592312613509824776996404230008835823333190910284599297491165456851255490435862017824526872980177117240279597651047986595096665205969659583766765001977279459771096057790980308666499775445122619269816065473288108993275745584188205271531157375396978185550888176896737850128428459316316901335813856319736322640151540608514852755035394587607571432833019831920486006822318180055915006)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2476175087464789762311795196929,1393962747637560176325302601899714329527300,287758586296978642708415494,309521906732505310017307657,309521021180690185688597516,229710959819300719997764625,287749434874240527056585752,2416712857377254680257644807196,7552904353546724987398181754443205344266001710160785884189,14929596688559682801506912696452127,3801394362704413728,280504145485138401050706978,163514516793612871341950770053024269348,32025709556336937321509,267202861029015902468359206,297423793991231611942421543,568764561301113952634344160108944932823119097360204842,2476109802223597368404826997804,15416374519055588330234902820504621,2535603468217977922333815292975,2416730997463645801534766859313,49016269687149064887751075419123262448578194518218328880628787,302259497017237831866270774,163514516952075234504828303810550350906,10884048717306301521517017722195604377315329086,255111390304446878120166465,295012288680532628724139074,295010369786550493846979653,5983431359756332738633074895328753642420612163690182919241,20284499476161636622177381389354060,229723062180555324095415379,309517774661832786191270999,13827855963235447167829853820093166147714368610,35421658194631855850596,11017602711429007552819070316038912807661388901,50222110756450892919459301793822190136767038832482704004400372,3451284596341342083482528254236244448587011893662441781243072809452844,2416744287382799546939723793712,1361287664152759255295745901274572127028535,2436495720376169354037059405116,1263277034962425999964769902309172545766727,3733705746928078047307618731336,30830530399284500837703066202326346,3603242577510581579,126291589216062616503136240227219981645,268414002007379775994021198,265995560072326953523889487,3370358678798032230846784138106744898611301248228932233361723635975508,2198842667266157769249843266901,3603317360409429334,2476109800747425380368759014743,1742368682610666580389324516650974104798555,2436561008569111050928561931612,2436561006207351190410150888797,2436561001483687657650998887774,1137488927470830603736974280037787591385835481043223907,2416681425305836516741895046501,17710874126709763065196,147561832791904500308347641017731368308,281709234346018479101199733,696981374102783336587683127520878750483831,3763492480381408725489834444154,2476167837747353129880640701819,20284766926823070213097807129494911,295009779274642124650595712,1005789360686440149050305073475118237010150534979798404,268413409549692043239638405,2436534406887480372786665178503,2436495719489068078540102845833,3525939765605271714498201568652,229719371534620325544871309,658847813743574403891619203296090447824271,2139353838155034593885720167824,44597827511739170470575663618161562138696626879814399265752474,49418788931716091377814528154487062387774119613368753116038563,31878676196247619716516,229722176664830570510566821,18012919118145070428110204435187112,5983431359754726970636593839645088555721656706719116182953,4313904142341486146129787107363799385178932349911908892582016074040752,143572851354316145296964711159952066018,401543290096817998904184750834551802587917899986179761181371057647,51628402224520778145505946751078127035238066160930784516425206,163510459935306366953174599948062443000,47609732962889802721523266691122872589331266365341930621814271]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 6924863001920664798515210994922887976815063349153397786680633190929389458432461923928302606807818985768035510752541291696054226465732203576928406880871849519890501798713927523240386397163612143192788718830874798712100109995486476634126510927433051686594226957074553965835431544151717420254242040611504151232165493895923468192765585674076383584575573997130513935686736555215777662480357175006037991493149269509593487728900288266482878835599046403382633104400358093111951214510321026637879301700499088798860502766790089928018064200508011689536633944485499057680494860596567005278126468867563431237080804396271306904006278766224296906800686530711703800700828043922482590004352086262270689829072391328313340733505266468966918649252105118250470562711645522389343841850440275365875167369046218368694487991713176500185151744363973909939533968234093176911216347786348945147395860158530045562553392926520461835819580026618732127232204385405276954309554360792598216706736047501017179885913184542700350822765733836894811002902798603552507535437110324338445843187898787853009017618729385084198964678992979402437149010734294210234520747261867306315806457527245329299206736440836032233683410884078208761456217815738249191547022448271452648774025474783634914856632339881177134962199940361588119735258895158702852723040328117512988529600952559997091664886590811248955572469845764995248522383492792951567211396171357541026427524807769363120246453135615713274756097711421161404348840426295440746442430328992293795298211826521943264939835235619166974072904522617384771853318176548489438253785922835001968897639939931028148399441142300295741271254575930627010765307238517657955117276418206063116993491510251771098402408127371183213431894590098554069608986419807801936705826162826029984400688684279692583174853273343874368866599093017508783850416439379258936434036762761252123073240996385977730470616941076993402747399020148212986424347022388991311595788027380029648793947330763612839592776259433701415999434923748445684651702621948627764602679894118356947620384860322239138145543701112124699757282286550247246796466447130619746500077315243097171412189773252001298372642517054562783714051065873247668406533887473275116194171697800214684701244505524395335700308113679054053152105327591169507050371288241710225482421918376087076700186470675387699561702887163634915364973037883774596731392751145194560800327351000737472748555716192951724957990351986136621706336654718843685547457847500185139039049726666953627875721765431640198530785669105917556685840293665498400473418586320233293980363463744702487412672910132078778425345658375591910634574140605866160861517019749710274493921581580148340955498379034529867174570884058373017679411055584910316366338371560130888498218055728824972618346834457297572611827074718232449981523948625121990873290862824479872328093302850915053330071298226126822121812831282812857769713239584802826508687471610942727703346403803118090558224182577376248348100190782306822945200546633149040452750588219028112746687544399286722411195563851499302425598)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2436534410724475250495827166803,2014626477132469098090548464515938180679252,4129922732009881355036944910000,696981374102832845722641212280020828735153,1881896156216825645969767548598,28041321072349977298632,2139382853850444941251958294228,249914254756056245860970384532396361430,11463808174854323509158211014751394748068448131,3763492480381300652298286811013,7847305094166175437166934367721691134232312930348850300809,696981374021406102911221369877220146759595,44597827601522503449247902125046700768538378274055059831441333,6302295193422946545520563519777451260298014619683741681653,2198847496917679060544667863031,3763492480381300652289695860728,295010370147042990381221881,3464723423422662368735913869579592964677632270599941404620319003428862,19229596220732555149263595920869375]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 43791170571545169628188890091825843774608357194804804339005862324391798762972220799335005004930639078385189218760639821273168406354762768393350280505845644317665589682909545807551073487528397934560795970507819690629682004675608995550088474070427464708191648808576335749767360270257547747601562028289043472280377974780936465232017961587546100252745440792063859585686190906470053976182477853876832985098883689165794329001427370461454430721983165683235753472669449015679665418497984996907742890442616301528937643261432088015593179208445282890599943275115560055007907103576821080024869123885127124857761881502653525454500984128343559985834592151853697517086893340848316364416298096167478098421651278637505268398227254728658207198839884589824240973561280720488449506119709606488334770730630680069471525245489304027544367073687881048039528002684330565553869176849620686585698502477071814566563913428033195225255182854244739107846743711953486532859390537348859681250402168835224748881133237223897631400931558519614110905883785461876076321230176250574484892407576531286216258517967504555700258105890587461591269171174403305807563287238895727257480159870729222221312537261694465447998384066034879368323015976010848384599975260646991991620682338243568351335960181523659317119620521338883527884100205681237390645453874534827339888947331759907655951563899500821792505008107090612128656323032213504020008428190608616380095285855747388137891467298452245484919923222474997563229115912032326914238553327396709027420762037390019075225614978587008188111863399669652588323505684117447284736339957646899185360284511363748399487058890611828828391985227083663594258061656072419418551290434339903431744349276745863765107132947005709147826000039979597702822521614029489476785776067609970519245182288543517411465400668425470170668828245168307073364146934820000998216096359111151260090501805572706726241403575747599852540526572256724007339314193880120907555398923794779632574558224686231983058520943402756120827595562946889456389157722139193924104435737398208557448524829710390299541879953732258958044186692784301560634855433653416599824842224933306914250823519216830524717640206843459801992966443576954893499479254923362951774406359602028697116308601392663391327027346128892073847893367370234726388068391132417953266573900275108278529574319067893157925775624720904275641798464080022492795166031403480204852701381144003337014396106434473628809863672456988735688191709911826675440809798162626007922410006679288713733202221665393196420698453835512165497522707294685388415933193545428855957827253755479653470848198565505025567467184562817833673678660560410125398909414469385694501098634261262776459094582589307356896707861933105295137017448085839508325663974039506779074969026035721550988417653349705441227778598292219303451439009077999465270262542762639624391364255040932976)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1125516303649335386193019708279028689604110037181745236,2436534410724421066549924415574,3733781919438559667073520126044,2436562216904274523253745469534,2436534406887480372791229106272,18012919142322848644386268525578337,93911516568406619809874348637125659878659462187148,78433863403456934176259075675624458457,115168037082,287758586296901676894472411,287757699772188087848487132,5983569022977292408959065474598891323562458306596987095307,31141526850896518727948,769323143728446933800576702838977562085214301050554760,9902707016945891212864453712127305926802360730,81122975490773580520330283494225369205333985741235,302263924560206647998695861,38633415902699259616303609450195425415438184605637230293394223023671889409446207917172464085147767510762473015807]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 43388206304675865404708509418633753269983146883482278399739975987030803504664443602946911485942823093741072575284609825186806918168846973453848150927711046998331795776996824567614306190074467180962482151267280064639211173471448515787847922455658452456946386087469009482189489920734851572394534307127467363604111211472569167157674393296672232102655221982960318927422376952866258794127388042354726180127158049289126755778552409592528043181918148837483611532444568327494236125934367812990491420987379853766557496859366380849359100413267789656908909863843574966865221752460358733759855132933615705302340104711510731582885273051042764491545513390018809081953317125681345880040828048155911808453180266623631677896805771053607025619374404056426810371588200622660173444086805748067662689599501243603680119832044173550217488035108323668844273073611120692326747088787908614860837119001061105802611866602535162081015987746482871426755412452977229452575842111908143255269922783499350706913004858789530242509227513514519272513795176313756700897606414772329566151533074962928784513320389595657401327439967730799228224157848911475797331845085200297645716758451569725078434313761939438743509932606358300526322350620492010815340380883851037079056593288818936106333070624974179651966923226693733935245987300172365212222502701484931726166110158460889525194194977994079419555961424693348600299435902238712154440766983050836684234179001599184577640281182299473254890368506739821722979136107157357638104334716390077878993491247558319644657018677406377463636796430116238797889245153354960176965311322906674437177623393406622674556571732942299009253547234019769963151899603332008768303262988504544860469390695765983956351160467195938660918483008271749504496891743321113078808912156315521978260225341076717730387698091483966021997452369077257912647906647710489303826043047182582737060757394314241271577950238005083195244804497077409145155311699218215707501600872972776619319051922110434148568868155854641867238404279967879911895214007473309799081298730591261722597530976439126514782638338712147335122273518631479987383287893326738934002519598427318139723308423049992916834863703834352905694650407154794714932214928401961423553293240127606856567772252543176503174549167084543362395768356168026181213742098469946857955270062362034492460133005376137440236037092339923191626308195301747482300723176640001418257490682578850375668470007759886671246502961772452724563175660546693187732270424738121258185688084981260267480494208379976873276924676891132868566205065359800610292188670177811781783587955729130747132789336149478057566946202725864676564671847120811473302898212721511678309503342428026900828245271906207268812340030235394981969085301284662379209366229638567991237194957414234753725109018009497118312252531479313036653273452843960916919313233015882508)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2436457025451485512928756681235,927968051762046518825544611312100973184228161343801878,30830530399284500837703066202327577,13827104533359080702827835054973967748399974970,510168282777976669737678575592614057744405408187876824057100651070,31141527145600532695651,2198847505330727555587858123382,2426592200061399793344328714903,32470161110855148260027,1197937504413057736552367654319810304297665,17120235596810344966567393003064005,268414001088504703246748371,36159041533649530735335,10385792185695836269889766020139757,252563705030938630862823896467777964782,166168915867436953552791589935794539321,523473735339212687660436282,455773889440793453876890427,11463808174854323657724315241682778316377869121,295010370146974805091044162,11463808174854323509158211015219782303454513994,76740364944891704875199877772013595594881570566053606526208856,2436495710929778837135500790620,35339853180456428622709626491291470795989673445435202112405613662527703915,28383014284678450100161683514217709759472106235500686040383988283630078975]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1374452263757579511337478938417924391697747164309826329190545257896514435209607594017935520355404264038779965841427879119363046037785867454663322005929071811129831233478205629550856248551888663018139059615418820305386342049106890671336166476885056706611067357831710597598334482060680157868703715902034939809338066472783581702250083561027827682419213253080339043972649284552302287124510541195878968708895706523839103556973276109940918399684953276922142582709819234788895857470979325367976019140534862240998305943637178212706650287423311740448730926497599460280799663263209719979195325288961616454635415797466228967964598646705029048162247217009999728532500583997238008736597674091980899653116691301829417827566748380948212350938989058996748947406842353942112965145193824633358529213269536955542790755663956518571190925264758178947937235343365027747083046480622326623300565449720359558441914164886728532577303233666999320063604377149276626631441036958062854800648249314975805239853760676462393151245532623178336444954912540770844991202500504765602235618525693384127715251539905239413932934782493172473239488583427276752200142305710876092252445677277032143506937954869428806304093420607413025198576344115717664481287769570993268899170517546186282091769325094259488623366925824603738481270164423429769456186008615999994299829452352770135998389272281913335443091521505269476691728948378021735900871757156404169685001948317103272431687346398269392707094976893192753398261460411912298362375808950174478447761215914239516952737708892126301575381461020746630720476570417414581949817447012594363010175950478529186774281028445611736651937565936125878388982169437677039596693749183294088853193361109227476798635234583541648945151867492587074551160240331233156754109398023283223346463694678254348530117979915450305987585557979263062471806796580607493506739765258888869736676103836523911906736417943626620671242310903224215171500258727081966296063891611887268449616240479762498608096602479044609107098620705194104511501420854959064359256737680458823653024042342844917232611064139975148583287332127210604706126291691681711203599261410083788368697972569310404983598747160097743668008248761456420700432568759128433178586624779157380037589781983343602099495822823954417300236573266972696826711702850762924699063733546510870339146879747048114967447881010383415298718758058064587550463849741203996022451872987062709322780308981362885889529056695294213181219475660663859375907890666507990160839364238390828173290614542553209630409123262401982413591798943789709545319168167236948709243912907975018269784009866571526735725736036211955728796069123685927988136970460625797871782103349441721654447745574488318400455715798805959840456031205796062818530934635266022141028852437688956609590891540536583848652742535908413997723942983653998957469304409939907264044215632672)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2992916129224249164732432294447778452693486787128700111588091711376433,1399390646344521912739039430511638961114206,921981742036880834194885165482206610022229408094964834,37782823236945384197219,3675370541366037607,2179035618962503090717745663085,37782823377703542738031,20771663543941534219578954991094900,37783453952021460962435,111412497679,2436534410725159797631402855704,1257207467468605799944913434489635547710559852862295460,2198847501493588624271323516325,153467708289640913645534963635393228191650515176870,35420937537307482049959,3535696996449567440354935983528,84369764966107713961509531134747380815927098564691966242508269,23557232011639863917415609760264445490437877055845898047243134043283320655603562892799]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 753095602743538471709069673692298323688269613359385464827531665909893461611701196169503132974302282703024447022659692740429220269071523565626508531926644822686368890227499257570243262190982450043198904765323430966136694806063040401343525718810060616814515517630413851551917823258339475142782049860787364438794699735720833193523588066916098215840256860853014738731706572699355832507100516990218577075539433876419247141263979507821525488475396233214355827914849617345639931616823785669187732397372651995979450295022936383515470635395059328914776580651372178370581890878738799577476771762685278152686989533722881098562730148486096159264275922585820545537312800816316252735423231908926175554855957251387558770059408838418723698818427797439503524820505211417531619359429088373778099475853553284187374552191543180234707061622356796667593566245682912323469254529879771615828201889882997381238240905130013146311525849216161125544255491182754317817408249957575412404111617355241638100261851958610805213606466874027209792926386324371738306196769546202720904601839124808559781453886748076282627818643221715418494164469202099590301208025064885572686103270933028485465970215319855584770650163154659362421344962757564184304720400471991531750692988943113970348221335763443487191289778734888981237056748510672620999906109464898858898535237297544922462930092956701830800086942509921698360132235520631056783178822733375281354553228912208948010172362261165046521604130224033366867537776523756738229467030650872537330722258086554064524635714213056305552840397394383055758427769689908191694622996795021547943377207501604256233992020356049502007396379622808396661682899002860520244954800833643846963238757716832108812937388994677392508774818776051555022864065957437628962988105823790679913505483688713349847253206724340961028503174768551972487500482996637889765047223688258891771865823144198758898662910822872659440573602042986352240971961402551072280595867054510436832333403628766951829504114346026957442719010306111885472895956087095860492749185609926877497118774365208677230120874888373097530418663635363511791438428134290164748806657601663275075555407838382826318838409010003686602631388760076030576519386471096465517467783171107005596202817618635740299949633354822153933586439969420596375454131349602079919864544054459269589290929970220958230615900732217352241787740647549814420224634157385578393339607791741038530899483823055667979419784273916103240457085324983643761525658540965428437860415159650931626876291383339898752065270758620702335966116738847142385568036993252183366022331735189946212529630828415764071950017580525171879643513819244855003787499470519585896721169583263165676640261728355925796866191894432046168034971821169125995826454618758578259139130879484963679809396505275645592795286061475738688434070445874219736107135305260236515232540455841646853753284531471060)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [25962128096456232308585561372675642,49016269699123879133041198988923370558162179365301900345790100,280458814969972988274807475590977154257936569145693686185344847423355686407841,24989760928043004729057394794876664,10036369896107153018417785576829431988593020721,82219325063797808056851894756208919761572657549242,2198835402051006174304541560767,3060342529211794655077980983243,673529382411549052034700181774102629688402722979500017,3451235222566300439814483304630171089948250532552920430528948278841338,11151597742074894983260416757280912251259113468,1225164083073570447540322213374905056710655]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 30926267529039557252198269597490541353063105418605974625339433337928154359057972090066804185090570905876550707191426096598482181738120993077301708473617847556308385134932073150196860251532243145602790364611981949223571790849510385862768164026090766648722250414443237567576133369994836358869522580928188572216490259179594465959254266778375244829372100757504171557464507880098419759502481437879446511841201852786717978439661176918931134677465821652902708367334978234210202985866296561761651951183405872640905319930800321706242370174487793084880423741093420052882900732971180142756625388753130047005046663372811175863365660167793702434586672095519593598022350162501437335453317256451023480980247911891832646631406423052269257805450105650158985621920506051644732357147113635793218666414644160557955601429465798111532378012890828145027344247413532992093874687040175407743265978627209583107046953265456038937973591754679949562285566627552122124434126831094833443474863327758809378039358771772176896496843361515756630835913316872856049724014464029867016017642720378690856208824611912506411379910720131702464552342259324677525408299035280650491145932045784876268986855675442587062917462948732389631620867251139609323872566455791531231680582411479545863632463386830625299173093237197606019801605433904730832769491268957189691788783625380743641169311737106678380626404644575036592950489153951223603687413060512449515789867250331569320714331261012695724368218744870757345613602105142379118107148677527737865113865334862480039299634811698371667282378533231305366728864164330809307191359943064383836566641184188168050282856275001692316132098061090763033442711891363978007491856657902063985357421867632837900384308150569975491938806021412984272725391784584181689365902432595123025651584162824825174905733736739327416068982099425983508603937165141384652294158777948360330514263925440831097218607913112135447433592997583486166724883993471853861743294951182408752190117218992691520031941652924195229293586615850731776488132146713330714299374867206166813551349423638748572518702716797481569557531013843915769541798533809491326748730329558480199893025648634768771401607928905822703973255691343001629419719780904751732032636831854259245228412193122331656846094587322437977167324342072992122394314633979422411640851845479287672503699646718775520226753407788879692090815237750110821167534482114203402687262515946324436367562737837719033654802073009220801735076739352463431871456991077322730130763912048859360284420654109991333360253731450476572447437344655799220890602547051789031398025662749751179721643063052468592319561662041595092319924660336840680392703867621181860424790803191435007612997552518470630010090180159173700908057914305321367024348577907744851793108037842494022650680931897559211029690898860364716326788704)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [5517648507996687411239044386560536894970083214514960912387,272041074794264021135151157,229722176736945350964367415,91354825508645648797527482381847883878072331456742,1328595298188538749766103072198950656954657,33205760817673542586659,2228558065387196072780221927716,9817587571284296297120094225223975,2416674169685748170642470752552,1225142809583392685516992390647099882918185,2535569613867810075644411990315,1677034467512700348155120205381142634746156,24989077562165678022353925388423469,696981374102832883206425746529584380891438,19797929541008758921864254892298546,2416681425306701300229326786867,3733769819996553682239638688052,10201218300473376920909326763647431034658673347777375392055,82219102056347153925925669971257804376319252681017,11151597742074894983260416757280912251259113788,84416120086063570990229068343508226470,82217942188907137934963042202111238590939431621031,10036369896105692437314134806846624571082068458,45200576565536241369010413509516032668752526507443418756338161,510151613198942000000083556876707486447561404931312854189806113273,10036369896107315277694614790192823566603309567]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2096168339205037274292952845932891028454582627378207747447024854341417089623093732036411392664382743730842158877402365432572425902099698310056303845797758657115743906387723784998502289553922051337300626595229268686653741443508913896532802889628435718076890440542111525296212269937729808235588072337342266984881378459380621637669717182762440714729703383451393662376576422749340705643162916610539336719385402565408382254275890245489051628643818608036562263431637089749644884322490515844161490240683583643091707137387289650492635745024869002754182549680412195573864355849560439280271777183979222490034628625495461582940160507367937783885053104650493244834406573397788572352957716377977628541718437860317875932043359305746394688593026034539058628479118604328283677477647407893754913153771202357600485874412410547560891312945712422751156600076065879516467142632070518859850432417319498197981122675436318258037555899188110367770015330011932008337333549543642296316752985155100998656160337325088640519333514825005667726222187114782466101331206355398785561430015671140005023190950821279381597539073383763565862027343542150337978641296500816462588640319176084139929245459114161431741988978229193779153583676681388026442730789333882553336499686096289850523369106200394069232298595678927329449636113834893243564272028922472436611979362406461746005439826745974620802482507555820888986532554417053586448275281362170326167955690782068199081293156450702905887068005067650799457044070835645291618446672200383447854940711029672605139189935640833302545601663255524390407036229570100115328325133020867023786558342690772331949126192823759471725242807168685820923809597333448540066037719175905434434372583911477250939572650914653660888822527207650577679569661671121181903953481532464569142294250672856811434452076112204383515981655875564450303016543120774833523295943556234057195073007431910852000334209274727974642426812285181843529823727647577272755957916918300183020888617480418376431111530660132100322220326177102845379389092179357025354002284264553285128792784753128913169002817020173574171317722640858282726966980783915600223141137649354423597138949532266169727738096728213909751138287885296093667184838676977863328644927733958911313820067545800786304514608641255033717687567788116353237068903832404497327416839922548169651459536800500921038217836311518473880703436902074784267490659799890517758449726619016429353690299797925792786542782717981213338564448785933598442233747572829443524887837427754275117442572311220407081670926358441648608675989635928480746214747202934207658958345409095194329592161581212226220447293113347223717506112851424792063374469252817350478183925536634003897929627489872519766869756824620089246293966997544772692485150270777584151303484584670217588453330912442946770603520905123386523428269679989208969582834127379688049027811604846904521463275574881764199940500373808)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3525804365470518820070296277597,297429992853818712708567678,9367540713824520818099693546549743730491072566711944958593,39847255166376565756634,27260796579135541762663286320321243,152334099139443677098627805,1225142809583214408851822610143531064283871,23319477073014783136480,126290453282272892108191535454583968484,82217942188911125618950401788679855432007899075308,30506398122813768730704140189881072,309521316905196859664519926,748358267090504727222439714501073431575507910286693116,19797929663118384279347273222738751,459410555597603895490007872,957922261156701426131118185571023944499441613318968134,20771069330304235193670305037636423,309513050025386169696146250,30506398122813768730704140727702348,309516889110017669915693965,658573108171346344691575324174526254298072066079118282,1225142809583214408851823078524489380582349,10036369896105692437318970657698980701607318478,27303433163058736714704,10304702164986902995967419068765139,33502890555191722136534,673540346707089771495025870131916146178311166882665450,13661021172977932568003524009958076930954942277100146827018609998763388234699417342970,45830507627578085579610455401952549483715358964289528053216914834037298175]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 3432573158727778297910626313099965608373146132245294880051560157705482841337050490765401486191078276346502575791108582449843005872790483011093246783731437585101139446840207922296063771174139511343730085401310465286406882802499889320006146741633723303476645878968606927021531241779328736422009333670520642140986235959228479015992621682157123759855438742948064650356435225267191236529798325708345241247799830491293872311337553160177310791419461550972654098452908514263469850635459168465572224518001506109252525149125024028794113441117431904814509573623403422137469075599672086298881309892956174005229970541413473163660703592441801142236801936655823177933077771253374882741107762500025447159003943592924477912209529660965941938356269543542627437971046739834555363188339270668398505821374729356928889146099073324662344769298375367705737777930780484492635079242513346408923681833444474923902607873791573964535341534831766941329336135243574774213589087033453616785552602292827671284488113470267056088024642522214796631442474882536682490362885441683537597190149591376030670369493966694598393499352836723992215155261673424075715143842004788374174322088195651236615171050014394478926330616307225449823342773420138146873638964899699034457076686833635357346874987334756096830371093587111604608068010073791283388982168963514702277717110912754232385318714304091307555277677646821172900604629653615702755882263882440262035521181729123507128222173253743149212126113775205411252558555917644947913126196774511116172086438552701833650220437142202830951291775842281683606801124453143764936901381622131519511681933915928106671568572071901362393929676441558613511306307571391990303934728548861006268046285419666972327142178437560611738894700725732736959353487662606041992503880788423631750775309201603842822860830872125299053685195827687196891940779349787997349861660870304123326357023327544234023414216708810954847865134147102128839234345650353850425921375533001686691529267735955396271342577187737475583883621264150045669461692632659003321147960823926631634536491564857221078697061853977389752557694338274687271933538379838404665840452164340705715872205367110605879219783917761707805378115995000940991423762743288570446193531730728328859154180615573303725275322671711568587999891497161172835669882161658141801262591226143664278125928205516703749251492880116638154201533192039769499403152575102637337335600273334608433804528520816362807783810840040810163160188516330476998337610315581081104044903610206674480979823006280470155563843179939837855630371570461643593471965644176143682612556117634471180040998856784943189308622857407768429682159201822536469507662053111388215988490787372295373150736016815993705300383368732745227553492207814115677977342491885333445511874160319246449991923109390258654133105944724390180271531872163814209989780806804120912331873089861526734840903115177502039047486511278776932978330228292377643140137309897554)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [15416453692805814288304268227957855,5983431358294563492359789609647370381085057363696178615449,1822462948467096125061457400988,149553565622950977643044752208075609261,309521316905056104458376367,24990355139255811107475573187597491,288955556824775949546181814,37782246776193080775863,3070244840600149985260215162040,37782354875779351008483,38168407862802321689735747199967644363737895955010842163860724,25622194459120750934859145768012663101489437042379989005936864711574082873,2535592586410618467304263210308,46161441005829058380649390528055380370121481416627079423373262353215411534,2561499381453858895623402606758586968231050571341517581961488935736684,5885489336133439679652294828794191606699868884103771116916,2561438493567001124891339545379448119989841610430009022880725351716224,171895227509152753378474192398342742709339059523219058369897746366972904101264,163513056143124121159578590861119477137,163510459608427337900207176386997933458,661556762648920118419041832043068022484063172672017856,2476167837745191388865363334593,50222600969423856611624452290571692315461348326704903156454862,171895227522632726912990327614011597360811287958214674806795065185718552679893,295005056259517751550957015,363694675575867302050733150591107914419004338236434853854733850084,85080734143412217483360249268320097766,2979386782317357773926333014470760378037961373124512455496732710327792,31141076592100663514610,16771194958691391695587539958399477018539120115,8475159843187547049399978748994218121371637237,5419472986099859142862138495874484568177526546613727581687,421293562997038640296515711870807443662500730078575667621753968125,50221473232311909253389886466265442769248085061368294729897471]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1723361141314148113235887957254951855757983622265452183703932200290125121882047012958652827342934578613244814880244583609219540687735118655649224568278654089741727219517707952432660494988441379936316860943919067878508224414617918865009096222675460879694328118016696075869582775748287523265767331339889128624636106262257298067103935005569596926719447379151378060388434407646412396911953147663825058577476401550310718786579109956727932422141568188146216564228427520230283482093474807148546164547049898315275442101132183114236594116822003052949975859262504532026390221859339481350903100535760498693369954794074625908147140675116720185723680298204974410191627660376252074856777881747145991582065345225543041514851664947788967466572228307879855410309826796577016418210892641601554466900777352009649942977140216348380436602778200959324376796964976102773564261858166097881681525739958471926017521929469430052063465236913977548001327342197618622400572566025482709354929320670318727708822601266153553630300384127758244196929351252193687220588193888818993839960501561559201993305616926013274567684308013989146675697332102199562411260525519207129389052555356280353760723556348104767759625877165262197560221482925164399108573611802185504173270012705417656720623911863161514755935869175764279924627959872967239695406251838630384811751615193870638877992378076680906696487982403274094738619598150900979604806663733569202058276891892918512620897444828289617982972588120785849952732360010043917037341824517482214698471623839533978048232768631831049555666523672163070071424251484628944123317276579984328398817448769673717032376269305930808542737441111997558548679118976186903261471177424727811604051253172805200875398036817315835960635019496354111949965198367422781031533695810577463083657263544483236445530319860575165726795537297368756209448013042187479721787682688119270662741292705693380589684029116618158491268246172072271201266445075258187218887800103063914634630373471814635662108988720029287877773705230364737794132815822642919004662460961508599653592524183313930301323583303212716908440592263017874123793420704899830583568810498507087297117445182431820643223204422074613178871426650350622438543784158218837677035017788747625004988703771792833450664868840404180544927506429929452761059719220959812348739017650423454192136569994078043455955836566640752318784942269970643616409248785697091666487223672659313474670188844361452133271728492261150198519363963339397966184873302840076904458101995251549504887862940394525108886849022410750829790384877460688715066171023836932374063396944008088424398064383244005577909545615437101485959911650887452591513111686300204828828153758777122186727320623747413473221263178484243104065806093783702611548986458722810692856291244410154243240115404028303315646397122353490240254098571787065543731348663578955058632400019827896473757818081470569386877)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2535530923518062814002314630674,5983431358293225333305690921441403723890925515383531034151,5983431358293225333305690921441403723005409742251434628648,363694675575867302050733150591109618181025125643370626890270004782,229708598239742521187784239,8475089045842627999447735629674445883646596680,85080734143412213646149181190763697738,14929319335589664616330482062480997,19959772941321579456357981559215718,1881891328335020603547405014632,39315717586193726538425520626289321986126811201909908929716171856111654515,769332280611831998551412647743728927135714664342378102,20852614950425801941496534542276227,4659229476901371981633529647626768389209498771557926753947,295012731510395413407618716,5419472986099859142862138495676409325893403310136797091488,24647570445781389563574,229723060883421873315272378,2297877869818151944528931215067,421295772536849506639637276173740187397119417980260150184973719266,5983569058057747769727101967263168380690091967366430480108,506853572945592515519385779360713103830386698208525191255992227651,5419472986100126833479600408540784037396376404703237298017,20771663611648906497642487428896636,5397411960608316209544642996008855171534313390,5709671415985549354707040990286425612628940722,28383351284015606549492519280758085298394131649005931936849581767937120182,44396322702130046098326638556581145197718759718482257988343753,17931531980948736604859152770815978,44396322702130046098326638558203777582510297541941439732045806,766328526873496009403415832366756169031936797001570288,51427436889273788676485649093412879690036389204335318270924787,1904774467368177598726216530213975127144391468698784359715544217726401971531732991]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1432316666894651513725139408986272902365174915168299354423290609379694511588495713477139213626851473093374724882734654954318523214190365549962485833808370995573205794258853749870371373295511311458241546938929731759036532041334814706895249331403997235477894757861802469295757339338328231751291542293271089217806636786724247282533051489883058349380385501328445469677330881333732976813401737517779179571177807527861127142243714031830204623448457065032620070171369157725251971226938431889715757871365001738993191124238114754213918807302862384895580228481952785713796028645921826977778373149460781619363265681942760611377573770926509287601253580514735065198227052529651578186256250005556153412042761785536336993632803774415216813836718252019946052411479545665604979710569266903647831852863728930061673019815799308704056220050313673331281846617214089064059539883682846284671482737074201021371946818594207324782812493136822007128024232452886490435748892088615205705420587408747576226902295902323727076121067367864015285310383248826535857763750622687622742997783178013307550019140901896887581230510962822957293223841257312638803281516341005512930902220345960616715210795435538742473624873809052512573271809003588695891598454477910989020009699637606875365927643371935135418411567181466486027850221324360348510765242390613000127348556683572459646651183820364722374118251757625970315633143072767737557733548946436382706154735984076574210496195184308632263576165265185630588356546226979889880036963932871457347256720041012726560787471800544845130444855899054507608249156200927576068823201803464433367845047013765481066136517402589643461224832823304120385377820462462007881150593506224368024367585077887685189705084142362066885733746947150223443772769823000557555720591013140788627264128810596964956660991896280966920385172824873385448835772703561170868281937637943437486941758722309936306058467599072128430872667048161941248149948999908846876096614096848270193109759980448907300905803155467863375453462861771377816232914551007160411973721741870211652984175480563744689049360874484021738224519682174206159185550289164408968660320517372640262058881646529474573498372104598434503287861668411108862057776992169148504549819674549062439679065955517990602679999171168821141618297375514150674898623222675796272137421634110326832382594416026685205418958060107884264440979974564112956722874810543207746518269963898509395504349907864588086141804808493742204897930188629486388050614793020619999111441350535848028856873692344967992551708766524484492141808352396478873992076803056520369207215855401946741995938069516641077365767664868933394003344123782001324777729996969067326684295886537948029609082915513543377133777272765054560675280230282805322832752017121242273155959674089354114202818288646088260604917618327134157392976617305259639297284833281017978027781838034524248792)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3525804365470518820072444057617,162181231939498490639283175493399763137,1176142151667682206936470973597905098397899,229723062540966451398531277,222464192907110905883678943,4659337238898526410376212042519953365786939994476320315616,2426592200061886076538619451641,166173459562975708271173596099074939235,80756440551576899630757249827331443516804797749629,295010368921859365391849938,4659229475439736479935757279160687834439820701578403174869,4659229475439736479935755656528303042754639438399841032674,344687129040860210521114351750152956996151516494599634433992601101394378512895]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 217473858436954282816484375070655875601671957569241389649028024780757123572763780045847486304535360936987409750282608049086862011997487282163400433431587913310047786678729419305750505527340267393881371183682868053339882195324959901874150767035661299881638614523113127190924885663642690579444423382374726336375706171209372236496792373546159790115937660443021869395715712720849901675319979017793330090543494610272902829636434291949844397679548588593965235630468344810508851898021009124258252184513170196351430118761680305091870043963169156735483197558719677153871108482547403701068761196011479234759603580554074193500162937577753487310657483474634834900971624411470137067578887918563699027654974606467563539190085832319980128496110846859603429280677004985315581217818198302318840343800635226524813145067169843311236308426188286977528883957614038207554030930303540514683934222895171312657905544363114927645055944000246271039957163105437927896949469855698517768120672915881824181502046154686592885256840831336507528488205712840707855945294556802711030311600459895942746709831700902601893050758318502273197467747471161173271455073986264649714413683811588748816277485036345830500844397799107917715814036554509844902634254739704669135111670622025318373126878982644051272465888171007415027670833069395933774339723092782742464841936557063930638143720832644632771024608570517814766131818144140774178717744856559958818637117139431081855091327894327912277436277356663873160214793654542639092473142725082642833635716091919182326607088264398376681009126990677573958014756816492790646198264657872772518083578146105230739533090972355000954412670056345551373177371636832400517163700235812954351170847685970967352990255775678149094120444060637192058555684194744655031906629418152927143357401900181924162596540465120822414472667048947285709686748116834824653234935915104417231133136695504998147608694905972707594125389361804947460584470379990116169018982022499378569594886312049829333548238425339884346522380443872724375535948270626662306469376923978351186236358084850778218885312814514113685930524950393173898762229414568337502640258073292783949510992265046964757876286845384981300959399739740764311702571958066198850694870106544157839416235672454590014105332663858682830563616845148707309712827812413988729783082205522791919642906336862516428785443225807373960023854008209397856799183483402357148132297341330950693434470608846931206066957410892553512131716722992025865777537806811731397511861079802670618050599052572650663658711709588370339433652038069536259502777235373152120344614209412588543336135099796410777889166798920473472199699910120421653887285362639914012830669455761387358682682482580711991161463327458550367360227027419915683770362993089811234895933097823221453681253197961469150748871213125588445266779275510896486730134222020401090146140765657851101091423066251522813410621213760003541564036497988)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2535530924109403459470811224644,114094824005,3733752895034952956850417588807,166172323431078098971824816510219344461,1361292980740095095535101652621376889772623,85080409565415667355714291141016509048,5983569050748856653727429082722094932832606007934426471115,84416120135572709342965149794418219728,91354780874484156827269689073189273003585742592757,437658513038095,2535562356475411121396685495077,1339498958034229636611298579079385974594342,69427929452653772830005819447760329287562416806720,2535530923518801615474279865153,766317198362315407872458132715901026430199504290241353,5709671416650406979227041929918243225537239883,696978715322273223973710376501420252355434,2535530924109403459474570304374,6277670488985024594160274743744981359329594449263319767968,42186782891273934469483669252276792465312263947868656498564010,285340733216375397418687412,2079954478262291212853502106566,4659229477632658018187069641860054158419612373206889847753,229723651539590572028943306,19311151789103067976164852065065936,4659229477632658018183745841684014917541927315744618241010,1465822565728443731951062113270,84217030301627075939659582353721163106417563586981831024263706706037344771505300008002282561987173375]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 77035449746279935101486498034711264775934455349243518102385234897815643068976302892921819603775100278078704951818012845126215933235233451328292339762446063483826402174027530402412707838767769523893830618589977650944753845098687899075778500194018634167070700944729072438682600527169203886331269680114492990567020300043371730099132957278015892202657077508938996930212079682458266449985027178003240272656607275487835680551706800270046362484026343206730014948419545762223174021962943840081831096361009733160852564204850772424803421169739226988263367592257194104583553722346214551100921108936042397360206798356207171386424855857338341572056887220071016162479413635991048110507257298247585647099223794110598952230317750501199045012667004867346799564242331371141027996731290173565165265363896275417711549973532061210014236021893853652457759498690438517471214268439272553816582355246057346115382154305917152956904252020167574064165530154054369047154085389851950048711518654789877575464939753272038232901520759986989061094553011532293231711532504784841871044037306424684682808888423968772274993222776821100097463044905193427770164549095576807191647381681456538281406407327521668087922018177986043804644692130838785638435226509901281821926625067643023561771651598958129137221641172228806348361401657181776973629764503725770947554871695626188412890446219514219845698551016763609254406844134029599403449152628299623777786276338389964963828013158828271209823927774456154811838230992973241962235228331005025207645244963489305534077638596121124462828259190078991545527569138715642101837164436346288604869174582311383977102904876619770680485364073872448464068762907709524241971950186575843685367512682519038655655419751980290465697977006390568477394653766049478031095226368408132982218797634839783446331562615553773487320508822608712310367193623568713199759614971084084208758896608227131229704847931824338235756307345033483536878623638742376257158030610951535561741623761064976411099466426261627030995081509879409511768960954568892328189875040641833065774150144528817118823577243018311266164721599874325546788021527999440824188777366699217788535600241539287690777245968899609203272334315736518173899427684742965734394309803702248721047664186892318213074323813764374997263231912038050524714243257537193232165552112453787471775690664982276953825407135877377739770886074937600091353967338605323000057610065456996265281417069867630183176497900950809406871004526088597091704683230665798539969857667687632490932526160785580187617491205202556644067358376334759054208729587553966775808412347796509327713094794666450256153947024529055613275274940346478835487173063823829860410660289006180565509742992030723288657280028497016729811579768172669663027627991172311296436217056440736425121356315769029459663068777157206541752532989256357476959349336708489137669850574701373576819233168994337221223458917)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2476177510334213595597859085373,20983304140946377772431059597858806707067969959846367587121960550352444482,309513052187263525489171536,3773381491076774974134491962468,20284826350367532187106053782133928,1034556768129077148884621552340159966403810,49017495779374422031167960103536593558137719703562665537232107,80757065201130155178591036123678534793169399110899,769328624359527021033372444299572455092151072479698167,8475159847839845034647184304283705194838940922,86602893344492178525291010800148085649963547024637,87698885768019163069812006579612393571889229782270,10705468509878544726721418457337034768884096255,41524195530750713335798490991102702146189468431463835813433020674242043136,85141570113122862391679539622414246950608766426369,49016514904389419535403880485886652000952395340697629359004931,81488574245137010843054608722078931909956240071941,80757065201130155178591036124416422570516290657542,81487191424705476078983699076628494312734775500039,80757065201130153637018962686991190650470479617291,6277670503602583453897012314442175023377903279267199638796,8475159847839845034647184304157542832352845069,49017495719504006298192520568182275815644128572356549680225550,5983431358294563492359790339814116112545192625797224914193,1034556766912023623058485101850913116445974,8475089044513400003662818871308884697542483223,8475089044513400003662818871308915483868060952,8475089044513400003662818871308911085821549849,8475089044513400003662818871308860508018105626,8475089049831853707448072038386423450471161115,8475089049832015966724901251749815028481449244,11463617588813275020090316847102076919066058013,8475089047837687046650935575372557130836925726,8475290509619195142329554358739585365151866143,8475290509619195142329554358739633743932087584,8475290509619195142329554358739607355653020961,11463895287140255269404857638758996865927011618,8475290509619195142329554358739638141978598691,93912185590762575647438956294067157633715636460840,93912185590762575809698233123280521025293646748973,309517774661832793707601198,28041753415712228662575,229723062540984050027027760,28041753415712228662577,229720405867387924057382194,229713616150456134024322355,568767118170606933675600093312712620490278989682498868,568767118170606933675600093312712620706451771796282677,568767118170606933675600093312712620706475961320660278,93544580096020959572383205094442834052846535499063,37782246776188785286456,10883798213649856116692489002154251328034889017,37782823236932497726778,36159041238945516772667,454574999821000794426858812,5885441450033184791123785793286993425563078717504385637694,5885369604802894162688715153316869704806457192862685519171,9220061927447575803705345129693178350125554918658975653188,454574999821002981101985093,229718634817915230876294472,411053227052551430178757961,9220061927447575803705345129613941725130553309447534337354,2089870091524083050924389719371,459410703171490512589708620,295012730393408147817815373,268413410792685548447948110,297419070489683290152426831,5885489346363951140968615256219985435713850021695298919761,2436534406887480370592205856082,33502674305455872433492,302267466461288337593032021,229722176160273475784432982,69429267644376973477130736811708152518993190509911,7552706778985310238168148741149062965473117247376198360408,48213536340705608307685993229896213244825772141083859631136090,3763492480381300652287548382555,3070244846207960183667919674716,3545606568772492960871157652829,2089872509966198230130103344478,3050435385071423718998961741151,1267796895158452968055236779360,2357323171399789150555843485025,143566928108255184853322785361549319522,4659229477632836505820413631857773631329898478804679843171,3050406367162404153156858862948,3050580461334937879327292579173,4659229475439736479939080511617400879934937086448821394790,2545485223440379283344898874727,394967700502445596052149011378788424777527844879407315042723356011,312675597383761021208901550719612951032336785292328056659393600876,143572039641911601036169980231834951021,20284846084862131555655709886143854,84416120105892372283584253660419349871,2561438493767770291733286097900247427798139078475574426444768603987312,170824621624359677418255067632196345201,85080409585209414523171599816181046642,158196469005401442247471547499281210739,4313904150376666768990970922707521204222848599872479790748892364856692,1361269052039596652557357858184139780709749,2069043082792545248544375803048555644378486,112546599326177628046681643148717228979767884733815,1143498622293032326428185247381558152072130437067791736,1034556766912023623058042379995343110462842,1034556766912023623058042379977750924418428,8475089034543297520091483176921883746333810046,17039108837282381347396556389648739557519089023,268413410630692301842308485,38168407883759890373503611902270576081932893782286850973425041,870825558236562,60212190480347674467731,111410470292,116242308501,855432395447702,106580204951,890616767536537,899412860558747,28041825482103433354652,27155408843908717108637,280504144097781209816554913,9220061927447441999235483173870877426693821228537802055075,459410703171490503998758308,459410555597559907776650662,4659229476901907199518294788250197001992770378675654679976,769327528233299020860800275307574696215976125534231983,2476109798533888076549882568113,10385831767129455318485248510680499,312675597383761021208901550719612951071954494064950986068181573045,9318141642062992696084797210086580555073713269051227037111,312675597089476972358843975142966972248148913206939190570867383736,24297059160536962246205193415761548765338820515699616975226844578994642362,430396040382586855653432764,166173459780877334734936629973856968126,69427929485320880054415911939949035576456406556101,49017495809300860307985082741766445473349700518569920682712521,297431763182829821968080331,229722175800007500659842508,49017029900729998800878780626482803641654137641269344391323085,76737311048906946503263093029335806946710618299858,124239058483287623425694902891930217694114993561047,4659229477631988935932111737595851079826367633061543992825,153684416040548547869059350991378037008413793741944089986417580882240556362229676767862271]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 160468300622851476595421816201570148996749944673217716342193233416662976612998252029914290577433674434190372096534330121978551152123894261389909016602878819827236303886808572324401513718786079625313325254932491705701972044883391609595331422172274389892662654375085832842316264186486850765504780053829263470290579195672319897227344092181547723851760894239500727343285295068046250673520396653479800828413546158583069775384864977090806196108462022245627340920632768022802440912281022542063000874125033851125757375873269621444638886211690281011420340321550488376648453044366812313624167256715989116434983242576210783011709392185580528034968920607667600864415152318585649259811778441842871710408540496888047558959524917317998703440088608923487293841141682963368413069116934248185535200090824799911538222095868502306934403709755153184349439853804044402688708232256568930685467568941988477471786894227460163141937294069412862258260496581217742241111055235958429352161991609916290100589723770553941874915011788662559326663809454319628032266794388279103756268481366723016995864435995558950921459043323133904483270009018991634837177319586242083163782884767920189726840160382332260096360768730251096862308802873082201653785066269697085501999409712893082981754792350708653338039436018123029371461202051436137722001087485205125353117081389756079699659312858514458546003349264653582304517131968049070713271901362114020259668589662213889541925555566441376992263423103469573836134088436369644935202930686249801102452043514736827808738611926664179950174492562028021532301270632699179436252484284145839239199163292397595879945051174230463734081490782727867730449917825924224774328966365660490147468882415939109879420596668114694918594606436423268695492098039677680027904651805279668334677476076702303071016666472389109046364317888972363807013475337301938787324027929981640332250112735766104730017368621631130506977653028096043175892529057871318878603142807649240893621385794473574096801622979032346804398861585460762855562159338597515764654941775147516415104627517810078505638268356151246094744672115722045716096004186314306682604367965237858918889790310837074408165522269900020882574914684376754947408192326094707131640789595597277446653355788464498646322852087178647623075774168818283649126953078918228486210650750319125984426061691243372134578580785407926895746781910883201673033883554033850091231667295509502032785636669632209263165449282910359841080796870965778314274317501125551418014127321665990011647332471981203483128376475271730646684692701564998183819781782993190555996824968060332520462718969632782630898245309131046952424036536787841275525818224542399818566769523221991691126926434393095396988495569013753951143900954843264571119019603475588498595094977527605779547498087386092133891784007468256610598276753420961461896970991740963209414252973171378177236599399465824739846201513706287734116001689473630179583496196824417159362521577451121560575545297983196612063568985633252460492727878306611168747207369026308582231305522948316001197059987362127366187277637725910918905547339553198687454811797694312599805762137216112390915211943552260875001347085376027639426414007997686919390032606510313454523178559139629880996850246248543974578391769390027680670379372192143215085435478192543149533504100765433804273844829207622282371323735819441939627639621285240401414809361506879136196877121905357227783974873)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [198281545200860515043532481,49017495839245568961053164390549846237273766234004475352112863,245441459721550810063757098,20983843432032595966611666742166088156249665065760876329505539103111405382,295012140457883555179683683,921961276731561697539669464255224265753763082320797542,61871773933444738467798812681656716443492410230045128984026984,1034556768534725340957654960819104992124779,7552706778984507351445321263000079711059689907496598265794,1034556766912023623058485101802534336258013,87700491497929280366230152507569145426473332432862,2337504043875939576551383457764,2436562212181799795644039454695,5149753770908131840489212107438513955022090841954246909935,8475089034543703257445466021489062515957489658,8475089034543703257445463069901911137232805884,7602099817663083416139870906265974627885102467297078697983]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 126095071676642496195607512410940674888554587261062632692672329020999455911156296430185676400518266351830302388662120400195311515178004552539798396294539913559766444050210447962096363671223871566089742018497616854433210126464275881395243164002924880103308590579427372463378044822775299144152504072893556703502401181105702686834864515547155346769797440820632223587646902500330894995455639168332981076626394600979721766090008159168549479064697140216851349235075280805271515825513698390581262757578979452371265659132086908357725478769142602662395335461824908323064774097272292473886262011134444371362241173767341580941346727064317841724626219794997419712844801610530497576583030934361915486493713031159232053504446191393899327227737123267427066496635644174899667168635033575646320132678899735551235254105306048752228841821114977602676525440098332910994467796001309503295562774909497391976611603057862484633373173910207935834249628543617661911920133682152801944026411536829251502565762985285538261803591361301506760590417261499220581716381147447494184668647614134090751358429435059931967958984401649739560365201454480864251125099293256537643789765303883533568033774035770477206711816030937161595716648781277718360667769303086185474620335043718324786528807736957755123193075658123833103975756113101942352189367148578157503966527546595409206494827701836208491079498575852530412642180789402707207598398246253038454183510925116463464437825039421526056437394710140460415443342376435634474803618065413071573190407120779307925247058347145460136482916774928993921256717609629321190735826705803879287906163843423139332791787723950742740877171373994229358182296490484070987566815302003618499926207152982341614108812259518475683325195827802826675742493366284620427613124762539060319960096477026890370914227756946998215005415599782089849950499797138667235486351674865307275631876756268112939755755995555665767273214965153492015881289118413117212198308432805097390341053961796433989101396269626015578212352694724289569608991624539706180186825935090990324960145661021155625199380013013875045549883822528331252796967096499516175175799513716332883872767445624566829472222721258465394700605282584015007642175959833997031585734105730210781561124171643387604879840956163954054789697912200085528083780571785322612243804699686186014627346336559047797711549439888255639244508519086245672861203468175731467196434445417787154351796735814729904152461709537859352311582086189753137164001815224591302042453403573855836806527927551822191571671406589446715957051249647553912164948608440452004385727439254547547944862804180917310918604986034394676380434587540520496373514783348366425825369441057682279693119213821125462320077986586153167812786554865313332688515326179761300609876053502609320033389346306715496385622524800990044873557894217211797280427876169)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2337504041660600870256363593740,5983581033967316428359244005914746316907821544961970462810,295009779274642124652568720,1143464271741007439859285828610995689452111400773869760,295012731618618142563164423,2436495720376169118737812447510,126288667835940383674131482153629704471,43592853680002744060576097650515158318989084631669610094846274,43592853790757165103788787804520054549095930327156459129725266,421287335989409732173434086826389768037539492763857875894121980282,3451228640548071154990679391107750522970140605228371265844513331929492,23193396526249310117506782327624661104596239393020191182097947092468135298865233322395,309503310901212348501615004,421292558660763971582991353327397072994798915544840300072660820403,2911986923082231730078374807009911497614579387850166244349810016444875,422932840546730938216436593224160587080431465507857508915253010898,1002340077615735240190789720683533389438397045927470540078854321844414451792024744025207529945,312683029962632253971802202458659132216869007605345635706126393829,421287335989409732174236946323967895314237488563284098523142742507,14814629083229155717702118541382218900869784909104324937388630634945986472647815258612,295012731618481804732948981,67265970700058693022411116262488069381021828699093327651220691259754958964539771532584117001494913533,10705642737108702197449239680104678771219423743]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1453190324433299904524517609908033733467193632089503343391648016890419654293505421501634551201241183539456508657393639471045849270202885042094760014706524323298105828639991188734139675901590956502411711163378042474458846582749895557517628678679186013093869728369828937413155889917304730865990939639273259921557481558739727900730517178234180061908880130709755189677070360064464388762954520009972952608864948740927310220606048770452719015361591767623560643339731786863577163564902267455029237536403353735332900148364725598366088821466543319057060418403039845378742267894544403824765299930946485845651406896972033006383537647401538741798498400256238259914722335727433159093907531317804309062877416611805382499270987652195292606590929053612882585449423994229034099196136963572206002168846604601333516705835089949164107288175044843754396373797418213599716953729889516029531538524318855375354106523634058299742236471882468707264968425433206575048501106177754897148691195413080581629771917524484774556553845433187654780385808472787493847800497255930560523657287916958226007335088371888482519480324368438096265450626002780104455950249138970827172909893536354804045277822535084613379614537587140951968954735760028181828259915087579141915629382626221254238497074487002562036235651111361610708279952987744616769362529943004608497835339221896975642556030459509185079567357039454906365091699807824241972115130953504999621839187981053155449039528325784581128611576737655024477697404232759828968742870104857028004004310014294615811157972890397286941694847143393568863615058696865488599675581675434937888482553739975601195366152227464102521404913060196194560396976051485328352780230705977063409202561382195232565260806525114625484935924850006920359662713568125189193828836222021528906010528392565174719044146074997049892749629073668294084086109863526234301198277552833574941099006478617604903277597857325542254712090725778708012332455311419283695316009848472971240734902764710710395070028416641306380706220105375178067303005548429403380246611625068833362184950096905841846944978414584663386280600652108630409845751952921206417731740940745583756693505968342353354122390550743449596045439330096297821987254457516828396992156455244254325140792383191202791015552591986305837639132649739572574451385648980710239075113413291451561780722821058355694359372364452902949313620756125265641002040091354580580348978323947754480940637660116133137498155456874553493399217475309985155959636981012621134833452138536754424526218607895999926738840613987973171668933473654692469536554507324400324848985618758791386848951626337186651812979919781073933016329521358900562178461722225413502420998791379449485776425256236722045790292663286354725790593425577921983545473497646445559232203585891842854398491809924103987631417453750522956837198110406775841004026584974734054262399019650465232240)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [7552706778985354839658545802395344827984005083246145495649,568767118170639600783230240762811332331744331771601742,17039032610039638915186134967606432390694527888,568753598343830324485726274641116055300267881396102133,994180989806253973145571721938392873120155276968391779507914798777803139861322945275446092799]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 41106104563700872898817513408600675389526974761519327592724963879319468157639054745748897683857709634133202064138977658451266186768130180017392896712517248336376862173197236964802856392803177656998262740693516058008555777944177516604319741513688534124454217933524153576119402005228098760598369489919904046477454287446155033396786238076675914876569546162393187630453161341454256927332760021548062318595197930628731681154951825598645830669183739381156485042462537856425745200542345690516083893617169428277189043051598439018126959025631533418962443230977142444222550091316431666970296689594194792698242396525191999667257686022101068445508115462470492434807163093475132896477738875328628789796708738984319740725798716099555896386437849022396727997412361122908228756866339966659148202107519208186467816131176626270064705978701628009755743389001162402452575374229100534758168275246455413074678967044262450973245840101887137449907982433430812761873704383314378554482375911038845458134142502855278014441425589778947846703125295505331603837165230899645317663773391633188961101562307763909384092986695162125587293819142771964076532147093624662228006215273345536658002665612728654223644895671643262842169787550379261388452236844637593325145438457525298579521691296438548079555006543991756686461940094724893883668654395063433520649338954574609661127650954352119531890840188545707633299111258398279060541778252053001850292562105132104954506481481617537940120868785097910486635753102070883214231998134779975627516410719347971973681637341860410054322474289171806109413271074081552401518062176756780390909333605211080996536563508504678657309008838603523046790555661361480997625400062579038526274967242088295600715197492535500723404166123743581993871452327279289336988745954808137338755675334505957130999586971059755349715695516756697789010566461118647354006195648917479702682342592097378238772367520606439927845911448950924456744440114634269164621881241580877792247560875629935125083733319866435955594706838023484898098108874592788549703682452155649116896854907153345475695354146954918069360013903893795171768159171464696669944135034892137636014599791087059008798598673054445926867982832664164100420320789677350921725386064236207046823423626189723743080586933977297934512591291283925168818599007461551413652690018365378221754733375121138216784954559777920268178783975334255104293821664326337475826648018674968200964087066818357519324941514768418701601466049856626926227321276820838058538640830919413450359236807954342044194805865131004318900168292037205156450132518199890854430646993082418057425419923526125201181916468331969567979312982636585215523815461190861727805267706487710832310126572608765873138170890278067907732294323891679927298869600055699142859871841529396217184568262253257309424781217)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [43592853680002744060576097650515158318989084631720187898291250,69427929485320880460153262292179077002430564459788,287759176592580082392261901,86602893344492178525291004754190317569565994706222,1881851425813349385793595958578,268411197021341888339993908,2436561009454392509322188580150,667554400216124267244070864886502226715316039256565088,295012731132145826366580095,51427927425547358982098471646131745131231663287584740271383948,229714206806554462383400334,69427929485320880054415904685951396033111352337887,38168407883762082938159149341392276993998615758089959538353646,3451278016533682485444299570468225562689746378495449141564844150810098,33507749037381269130146993613137395,171895227522617914157460770222581776249115056483579536850094205621785487926773,86238677573936359487686043427097962680843876230655]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 38316613389940079161543382680351702485444398282645253043009499136936828959284836524385316848231487758045948026740558445972046025064497666779203278186134196796573697552796760076387354540295363775700756064890576741748529999438590093300749014143245501022131058738477285816353842861393936599172431211000056631792222575351800234534150925274847086497967534827152780950887907476477391771872025745172680960298455671623690728318925963274641023583526321443079651410783360618796996076120742785059255847770528498419581276092258801033368144018438781324112341230688302218574219972861889768076982676336814900856348295390196173974294063286062369582491389279430902405733623497004089794004483477528110507526739594054130735139177410730715095616008130214941630826599807095743365724371213543614699965167505988085265244699122951545032899261919275270362387350003478220875560222220098510468640396324854384976310343841528650344762740369219404427689955706565973240560060544470830936427747835960936853461282568284295844536103336979080728784280695768774803662052786051095818744866545744800559574310221644898568334248076303910699517885726738718614825937681096857334133378726591496021874474334794818168477955049541114022108572238792855170167046695682828747508844428956886684954747258981967156691383923885731817764037774351831764255206080282733219057582394564790513361400968201441736451424651796438303474121620870020390972541124363275094853788888999188323807239928965768254714488512198818871937831556203741303319879402834956175457938598841349908971820555471608278198053260281017376304664895915064589650334988032556316058588537299789620548072574096820715369261981060598738653936142396543229354996436802798296983857631772093064096725583133569689112183742070686444542896377209912898521912299934847988371463600063927697703271344951225415705894529493344466135632593822320637610675402693644241147615149903865056595714352562095660678833810527210517918446090557731365557327355737710259369897355008392594193460508863867485481458631614727570058481121948672231880402485009875870999597157840300551434098122319178194090387698917852288355781404148073431279741948750746831064695039020732558170144022395098694798726562611858494834151681622876792354971963945118688180005753133561015437734059047180825182797155319595876057964307991316127381153370461893983608610609456535617280892883407590444988890906076318243412855990070543049041435943889607585843514508425445122378032100107075041311840823321808902407272574060306816135084154264537200452393945556070781038850082014872283930149118902103799283562810886384063812684043221124344400024060244299553150224676848661041646428153302627223460677324884085806159743305412451064421738042378707699608894405558906081189133969847618493982760676281907005341784170650479042135246306505574012646674702506777377751094378508486188591794249360477336)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [8475089048501083991017566489984277081364555358,23041728512206244876067418248210015,696981374102832885623539588053488385713760,2436561009454086264556117321343,158196469005401442246895086746977789584,4110115682525761090597178861202,20771663611641675337846611345303316,8475089034543297520087855956723158895177951064,28041375126551629358937,229714502278855168846161754,166173459780896679909233674676799891293,568753598254627343691603782074973182209674435372181381,568753598254545673265086765273910226496276690440742814,51427706650408502989984814396600887012985685029732357780727732,694481469884330320788344679908945199916805778721138685,11419016098414591072089345355200029081335687166,82956314623]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 67989831979197729891378942712053543003160996496339877599633938123278361511862290779794329558337593588122042573656734408115919076291787314911127092200467136359038204777378556158267420947694528280073302234987473805192546875869650560894123078085143244400883967022202501596563951147295665340755324611363122418413499871275232444997183274257539555244467874822594609500178466083796990309887789688736428787916564594527344069616271746151281382885356972352768875089485571599605481833951918720312993338046757121465109213629162423312482058256723416796698205739764106384228201108719344184487778585999092610487871002150045611857258704408181834765867696179180541510958025237544910034731880921055651220348662616451545665911212879966984728668111978611062147028248631350609499691410139377543660435532753297833086880776468870002216122269227453089079240209633194425584387514458438091316213470970992382429071313906314463787911262290528249965952204316670753900804602703217195277309699837135745349174863316110376313672296920420211514208597924809033718138670293043613106649560795994001338702195080871300747152240593328987031182612070363259321991718714443126549047626312014834044363488669130469410920998636286191252183391909613062256923847931095776064340320389017039846666032999264470548548569164943890274058840870302563740812937796522048369682698121232417586951551008577240840262079644107658510884841661509103230268068535419394147924094732158639783836910371587018237589824474862414072878025277711191493320459341218394982518782502173767756303517879002878504464921370603102393793267850531862843727873578057002315122916483450440539609143237629153128194815894771616510017303524317444857699553816400318714675800854441023148706483018581472853195917510664658461095139726187274146317789403989277094069956261186228437811634512827488257208372735768153078095630698612759014494303504440842771647533056643514622268890622107460961018608190828384179504567900081455854310204548659393766554522933847851246659955291889116783651726726453422828705443262876831181068623438804859598199171240600245143393560663532781550348189350150923858732453887915766759319340827699161736705237944594918316843708786607748251414549499735173209340035380675183502420688993190395258482829492821862957119782848650275345631329481483547571926201832944072546375043665348774598220211133951430968386964595662107328483225048037643520313999468488528380223875822767042519473498698596241242139260322336325025488197884634155987815650692831081287940235292579123350498944275267753883559829789971130413884834107699357473505797884312493919614715345495449276355276997087623256624699994447317017552333160276693932107644016070539994626023809746635421571421610608607640295992401721361397894590096069074417599151095053532677985585426598624126040859370711720979098664835024964722032855649459280034247217043246030593441581107912146022654085512)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [506859800345558243228417808976547912327948663337916968956748294216,1034556766912023623057599604067990273714449,269615104894183317574478098,2535598624249405080715551992084,47610198790649854374027114674077295082423156371944850108377368,152333951475410298781788442,4830994698407491625727048221363655504895519404861485410591,6130718549108385309958129561986569149347466079486121797927,2561438493767892900356021428813544420267596276488017696334650727655731,19392192295843258204047840553756983,6277850093653414402193325895954635648031256475683271928127,11151712107529240201722459277768788300621637958,69427929468996631930746069430723429126027665664357,3370398174925292509828686836672235249374561465746504372842160601360746,62072641188981497693844744670615880465232742844157260022475158,19960307789447874679248118713346480,5983431359756065129686040229865808008246177058641129957873,694481469884324885575556693218428536339908827399776765,25070316159863745648995933043124735]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 24189281436267452144862148372433167586770424549402355954428105299146455750571521789300602149103992813529482854978931360529620494788766423286642063984663666653145527388140775677020393772277449481508658581087254103953155694537727732860239312125415850286119332427486836843662572875684971673347094657353600776418981900193676011675792874717370538008835311644423190984127319143179373887217651000546674597893156491562509423278848733595391256111139400764672050023480023679811419422911681835439415670870736990137771693538895992909621733865891132238352729882483600730578382770427101593228113528000350658603426283879223521798337359494770997155380291569777344103140409317308649344698092659914984653997675636644165869841757520410308349095590892665067393472257146577220886376953449560640371836411052664855179989780818792381225000853820351429183046376062559359350895476268317909370981167932344080427290146760049645359559015753823588015005545861299278486926745759159554511333018447782550813736745048339657272357564495700268909969893508041616550869823251304955605395231364659651150685426464666160407900234423799358123498647874048669105909837009208943615855604950691101679503823175862408519747283346189585662550392938222978289124468794929857426212915652168677387175045910081181113492138306517449749896424866881460681017318133599435572561665630874170330803524066641294846857549093794485017782011029943150115855368496118574344776667619043960598946582888384707328535967945270130193086644292188748646563094099893363631219421873283591362757350685131434920804077092856267481492963082060813485232476690497640300375601113857594833665459729545789091220374568144241779885865375962146772494693038096751586686984725142611529392465670146723075633233353684530375495407193671582875529631567250785643700104174079420377214017481320807255752780039050181031408190975279676727394021775740433242452288157172718170113121115438664036908919639124972627046270575709622294004720930268408075819489821271120868165863189799130648499715375715629891859854856907338028717083762684581167031729979227758031866251189687491236870754207962105585405128404914320188113683863639555907505825358332415118288293882913079434253512825570882025991105977419327622969784950915123140506651949972646769109154285872962806756902738198447341173649094776360405994861556442568284025299059118054618262841064053708685883103707955568321910902645183128937688506569268852665799124539014956304004653043732640877906758777568705603318718421455677180103555006649888232014511277244058521982756025745157799383504711295291260980540531586195266472785076308511025389582569109785240544224816907337908360090301728418242619642995186098218016063404860571483581624057555572614368388169266616361514882810773751671678598459245828182031083100585150139403085576614183071565160141132410992857981480807475196899909854409751348844942858085923429041)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2416724942207871853121468295690,3060811922854633789462385083284819478295776513947267531685785539026464647659940442,8475089046508377921227605095787016898156096092,64282181122564286359002352328121883116230583893652059303242393,38169413260700363357131853622304893685466254052113540383927068,5787271915907940175828462795747579742376607963632616008596,8475089046508377921227605095787043286435163040,46407672874897559124588115189997858835401592335266,20983856852763547315047812153913451842656571710170779477048413906981776308,60264835889182825188982188783641425545502029379092660716759989,6277811198346347351742218818222900025509063302576415370190,2476109802223597346412715404240,68359495921740712498101577728781687507850157657012584020164589572554741003433644672511093768763403258,5811776870015706051132669199164607560486692744744152493055]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 25774875061290005581696297708563331327099311903264360099044312231177680586136219114993146022642925942390001277613624836533687035503945182496472935639318620835127928372169047759811910056188464791651180792832567559718633724946479676953732092731091363932729830276723117238087029044783708159026646600762452056310948442380822886747941982999313894443066124572154280704712444227255926530967957277737035587306263541418734534100423962579090803405250396464129077668433172886565112442965116820851761409605682694931886442931712409138129871040036906747386633356406155653061363595077359793690621174658934451704196017878091576795233401286525152160662054966068130193971531613285416625880912120088513397840812545031561293427383652300678556760959751929279446231803788216970246371502233743971444801578816288261726661359632034195049644151471107226588381525193192120141418425426375080808499821923534245319706957700699092841107804791602218416561781327009044939900507144599798048965646351121371533089622630740961305786013373631040735839979151997184203880883030153390815579950033707218581467023661789519510093766444769499071175557962965345348322059742557351041629487370331685584531121478715198135517216644517806239145258626659775991081101500045204956443579622724654585070048599554270250039028692285767315568690293900840655590610451055364531250524685395297304357335062566085095840323166808857384319727474717531537478592678312887227135957526658973821904342002872833228393543549904940918607170137430164722326597820001058241380577024677240955049212964488212674726687238807204500443793457448040360897339922800654967567057927524420774451010373658648704352973355878506004546804414944055953377072111373980088107058667182348326097692379508164072130440668467178133298261275963035643740531149040491409501350430177639918644277062338084801561877062143655365853825719613797937824647067786380751317061812920826517072685909331731447757496164836962153182696997721416091468718106424361027185392826445069836410056813960871150482514722228172949150163115275729335429200070436949808019817832619264802757448038682526122187468409086016523046031776653269022460138316548172321110045120325443483262718496095199167234748622944840441947618932741984366250194818917073488244838434149588513544372951840785744004578728483353758196179714961111540403192416664321715339163361565336595396675479892829306104568121763228288724758185965510332059617562032916492268872454054111961307964740394044566328010939637146191341709525178945632789832472617877370684499324977555758646574988197326161513311122110120661760283862388126446030684644326744673731196967226237007396196449351284235213438180705852689471452523002675977344432115812195652260348415716360317524476774300510072702428930496101414594333221702083938208313745914430255765818533669439533)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2436561009452933263878620212389,1393962748367409985219038044984088160300312,2476109800747425380368758762777,1034556768372604726712354137669310901841243,921961276731561697539669464255224265753763082320637278,229713616150456134024850819,679642800177748536993588604423874029745622062208841826115718671754,6277670488985024588715756873009965943030066931829306224024,6277670488985024588715756873009965943030030874444984937882,6277832151529946355566625216895102844488514665602849107434,568753598343852102556803477377812923499696535903333873,6007951273792628149644687796231480094346692946388587572735]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 39925503104799867381922656814408265212863250681610453199029490994644009594523667226135330189190059307368389230030993489369345321033486884554244626153986685156714581106171716309003600275199803632738204790395508402666309888303165022964751120321419966619330821901010221937609994069058978783099333244316487669505440649033433379708236328214043727510899020921399208539412666867624970498211296858252151572301155587946877342483766329049677482412335522432116426298747875965062132234036276124382794785105322223352878385435640594775164748638067545462800144191067033630484636651556284134335877972233976632829579425310614827774287472432247298824922299032799069725573431718056106363140074472482751479593286347063799512167782642280679189529435644298715372754670310891560927034252592408990399727997756611619488899795588074471234277127685403112169711163808350276412098153982327132631598525854940345230398596367770922371615195551800178964505850564788401729405827479619328495410859436855426601867874211269325689828492552954806137818487903112602515583691063287266235305409956702245250616652677962311067051639592725174296885017789930388451045904581088868614773488253782816839568901795284632375381866819711965941800954675065915410056833291399910229844577624966029767325562754251216500103713577406858711917783435568014901351296693907967609327128997804321997978396064135515869815254333503412450175522751386718602147873902565290318530943645103592552546775386943706735242119582408509073988900226333647626899679088424858607383989614662030491117869799784470319173793295787606437291223776793314380629367747033017927747784358809945405195250122529249355520809995017988776870893978839808926501193336987900505492232314792620331700927057471790617244659646662311719530947724351265907596609018610393838161806159847275649637345654522342092883308301370747172288494903590600163562199150599837903403482638297612591230271813853935610374763614159836857277533585668607657827299632644198666128091126368493099736892474211923826967845682901683132570537614658062751566309071264895391576639034754627808642437554636293844865626377039862457686676612576536085188864282145121665542497770273508947212209968717548909060151257912852356757224571263739746407689275252922895419325063807897752149831041311313514369705416501067801253645939689989755329765764695595298365318362373490921393072743403974639347756429149487176017927555089547050039377866834643953686275883481554088154714754299463157018202671559035563901522363271292677620371113838099243024767167572338511653571173624009403075929405905881045737692973205925241218276000317999356143967253910080574568529047087110119214825719354097822739483318177402821117082994994120627962214577428913799081756975277228839847935462003049363782941645942078950788047814025874194866874433430957014011937641)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [49017299649869436062029325994034887892845641798369989719158410,309521316436694951311273613,163514354573912641961539791053739880097,93912185590762575809737847204537653194090418728707,1034565411113262333330955115253606302805764,8475089034543297520087856251925133658338291461,8475089034543297520087856251672881501402099462,8475089034543297520087856251889078473040260871,8475089034543297520087856251889054283515883272,8475089049832016006338982508881983825253429001,8475089047171855995232651059856397373920964362,1034556768453595702543048225080120458538763,8475089034543297520087855071153342567553101580,1034556766912023623057599207727033540734733,8475089034543297520087855071189371364572065550,8475089039196488020523155379549541268345253647,11196008646429284840673988910397382396511973136,8475089048501083991017567227908114011600645905,8475089034543297520093901028597146199748701970,1034556766912043440982692671382165514022675,7846945922831739304934539615386673532172737028357855571732,7846945922831739304934539615366864073397239694333691490069,8475089048501083991017567227908096419414601494,7846945922831739304934539615386673532172737063542227660567,1034556766912023623058042379995343110467352,1034556768453595702543048225080120458538777,1137468462165887220571448634694607059169886539795590938,2561438493767696696021786520385293226623696607691332490277936687705883,1137468462165892665090617493442257751972366415192583964,289514458316609063523009834932583184064712345788299982907290020386872171786013,7601746636293152486106807029756722073953952896213595156254,312675597359253065176460300184448515330091421315340640048512954143,1881861097515036255182099541817,69427929447209254959270829419493363537492375957386,1339513580434866874238945270910020285591473,69427929485330185542901587190929511867373346287582,152333951475410299587096543,312675597383775990274046459601225500851622728100660360017584386022,568753598299223389570388556016455491184205040769232895]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 3015969286094953788247484405731956310834868319421485113568654161633424571280011113641158109582292900631958906590176902783625276362364913542137949571076073045249078279816558054709322827797702924198884826734506066870711753235083973048315256620087475018508923529236408794570859782264168972297037038930046987553520797801245603630250778144930163381379570712966961339797602668415288116442517655115452736574111892254141908915740898064508447098014000802520776011487207381618915096239149920719502322139613521038770087181249146280776082104578159803257172286846523750166526727527405477394513420103823662053454366368453695978291460463058069669327313698635916526642472282155742860008771995795340145615179784078093014975027400655064040996196364020274592118826198533537064505654110325804218150659389155037916094870506951281563864821306429126890308592703365007998603030355130220763497313248744701234422283464792810380009052776435944300835722014670249473399142828043323956244549851971831061477385520293735005004797902392179648206289130405567044685989653352576847606135036282489853359217130174034250523344671827108271083528291111746827926323979034407237884883070783842270259613281097484104674282634080897702490038489668347987452753361190881224094045057815083233888422160518667249360742373800533920905722746654912746268559944623775598128114735287912462833688767608897120418597175347384047594707217040096194565767825831545552309638021502290085067579298595486390366392019567375098288703523504468155803563471663029617375538618301886131496328777215417793465646220405694745124458378120065297427532751618296192463770449471464266573620489825530308006535616733931327050139776415931130345416475849239914472034527593554990298357635354538830361594533452206962345878264964019060782352213542107105160980417750214283924569104237688645570504477764387151448361929790733414680755509225419383217338081938375207340376914533551734672743474311556160401227661314033277118881485094175195551730878894438874681037596474271391563918568158809698819414603585289983184299763053048917636454974855245389678934101136058359898610317808026587728331221795054270536641335397760874241558541022820875692242947746967680516467191926852398224482845088887471599136709962649148417839797262570077298685614318705981386039858967961720557265691027231310457258886426717195705806856107317313939548123463536898654785596203039713806549437387586062707009130619427399224006139199291701723884474704504666490901677492364437172246352198938650659280764486420954043938290207595792899372213965771356284706748308710765662062088687899194055912683853305632132697411937037239961489111911372702362641034637600251527255443483231987088725707064023531375588680438046028075100132843297689784226544671700121437295872301339201022109724706543480576363267274707011765139645673049707437472131422763801158787160218822043173027262117987130084791558485983068712624106090205267768825526814996923234525012464626934909843352936307316061422)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2436561006207351234392226951179,1267801729386496369806013001769,126288667974602967586671723937549709400,75532071571396136831494358679069820240836655943661653897179268,49017299649873091243599043623596280571494723438237046782488811,568766752795235712574965687532053779479261347421548838,568753598388464481989606193691715188032431075498062153,568753598388453592953864723660884360044993258915295663,340166872247712766854153002901174185296913624127366308388338989664137984635323,12550186905774029095743123263156026442793038676081460258828095452691920554778973888441494924980735]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 278665031639966635857474323070702760482600833819948421425803919011617788020219956590373230350236539482294582612300440326234196116289633803188390838114444912076462512032390403346618849460617541865059035456732707911754188007383985173223983202820232762976354701723293699040405684598275151098466021467484171214267125362599622619802776494117031387998781753686015462910493478237447121537787877828549743147711724247905049551884277486742537738623374490780796091056313746881844794612993077577221467076577427934970829986214566186502333585594718038187392834085441797990298828212904042284859600313632426047385133504647621501635081587286618939935688235458896851775157078179946946348814421779969227141897036246804013260686303025909350398648388406194171303805627142301249145046636530697141404265215707352827083742934894759810130219715522665330294234383265927586555252821546749318838542826746829899197987258277692056180072915806923138854714788028653753300380670853447258974903651649936930760267043714879862369292867815332662678584429836672764930689656726858656334620709885622356437631337425186936576470072294149325995881808342295443208901234874444055149940672370097539743731139320331662723512365744711177158777599759296492301966174522598714723309056196764573062834853261511549434714363735654578019336674028016752459695022763205607504742103438045737528879199272877618521234153729623579083259661743029750192834128130264786307456494238276280752999658891063702844957722707300774936793409683132779740619128413276255549366036116487686434740311927150946197216685588278998125092640303559184759540169501171923059643631392827296852950490095053931046631158864711783091194355690801870544720496032360381764654812531811951498823243903537335889451946892358167414763956379271694380367262776039946003758181789018101531985159154263630397708075747514116232305977297754547974846555094785318677312698505547106828140870140355245676408281034620633104389858427719611476811902032563124651923787176247131421806705182413235584873528490445531681454613337249809268263555307845369723053744426808118082864985537829525599411551971752358341624363990238006277198340565375844175440135212550327952227552779015183339867195018436827776865160484197791607963240403165896855527940007083961027062393281117523445272520489298523456112877544105998945500782261558157969123555268958116620451298569760683585246859617199863918427470407054218057911885656610399893598995086338897199638801269384211553452045706349639114741255774020919294948309147382706574824705870285083408437006411765625027308806406554462631416404806117438816984388626609264175452756530573434687805385763370175449041405776455110548754212734060577109791263789737439268317290380277561942769682809131436387204277927047271898632186006560521852852458368438953148974558944377553288578312786768998078509416037928)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2535530914958052974665489216117,748378729139207192487767726172543550369102304707015295,1034556766912023623061584154857495344378747,50222797404248593970260250795344328852672877603183059406877574,20284291479260575588730234048705417,620393386517978432301139791357365560266994571815457055189011887026,373652600582554029727942969804022553943988662354406890817241749748885454877631,1034556766912023623061584154861893390889971,8475089049831934688520382418623137625062437876,2476109799123571395160243336184,229714501594162875452912634,217133470231062136486169848589107809743128191397917173486944866385372367483903]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 8245413092113740205078847632766002463652525822612724553805791222802685427644005409232818790382254602367431550199993037171413604230383406118902297464317801156661185820184338105208840346029180853411443045157021111507189511993189783384773004368515984997518274638258904069003272274275029750390396829662727617442845915047738340912753138494597136035214599360667388399726912008044821410978356779651437821638195111713788497701404486925485913574398631950468331005810345495410037764359446732986374835407617074792324737893375270767362320003363921089958013690273149620825602394310039598414838768507496315330636400008698577329607642994516003874304251975230631007740462187482731174156800860416947959762257028920352360717671754508504251487807970204996228019745410559446854816026943363787804453193246113204189373023544090246612898332139746966350569309343899781450061269865507600042299839116228230121889866846262417499740585046023711146325982809411601592718787933124468741292107407279099440456558718563178010865478767896457143154858116920219888142758319774722541976913049190510211605402703486046270809870221438930087226874299491665530106961181402766387460794340225554238505725353451209707084079239404362244946874447240502381053707489525569984678057012469075689023581270805524458246368929827605579324275744280647163228323807310853924694518495226606052452492644104526821511818161873105379722295825326710037605661802455256004740620154116800528807990530716471053309909084724063164886970032799132254321520865865199858651417232357884796164753579899241428251391607815654196159488812808419850620447526069054975215708342735061387245449233532321680750263535558041072776026815262812427354296557956354623321720121908716084075717011905433058534917264944930302079200992213795731954510775326483865589258167467248999569970831423239077553341037419312666688667111216731019018984091804675032286915941977301137073530217184868535769419488027049185735186487771813025331627568303097087788887672628561462344506099643283519576739069864273471733895202828782783641867408014795812658929865901137981466271415813359217561467783187035240805142498035284456446496586859113775220036954921951209077280381135944872121104518612742536154467036820551717904776560788041178821059095655705644486962648853386832479676027017412271010384278699354336956942282270660387531810583794315243496931561508025799847710623647337648362742367141511860257686714590686621900283728155720266598843314108283387513173918482412733929599442165080561984106783939848286741393325850091377563992669417633690518999049762749822981203585749427529525196201005915936235186263059838780676694944010569689327116758851233427426657545400665731239879530517355073594295424104957481550537927097210132652134527687878025723900827411602449411877325041993569120666297396416868400534812665881973546815300)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [7846945936351521594395519603512988224789747102242797712438,126288667835940383674509784522328831076,8475089047838011565204594592899556002851910757,6130658686001320247076263589944059392500280394479720920173,5567541662363966361684449016063117825970951040766893718277133314061423,2561438493767892900356021428813544420267596276487574974476881698419882,8475089047837930435566179395417635701759341977,508499076620136421434601886943465725928168533395455772420891014565,69427929370985340641849684525155420659027276494250,69427929485320880054415904685951414023320337282500,5395012935900041525145739121036376351799996743861580789247]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1961653216071923011357352803158091008775778503617744729314851572306329266732926517577251914033390112586426115163482009368415489991392901878307005812458789929242678128129215005372589396526218739048559551203349988356514183229468317346157008224826957313024685150477898480577252019869238932316679021423983604076363674241172833800923423244774621058886201324891783989394554428624530817543613549649078172445589805106797235645321523374411792917270415934066336374176437647192273385098401903449892028908175096212161699303276457418793087118723315074417799415172544331047375541098273454118530647292129126304988599300654903221428575177345844647193704516655946397862590643752242902389045293037408964433540539011562145599728218019533490666183944062560018785841905783210347876558767425405697648430944284240978427769303543518182379405537414018670800860297539061759205712699532274621517288280585227806200464606310703108887643583011308863090089017621767358874091360057372561518992988063383572241822189957720622749092135457162966756142840555045831538728829295304591882808623859646099337234893876088281150282450026162155506394215664676887192615507047571782767507632473573417395599393351732226629875887320648126769714640882854105120390028950912987700339513653582544047964390414393635593113269173706478574406323677995815501484523353660117210725454179196312269194230934965709631426633192529127427446490183466026882709714909580218865182479476210207625922410392671285385759918914145301007159725946993953435267021122755086958633466514903785166712891198413072994248379040826490234670966267737601052095360527953957997877499435958004606145105923266800075900638815581028575887293627245077574040953427869591752840472753000910321433134998587105640686003053489508309071572278558623279287885634331161741401622624293649461809284650984129971256074191651977625548710594615126896841759257356504549228216160424952836523258486918291664628330113748865919143181512212774558793645631379092867351416412369019188388949366459723861073883018619032146118318875767778814385823668719450336737409014751932750167563263407205659767602810813152767369889518570696114947516847188050024556268913490516875740868575428564896613798048559097579270257528783450524983524746910843060687245200597082974782831335727791119597470759923325600948447501066797908555482228376572460220104564505010942735428765117932604259601644319242432616752424879132271077957503005865104320086017901158125092369664270200880544395310497229956816946465205361460197619424471190342000837430476345500341760735333110466774334900503209595353892777063722923412154430697296626750770028929678805491245510198342465273168146775399361717096642238084239590685898425674770713360086091508496025928186407551570140118749997278001663532019218004637445698288118557669848529745623161538581902254748100200703882839753535132237)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [9220151737454832674268039979592404819327423177340230760088,229708598131656130131424921,126288668014217048843803892734321686280,126288667944892406643822597339970729738,126288668063734650415219103730286655244,8475089047836470062460635218014944901918029613,38168407817900971547716768996279837858759026961997184373552949,8475089047836469993125108553496342555182168017,171895227522636018524731301456874921747566930288448021011026244040394114103295]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 277659901829872708360025974037309802218845798597944510477470333182117548451664089379707269946170598646501312805890971687965411071125592139742604307656298619191363084672694663349018000694200019719315000677737856616737281533748848770552993027492180885131956222064005229394863340197763681607393545040907996584941946131659274156544606196409482196130612014187771068126134532863678686505993002470860896073548645579617564949897251893811667585100946893150669705416572537567814663926924894770411118067586678841439386008542558147366839044377583534404621318485228397739504262940110689111414515018528391757554174832301849327637823317512816808233954395617798896025128779203016706945448157930308257492760879438788288149653057687682487436664218924763713105819639847335273568153511381798195137449724327360811065862543711081704235141133265584378500086760555191222619830262106597264737541535338314989378112577559200282122209506741125738996334352793518664028784147948557427918257662803818674202767745860303014346273361295547141597744800549551651324744891797687117562015499584501997989750526066393028813271337848121430731629697219121809960250097844845242703343195925798902101349798794599014194651015625609486034536362366968507865215026739146366251480376824200192252804099514088614807812966679790252770279938924097774745479476514512727634090089469601029240439274337799045673795971488503114279957258681306655900659766947576191150039740074198745608202679592718851317724646306059833789175811189624153491958755694656268068797807101716472187919584578679865017688615015879133560393372364385551358298317685322131624584076653072926035714705270507109199337962900235920798658458589610763543961039255770065215099872939800915747053724452039196347256708674693403631582068024539335229899579474578546197245945870790657775366984714778428770528675804972212021636860788650534398491956596486684070371572007992699213995156562678611912810570281466923669821235063269082680474590344693888740917059735273743155547452070434871720609037174108061056196526217112101095256021756086225167958945233052158078652211537902351635740710369307467222552619139725730401280915287612022570529040835367367151882732364929828403491590080565234346630412932463778931639164158699867994655058595107083372822388925908484863939272400180903173852338646912587408555354343695447551309228332564518512696467689907873233543697329135886205462511912320079857770870305765394609158226302805790302215270219537621145073522071387548837197499260002109580819544083059749774745216401718447935996299221592428927242012485282106250076269287756497085401857087396788809742532534347059898576983292409495133681279256847094045730937015906130657317082665171771448145030334927656343088911026892453539570593762646229844553569206050797968990207359741502025162066064889343553069297020968124989259598033419495344984)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [126288667835940383674023384767456541121,126291183270692389193729474974113003973,253233349294174415729541702909942495740,2069043079547141798240991636552325996149247]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 2034319679817711679314480539827323246030325636059458781121289304582155266702070478926489588093168217536392160002096760341941936266385482610014859382725996531829693720966555609637015950101037435506935212947800977649900800158459948127172034881480243332756472172428425785891326228694516433985576523602386243129321967438231760606129389225085041664366655930051325632885505430619299696717001358988111546821825837097467749348664925902034771060875443043533779838445645483461137752986433452021950012777142684048409676173232871523038196606208161821288161150677935327869088911223008776853255487630017300109823712081689959982919351146150543430597037800520094811203659182905250888867772136569027977216339805377378172692482612632135070795120585784288293857093221296342142739879486470597159844545594060014490206188912080856173828427258399851927262686514155708285080385467548471985362369889814742975292746549517537001390547964945095020054384790662138987824696728642445920725616201481000747592069721925087588154525591893834241310727872654159750068994192460084481725603189513097751283879077948015069325384968927847736743815109164144284066132260100837734334806373924808104332217108395956323094137061147070494623190638259762891559137304728187884856147055750965155229731433341494070783725680009375038131581327319333381752900186722075996825553252295875999248446024387471369088009160958697296115954802242635275480611458293505218982012515723574383411655861923756739235638770527239061895826738991892433268020658077979219001278660358984403430133347369158596610046709660630504850656620635406997307420912397123899513128913852886490871499611327821132088143878610937252178155859181861550939603343786648479194545144923831185560607451580449663179954749786414821204370444644059155528153229892678557516675678436731254817388956453118134033791082298580633237045031563210420819038598759600132299861280438064866697740132587590120498380175365516824971907397682229763546373153679686204485612647782887626812310016198791068194391511740879257363492909775254420131325764494656263953554425128024420058702079400265660823731331257530480593294957377450323797426677226441151841725774356824256940308312090214761126904115968930576774556982740242627900526670817968373543063014109214519503326262846747593713920261621411400107292898356185530741982042254595316033115910022477458783070108286402002225996439006501305283727786956607705874215550120078074990832150367609609721258036248112311623573829342334367382504216546391127352438129763939701439624506843138784716858719243243125188395873542853798334203568852274348006849997876316709558398470700632605025189952878167498018396191217664848490982806738409505171879227969886017036337424616805495631130132405587567024121146631291892554583658769309049724430485761220249918288309529774018863886711514357942358612798638112534840020)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [15416097147941941366457926536854021]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 6 s53 31232 (Replay.Compact.unpack 6 31232 158377671279392257343423898475816944)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1569275433847027002882123926941511042634508666130824953856 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31237
  rw [show get s54 31237 = 1569275433847027002882123926941511042634508666130824953856 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have choices : ∀ i : Nat, (1569275433847027002882123926941511042634508666130824953856 : Nat).testBit i → i=29 ∨ i=30 ∨ i=58 ∨ i=86 ∨ i=95 ∨ i=106 ∨ i=148 ∨ i=190 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1569275433847027002882123926941511042634508666130824953856 : Nat) < 2^k := lt_of_lt_of_le (show (1569275433847027002882123926941511042634508666130824953856 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1569275433847027002882123926941511042634508666130824953856 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=58 ∨ i.val=86 ∨ i.val=95 ∨ i.val=106 ∨ i.val=148 ∨ i.val=190 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
