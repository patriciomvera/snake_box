import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,39464374276,43759341573,52349276166,43759800327,52349734920,52350259209,28589718409227,46181904453644,81366276542477,151735020720142,81369497767951,362875617185808,433244361363473,362876690927634,433251877556243,46981419029,249064399554955874580762646,59379802542103,182526178594840,340889143185433,464034445496346,354085430464539,354085430333468,420056665133085,490425409310750,349686310080543,420056128131104,490424872308769,420056128000034,490424872177699,490433462374436,85771840229413,94567933251622,94568470122535,367281180872744,376077273894953,393669459939370,499222576205867,376077810765868,107764757401645,107764757270574,244104736247855,103365637017648,244104199245873,244104199114802,389274098044979,389274097913908,420060960624693,525614076891190,384874977660983,420060423622712,525613539889209,420060423491642,525613539758139,525617834987580,156149175390269,182537454456894,217721826545727,437658516033600,446455145926721,464047331971138,464048405712963,20671926340,26040635461,30335602758,55035859016,60404699209,64699666506,64699535435,64700321868,213330760077389,283700041322574,213330758242383,283700041257040,283700041125969,213329147629650,283700039290963,494840100851796,494840098885717,565209381900374,494839562014807,565209381769304,494838488272985,565209379934298,248519427657819,283704336814172,248519425822813,283704336748638,248518888951903,283704336617568,248517815210081,283704334782562,530028768432227,565213677457508,530028766466149,565213677391974,530028229595239,565213677260904,530027155853417,565213675425898,31947657323,33021399148,31409672301,31408623726,33021464687,31947067504,31946543217,31945494642,33020809331,33020285044,33019236469,26577834102,26576785527,22281818232,3664450022650534889795930886265,66311590010,67385331835,65774129276,65773604989,65772556414,67385397375,66311000192,66310475905,66309427330,67384742019,67384217732,67383169157,60941766790,60940718215,56645750920,302267762492004626020765833,274910391472266,266113224183947,266113223659660,266113222611085,274909317206158,274909316681871,274909315633296,257312835670161,257312834621586,257308539654291,556419732115604,547622564827285,547622564302998,547622563254423,556418657849496,556418657325209,556418656276634,538822176313499,538822175264924,538817880297629,279308438048926,266113761120415,266113760596128,266113759547553,279307900653730,279307900129443,279307899080868,261711419117733,261711418069158,261707123101863,560817778692264,547623101763753,547623101239466,547623100190891,560817241297068,560817240772781,560817239724206,543220758712495,543216463745200,279309511921841,274910926442674,279308972953779,560818852565172,556420268658869,556420268134582,556420267086007,560818315169976,560818314645689,560818313597114,552017926656187,552017925607612,552013630640317,3723878398533908730531425292478,3723878398533908728332402036927,295012731618624758158037186,2416744297419810179582448275653,24989077518643758166367118157287622,2416735833167915194939288752327,170826325396298505237168364133011820746,2545510611620262916089027629260,2416735827854622320786284351693,2525695103050705262469591109845,2436495720376259463441191571670,37635789718500081963241,33797930334414243959021,212695059805520153130821520931770077427,2505885651507304442240764612854,20528215258356764188438848204869882,560802207338752,27747218134252147839234,3723878398533872701722058199300,20527937936814831231458130518479112,20528274672221552708065636419703052,110876004621,3535704258564855341206421967119,135204780247999487831008955497707008274907452805393,227305210955804590183977234,295005647204103766481146132,15741011936721846200185857597640984,769333374908870698435361146431751732241177979567968583,3819169040028045640,305890850151293329282339145,2476144861367694263810946142545,560802207469911,309521760167618547120083290,309522350535486500937535837,302259497341767517918794079,309522645683402679970107744,309521760167585557207355746,38075268793209763008868,3495149591802810726,38960820573146229903720,38960820608330601992554,38960820608334628688236,3603213990211228014,3603249174583316848,3098819629112496498,593748628017526,46712951162,336089347386791491111817595,26861305980577678692732,31583672463447323906429,31584104822205691007358,340930363831959589640278399,27451601799733551108480,32173968282603196322177,32174472685761461817730,348184804301455891679154563,33059466045735098388868,33060024498686499099013,33060024498685962097030,355432160788891122726408583,355439244338615427194229128,26861594246142497984905,33945143970446965805450,33945288098829181194635,360275537912893099765469580,360275538129070279925764493,27451890065298370400654,34535439789602838221199,367522894778619702247952784,367529978328344006715773329,367529978598566581964640658,35420937552734740287891,35421207775309989286292,35421207775309989155221,120960507810198,129756600832407,129757137703320,120959970415001,120959969890714,129756063437211,129756062912924,402469848453533,411265941475742,398071264547231,398071264022944,411266478346657,402469311058338,402469310534051,411265404080548,411265403556261,48110946171231213261223,3855521139105272233,4143782301851161003,160547758838188,230917039886765,160547220001198,230921334985135,195732665831856,230917037920689,477242008506802,512426380595635,477242008441268,512426380530101,512430675628470,477242006475191,512426378564024,48701314078767449182650,204529834561979,239718501880252,239714204815805,450854266245566,486039175401919,521223547490752,450854264410561,486039175205314,521223547294147,450852653797828,521227842523589,486039173370310,49586865893890972717512,191337842971081,186939259064778,472847183614411,481643276636620,468448599708109,468448598135246,472846646219215,472846644646352,481642739241425,481642737668562,423142632912737698654917075,33060583070399651058132,37487819673483569205717,226526510551510,222127926120919,222127925072344,508035851194841,516831944217050,503637266764251,503637265715676,516832481087965,508035313275358,516831406297567,516831405248992,442483380261475680100225505,442485446314837330269508066,35422054577399292957155,37488107939049462239716,37488107939048388497893,110337102310,551988661916136,4630248007552471530,2476144861367694263810943947247,102284038641,10385831804612796554405292660101623,37783417923231691837945,295009779797257621170950651,424462765625853,37783417958417406104063]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 96876328818107187526619390156884129181280749939898705723735512732345270651713287145530371572202663361098968231375842670214732155916724798931255962809188800717876229023970349860536954475665246146232248872330018611107713245911706308555473496784877608171417423718480524784693343879157568598996264079947491247763338222547298910045252590069302027615483299818840100537476324208865358758064301690213705101381919569477225453202778056570909854452947005757754791628355159649982369592621191834022175198511770977688837584508606168453767208434627944303001542515983457020794280900694945723801526237225322116301771798335078670022580592582717453890562647221285150597865146513769609337849466496911312546407950074927368624038150289168128457453438242618272675619444935180272888139453623129680926787658940324558845586051391820303293939757315049719671572530969494121266071234191461478291806415412822996950426544935783902698130217500987249315848265702633629069503591785288366568574036876001990391636514397729052119784879117172889045937416689966118650440299861940555704337971876291542813929218709280536944339207203974384068195515881491020164822761083235737074110635822623762858757197169908975694521404282288717266149425749481468466144009802462713943739619629911902314279940488570449894228868171770703009841022274157715070340532561110971057025778666987457854603709328745826503382732134154211617354043428441756000152152562983583758839045710347467701095571692121555755382791587269904563710835677762221471280874483763688692619519873253859762994745374678228442207362777174282304952407759514089613756006334072194843786108167643028674292236413489762843702655363369943388665206466689697225009599498547368027542786107147651325666522469793398954905975806014844580172171253555901777894618200438668369077609345506355624038306788314795825430835953635723829709271580468770304287162741207184200752527559206951401063756203498942793407118819391112467331901422175268285269850187524408982710599470806978942012597624802230506234510023082719929020001278490641577546370092264644740963974653943615021717658541533474758713219293592465566498137787081044607669046999748074752639535757428763472106619059680574678144603264334597348692105475855082204833082030406651776101795066991059272369852744149644797343983896593271602684453243789342584367367145782084212600545828084929376962356524490757841963698864975607048466917873981292203556053262238897478890381556094362632397444225477198214387980300747218371976644391668159261665142170487516503759209410961807954379787155761028018126341155588530552423006710705836078585355074779821693330226924655564917593297940432178462456332266076842407165612917458885513065360935552167775521395202846092288123047584288381057139581164003866896372909641850773655706694255452031142587777627900468305102116630574929843980411452933222190919356188168722029407052342272170908949318822616117993531309986509879460189757681147006714507955016320980601136911275713502848003661362167342446471977378148126206805572013109372421980303560562883213827501836309379435670676594280696934299944056865442496449520021958752611804245744898314829364397833128013631554514412160478734476245576429016224240114521246528860454758181004375147719014462255142263530994313117894558071166917128418191475300381321667890370923988078639432141964356284511590286579572190926126294288080863011879756618707993950515520136367782908821520949523972261478458459543156681911626611682317094379723192945564724791918109149819315654467458201630895059240788061347958383793699144314075754451049701874670751883908510282362035144709482523774233334576485223770937561532529342425846501248863754818246466723498367087153354195678717364165102865477332848686244767751579576036509403218307028402460567747147272793329030677410184692902298593427994786695055006706886622278644522167780359848697404648456365060917212708619701071599739878699710044863557894034617848221375236439315902526898256230248564851106425512372846089359874142490447063878293678861604718376009845622865712218373524961622029971579250216526865634751529532109811019041157238135585883959458076188449353122865993368478736688705486979805426898989058567493679645584135126993406710114249066807088619181834242)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2416692306525116194132773704192,459429742229202728121930245,252568005337581484426898824344882745867,424462765494797,305895130336684680746504719,114634297872,3377255187534002279948755931666,11285538336185708464161977186103349053131493946,60064616527757998035516,39994558975562005877309,110875611710,295005647204108173386060351,3367337155829698741366789116480,3367453216250228667713392874049,227304030166014491901694567,4558164018255499881,6130550931679190519998742130196315040893330976712008962672,101211345522,696978715322273213097510593123601095463540,4268572015819476077876124324471,3060342537476944929574579081848,28383391822681348817680272947316004803932711454728205434944571784137970382,2416744297419341525914911118033,24989741192331213057467363187364584,1377627865365445133047878256378329244537583,33059466041336783442672,28383391822681349210035051100278054886845157598110885362110748862213690136,376077810602792,4233794912984699708,305890847827435921559163709,302266581756268718383764286,422945496777912217528150247041553995297283893809694304837112337383,111413072872,101211870185,696978715322273232442242402471338898133997,302259497341747723753034734,95841588208,658863766345693713197981289656494737462260,389271950136309,3188915816285049846,2535598624693243963167122985979,297430878387738208871060477,91546620927]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 25226410142884051088296676767273432062023352400911105297250900133915767185180827216652460152361375939302038115686999778850699562775384542321302315760111309650121077825633610073158178456438924413634472455526558309081649388582415043930902316379563724890743369472001703103781617971433300615544474258317586759661826669534019660778967346658026388992101736847086316190277152191982523092372915956414164004863625116988782314482109926051999108232065649642350539857523771225581929321025996617905332298569165972839003026247388120814856717502944880939137131297497967030986919110779471387161886470954889440819790692384528864775809049230546138102916317531426445875318501806305980477826016618366504566350463136619204583178311528084158241876215209267266524717751216266027440787632336546354914289403294627129618515221574984371204662969033949411499570769312095131043198000858244073818532432313219419274267314345024751949761114827271068714889448745706473922589485062030481772306830518721372821541726722901989048169691261138572573110308308680432821138036409700474338886209780796797320704615618318957806636657307041819182707191044836486035853174243751545604163782409305874997858857291783319970855275306320550063166477114292358183262991434603621236161837058848324020530580182421017768292013838263229799433581354877094922137134603490861093223433818878038987507264467256316079388256792375027379119240877318189822773025447817079446396300558269509478899324407433320133500101098144013876517502046487905254994332242142262565085873685845912986603417586755869475861372166681490644098903031489533829848068675510829637539839038153994265729473630927598463398263717758515524272019391114298489099525004995050851259553996897587232813028216701450125971871206019293866801091052256857686502674331293071252560295029971713063967774133675338871897412988194544434627836712673324568364745872510212267261342200358536694775315414979811610274434841617343998412236111421961280636775255406680756198502455404616093648558164778758652155899226151486571710006140910381422394471120474275041474157966372248992257789714076963796672944443270713875520798880321321260165659145146092307015252779904165274118507239469958822207192070098293275658467226384334674261831833946462251894680140421822746037765028220441516014484785742632528337750224464027485525436810106431898295672506934490964513563503417486629899757432802254174666592686305179364787460137264566018616016046401050772023077280374248942317291613655998868160015327117885013826438938441136657699087340017662192482292212996428191638179971835110547186851675142872490188825200906877516726078847001184198419475867224027368202182327082431071306120423545539267946878248134027021146615275517704033281462866241474450770182363939331502323069101381695948879733094121002728119060015822082373301543183178161272042978757320292447279971673528468367401366695701431802542542297546)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [164844231745512195350458477219698381826,305890849106689129548911622,3367343204000643734258934486023,3367453216988530785022095528968,50825546362264694323167124314915516720776341864279956519818249,33060546916242468639754,112483800099,82955899940,37044485240394988852273,11285489335524871898583158633709956813793694860,309521168916921917546140836,3367337155829698736959615800485,275159607076763946997125635692680582312,2535604669322342036312996517084,37340479534194119316702,295012141214655439283819743,11419359140930504457617357911270473882326177080,3297006606999295289,9220600771409246614411905397070417508953457531567163446586,28042366043830084113724,116242683197,3377240671420984715371491235135,30019174585553181907322048366581056,113023030594,4558164019866113379,3723878398533908693135144031678,297430878405763610013013439,37044485240394989376961,295010370147111172987033026,295010370147111142921770435,1911609144309572045046792852932,3535711512562530955135843833292,4060590835221856577763650639309,11285293324905751765592108926214939004185253367,556418653623800,20528254882109575451477268050908667,110339331580,101211411965,24989077511390203248679344988395006,1911609144309572047243131524607]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 79347680795528213665451235010462889769179287220961009329499368116869575645404134447382301859733488060006487642936219643593760008170735865040980094455260459788333246268495849602708751918037947015858845288187067180316816743224025170150840420841821903835398053592937038717701751119206956833993987765167273750725734434805296779942701175534952375510619659864567549852606275087708023959203701887277305931251636305819305559369552260639100729828642168933342757987085905657182402436203926264097620608259300432789738116456103100037819009240119116147481083635357641079413193554367442778474917894910881034614008188472720501541634674695202774862734357619278608888676249341881534502356887602239279709944497296403122958957400111393062184756035632212116534692721976989771283976001065112157337158803295628537203865009315430088838508367406587111896059512866692963845899630628761944893468946984325702145585108717407215737909022620994219866994580702786073333938822588181540404278916623289427707075702920519273661700072025856968164356484812001091325866465667108656094279085317729147416789418662905074577590527021267933054334532237079365315850961692137012886040101190687391283356973107148490785747079595689915730259813344191013783523214070307086832573243024429947013443424292561025232969765677902428856152770554360974525710330188241411239537028271453396914441303913314357582958337146661598242892064934318648866022508769274584998327644396147786377830105752051101360213093480271983159460060383742774912577210421519597899520043889124666011504313341499285032248636494486953652233401723880974129043872822366945555827304522303972484529916882424205523278808251239300747036934696974767392477039218605687882919611618023793419555816836472698003498717396456730123511924126041061402959028591008079815772043499276121094621746978597155246149521302819113994764590699316438580327273288094656512053798429973777227197148388100305331498884136930738720681728156733691567959162977412420681145247237923297845344628650102466701603769650664690530390306772942739562057579963216214046688261591529866376486758093896300450841354765766740124427186487511532674466732204698623279124482819632220495097444152009158220440539492127966780058355333969796261416453555127862103217744335925564774767336778625746498614365392854733367601197035332287551214821324790326772195342832448261140902105705793799546132063554596906986073142914991995473365585564940515574385966965756972348021104933401650316485725770043897027384334619790894770798899957891499508830406201039504955946037614491996803198749794232622533568845135072331537493321360789356971925769448897246590234634624931733915657405174171114564457736712441005101097265067639648666699641725184839009946473107833037872625585472915082688814021516465427943666908818710717559609459881501419396062387766137886066366757731433290368386837250060650115061912913371902977045198320595677796173103898326)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [302264220284781508074215002,36159041524856930899548,10385792185696870062278184732497541,114096838284,4143687735260190400,162184396351985055244087681403539068660,285334240503047360043423477,1377599282825409151070155674512791264204570,372367600248352166950606621,264782796933714012697696030,3773381483992360453135567820575,3525793483219680904740856796961,284125610047548079492994851,105504937764,128152926073697919178839847,3723878398533872699523302987561,2436545287220325404174139561770,34093060229596624230189,3723878398533872666546276144942,30506893365324092436534244784478001,295011403236843491831715634,556420264433459,101210298165,305890702469599640033040183,309521759861241826231228216,309522350427382521453516602,309522350157115962514282301,4090301396164705704361229621054,110874171199,84567299904,37783526084392492177218,25151356629110853625134670737610563,1029092311432568960873129787233581675452234,302264220284781517201020747,302264220284744117965887308,111410911053,3080142315842685162934636975951,92449122890392698604082758282125119017468600031059,19797929666749884663212764908787543,420059349456728,560817235498841,3837530919917459291,1328619227943722517527817759293311927523171,4125668937894860644,2436545287220307378778097260389,295012141268731628753131366,305892030869349132628268904,110876399465,102821304170,3179184782133857213496648734571,295011402660312362194179948,111411238765,696979375635865440794415236072799187310448,111413270385,102822942578,309522350157115935939172214,278086737036176476679149431,103894128504,37634726994360536995706,5554301964029703025233834076369738185873482979084605918174019078985612,14274132101703157327924381157029590517823739792,106040891281,65288783381670811963168660,28485069856414278293397,317307355112398261890365342150279385046061293756389331,309522350535468912777795540,302259497341767517918271445,27599103485792448583646,305894539031988820267145188,2486010904538577139145221511150,86177912823,408134749013556053661519510351765585424193590807308899550554101759]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 26700224087010317289670671812375708698037860402498066784254516284079973732505093428274926099729063650715320558560299997621565943708461147967349799731353068355164457570397587754624581449544268414733797903342614861747653699874547187093154296076910665842994989462224336003223429347101580133265849573448847584831073346474858559432028569061343741814153409848738141297040927529751041461502092310226056508314139983874123519770962105057400732656635003300202878149714687962317007504222101018215849461997512761871657724773196295048009042542858636271498124386822918840419974150879935109791812317266048417211009418210892433807531655344006013967538030355894679607316182150685658637699195977669672093201121006151035372887978484157081430954490975460525065996868955264710283239388469849185006111244279771393641670988722032953527168388298696388554449215130117543375296412286112909119493847934369800564888514346763447730153713089041430332170780780952596685878770077483351710540619346282203589592391648476848218910144145153120322967827103793229529784204948636514661010468587504849593402302614468103545341404093674256641437808444620877400920210062170056665625965808774568198154116577535296419492674737384215032258582825632990858050607029323416289970913675026797215203253289482365968601417563715444830124756074482251337919312019817789580849678588610317015366683589903001981188458986007145636666757224690073024461480251598943731373748536421801728002795557588192968562664118297215043956086179486666567036667887789424728349805883748801136908837941161831359403476975531581615956634631509959325742434896134185798835087814315086887133889342219471439223231000344007554267744736113652498323739983966656581399489388559393056489214424264792698741655500113844443619457636124346014245985517862351245952743423579507661243755238706120817032746669321448565560182460060600614000957870055720037365788601313442881922252736301613174224199494411764056181285843454440028542777706201589073287653190337285934660043921610866990887396705764725124640629335122343054629495425910067089647632163128788417966447141886877726502903506073097050653943394773887292159270440911802969304253855967824992147102370202842821898112654350702560066959463957413869016370438931924711197375295216478258838853541414737614081689163651376702533158702412047433455391180274644253753196514124418246071357343926617363487485055972946708385301368329138113686468945571823789709142030708773433981538051729268223699086211816378334114074337993543644438224695830933125477606648485568038885087319384585859897030049723122915680876722713685344267826761612201440154563866054243011278388403574611510046487727809021713618862446390908983876171931995706740324200083301756196683119219956311731277313672880289303301023772159203162010587469518136051395340171887593862435654872408335185952123678832649581652004140261177716678284018746517276838234132703900670771469238322736117776046331927791789501528789706285854599255701504459601535997004317679956619122725582840077950012362493)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [38733807997118926830731836871270841646300337969176,664309609712055054976368295504261634267161,10304078169458791172989369095231516,111950075933,102284433438,86177650720,2080007879580807646696615268203131519113251,302259940045597693493188645,302259054493789160862652454,302264220266747311642548263,1361277029841975522937827631293876716836918,37634654943363300268090,411420335496960753820345919172145326675696653318300759603808049241,367532487355760606463662170,49587172167257499637853,1005811286198826235658091190386978431651306111859300447,1377599282825359631050732620072536949823588,3763491271455589190032745699430,27009078087144321030263,303981844185793700492415854836214157936933563365238294646614553721745492154498,5441735763314006054549391839901847597791975565,116928338646281342332440237202020372066438657087640,613667373078678197381356722041002097284345385712523422,32322497081878637582495,20284737199339529108391023922518178,691536856232068149970167837660586129234084,102823139493,3793203040733890052310565656742,3405132568928327848,1742371345853306816683159764288215989622956,90472028334,3060342538362460707106332809392,1881890119409975819183727548596,113023686837,101210691766,6130559910779473431075445322112508668633862565843417307332,81881700550,3441161381789243591,2952451518218199105399080784804236208259968995650011334811308022471167]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 576255366562408477050505084687582339970354489359755444325271952471825196064628105430280526896263814887939450640220429508145732894477087512820094828180012404520977420823836598990566588894282666568499841608128639963806334391796986159321428929125199978410369292344897162227312962309286894194198125266744870072954955816308277048623758628764253957010820227247125410123927341642253581828119449126726450277333913251414609435287938198315183414035459228022526155668819573011565380991125936003777838945570013383447755247514136463074680535091221636539905507381327034387770775608824494451505645769049570381891437392178376681404624710652045980601968841805433235307602596153416414469771993612349548834756027159141884461122559218043496342039093419242056642904480189955785606023683345599731835352899724961487167963276816722836226184720829672424636178581479314055908300743998290425139029372594751484170703758454453272355814086264857057406707020798359304896368297735985926137049099229877717811349304620728582379541641230613045809380592891235661169742081572623577317597086670511569962282111907979587514710629042216238041835861858075438809322220406285500197940511747115472459412649846697525020443043863574202169676379910126795203239884589709778556360784649677315547745619830058631858358780217699188413238102470760166700290621884184147313406528224004442200620774810880297947575935978748822531436066059736205021523763913192332046124899572224806543298355605621554094178649830618819586268814872835800186908417920680735646266312861160495172588789166731245985177559332887046215586109388857813616489052517251838718056780942381818788036414115307296252217700328758440158819762909526177626089282408172699738456853319331119471078384659465178978578873693483376920769439695112627828219101607787876680436259972641389376945045294169381189369177517880834431531760826452522271377560604002678519749411955486977487266920647454630022448624124456278863493429485877234472059449374335342331778967427259948376395706370063334237751959581826557106883192387106894448241222015213485057456996145721841159346321567860881656717048604001934524016545175186164496567669474116084159102184211900385061618416541049453668946187895711371294481283359013909794653970477912651579626715529751498907624981739179407439165626075092565511856959251237957538526029022139199973510123733528333625659551806547284897898580393167987253608930349609777736344923351739307651903924078675033975121499489096883166728501866104698008280247360372068689401030390368122140110584037208318253231733004555678546605165557500622504832073995420765364322121886194091710294843274807956411148616931594344324348392922624114697956279447074143243688869176814724013357734840929305617542133729380386752581948330845747863717022739288948133281067662255929242492982625968073564772784429125966896498262104553245683223437310866303848717552526243723877800)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [613650927705835571109914985265592646468195100160858929,3367303305168825683815955045171,36896965337597373913908,309522350535433726526888757,30507289554499599320766981722610488,3050435380791761079496077876026,560802744474428,4486097646648499005,3377247933536326666019334069055,2505892906980521346705449622337,4120019211105230444883934452546,3525793483219680904748104555336,3525939764424445895595655306057,3525928884092087371734522665802,3525934945249684307706268228427,30507289556917450959996240072022861,206052245517773829699561231520780720975,2535609513438380739717872163664,102286269265,302266581756288516842920787,302266581756145547311455061,5263329801725761039705336225051919478990445407,302259202175839138057362273,4630256836665088866,3297006606997461859,4558164054496123748,556420263910245,25962742190879372964783418978081638,30505982130228837687531035611110247,81092481654303595578169957947029298026,103895571307,538817878301548,115169991551,309521907741522755330186124,3260977809441561505,301050571450086498612485038,613650927705835571110077561456281137856456860874480608,4558164037853322209,525612465724386,222469064901398921115245540,4120175154270810457555168402406,525617834433511,4558128831200369641,305885241440401392973814777,372358007887384040822152187,36306561434251078343679]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 796238700859141588782160501226819509165959265895422006338259034208798534929215066634553275358457051060471390833650770735044713919251204279897053541731119283675204186360602906602617401721061805264806303999015811275005484892503399772234495524583748183771617928889052524368374860588748236443859174728010650397667348219372237950421218874856660415330967815413711847704177853028353399457644172846848935750422553050496396058138885539083984204072842026889609042423671599483651302967966131204213862264443932439524805050063032768983907366436395221304623290270301747334890043201446308502214201075699357662740500233277614889837836057742698767720771136960155513936721283161027595018645284651111856954637011730629701876112999678985256738256663661618660682437978892520529466743256178766757897302708372474257284637312315359449980731683688984670509786102018531927475029733173618936843490774940840801682296489918482494186534145919220741459780500313342729102272466432645153722447369221944934619813110671226237202433811991580577096258749386513306814239995096428006520657207585117848974140221275671379061225877490995706911220675439133197335586295947979459001950750940686396535725948604963967510907622834196193176397661987054914888115026460801582418277514752312352149283972441001580745603000083760612706789917462743267364215441068000660706736433319623892451839750570194539410753007687220369297262009399669206272709170440206530978313450544099547681965167258169202643373093868808294617762670781770064369341323635614335810305398124942897439808376344459365734475112789486121949250645716088373465529489378301521690902347966720181730370592071279268725129612029267656528147175855114870734012771501311316487704692703852473772680390179824284407548940558513982191318899696422752116302472756101705337824162526013134859647192251004104214234705822660651340755207226601654144111392820383871547818345698902038523645742756187154451687013421789874797730906837298653933226698933989052279129475463750329500662970286831311990839742279743738311236507183869485367156957827201830029586653693611912610553841900381934425401398578510384741886275507958222149318136644521763316619639753062990930630686845392655348748944159217050336407553733190093644084778586023059901504803798799020835939029691148671179613568939763571065187571623939024007080816439139816144540264988019002550204124568810461437681568797228602000571823160075007800798789374687869838967863204737891901565610471234686172736578972227575145950957345968096974380764018116600449395587937974784256017157828297369879293051399553709034353154376878256276641546455513043321806887226624148176904844574144404182565647208530461914912723602469039114180702957722469701305441858623661535184090034755407516460806756416732693865134398972954269223642914718098060439714331999650752023957007508673003853581183490501351605380872219624203339005867699508018585720424862068780671109763598437116893424217040711846702795862496844040349226549392023620605)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [114096774144,3733767409229292945178363042818,30587072148515344259502050219531267,116242881580,613539837320238,36749283292020107582557,36749283289817326230622,74908560510966256239003294099803753818875773492381,309513495017344054816709794,1399409255779554689429230941960204286827688,3477168186423909555,24341397401552581287024190825045202,2535534551182082530048612277461,416353835522555271444980491461570333083302186868460305859486293280,225988962712649822295285877308207537442,3525793482629385094389398904099,1005811286198826235658091190386980350112689777652669734,348189674241891351000784167,37549328860267394590399367218078567819934581828231386174799687253257231664,302264220284761710151933233,2519892803774959588859204521004920589538513154981297022696031646173892380960628032,170161711725259697176892476219452071235,4060585991253355815747913456964,556420263910725,112484326726,2535607088944958762034886483277,249904681062567996982391918669844487502,15209767090494107580343505154443565971357867349,20852822911051708860285579018542434,2505838497791664467804696517994,2535607095586705468461384867179,848835325664620,49588541268142095342960,232516745204722877319851213628821740285657769847273114101887554290262477151642,103778035609664949464435867131539497991435289238943,288403353868764527967286623977204173609718469458420759957944989743168078178072963345115669906164916968548383751303427008690953727]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2264257562089386799124725685750898492628968676367179111236470642172122220046199479027008306727419666058106613330799137380198209266439395255510582037477382774642838857128678693215212023081234369292554683699391667411279402258550831723913079086694118758859024651807198278040491699813233417199983660525485146587839616531322427352985093036162742241816186529013553933103985893520451810374908284441326944266430664269743951380245167404415787179992814050802972773256853365866508626239351854937790062879273691568147755757253235188045785183571312262773565993874159070393697896503245676941936934730847112006989484203804158077846558780674282827013891425214951970355123500036776111945883664691738188260111927080769742881953618006896742857792538229870648665391874955820615819929186488630807483501711452158800021191658611839917968392806778326012679969764721982008323583803514099761584678160493593156476174521665178321367369083421958052775553044229194500993370781140532650950607495492908311465596003461953752987554490421550986417798384775296810688732530052877473413534157877323816738809450053005091823402402710729962249339867715419761883004197752064537329392682995263841717108947698263049200561796913395819171450752786869399693486539300863048515618067626643949669477793220719583154087754911724356568208694973879844188448344946250405803837519830310574605896030498326783932274967268959499466907557023028751461687065742695567836836533383966185219575185872881184627827808458663376442256637464626765409823740735292705408284147985430584148244236650928841069628726268798589146124253271996604326159103148402989637458175572490726308503095431568149653276327180885042133069858441365260353565944957090335974789155959053758792736938659653947037841646454596657657555691765724486544686134062151349569905400909918466159667505280721616248681598861392045127034511664983724282660590781434489819830220353125198251099921928432246674191819224531925483171740154516617707207877920943678128981263865636008936894051479050812512721641769123624450682097801340730971610221066920248614601257552386737712769857894783430615991853754514482519828616588167491435222126870960295379426957527126389089799918106568874325087348623843163317924086772597706828796518958582052396099471021101879731826345505736308971880682045386802866312453271112245431584066893124016172236515644100163747451351422887786587387771432305165747211627830164397120414676337353878377053872705931743556572596578499230903172769727509171729680579434800583638266007878247507121903962296400924339917749458411732164077418249798689021620524007303500280771501097507479520232325995259890498580274321331550301972031345003055346846163810933032007804343718084465652433007964631768910257594462799993166976319441039376684555115748044243487356758690344447385913834747830613833064131824717565085367038751498079250344287304430600138480152602480026487037206424067262)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1065672929666580662841837122657422136603677396715216435,6277859094677916953152386086543173542620649591947741765190,305889669307783334846930510,154205377107749691160969843295613263440,2822643537953817591251349413460,309522350427314343409983061,309522349868650262688505430,309522347941096425349848663,8519146871992133297895605837012572,263211482651220277404162781120223911519,5027028406343676006718011392039760871313996095288414216128,1897366483005901640324326324849107392538052237954726563624670765921822548200660973,1030847638290967498363827519804499008469324521762325803654317138851537003239366495812517666814,245917078204851667070298035141117288447]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 29452797159102410015595013044070025563281344052977326655506279518892741530166995138678891376261172257587634177248927833245270261976854780711152947540289415728637147710904563155330877164500754387622260054045190665819521793035150257272539944926942059988323946944631872600512026807225022615165429195505329795103097047561074201136477628532980340466311026813038316431847333634449471724466790523688135008630180998289220612081264814860852039584428634053661439570488634836761948398824246573821002913320446475772405888292718946450347961830617536765346891320973056961419762218253883105930181699397584548426205041196403470440939208765167739147267798269314912433666461400927460713197508977992457410321423206208953951712446898754908112818951026764950400799381255272046013298706302529732072272164796471171144600655967690034608612511263820285435404926617227825303928856244175758448577690331439172905392300211814895410543584605025893815950128877860706596711748396380703459977356055667727323843631264249264240666199200861377635757011252640266125240462708995019952908074807363458371762026427908617011716082225395327876062092048994419111766572792061706682738391110764446119696607043753634914428585944427694109174448155862732437826112835456560196712365361915186593018856874810714853609416141293706504758116268060126740558113970796139086861817490962467308511713321931301932888999030186525876154602400629649203317282929264364041049297943410946155543912353717749923875629083773459099225460625968764034117463379595065757582296889015793423438362750090377635289751255319115027938560546615554666170672794119338667928268978674880317174427027405620033319388154068465295021409899307573001570129007438758546262576323463983124181416535488343785018517278991364019503284796376050167136922031589976214911919588267686366238045174473827657465584397046985861637886086630303913413151842509599208259376697714915445964899320199213330358074352993658031474444840821032057043230956932694159372027810210011616240590216846164787459534774559669174117346407167678272472618688661820181698423988206002251637832824483344104363810089345227075341267698261913137772943912290589254107929981411141654876655461930529975543048796693863670833102621638823875962944976066401925298822920312837245669025633878255695511653261853132414068782471278749827465162967691308677739249534484007808381737330145685696302618471022078660594352631615436083120964498884567398177793102464872375551874652046497872790040020468761600305669298799959669014273552653314012550899487495097995863459879886565021137533564845917025495477861035056223085126207122212153026079110061115973660314217061689905017383290896235758801024281917732660696653855403480969390243467030927997037449920936390247674196105713502056121827021520426367420189262159914314043265391900)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [613650928508749512538819750004849785045776860981666007,556420262863064,3050362845242548135563302150361,36749229174024230871259,3464655950303772844314423706681989214160816835723923158201194372538629,4165733060066969751728664980137103985429827347719225163386933609898257,309522350535433719812595986,20771713134087214172995318522618135,4558164046443258138,36306507316255201632540,4558128862070645021,3464764567464494659563832567075978855631407065840574506654240682156327,297423793991242611088367912,20527908216579972996156275076243757,93912765731418132041870538163518476613941431902519,398071260979512,2505877186960243573193375916348,3819318589717717316,337366201806997229526516573842080036450881523468815294799162810814,383167002414207952024024022901933364040995227887247834,20528274693983398160820689217855973,3464690512930566131129622538368929687389086320032180779812793329295863,39316526384593339151361019795524461899724201782720406469936394455405076991]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2867602105815926416032632513380834547602513803087993190041927382627096350141448426827377198602627276110920132921531497902967007841575182903845458145975266864596468895940049969306397842198573064972328623339854920173782295618955971491048078584479458996875191539908674097973940739824833019339528088326551312974689786830887257434272740716614243401990607668967256657776689440303482568397793279012340068710263810157394052554999202490211596726457188364708760462243814947694071956252628798661265162796142680510871435411839850657976448907859997279835798061982221145897570045598946396443300814072611296308563249407557414699582305450309297488044334958216419199632100989388035505349662363631752778572933457570668357415245398160610852790184214976409833620865122564030752240669993753282946113046076326162021624996961219684560494529906067503259936426827638036222193873233964190553992140408571400635989981722090231809990534179660123226559712359674711729137727214947651261894095325025696858340253618214274102642621716926520421972217312323237028741378195630309851610424632201259768050399453725640064277687238470661434039305586038534612340128426322167617813243019184203267550446599894259863928293496243328341067713008373316643486444558215757423345302809334135575208843591822645164253580882086563196220818462351275490104431897356489847381760365448810376291625826904604278580570695009880947403439732257042230534405669781492066704686886069751489026744017875960704562581439090942163024690259081361631554287489929741231643526378997578347758785228638339827765823347985590542019588521781294468709963645374604120334741668836035256125004914071370791110281231525163364993707365235035183824709869002597971213372369651503049595938915521989043169838471061563410181495451803334263877862675349401749153103269216096019777834906030698041607371480518240158660517615519577012966422870139020616023016739256455440527165750258543271142528848136465270621453531792378220331433119078560455794418066184546936073332455316258858001879500333597330357081295085258860327343125685447224398121780363396013166568352816509851428227169410028180948599063808919314623388786220760962746026380814208398703491547322758609708639465469271541364810062210495803561962144543034372572660013084951257707700556192330716913194020102070062632427417724731457922773807712350785096647957363187111371650218720197191087021876372918420389558736970821188920723910013030783330215614021319472228302817756316172501756802447675045339030957442981947359050207442979837891699986501508643011643602810855609519341738479863729077021768198026459099288748096573488243519479246213925636591857963090861526502193695727944605895055719937484766125204984140828709617243292984132176650162767244701162625194141770145068795849240997923705800577677066947614417954400119720270413156765318186470208305051335135097)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [114094940723,9220451037643498783299617717658836124924667159243569537700,3367343199720872966578720350885,41182397573755854500305022203617637570818446892515067223515964,3464762908099998722700585639555759090503608058867341895658173739869005,27586543299884011492598830340907854,3370403105210019659409652538790047839538812996077725816077307514889071,8444842363368278036983069711847854804725860778910336149808600622946591798175332369488668541625255,4558058453864948662,105699796056197162205307716365393670967250761997224160387777500727204420993863263974251155228483532104083124608098777150373099785486030119925,380514105498211554763738035025040631890664542326061955406877282330210577373734171628867584029404596536671696278823935]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 641879097553740917347139246487862957510084520051723188680560154481179377990809177218007387954609487273905548404731743166066379821469989047489241616104624489550224931523233666317853921992329134991915673114646998867087148619820945685030471658176737364575202223677023858964113789330663882921320589724371689545786903925874957284919925486245875109681098036617930464268219912350286617373762368018668540564489491812682643485480916324421959894413982585905357196857835078379571585013315062554926150311873099059227456563776523533164055898868546794358857893753475665238807676940250065112416328939411211577584620344735299373777578343371498485409436630121034089405739353146158249956170617486192680489877348955010724992491173070261105774918626214397555778554007996339033947275630074697655283454691015413250043925133052742052112103935976047940055671330755142178508851274179543688887331155416376625491818232444566538638851682300443837601240544593370741997328361222328377647454897067326490093829975098664802598571832965508246388192436437232282741702536625475268518764364329613358326375917536887339079499184959931271724663787521426953867528652784578001107432857627357889962163874366759216434681293181058605470225392467561766672642818471578993002447210643342391879232876189595686736696741302898636300616124128149858784728625187754359827705299848101574415281305391895301914437052207013423758341639142191223028923453648287461194809673712790167469540003464203707654260788547739895767281095613769881012671942025290596672156988773006799210652130221443722358443563924038500944304742460118371224756842446096420779220501911679796415001393797413866485839195645623138376412391177324414074563458553768489526519770184498713069898794290988474517302462384733635493557902025518817829077859243918446674405935916507857301705971456630362003648906899901612428249252478262306776081563298528789227330350808313504145130833300696997809818624734955130411329905521075674228136142171228819057766660882178211154693432475670206667567649524141298243546557045591217278546217687465179871154632100383300575935615305989173032280495785848907796441416417803052805708897107009095733592309066866271172678304760882910362641045657834967270104401601636083040399445407787058714301104502415728677213134207840427341863045546882617658998621092782306881921581869492887378368900029612258346530970808927864119357690870728359633348939119449148452976319210100674280498939707046634710098339329842438863003590640497626483112424884107124635183870472560062579689590432241217105959570488216926573648823500742052073144200693948857969662945791018156833275413157354551021200967014652904806012566716318724784131231968558989159077864082342834881516493540266599769391338189660019208117913707142716040667297420656455987327278533526779025554918891366972102595484390411234915451199377498653064174421148336)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25151356648453666738968737533436974,309521760131561170316043320,19473411068359431344913098601669739,110874043500,86177981549,112484984015,3733781910583041524623105074384,696978715322273208258412699375977610355921,295012731618629172310713554,2505885647669210554263676429528,11285532883027531218209303922264802868789421293,166172810664556368675304243158059918577,556420263912709,276875449492844469414929670,168165922263686486301679104786388100366,4060590826956706340654743364879,5027028406344211311717057766730765284939473872234758710770,236622786946400369683821801230226826749,279289906678977981116524031]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1403924151791833714955168967801845206565858696840787513917761441379554660886569298758509851965662928205823838940628748321359891344157341573578397386113208368740701156136067552880744086429983812456693072737499588411189928341477335473947246691688113177335288739133804068006527743400890182085439391591316375704257871229791492392160347165488672621582269291689942804966639460513734993814024450945150337646969305491637423140476917285082779731900425755023934214476983177441876344122780454892823243020527011061116159078809937454171759379583048657978368524482676959046886179944912302006520710552309898447544066515908761333942360891813760107845030525140403552013982061125368050513480380355185532510706440670152579329052698191819121833495046088473510908594516985731162404564126073830918938253832726195542841226989940248793256766928241268544327946800040691342055883456585650577303788440477042032332265156729793473891096343504049264219987899414800616320184918821848969707932666684287569477275597822624504926404140998223022973052707054386823078298200304427109869929869294051318035389458993198831642472657930118669856864801460478848670183925429624846845593194214724035608537914447118327332792986368502399993428177638946979620215836652601909175337168164527872069086387258949991664739037598169345708216332355684209638485935420795655895129481705171920568548646509023705742557259750353587195126235366280616090661473617993859445265494002264675775532688611177750844479961034971635911112764567450743247970866420071786944238882499333030395490410708577794905683052355243906078616695988641036578077698771320763789242357716530119481031165470232011505501367482403958197601966055573377109829719933598899669690025247744679610393767783613834163178641121004093210432401432960329447913872498764749651352682198168089550943501228085572737891143480211934613723283615228219979191391188899339917140146763569755052222639913910456656145575575015437688227146520630237153915525983423634155442953308154579039189917220210908561304926392221734541376137755538404616920188953602438869369074151566326767181101594110840407670658856489547707381466178908993780733982913307998331913087869941086031155186255870465501759986187196441961550779623400018990895503992993130034560299892064433653263111653794401779353900963329424767425572274800880457668206868147476917185767613931488542285799634166760516583059839158605963052726356107131271543502703380529791694305556381170882281851185557253355334223407434109579940603771562243154959020895479954846556840183832538250598561300826333608111951789823680538623696834822501827033497618990865589701979085247754848814154018620954138156280936816187080576477669428033269740204037161423135236676889123423018393371609263773957996171624554411091833483809287740878480996158822876823509199665191398625909844)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4486097662754629120,308312833230977064569087489,308312833230972658197931522,2525698729828128015974826485251,302266581756268709793834564,302266286428096384206186053,2505885651654878441012345316946,2466234086612419232978899838547,93547211899800231961187169478857418157346771314272,36305462417371856414604,74908560608978211979836392841689866036371406366712,3525954288801622707424866740218,165508926714564980429170670184304551933,1383056430552911406996337211268081684129791]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 258002471569025538310340542766693736464295343174145831310989938206758527411058354723580643517599231146824582566027894320524743255691391740566934613228076764739538781794667759225289849240173294751079409243545038424703645001941783276159957493613950823145555005733783938691580670480584377466506856834078619350935109400789080931737585179682750645274044511323482611787854211635377421183231018464798262976670909584222309907700202043869779748292242195130584759517056620546496075109809669017663773687540123583927529853744480948397067357136925517393264601916460215394781180834756199336198165387636638010820004628915813647075513962875011175444554747447140456830387827061876270558245638467284056342427261717053853363728427962034599302735522173395075129965241037840665869249172005094628072952317947401456759114616085156731321575564221666161467028829260560499181716554822581874642106804260934857880268346336751292924415633526675565263403843596698976487412994276261349847761309781855310676291368081324668530407997662863990086602137815193460730301806811506991878968998528176447703464680953141494612953110477701706942493562042716290403126147560601229903322821811194603197867787519723521702089223144149282320723104148980641909331419127073515911124897722668709743713577632205682401958083513572227284252730853595346902436976660341273525375239483344728202118959539998080219073894024261054388423230686364480713865585411186801411819257517702640275180491471741909842965559192143627670688758759731637934017626073367902421952878988598501140869746891756166289871680782370753860951931464766750912517696028293274765870670850553031309987441055529905098052676177488694886805633246793728036175779794459205498299603894177706432251634819834838897187961681731630064173305179247918792195360423484919140473762502763084077180213366955443626325424046279596781031616452009222291786765714449509568389231732207680588173569956586713556320120885834321412072745067626398070937456256034695771524596846899978464189909460002935653111858088982337311505442083975399185411700762648424268278194497666001740027671549272298546913099074857810121976757431735336321602999626041035853684436251918512079010669961830681365419277289152036982191885781868836048697115911165541689656584519118284308154489930563788402937950688223485624120248949550911513953988756801050912754869229708501244127631741690294666530108053952950598012408577343604560458603765126517156391928152046464410003331645362602195009679139540723947242377230722075093487207136397627780058297047756290237280655093097579600366040110682425057514206068785581213664497979079467666528023458080823071258816873455155877442627089084810088158772686489129356874475052939242191449393867477065818693534864340724674145630114942623265522253517621355153972823497705395715574314537457962367944598191367969703934)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [62074088035405680031510801272162074106376352437103631565989916,2416681425749801515345052084265,2069045076066631457016824010853710035855410,3773381488715285452732582471734,2069087616879955783038728306013241714059322,12668217197626057896065488973365901043737962560,135413860265539705246787649,398071261112391,25151356648453666738968737533634723,547623098329313,3367459260879236662264548960523,15165862542252026687679409875355437591960365333,57260711428554146195734,420058275719469,90985301768647535284892867667563469383886619420999,1257191388006559218411933111379531090692747629343156554,1845448199251260346299660380996637723413068167211914679117109676591103147642104294,76336521339784855505187355065809442013796985742037075808889319,59678908161996096512802954222505902469059431713659488090101752639869966892002085930222775285516199606407053617663]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1707923641001868893231149579270586751944258382047834691082034391704555404371202448967548675392679225555483780299048460393303165198352918835750207040735268468472495578275025916328214827536424309321536389565144550006948977810039567886053545247778259912688732010443906560720044563260143432042199659809031355641142397686129822318106283511244583221770167831922959747849687218141987863267256511877841606045137693174096816249675171086122269756784066102840857281142492467663188631995921161609598385811196168497785492603298030348355834682243810662948451270845153609346567933378985594191118431498245134500432827905992807472612201774426926171856851928493600720122333854477623731302160341300609664674608291983295826992955253055492031024166483348826881286623681154091177913342733200612829535019957452920737330311248440727341340603442889458607991624704863597131526171186946606981339534471750503907277272960509150279138146493978397514604141202981422051851543036077758486712627740665857294394376535994789278614807790602436182096192086538699743443752583328939926557580682184457074293388121307912994395094009445382265162293085442668860651689339068150839930424429410842990315699142857190799656192053041474004772678247323232302869480388061212605851280896242642690343768991411897746510738837944326995931895740201985587807899356683656288651897280156680218565169714822187949597189713361899584227306284718402778879757159239222669760263210856811572601076134685535616551189118166574725270877099934391839369316168505303927728529367884051590493413087915625041248599181380418865908782559746712923943397378750958969049347013379824018253211118355788199705717908992644395506712543058363902729466676705655148437970231361497630680946214566325872483712046139449045730104455720597769102732712706456393783145844376844893173520592898688126140491818115252332515401611903497188237142007675740623293881918803718079975405472760246023255315094490200655555409801359562514861570326023433757462439173029815723563205631792180211874629700658224594762746646152760480172211665894593793820702733676595014625338140067009145182459622246087503010668465783203489449947231472298359748175873187651077755757988127942581887754483073001460188270785395142014285282449373771054200472951263325393194825809546412677286241217806898453280047252510523251099910207913763650185763192092108067702124032874654233765429413248216000430674083345746684767298025353064423651997641464917502316307852833742893804100060394279560362517470742441036004171715029246917573504144705769836169757264512393001662108222284425501641777220229201265046915740551314355087559255053549383347802174967225344019208708506972318514030184727533059886071530498942515697895935724656857230888617059833330966793813373762931201999180281253635112640937190604312705949612510577481437812332)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [74908560587200140496896331180033891160738240834152,37340479868448875391611,424462761405075,4558164052885711508,162184964378319173952458463128876821143,2505867513782348818949153794720,17039457217298220337597478752614889202824751778,19797969280833650768601013330160293,19797761285142696344666353101843114,2535609513881102505116381751986,309522350427380325113801396,3060334074553449714211733908203,80427868042682279378929997840485329647,57997752392816078760690,3693384928871459572,3664450022650534826020229950198,25477212286176588612781986572217082,116242754299,309522350427345136446745341,29045579300823467150449069700459262,79795893108940175497636610,49820106412416433443560226426144077214807960172625587140340657,2416738252347521801727792786355,538822172093364,8113419456593764877274853830437815,28042438110221288942521,264782796933714012695505850,28485141940380487199678,295012731618618168333970367,58588048203174784412609,229723652998956975299308483,2535609512847130060672430943176,2337507669620128715681066265553,862029465201618,231611788223731707034086046592112129888591366020998757829273995592402385644541,2416744296534042152081504218111]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 206222598693976374285164548921978217941362793951933888673660649859975519358194170972952851100142643265348524703773774419946083211038298801513880131404163752581159501941586921148290664202980781320308509737816991720393532313668450235385598486318351628950643371445750307596459202588894185084782174414900267285147134475741192684889384442861069128359688053454324727505746342322344686499454474087481146177738952959597618777628605142449954469873289278377004311685948583765764623393169837153705262905894961606083674000483799976894518582214615899701255810210911340064353693964527922900880404472744143132686059680914067009049903112231135096903866150044031971540173464408999047961567715712176804333621229563471596017607356720510341262256149121814530532194864795378309026513389794599790886252187594963900763199268506890305076509402936484216071772357839469006397889449441122126265729309557087163058536597116097635443058262395643937978297244909937067630169106474984269578527355960238166326392981291341357921706857688411369758152553004497526579244949739457555894433075180422125328808902207725788048719628912149313689488019127352043292821029787281015315387909948377656343383252030829348844599767945970393707860170273396929293573204005397496120906340489310633644455617711065585601548649989865449644158953873200003343739948804249116946791150260503150089638597386437991491979597213342672922663102203282949599996447667066967602483972199751955563414322009588575331168820855880272021553411361905180378564165914207278949337983167327338674159162428750115649784566769938423156086737800739084288365883264950844785887319605578920713403531686733280176111714772975004870693771192532965756027001032502047363227576186833403043776628740281148908059974923795743623365905140691103168038801507368585480591003534532412936582314744232927351250794984991170655117610153123922504607076454691531436712508133955471628535633531357199876574564973117593645111767540486809347182882936485185689443841922496793280988316533413529910753082213461026421113585690747892762524335425385306725940300924085779894950492015741144221461850278990141932703295742897297796203958338749697716919880528900578322414559762004763413204440669275533238321870205179601748508111570366323035334669868072451675013917640899234667431115217663359918603859159826170604346969589887953395980984620896347007505403191505166903296910043014230468462749671560080968845545003379373083750701828471824589185284765438269818464633743370165637049599020548699929312708482932306010855564816016009846099906604487320937301843364305518039565673229054604407838346692068320408354391163226327473321052402480787609411572600521486994302056520195068047128474460636716630030951077778079639396095783075388292464859951377589884011628676017669316481827495017951043055770010978917087449306057351774132245873422918173386652714787450715878143211664808305731859084958546183077058411480285955358877)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [227293698547961409457302571,24989840239634091834669517110914095,2535609505025602478228135160905,3723869935315031414004725886027,560818310425676,138853539361006248273053850432671667397240045808769,2931641501136716885981953993858,6081555958546927812578892211596910241414513549621728685299,295005647204103766481153268,3733767402735228284338795326709,420060960075007,264782796933714012693474560,3369068582705442050,10054110690214818373734791190787273183625717249017768389910,170161711170597271531782439770377956631,101210369305,696978715322273226391857163640258417700124,3723878398533908723922275446048,170161711735139033661652505464700415269,83493170483,20771406056040140319319091126742327,670714441968952,658865096222746400382963514737704817700154,2416732202847744537838707060028,4090355797825615492788354886978,70525616890716836489732219644941640524434829356360,295012731618618159744036169,111409933642,389273023884619,4161697735454436684,9087519874057114649233279112326482,25477212286176588612781986572381527,2505892904766785827310379281756,6081555958546927910590847952410165675635737325759959379405,112486952398,1128496302722282999616344992072211835615926430991822304,4197788104585784801,15057203277046611997780046772589705305762549527453508536974148255840652668118149869055]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1233789685870951770449030445704284588946067831361902304750543861556434370696509730249943213400513586072745937802358468419441027552879544130393038308952804158292245751264587774083489775089055878451745845707069327968339819027449482610062913463619574747599879610471694880174226102908641544485932351554609546261151159852773579008329970589474829470520971714399870226032764075574783386056407911971166284490481667865338244755267485246630184905098105670956819882569445870566116885494044302416979255680993600735247672670570698739757336578880890748299652028185165576389781320487370391347607394511533471138834556071959490406650067394521430309738892990306785627895676371810975849134046695361202332292021581926149079153743456848866106634573645281397019185167269451066366280087134830172379774637612790667007755050323762322994433247786082023273801405329677804269912030641623498407424247064561369365382247382441782383022760194320614693723514569137882818933580284131878824070485102249582467589381481420065150479176201167324874391572190134281025300279853539186240784039745347874254608910334067991571126404874284846034221179751253387552272370555606070910870730361539915188458846602272750060513270550489519546310166879736917044553873164898426511783490739573717774157980167435142582322781908584498309260122263681186583920848904628786591221541600826032421915015086874009399036267957320073270043067204274964871386413122839620178589582771588531972371721657401981363164471567148801888604157057285644801064521439859808763217774401649349485851662443307994089604217185238435803192386037811034472644264038816289269679448793586206307310966828010317961769942755187014514549321836633377708168067501184585891655308839202595129937328408167551242445557968986822982749056136445598538956581783022025155785178128072979817469445844946384044719818000568951421178946290299422232043270811627385807997675777160633604853915277693095893229187332069337218252618228439648145852827846736110909822677279203047905650204476362657679147088679837120673214772548678479465355271685999730952842678869140908789701704076642788074484491188706239238033054054802206824152635497690438983314049395472083554494279254826562767205644923060996899886255958096348777091975852608010387195632670107901548352854260726485221887309836830689319948554491269339199895507359469779127513105112461334531252043990262398029405671340908379841016292018543458056120057474531333413762698879986457143062988139548321920744223956594003718740949240100701555768997660555442262149187477189916526278483523270922924306869131614880951829370325456762500886033198442460359336260387794542503839547841856590695025886845720425000633128053309379260331283233939487728341845731920116153672657882612271103461229168646650136231797490267760153251804489247730681153522990320148741063089751078898017885607787342984235339157170781675145736095057124058500282888678490937775837689847349428)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1393961414839543386097941599314933655023113,2416744297419774144177620954634,33798272643169490906635,3733781919438559667069225152012,696981374102832885620882680437318565539344,204716771243065565530794877637966474819,37634835091749662830193,115708178034,3369068596664086132,2525699947904505646831986749052,4288364540335078647493603503741,152214456147527812537192570956039237246,9220199642193337467432902846221691074914685129386168725132,295010370093067964573855373,297430878405752606573145742,4341991255739346575,658865096222726593342039800743729032375954,6081555971700621183198991358868831425764314943354393308877,31436801094388406169294,28485069869609223139023,3477185776999673552,3733767402735228284338795851473,309522645611279106643570387,742377436346060523996446803173450957203920111037820700,83086567294393786450803829394547683106,525611391987491,309522645611279106643832614,309522645737445870935093032,295005647204097173703241513,1109316390876112628080234278698,309513052259448690256654124,305894981970061156074991407,280497946928769688545799984,28042438072833595486003,27451980106500565479221,35126762484450406379319,280497946928769681029607225,302266581576071948140883770,393668919439163,309522645683396065987637053,261155133526670056931209022,37339903370347002507073,20527660603183197319815554921049927,305890849899091750149599052,227305210901715207918890831,1065656853148608214963592684147428872439877643762118523,295005647204097169408274306,37340191385194177605521,1393966071762383539171636448346971627827094,93182014673166643392504774368691361122066010910630,20284321210376652166771614761693098,20771663547568311732479262788136877,112484790191,222465965343991384744144816,309513494981306463583973299,83492646836,642511599809138600658772494793726065520566,4090360634119189770460926128056,305894244100298207692402627,315254081723441202649212516503246128384039336363003364205053706284730189882264294826166979915003044088252319392509922,4642596711514706759431444678963309490616316708929077166782894514719970998913459542576848770495375664271503333,4697645163530053375802697709101909566129299177848641899298669604275260632230524053225843940106941072982061055]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 133932752452353063222899402212532330492270410579222522839264329134521519794002054741354899975359251129267624962042957239604684395305082526813511663578509193585560425088801809338167661208971063521542687060787519762160278869797861657286032439936855998260874322403729869067488141311471838663607595241400411182490105912164707790804230180839224443389559011439343749020643646805585869539319053525787707257186324256603739265776634223188573574853788072649834026210591140509719580341067900911419351236073513906495564189006215553023935270542900769581488754272966493413456327545977383150900071794263204182847090042541880931147721587489343725719980419449726320260497211886283759948382478019402292086629473382133846596494017455247531667317325839325249737518749774076589481096310285967167457186859650300577312568570539838520740360577537905047228890160914727764562836716282237352224530133283544270361202164180347105207676046596011437761636660723315510214232349096643122290299355235139236659806948575033619828416870048057211266319511298208355006067278085312280568574043642744976460423639958103563070117302504865642080732649725948206464025966069335744831165606490787015537721173269442406850949532921514459853447215889976794382656677137316730084450633505660747952750131559417342480119358682855439106329528549827800714305152762522597339626364210687116349436601155208273012445010009967278091275741700115132100791349405195649262817919013111816897088978293931148826293462103069918189627453334881400998494421526700807450595696301370328292242688799283878021986349697848304489641917236450796432802989732678266161876294310012232016268295465776178992071995986887853137046420925550701270479765325364657997638508178597177069891938806937564732506127191546609353150429345155395004336830518959480724880226220884817278886822211161433712987732482427413075751879964464250913710676003643867950112358023486683904486917787162809855575720180589409310849954586774705698676517546044502838921902301092073319042717495826642574846348629363684825560003403387174233170897053964804742263281783897505726347215332771484829789217960496425803084688992402403542023827607615357849857177072381505473967841499080495336185626134252407569051513978320472238479412179992801349135224444892969526860524699521046794786133484557909091500430512769234253727774506063756596652984423570382664657908586175611339522525231533142014575035724913655054366623553637958592267168421766187248155142378071088911630897893656060315082164138917627784534199253637221163362501195715881234335825379646214992438751390414407068332100064663262886303138744785329183113034565718760156637841905582893909672361479961619358384139239855572069482721714341434969997033566744324148140816928430857433587723595323647483883083268228754842624585283278437310922498100443622213877843497108043511111762681990248652340002186493446473531784705933158966253065522456707236391545314398519568945881064949674023775880565763214430444389006111943660074424260400111639106090377013565604876566565462769808618139755670765029181578143211209256)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [30019174585553181871258062949003339,3367459260879326734260854468684,20771693258129254581605860367642715,3724005335744968292979558854753,757343214941207908717790804721409601158725973845127313,309522645683396070820262035,4558172851124187288,297430878405752597983211673,2436553755013400604274502840475,92449122890402667814130373313686161919009631416576,3332778084201672963,309513495017344050518044932,29045609021056702000208238735569157,5397422868256738511929983410149545717218881799,93547479530516037246098150981759872784423457763598,3050387024349290319090062864655,309513052259431098070610192,642510937061211531882984864650832961646870,83493564695,3080135061992547499192058261784,642530209001119204771914347996292895093017,4485992062123258139,24339961183164980600140794237694236,170159115022168004117679893565305270560,3525793483219680904741930709281,305895130300655882383438115,4485992089235239204,112487018789,3783298311641361334880150958375,11285538336185708117487988497327519899832987944,11285538336185708117506125189067277093659652393,696978715322273208257969869420820796485931,45499075556136967019568648944223728916623659870938241547764161231836688730,3763492480381408776064148615516,2476106173970254769057214935392,36896965337597374443874,25962752021863695313050303571734884,34536448719079703425382,30019174585550968207919423057211752,696976717179873870962226688604103273820522,30019174585551263409874401182167403,309521907741557939702280556,279289906697023172663095661,19960188889175517412317796097077616,696976717179873869753300868985079542264179,2505891698497297526441281991035,92451085595558203252150847758509318483597530575286,152737805024558129935535570351422709551929203241420,110339469773,102285160910,3693398148512559567,102285619664,573442739920216896853863869485636727499691960318683010142061543546212434896161310923608091265827456594431]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5773433527227590806231489306816542135888046177435042331991233920620396893172512717931329839316843196418204776173805744717240938501130620754967718654374023750002101582703622355154036856704136015230258883798889108355190803844363379424845837438052293059958818169184596800292341849945200775011077987716081327070110287349155744159777590500492492741679903033814188868005002397732083814313388456971834926358840136272943587675864822710260824577165153884417980062192003554641535531649855644475362270400954469994709057665491317570020433750224291892962586018301568636433589859835509165921293379100665212769308792149142976213351163566902592403070863606681318054000259223987866223624725692607656688645895955174832563468198806136555235481038865204125120683137351308677961155191768971784330242268398776301152800854917766148548353385586784084140353765686911805534688897794916018050386901152155199702763687918118649430913126540502929114763853817986932971488300163940644397485163082551417420078353101611909181314926535716827139330028725061165194939516382852525151750984771064022093490193028603240673466426185305310233299283271854682867871567705202896440199490572685961593210747261898741823527095963331874667494140137845751657876638370927014963586706155013913243306887701932747322490228451470160916301697203732568997579529803061132567242715455952350638805633109069164944563962909859002115778093038203837299146774728450039920359737910979459838806823143394927849015897202437132099737828192480743119517380140108616017115639565302988910039687973661868415495295412165175152110192581721608584131650094488237657125954757004432857938323498893192805928846754566811120799320419157806484054485863974272668544580297827822394363135742626332803529341164914087135396367717113721306877725365604942336988671118371602161963752348279904732502525347414792292269933655482239819109978869866485433665199163168613878121361165034794842371610304556226935438866153497884475148661209994670331410187005342755313545763470972856209737342689599711721966995906034089068565333121911811363763528600007251455829466029424504773855162786458911028134208412000581306458790024256598018039328735288229126314520172772725045260176300125081781933306993267133760708306758724479973621309374298176892479758281719693437326307912969990188275370753307124912732503284596305353881290644897723555180430767451936990363818149894097673852834427077836352528279144953926824878232562409544885573594482805688109972903292765144618135737854862186312893011362963927000917281332560219152424947715588131399513942939647835879441860971387101084546943672572701849965492894588271223722977547300927597903803048195597180222972037056091032071411315012705184299859490644407800813627561795952424965181437477038423215733533334944019330778084527378810356885131067246901665443821092079587886319969597463302385753802948817510454916213601561696911608833261614012561591555274055414920316414339753748770253197865118818456616616)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2436545286334863663240039084583,552013627994664,2525666093996663354342570275397,34683968483316572762694,93181881091957907836548401858182792016517165888079,556420264440413,551983294263903,212796772684542991622550119,302263924956694953518248555,6106075897798007292728060613967407430062227236647229895523,10466981253694809837531898367783782,308312390509119294735070062,30830500685095894941917244101145455,3356896803804336519512805400805074156024161452697526536082401688204177,551983294264211,2466271570397493978259209204631,45278812954783752782068644028992967055883099074353684199457561083093365684,311036721445884358315744677791705187561993702674132741419009225687,3945494161643090907,37581250524668309335373869373954829441943427284044276468270164245079705426377603032669868357656071829373680792564,409780254968510199087662541123068056943302366511397157618469221375]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 124325727334861092803632423182549983314343909311118496471074857949809812840578520637595262906065453157545929327072600529387375191564815836149708640386636009755650956979733385304360862076552125445300926785760769532398078309868360117331199277413139325379147312278778225046246847767671799950167037286625574680176203340743400186716313100603779821472335261168292365772036571480173292183656104963221790390138206870986019984815464331236551024448457862398884104348019725623688093743699017409994802958516085971447091768701687277269666369590552123938676913036152869610551729736911652966144274437855102971045258769341890534050937428616088489728299210192204130938878855829796422577133746631024297450676162492858958352786326874124645853081461852462357593471226493435324896040115892097757640860931718499607456013727069710990176982592023971390350877731487968931764147675568606644074241660509646384399753697668803620926880192366618272365513859675375008270769796910756668524227637449354471833130328571715890751876165272518676568784219333447895409407114228888414663157009643737727405984292795680261584376742545477040308560253575711231654308474311086247595519351334197371539359679275706245115394646350598993203537062163231498775201492359245160697058058703604260976643351319748093655967761901715608848377408788832937400183294827857443100198846092022105514656286613574759276305748400888499199542515607657970342837241671296052399921467436518178722767364448155428270773537991599974812666640950579667774316030381320288340251588464169763102103241038103222432836154623794615942858850350196033625166462681501705153193022108417037834103797360074397152667990831420067453790949150804722747149233793205147127476068266425335923787723559033458693714883132948709773769801925661814423023536497832437669676567412277865839072561035071798374976520200711101372360330314364393605680080452272379606839051818955788964290326218993160618213687855545843945646693599031430384763377753649527831655236581725760145820705904032053263268069201135121247343731121592590883883017311893477559065777371530744470056593676206414013999743837142028585354757552580835214343765279237984869060819191640788342670179322228424362741333413328160379377294137160788322891187140254744186615300885292416092166943926215179675283878624312922364023035852900950750452465783453051165713566220043083985397973611876963207169943875150166686888896985207571540317936566207149978828878642586478975238508032870689317995874583664252968729055499238590321052442190173776290794324472624650313848221325151502648494135824275055755652083361003516903050034483110054690905723299363815621032933209893250984706468409074894834514964158922073494165640527935310647885716078368046795085618281450932387834312852954528550753155726982648503668117846723137228385979310542999525207474815942205979295350866645438962128)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [499230627411065,27451854034301254448250,3945617310974358667,50020973754761275742028272550351267467347624378033231794976222,23193248391985902860141704441903379246080652775600176692673656729085580269208223004140,22525144655965160590505328475519646666259787239762319880801428624472790611302579877375]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 83239312520334049507386824204678266925857854472932860206130745264845390749172006771797380126568348721831445398015034795696466760200141173950495493483010387355291313263309309632583384848721810287283477315284025494929141471484347975922679160687903176931542231876147539317298890453127954740011933352195775909303134609654251541559251459166590495905892863124138607528549247026854235954342074411072694187357401084052580529590844953429882100261155552404510711213642127758562013045291426413642169155457333628869841772539894683276303715396844803398187343899689520282464821601795918416721462769024468448216767199632268611326930036619321072822441247282943526286937384578024933595704006691989259250527428628141657848274815897819976122685110394312527886320688484369454597352629971584001082869681236932951278363475397571362135808602559316156508837332662211923502451712157312660609163047270302622110423940419373791623213043261640420152100164820325933787693688072033517680825309226417270056988941382335728631645155336694379192533537906772047750462496880922374419378807473196469715809371833023129724433515122583807355634084771530609520637020398308431585404294851769870185304357869970453771829232553965692187594169127082828516047372242378531947721227408831852917120331380415027975266043340090381834402060110614376862126772265781687432019415033296524360915282501122218724123469991029435018486685240766229222521211072364531668696174877143341470232826714654248083263967503476591896894268099056805129994315380227643165375679060429085091513005824972277685416443827416831654468413924507098772513133538127144285793832554833205230339213126884097302204458568151745448579277226203117093954825989278464596754127766821306056306285913491342066377942050522087806079002499614226713501637458334111063698615651959293109085808530222380032618741030249135341254671209808942267203465037885525634135098766014977429172928302810810436198654174968649406589599203642082551216508749614335885172111604476534174002845894296893515949155404942709473219001884363850472200824106262894381917966477465758447807008048593587217929552757257724772379220811048929050725827431067266564610425860611159380810547310764930947626312788264132790048550332938998305847586265892384231620563955676635172985032060933894637101310374039249670168720358019932052251105859039696016751192915674713563233170138904883234786919623944024527001724515480831843996588005247568660075266805350204063602514661329122662522554379154506850996828226966783750324414682793983239961853164044698226763341870460718000665032459418319510823920081094273164392324440650872857290353519544275083715401916822348692910308628638438775233288822240786352740556811573565216783947477891267622906076873615060484625656217639495594430430015569696852140948988605225214988168730536)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [302259202175828147773617703,2535607095586561331283076232799,20609404308220521720150790431389285,37635916100802210313881,499230627411610,6106075897798007292728060613967407430062227188260128339613,30830530401702795198825279295764133,526612282785583773058627196738206862479459419002250073791640942246,3783433712218764044866278078119,3525799529029460675010841687721,3773396000990839745448228370091,4090308651047897095822404171437,27585315147302701476153288563504875,3801394362704344812,3289450858790642560074550244283445733907314644483716110349007082927921,25962752021863695295038099790018354,149815069396956313493182174110342238733750488348473,26714002235161497483073,10053553918373387975802897573423152446746060687600329373566,1995245056755464430255517162898290289673012150602307919060806339934122,340161901857880500571555724864345720940780000419056345216510971933571706435513,2738454679148804026,206045106109583676890070266725567051709,2334613692798602613004885799663019804225910705888480621666345267790138805400319999]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2336752634688294122671008608624992289338937148907842033650572994977577143255115160884107776399624432432008295137520885034083859975630508086236286248880975713014305530286325237878379334874402540449369889542246711355523313408218012814610913084610545438507126719421211845157692547399407471877190789911263514722275632469800522747660354072014670341314594802122480084805713149963121149277167842832882982838375849550978627657440894110042397262215463261843401203336183700308395946389177234575513747980579997233430246716953023439079063690573440063413390959485101372130799438159767830112314315029552536977726998971500227636223180856092074064863655833658810853419325727763969769360903000755596487080455259376116708364047646141810326173445053691747360612765864822777765030353957504417359525078942588747633138670438952908883654616397317285700610393569248941026611773687886922455892233848903868388672298473225582841181907997631675863181844199273374006897269850171798177532781415175933192020195496294491930121903621823392114626710688440099544188982341013366208843614796139560790595810333751396965737147089986207272187646519985265203276442253729336554027023521632683327041665076108819888031394028413758385101241686161385984621667032814834577967469084341139089509566673915796219523166730719275560354461052445475411666885183290798903790153726616022107426352871232162878026431775006969799713433670474434788507325177429889709479036851245334835301821986326192695818384285441586370731781328059967468214963136305660112477306129032786400408620884457958940606628480043240827515220775633865545312778886305743012427947596605546986175485563872379543727533978339077711077057141827682636932557614228576114444939163513190900753971655011434169823341945165099850581378645297820354500864723978669240009596050974312607151136360236425938215462791738886892021663171346240453772131652343287913733096335353238331016369319739775047534899374621037480860567431891561861628053590710732511163712484342213572268722890722831371659138586194067135582840367861971596173391954533376946827304161212511753040008345499800199916206028940854863526248902741112366737307201932989399292341391912695448997144268424925189269984320709403547276227615123616874593581677516398954965393701077388896738573854246337676950349770102981230310492520556924040920634018405065524268118877001997732798282050214477400104577046109069739159755206002648122078679936767103693998072016858816896454989079162453549521195881188130834085725314081927327701743498037283927358743402534619400779692503252550166773243613103511314721550311706413056663563350083160468623166023723967545099768301043070239091004868309224573017812757945117301312168498840771215122328434317832645635210103575683826859477587196624522931154491242767869445572686936745252246104140004213782046692189957883113488849956596863148307169336544990556)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [63276814825308805815096337469960737740220041952934776837945404,3723878398533872666537954621501,20528215254727625168332665425377346,20771693295606692859415713410725955,2337497997032980166935141759044,37783490022612003600453,309522645683371896060459078,2535607095585696356448942536882,295010370147111160102140083,20690563634222494145675557954566328,170160656782407118145964350968360614075,3119749143249679667988830238908,4486062439456848062,36749823435862002284741,165508925644793752740051962456276351181,309521760131561170315000015,25151445780136495340391726604138706,11285538336185708117487988497327517700809734355,547623095974100,309522350517386313942776022,408126311730515424231682317212921573666186699433811410680850331868,10385792154261699374935314304481507,618759132439781916710779273487705216157492600479742341803054708973,538830815649816650001628061178176052193616780357220605,6204284338555841381855321247394827176411839519635794737446,1377620544631314404354297864162666549131563,766340221563206806676050063257512329362830377280780686,112547045433564620571069147237368486332961070692755,279289906678977982727240084,82361705409007627393778619396148222224322682300008558826043812,2535607095586705448670172887462,11419359170842272142709038394986235902871648710,11419359170842272142709038395220429693986454002,2416744297272200191594118560243,4558128862070454772,2327214766951972716228134640482755938018038420013428062392126918641249886023072255]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1005310613983938538745034534448138233577598996874066250066414581817175368801991547624998395870109713659973912649785939782037214139956482424068709395510415623849758255637822872684551682401483858854777193249187813726319832982018218650245269726051366780739701359856679734886319057952566742277804707443740918244415829020550936196404894439640087539717800734814836904751833339628806440016678782329898692703918357214002385924334466659687001145337898262418700954510299069780024595013174695858692120079091578406221157941839805799946301900984288094664359546925358182845408069176790413213711055421384448071969030446254266258676201542690314783028137392755961299025404549335444522854086367505494499683944430919847860074930103947929277027341561834905611947446831790748799493852194551610813401213553067849256175950449828640591762073945536845964917280620381453915590908433855547398399441763062182470504082159195208521367381018465441378640859308878608638216253376637873570029993696787239587096197956894420528402377684983437858942827134204147557198060204500096726820057210477566450677105264917190940772969625705273152910599862675127096831134137352765513135267411966915981654957849111527340463523678236186919267753505079884596119314955406272914307492727558235668205941169972240370179929680934727011988532127877560059629152651358103766684905179485903128169318270945958279742788591745802923731383296755444177207216433471406172550167459008026251542861026561725928722086696035589232794491989799264638826036751151324923657053929470446097911739514846157898216740113977574432127062823930858283515470331058601865076496172135177435292980166436627630874327862782765928444423027600718853189076786803649022661328009504918327662055381621825588457506595317069152950067612479534209248411934404792222217646715202852904988208184885932623348998225045698672102019962062001276016452967143567704312690761468868894871464011245809934856220168191961109604439539061670314569080514146509322426574178416856029064000659457612473220035376990890805599283427137604658788176548740102558920131154308662680030281441173752573505204178252450329624243554935347260826197862934882467949606908689624274019952139679864718067862351396950588508290542380423894287102966883496114483922284219887043573085140007719633575618163271102372490212768575703730163607685259381128092773245293823749153922602258953806650011327381913150564948717067572221203807591781888385512212448883850505431382053005321591439265965043788418209466630249856639909045606264624033293951457495561861813580105441087112826286327216386713200972356767253286652746620772145120478964400961691166016596287584790645374367887374323013524078264932397731927172675485029638661308672738154836094045100838856261419495055119280135078221147014846209652166331915063250652929718004906902935276577768764848095458980379554180422301986111336217711629597239499967448537)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4305958076245031481,93547390082502692191936168362455427629857222081222,3477185772704250612,110875098067,93547390082502689270853218240158712737497160268762,51428221700614552110380882386281059555582696378601645869546495]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 22709883968537637007153929759730297477130637000080665235872401373847360470345100320267459186195092969881506732224353980448246219245175525238795055881926930998719797897409996415612685800507909866365551283602397415613757243715129038359129318662011747332466597470219540946629330409209991718746434615688124753593740822845388808062713059909543333385106185467435744314491745670567637447437589601198449857538328321304478185278119234813236712485845837518561320130161794158284281168843980513157103017943741804613076651269503761054900196976494803028316638499024416079892654404258663061569331173549220561364632614997482029424872962774219243500676546929746910933415955204005495613408158400609451041036710562150142488041597103000482566779934184189792735706314800904873599778709887983094946097391119868964468737048923474433548300409881070092603790333079644827155427964990957122215749671799442817870049472133149772601859594276795228617364936336513410572554436182621668579853134313176724594897769948402661786426315201059783596315881962973329848718204109098003154245923491269625773328968853339354359607170272676848455163879267486861770592919602206422244901330330303392052795832283036732567657808375470552123123943935641443077586600387326117422980818229621726892454199258893856691568366807592958660514249128956011417143388654789554870378912661225626111588012394601703051183302795070765673460875672820749220447486284911631257540048211789199074990309382151264845415878979325968972776689731452941608971345652161261853119887556144391704082594176311366012030499025965117531145231375376928645486573416672072472708864670824602672265863747492191949280476728737835790441855157927985884676251932481297474170242632750429866658352293780186696123613343830894346971512332996351226640420455764062731374286512052129442858055516069323687069597689490471643710329739725799374131424104594013024868630426782431537014394820884147601945804633743234036316422922130830716928186693584980749727470322740654731944323192129951734271267378550779621328237678989380613253838636899576278301787870861651811364091200251856297587698690450658469569651235987171403625743709785562081682701673062883334180437519120869774241204872848280917659966921039700019786001382940278472195010229707882060351896716536852412395088169536404350358631525032003392607135023214241589769302321267897435154383292711512785066547253491107993798586865820708523850722353714815000928023677116228063299579521060692706451124357145369441915594769027989886013756281524425613917019286659214831145665577179070659127588241663909729963940352662758747512296144080563239365431852592655332602007392142812844191777078282337683713700196991419612003942256812463759394963131082903958688743346034286897767748948442186829718292874265269151096907131548348194076)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11419359140930504061383449492206874107289975856,50824442812812288114618936148557781153428656212754445481458752,168167139366728705379107337744444701761,27941639582003322188359554927044603797995418377253087261145783582243863682,50825031327019673337881179641106621912546995630358488515787915,302266581756215933235707025,510156232876094044556773327075499863029989660077684747862440590508,5527305806022426333965492235511867777368164293487327258756148720745700,34678552854372076249065938056609823994240839561462136951510087049274998022,92450193418734982612289660901440011636336222977297,6204227456911581217987120273015056013187190850476280036696,24989077562165530448401335712136538,6204155616798375013991568542726093021919390022302717361513,345607878888910797693863985713505558142417020720801545017990354578184994536823,50824442812813020471156611376318501928843049148000405107424685,38772039634039336000657770226901527420170654221786348600114636,224369813227261847084085519984116915161642402192752292719086800355345474436566,618760537995586284139810458960775689832728904040894601991444938209,1085412260301841067056251981784790751976838483637440970856288281785453460122758912686932556483210318467109181747415032455263051433682834670992895]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1413509519901686171620613670952178960313320795879261690460234999714880635381797472258760315316424845671452474344934547879050656171128742157995706481008500368001167722140910975624597641983031853654252649626413863546933226228080833140464137418388684327720143826326475724792175599233188306930133970411927263286823607642034796540612712085611045722794530136651747863921072827354469830163058602025146576751687046593005931909172136085613831674664660946868762969322124906017781645703866173199955211280239514194183755501371593711109442193113843988437015521791696555883341937674191248670836025086484070019480876264256437120326231454777034810564703576412350906463410558535228531192841091539213394506796973887468545221245214291047847293787192490164563470066118889414578599945863694061607138424311631358608013739949714651799436403679260306807089572458859331973504306445036661797257287858120122340376771154314094731719502762667157532044240561211177828824230036153520095679765537860107629788280931088752238712737165487732995102461551860945196716089385946348448127515301276283908282223343727429150288562680464663612802605640772191175018060170232973459295228231085657776509498604544369637080601669755055355217942345590436174689199209542290020629500465223840723536375471466047633955591560563292075109996472899504917906795428334633603076758097745089622580701196747371261827955096288823276962633993355979762962107144506836045589457559898950804935317873472293784447884187009860348064914433908968397918666558630819488700905162604729484868333964371043817239815897269661045311553203915729826877858263078740852824502645053252564720962470938435871675891226025811566355181439162926423245141928961022682641743746332406946761723344389594996467446694096879923587484903308188074288194598625202670057350316844528680353047474945036949904170987634999869694386014889889370660718774858294174306032597320517179837149059025065464631550492568079466099664909393430159771331240939096507252960646211589276287996306270580600083831573144877627691749595444738355650714879980946816927887934686936293889513563606147195350248132865322111604191132077405946069708691205371778167057526882210861484128337200585769682333089859051268353776497217636714927315528236237659056583263924620079920170587728811948147146364259193013279831202667892120342542485662447219124873749334632452395492282543043872164323375609632550284561338736328600745183796416128411907573707075208999426376837632793789788796377859323327944413164843052658967765892037593331164205969323882668134648520407095533639353476092678859168094808207186650157309074091218494222987568078749731758008143608030168242456967579866030070213708431518454291994286915424796691386817102634914883841544529916026448842879110645157076995712332160087139574544848941787082598113542216803987626349188911581421953880)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6204155616798464412982984787148254629985723772943094169271,50824442812812288872909630377945317658812182023176774740786947,3603317359603597060,232516745042856235302509160225630356179084995415873179580292238028412348743435,1875120835468595622539429930339239854206385860824732511381573010518885510241238814,3138931042638356453982201214102928263985545641731453533998,305893359197098208205815600,416353835522558270446875730171079614998832961690101352607345721262,674707693533021496956875049975660711546158097840233701382363561906,3410810115120702792337221381996917557158418264486208096467022271922121,1047162327061390551874053475979170948620180699645909804897975289519271675243207689087652642815]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 141408236714323659804896866884163863029601978274752910979945122738812439668174157779739860031717870320477445671231814489481923588223399908193310269494877425339750119993486127121337248406713838852371630977704251726470644388709414332428443270676653668287780057616221467950639394839576578259319399314570336819829081791945841406258378220529743679107403258537528570556569060931846490871577036380193287100871564352071573546738485153313227496517419403062717415151501726073650406597145877939995092133563668550479135518028375430210699360507961336584737379856112979364754235539177761136601528262080712060254672309040038956941830897750650727732794112089972055684739420248245926800260473285225417859557336612788835111262299806010016266970200695130255714936726971973139901890391011044087134551563060817174851356150553864220967118116376645739320935266407262325343998856617834275052395559072102956964008410094780327340108936615407458683192764592737456184851626670289619480129354972328416247068718242439875826825673410893220224156896344486927558864641995697566636043722870960871462458821871268301860802485851512221639656826721699223763112649507718656800732076327295973858775629201208150355943832621693362043529406272744724479267609571387047055917306439787005222033547948838410730292113346109044539893380037124022500350881081272181784299197856567674067914276661575477974978780460694754698636219712834855894461091206010181068173128148940892719876503763313798542516575015748125618974144780311953856212300028679950980301114854872963885089215042751771096827182091607070198371833156682657367593126869250396049163818833075217679293754461895025576118315589114921018822545751643674479556184034662478857551382024721103288838413027383581583628569025599765867941498379546139220822331131225102817135913277657495545730509436109954487106894676096802875740857327776701805762331748491322145893593562901389816301488317183812008223719676892782828143562282299843190625490158621954307466282858789762655554136711988223273552888442869291254370227014018343829614882302804597297133833400333462346109863895801986535111073475369282442349811013592865747646643158338933541896811337721293331958286262806001176367244778525617931842152664733963569447761068906959019412481907143394395067394780946541238689245134770183449563332050035443449732153266332468292809385343899977721203013307839836744315322705212099547371017621369266138024536624962317642234849201005997326975192230449318106797330514148184147892286800453774481282868828664699788112133720079237376902629564310279796202651907886120637406610368140753264417078291892552735201884774022956481344093692603707156510846396575793822416879042965756454198677633344030845850641664084751492945080471831602790363278894375133320352789186009)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6204155616798375188230100707805617013598124958221920550953,757343214941207892767054627502108641517012273410785480,757343214941207884788279049519244428072563164392112601,1531978881636036149834695221093155700757378777158170086788060985839563267561604693819447493119]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 663278017228769887527457509343510901061056811989012830816895497663607064247937894131376604047385549055398455262573567052960796674758405686284988613852395837756095421928448623745952368414027366204041496135588785129755746993054157065839826641464725214371206873371357331510428264319115160689678067679886488877538862761899556340669226139053897885782155387559569961244859555554032867229657698865344770491421554036942205417998112315696618096759889252869819917938549714802673554918383595023155434931720530019675941747638262702347158054607975613751616538743191746021726968574390289105097533185041387372075513597873277388952459776203536770091953746316676836253531546103802108883840424041285839918215998612342236948823687217325895534427498066665911010092268548664826150194755948129506004521424320275800185869752269521313643860409382075398135201927259774171996474300727530040128370586095367058322770922868046809103041155104875692054264628998165795145615293444938364049714204076617241698764036293150971784456208218063849814671720709343787014922498399460814278095533796407255541326897426581383306987393760252201510775924137635898943613297707480828338724838348711496707715759038095002241366808299317489344857053260401918015339936379132017522353282640674839994529715139952581717887312637572932196691473872731502248137067650909947777600761387665599157334296710803013430553923021183496343859243604630017349026488997567966519165590968915028498567507519868796777008662597633432567894167241443854398469479463878459487835501052948145578841095777258054524812197084091077645668505081917091093124426772112675418117043799340784753176765564985084031913684700578992561786493458316044585502993461771042813179160204138240570362010184747111721383302707770983250622390973165411142029808923383008676703787576504480260795565951457584730415438183918753953528716867333254164551788351038680853192656037072370839026136343334277295101855832396893700372920102045702095832469677051963666903349997088953417878881351502103316234137304936772942617977795214267920791448238782203770558396346826457343549890880454714294595361349787559433383274243543211068794482794335321179576239556755780642451793859673512604680393459109243933185666789372474340513477716538787393986793283277739078486912302812136902207041720303742760405889270275268093841292002187483579664657599015949008033433980606737709481465801009250911758725170331914260664728670069322252647699084443847243289459172504265863218071602532839259417934846436103841762361736213447763633282969613241473091827614709396388696407428188938710110159387641951527168255915998483160071041275597439512905101022686615035575517298042480584665417572464417615300491624593755575098870577069079999984819464237442428072612759713135711432361208884771703994592198329)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [149815069396950325314560877586387542300908100076090,302266286302050568876966462,10884048717309465636845983480311356788608647825,255111390304730586752533154,11285293324902505817388946316599492711617053588,6204272354241880001552677858188608372056547550779853947893,28383391748623399091283212525509267076395931645704435470735853031351075839]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 180153805973366697161642410455170275934723638210929061922836973750668312273382647776578459575345312993802623044529826856453169264277042451609486228105112506100453860356814181033755874640549550880716009452901636959599412738630412803308979189267916479704337056568367008876458966013773104500429863887713368750256540622129658383135981703052912539523803731081846286837390222588464705635547879261147642491581343304049928141776231707166627158559965400188605102434487843077107141954788245979947306900230321969815105099082175060187862834639433269171366829013175517453572808688293594702798829930695955555931983075100137851680855009529046460140438053235931955080102386702071069141712204481789180607471827773693080834701448547239843542640130297908827364412299537340555683913347436123117569662693870709908983334648167868364561869815552100870405347862752242131748424003612182116188817251205128974918691450877974489304722361424391936369088135815519522196710804006340009770191955983537544511746144705053884775556759441303445635589884907009092876405697706694689256173014772114040336704485044404238750557648779984399944248719337858354510946354944504712713632146666628407222955072076735095184629685812638517445696851406398900181294369164426591617354765021595435019076373251583219910469317635627151455361868024413178308290586849356408490513123066769183451405991844749150403368018725411468611862657709119384540053067256281756215882724321344867698343181125706374015988847768373289875583373141926054023532599021778638673471479933779663920250380212773584074360952837407748480815708716786909494555463609749229445307841821833392035727674040170799947191305258802113155737136177066598833143888848106025736304649775855231701215448462400040039904815057471319861445102738932960553798659340755882705144553730749557221560264827623918280218705907253176883336644903719679705479993243153949001082759112009342725127470604889412668971635463452627039074988887330835017579280156924300367987924691404413858006738963740512215788453332037247224921928928485485071803597015085467003833903486244689554890398831294156821187034531142290626039265781452023081864648517570518250615386616863867630301379637053902178237546381145373453464031816218025369765277095558954907315374909121306387636459272406840699681759439538889948706176210024410632554358750395010737327994865586931918081794325221866767303105838094715016560322278146583313303030722721416792923908305902942637128902193037917453983839013855129810251636532450301139683051331500360847364734354154929919722898016010223608774337532657588996438557020784271341670021142107408378529600263692149853710234094646920229171954653546956327662166886963910919016820357647341868610091361443083695579259236378022411867742566392161414778349600686781103393015597423392736353)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [302259497341767508789904636,3367464096582533135183515370749,1377599282825012917161736610913016228005140,24989077512599129068293972283933973,3070215826380587320551079724311,4485992062660527385,37340660012470212019482,24989166711986083212767897655887132,18287275372408392755012758042987357603516859683,24177870319380635522144524471190820,102285100325,696981374102832883203326639481998398866728,85080734143412212908225375046047024426,3981659311526528299,3981454773641168174,3981632903651673392,538793986901298,223669134248026608568681783,228505427822291087000519996,228505427822304283287536961,223669134248026611790431558,228496573277049315358852427,1465872139951891921869831161172,551988126631253,3404994012746761560,393640733721945,3404862071351428444,551988125058397,302259497341730101502035295,420030623597920,3404994012746499425,302259202013680962824389986,393664624674147,4630186451814729060,4630252422512395621,228505427714204695943628138,309521907705524744099874155,309521907705456574378952044,309521907705489559727785325,309521168826841096689239407,309521317409670403855238512,37782823437078512813425,309521317409705596817261938,309521317409637418506405235,37783111678449780802932,309521317409705588227327349,309521316328595364502586744,309521907309106805178385786,24647768764693959984509,223660869926533203548226946,23319405004424556037508,230928150518874904297457032,261155133346521670568658313,261155133526670053709989258,393664624477579,464033369703820,464033369900429,2792555049549383054,538793986377104,538787543926161,309503310901212357092590996,309521022117447701052933527,309521907705524752689808792,302267467199971058545214873,1328619227294635879301615504835492185392540,2416681425306701300229326783903,499230627218848,499206736463266,499205662721444,499222037284261,499230627284390,499206736528808,499222037480873,295011403236806095549384106,4197854075283457451,18418309811444052360123961214027187,295005647095979992025810356,265995560072432523821073845,295010370038993982719673782,295009779743183624014022071,295009779743203415223322040,297431763849446150641567161,302264220284761723036845498,302264220104600132871079355,4017696893364422076,2864630251074176445,2864630235773355455,2900667821904905665,2864621454981023170,2864621430015542724,4017560546137949638,35420937519715296003529,24647768764706844886476,230928298092827493973870033,35420937519720664712660,35422054412444897625559,25238064575053739509210,24647768764706845345245,3405097395562104286,3080695257157223903,3080809606366512608,3080809619251414499,3080809619251873253,3080829409655309799,3080820614368151017,3080820614367692267,4305887691393025516,270831410744534701980829167,3603317335175972337,2436495720376169349639012369907,302259497341747719458080244,302259497161586142177215989,309521907597407567254341110,4629977527157016056,4629977526081439225,543192570938874,4630230415368406524,4630230415366440446,560818311546367]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 258682703820744795556894028305308723787206033835136746928383711997791008499198653519796395319878979245266002463469894084498215010022792082280878384798931192452693613128543866844201940320089360033288420323021452481417252369556195897228520405704693575443841776513547839807196132024817044164735488222112217798364821960711495790610963833213853725720129931933200254827919531073150797547751997899252514109792454199825728145891962085353203393762750706098426804625790921925885493627631216641084847495086245335830695717559906799343267576049496294415767306170280252122895561957901560660495324126824527368853634387560670510390903249378145630953417701161061493397796204593213161582026869006375563101884722866906712158442085236181618039830262000437036671074407919866492171516806510583097595204653378410451310201002340370201214414188041818974680952307245660107469212732275994203419653640196309141738376346387586560363261163808626165082361155035170421278155208813294893055835303128178675135957947012442233783825974589400521329593199002122160469913533893110189282866971257322622785806392746109742127153092187091739176387836614689506202841750263703856293547619139731492312718336869438473799146979830899573755386540452085142445161402564944251857579340949341975384828269767603608512409259160283157627530598059277041931990422454633155000738996262524795435696926344017597413787246241309936228470685243925822030336176909054478031829472516928467156955657835900123285097710769081872458626392264411059175357379778140539895216953469540666522530018560762417460145299554249114783274216769241494825145821058664217614383968937091412534196234722748883805301907983854012623042500926821120275305636973699482471558272883179249001975602576161846879374168191130005387409324753673393679038650137426172990128607002186292780375171738411461324011803812622202025138714888638791792029126674445657631817916309503762638560229664913948379687374491137061504721654758064364196057516078930600379215494625741632840077396872746426845264460063019144686872104071280384155376302728575892904876299806597893574431767188310762599356664845235875292576641438838472957039540915221232111957618028749603563390113472087704252435368875583268265611120737950641866713460225903991335453674534297459180955006545574375092219204216667510510808745716796741957086231390999013162387206111332974044783431232491951126842056886315393631236973660953618032796792611321832782862944325389822838695867406126895994364683225301366706797452944177103722639578255040997686052197182558688747214072649040408739765107927877554841794457935626922636312999742804830613339589260908835872505151308030453735900258655774546468130423106377535695366318241561971126530170540937430130666177063016798603673736842966062072341340718630574608818767056593134991475500528123219816620552898100051013599507241691408148193954964095560341780777047692371629583051545066239495287816915187680945581740030503183162225325246986453398862160289822942743316198373159800788577875870256689134208682656866475617042805128217690420396616989608928975599667067261988707100790852525450904694975179572004722275198450266334613529141638288938936758754702459231575469583941736663361939792795787738273027437985211420788647507854532281111979502142046857692233354275683045373)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [551988664092160,551988663502338,551988662978052,37783435950801519592966,309521907741557948292220423,420047266596361,543192570349067,4630243635546244620,543192568776205,420047266465295,420047266792977,309521317301597208548689426,302267762383909433500452371,199496669594856060234286614,199496669594856058086802969,2540320472987256347,3549265342749099549,3693384928871466527,3693384937729836576,3693384937730360865,295012731618479604097107491,4630230413755827749,4630230414831404583,4341991236141729320,4341982445419251242,4341982445417285164,4341982440585446958,4341991242584180271,4341991237754177073,4341991242586015283,4341991242586211893,295012731510465797989484086,295012731618552189046375991,3008628865952400954,3008752011254711869,3008763006370989631,3008752024140072514,3008752024139613764,3008763034288735814,4305953661016819271,4197722133886158408,4197744124655584841,3188915817355167306,3008767426697643595,261155133526665655663478348,290176585041610207896192591,270831410744534701982795346,285334240503047353600984659,229723652944902799149254228,309513052187373504032687701,309513052259448694551627350,280497946928765282983102039,30506893262559936794384230951700057,290176585041610207894226524,4305788717898090078,4341995635800753760,4341995641169593954,4305718349153912421,4305788723266930280,4305788723266799211,4630226043360200300,212689866983696452170703740038838634094,27747218096864454395503,297423793991231611942422128,297422908439403290253018737,295005056800169633320158834,15741011936716975845384022949906036,37044485240390422316661,2436488465935591700976024438392,297423793991231607647454841,28042366006442390668922,222468326815498380091082363,252566706857274159915996392706610054781,551988126107263,551978998253185,229723652836627264711313027,267190906926366589356525188,3981632903651870342,3981632894524868232,464018068883082,3693398124621809292,265994674376409847071131278,295010370147080373776565903,3603181003517249168,290176585041610207357355667,4630116075552392852,4630120481115096725,4630116079847360150,4341859285082588824,3332804472480745114,2535604668584400202544489121436,3332804476238841503,3188895999033886370,3404862071351166629,538792911586983,538793985328809,3332927621542069930,538783247910572,538787542877870,3332804475701970609,3332927621004281524,3332782485469415095,2972595670350055097,3332927621004805818,3332804475702494909,3404994011135887040,3404862069740553923,3404848875601020614,28632319499235529213640,23319477062011076921034,3405110591312250571,3188895993665177294,4269685154086536911,4269863279802074833,4269685152475924180,2972595670350186199,229723652836662449083401946,2972734208815285980,3188924613448320733,3188895999034017503,2972668251002521313,4269645570057324260,4269863273359623910,4269828106435839719,2972734221700187881,4341859285082719979,2972595668202571501,3405110589701637870,2972490115086305009,3188689285479155444,285332469507516692287604469,551988126631671,4269685154088371962,4269863274972071676,4269863279804106494,551983293220608,4269863274970236674,302266286428166768788064003,287759176592791218691589892,4630177654647834373,4630243633935435526,3332927621541676809,543190958163722,3332927624226490125,3332782482248189712,393639659980561,3332804476239759124,3332782485469939479,26270001170362353862427,393664624543516,2720497445846664990,393640733787936,543186126325538,3332804476239365924,420030623467302,297423793883118828311496487,3441097576556480298,2900650249314649899,23319405004424555054893,3909478559836292910,270831410744459934653269809,538793987557171,4413943294511957812,538792913159990,4630239240183891767,4630239227298989880,36159041524852363839289,538792912635706,34977260665727725258555,393668919510844,393668919641917,3405114987748411198,24989701502078774816392750805174079,464046254606144,4017674903131866945,464046254802754,4630243625345500995,543190959736645,2972734221700450119,2972734208815155017,2972734221700056907,33060582938434899527501,33059466045701002938191,42414360400,310729357425085795874424659,2468265076630243157,2972668251002390359,2972668238117488473,2972668238117619547,2972668251002783581,3657351735416801119,3693398148513089376,3693384954373359457,3693384954372835170,4197796888597251940,4197618762344843111,4197796883228542825,4197717728323454826,290176585041570624938755949,4197744116602521454,4197618762881714032,4630212847609857905,4197832090420266866,4197796888599218036,4197796888599283574,4197579179926243193,3405128181887944570,297429992853889096216692603,287752387290181798286280572,297430878297604634275170173,297430878405691025332062078,287758586296972062819043199,3909478556078196608,3621195377330112386,3909388381897639811,3909566502781339525,3332927617783056263,3909566512445015945,4197618762883680139,3332927621541152654,3332927624225507217,3332927624226424724,4630212839019923349,551988126107542,24499978430414692042649,309513052259184775252428699,229723062036479717364352926,302259497341694917129947040,30507289400954952147174474691397538,302257725841576379597604772,222468621639041012047955877,22138254743830445442985,309521907561374354469701547,302259201671372181002209197,26271226347392419579823,229723652836662457673795505,2535482557924872072731292911542,24989800474418070210788005243406264,309521021757150937992021947,2416744297419719823870529914814,2069087606819157584061574501166829838190529,204716446090554823892958607479141091267,2535530919975171037148501788617,613650928374945041347636011155639312350681620477102027,229723651539590572028872653,27586226269958409709451942761744335,29074987313809031055312,5027148141327485087740725705573033911472202661435275986898,22138362843415642261462,309521316436785116633450456,146232118790808413630810093271720314842,9220199638904512724923752539084770150382019999016814430172,309521316436767524447406046,229718043657255400617297890,37782318842584285464549,2416706815405532588843254302696,222464489172058329090508779,162184964378315537728825239904514787311,2069001871613449264028400771695840141953009,3525934929311697362043001784307,23319386809697280739319,2535598623363961233236098172923,4269685154088372221,34978719988140865669118,20771406049994920763264217443747839]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 61935231481198742933668648155929317327876334986778119007755811603082673456896909054460359370655103474285916456326146914745358664658165095661002318722070839338424838551157687969474758058390822839455694143650677459862773187268893766660415811910717276361672113734193834129458987707113889134557433870061651448650072880782910915294732049862722875738503948777031592284935417766887433730514371466740688045782924259505905583541400907137649239510230571787791340580908382885668379735047451988825661815760851302823963957251000318825294276131522829317122054039066959908312156624634660335320969628676069362049157913262352172514264627237484447083860576142576537332741975455137040783544181186621918964176879945387817401121595023121678969708771945856461397032724555679822472227306299202961688427492149905619612437160798239726245252398388241709481073592492697073880372668368602228153602902362583494002210016261673617816955238598779345391960168646691952286913299930249483205487958006233405616914080872762649230126517692148815841916045734602120622405800337368526496795429715003436813719841276050998088727603834993103819612602649717521654515252763791628784563315098412707187995193604281033427922292293292185331165284437517681248065379535058334605102647152542119270063207976100534550355888702411680930115079014022784773406666465501721904655223352936530827622988014986900496209828255920646096469735566333392991021239438699461924482431080723932137988068742579071909790438712304978926593508230758009640112236942549569488860041841603212758623205577147631369856061515042721132246724602579778048295191802879859774249270714188949981106375455802892623562231876713512724183749372742992376347908987528882488481539068260567521184512098732227559418556738156454627155237433103041256241309440477281827091994058763150034955371906777534539759196296338786289781900226733557873991719431592435573467996536425106160176390311675229241065412448008046467302771307049312594008880813059912896943984778945117018393936245730447822368261137633930005551576135131474305361691376304361182649099767794732279362409961051876778049573694325637011562852384469212296436096463441635620518686489169061102837110777038697004572017175151047773708241642148365770246443106179542100867272088974278106743797242918665776224109693556611397661060653227000565096022259807752657527105587797177110824537459794702041550064106763420178654057443118242388753350604315538809800218283512851313330410191977379927315922891293877718895211374449397623242451848698815948922007391832091078399433975003285913146777858821122179367511585613513767121199342381341193345160417838550941458342757718002735620758055224638285139141617092858903782925535400375301217151096053622787392429568513161550410602389492234800837926606518285186090150270604326969889310884525123483100536129146921975700412335936334579116660609245374005671094180046008487164709210199988325628868550692685451336172010285260151471256831359667915926662933933308655937801111539753966776553386317661232640680710938435435204544707546494990975777223185036458065370507162756179847406779814547702567140039004082565802102287516288236089068019284077687873961552440254428806850112593980337607483719993782157623100808345619925558054362985707338898357393944174833131455796446053855045691601952132756283132090750631052268452007976914267928135180757140681400380470198047315680786430816300696037259137514412436015764233180990115252510012262197432295115985573889166673730498919691000463606729259147272361950111178779095730673587898005872222261362853368436558515388520662350499699350452601808182370811844401736717742842594739656114715495705450225443161228501652628701095791627824554744392050978619793995503579320519342960732860005624539902254876375627300465733801345050432327440083441557666560732047133901866484453417413326292663494119783253423009895825405)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [20771406049994920456817099624204290,164169394184930181818572790192342714371,2079987119258970392887600760843,3801394362704545804,20284628258196744309849920029575183,149815069396950325314560877586387542300908100077584,20284608451149031329361088131975186,170159114992455022814199949761973110805,526602640740359690805859771392243193541454251710751752061012723735,1116224536433491289315169979099391248484377,30256047264913667409948,74910344995293083626122505480202884805141963130909,309512757039468324411426846,229723062540843293210855457,26418584129381019338787,261155133526670056931215396,170160656782403490482611189653387397160,309521907741384206396114985,229719371822828707705014317,2436488465935465547409900455984,309521906732505310017308723,309521021180690185688598582,35126222004113118545975,287749434874240527056586814,112547044731221815246252158648963296593791482251327,25238154653643356686401,32025709556336937322562,267202861029015902468360259,19960188889174779182181084745189446,297422908439403283810568264,5027118215986538825986550646079034701700189248890904430667,309521907741423790693763151,3289450858790568961369894510742431687024575525346989676729242183714897,32616077505669112645714,2337497997032980166934332328019,36896550735918774503510,163514516952075234504828303810550351962,302266285869509287284688987,10884048717306301521517017722195604377315330143,255111390304446878120167522,295010370038993982719674467,27156453775780901242987,37782931336518767954031,36454459654795522099312,302261710950928804413720692,2416744287382799546939723794552,1361287664152759255295745901274572127029375,2436495720376169354037059405956,154208622293269348842152407516241119375,1339505603281723144106538220267489070991514,490433462782107,490433462651036,420058275629213,525617834215582,525617834346655,30587745598771291688005364313901219,3070233959825105641224507443367,2074486931181494086933956168449854626547893,3603242577510582454,268414002007379775994022071,265995560072326953523890360,3525793483219698923553519978682,22876683146655525816507,2436561008569111050928561932476,2436561006207351190410150889661,2436561001483687657650998888638,3733733552221550857218802993345,2436561001483687662049045399747,2416681425305836516741895047365,2476177507677305794711426582727,6130640734375816887232296913329419763787886619539616483532,17710874126709763066067,102286084308,3773381488715303467134850058453,696981374102783336587683127520878750484694,19797969277204364354459691942299863,3763492480381408725489834445018,2476167837747353129880640702683,2416744280889203348413743515870,295009779274642124650596575,420029012855010,3367337155829680722554127010020,85080734143377154059456550792464058599,3525939765605271714498201569514,85080409565402373894641550811883784429,229722176664830570510567662,2416686261895963906239368546543,116243089648,14274186590751499795348280106619195706655295731,149923184250695428865378552,3109852876785534289533557623033,25963356212765635972201867777984764,696981374102832845722641212280020828735743,25237938357724262516992,1862014162187443454571139713285,2270080311458842887,3733781919438559598892255463690,2436546501459059388247142779147,2198847496917679060544667863309,255107700018984580598352142,2436534406887480372791229106448,4100204916478988746560422627601,3367348040441701879324831828243,295012141214655422101899541,78433863403456934176259075675624458536,115168037161,31141526850896518727978,302263924560206647998695724,2436546492603901612944639772974,2436457025451485512928756681010,30830530399284500837703066202327347,5709682307679990185418325197441509926351194443,1197937503601701899850571788709811372968270,32470161110855148259664,19959772941321579456597678852163921,2436495720376169358435105392978,17120235596810344966567393003063636,166168915966497547089565319849223997781,268414001088504703246747992,36159041533649530734938,10385792185695836269889766020139360,252563705030938630862823896467777964385,297429992853889079034759522,455773889440793453876889956,3060342538067312797528396548456,2436561007091750057628170209641,255111390070404836789864813,302266286427966640489875823,1257216602299516447993641734934526008560662935718414709,921981742036880834194885165482206610022229408094964089,37782823236945384196474,59861433933177877938503104520613256460077342090579264932891008,3060328028448395935792596404609,28883389355890008650011861385890178,1393960088856733132930042154643655560022404,35422054482813641804165,37783021606457233394055,37782823377703542737289,2535603459658580587915314547087,37783453952021460961681,111412496786,298640689741153552856926611,19797969284462345914264404980550036,111411972501,9367552682791911999917665890822899741418321466092162730393,302266285995750819978627482,3535696996449567440354935982491,25962128096456232308585561372674461,631625224633337783837866845523132459665824,401544294384055803464640143296183391242827910435866724361298692513,642530211029607760399231307950915949742499,28188912916191250205092,3070196483567473495281719101863,24015403058947364315243420790770089,24989077512599129068293972283935146,2436553755899925141927996180907,41181416713752341251575202931933969962695458137213203695421868,3603317360408906157,696978715322273215515362268381656463919535,1328595298188538749766103072198950656952754,2416739460830457217862635637171,2416674169685748170642470750644,29731468214939527833413868736996331228824327824917798832654775,7601791533623183682498748890676689189914083065231754185146,19797553278573622883063954887297467,24989077562165678022353925388421564,3070293205454354057680053291453,2416744297419719823872677398974,19797929541008758921864254892296641,2416681425306701300229326784962,37782931477288739359172,3733769819996553682239638686149,80427705803212490794168719457880066503,10201218300473376920909326763647431034658673347777375390154,1238086332150018865164924668367,229723651539590572028873168,3060342538067312797524101581265,3525804365470518820070296275411,28272316735435606762026847071351377101419894995532136298687122186517268968,297429992853818712708565481,9367540713824520818099693546549743730491072566711944956396,3050435390384140055417203771888,309521316905196859664517617,91351301642396645926135422827269756965287271123448,19797929663118384279347273222736377,2297839179764705720685615663610,459410555597603895490005499,327634983559203474921245183]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 49202650496610559685221503700937160292467627057023460623330273831244450890853204574873207280745564377562015297987358681555670756879221133186590026565876141079045453883290388354263975282774186419998384753518731789725474554650143665481250346830547588360025471878196368223574645327562921110102803803211226365356742616661760946572721946407989812411510598178277404930087921360039086904138419135550235493012215727045070211119216709330021572795750570135736848749101739917069206942011000575098132325967780458512291107670778445132842397042840642917330665339363978891369451408819989682024311719884387488800915628438407086565449334695583146724801183823072290346955132634587901465852925265417007865185237115823552698002044195471454006699522985571402649286095668402867729265430537807180084554589270126687603743473570637725573468542022279887028287012664468547588645020018923246217801140488322581825813606702312517599438210282098450894776223602517960347308605072641977752947317182652415010914659860789497389524248108203384042533863793547133006517046885007932539984226311391510405196248359790087705935321009277645483069333364392808351888947490208242021107647983169000333098349252442269356869309677044530548670412799599955951378552577897403765066316041018757837645962686543466457359650290472821373970773102147694897712469916279981369133474173718011630791075635760656438660720204839870395474982454449693829437441317670243617770013462017510451193588563942544151362180151255725826504570630332353781767721159975075760102155264242385489129445769882230919651458168488414534443570658470937563278339683605006536100806560020181021730553486930398192214784432055293843948034164322536464149176546957688032986380745578113415119899545057767360815312496432388442170453439824352896149911034897242365785118348862124777701243016094257501089653630362098492259156803840099846818716888525238414839528273034669621585287083139309020242041316149652833737939438579458842741490276598373911003936085496759662797304763039565813445330273641284226248431967779012050465426117711391721662500851765288955038688210229794490266362471845493192171500124568805009509347000337068387371900983984567798262859638285660589540825769714385339140794309306229381232014192616702247103685856027032932293316975575785371791737544689996493637417623793243290449718444146748000955404747416179746657056580185389315686420879260751488376151312383401952692996838358882828523396566835382601851832521031004762033248799895535230812344143577336762784503806953971671538259271419225771481265954923159895765172439526178774160285341283964149079620946966466722772013090946550263104973704632441897433411422230859668281409515297848686050108010199045347554410865551814369449719796325533384504565580552593907907223665786845750890270333324856002339571310356255437108530389736887883514358026556623059289573951115427626934944137324239055103614507871897829389199098009745527256370678345847220901222357546436310524710767322210099102437920867288958757825174100061774777005107721241655518343291819036477624866313684544246254826292111516184997976482605990358876036519216155612157157084128687306963034029547709065478636237837188889890873303042901400210000747696350075649357855754401607500497799293943442723792727119392816380210787091915357894155778183410039740489064664596385174201948902807554787371900365789271317766549880388340405179627914565056971546675472498891272983389939814132738534532676989460820431882025758730027704807252792962905175957982223309189247647353568)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [131780146290430573385042432,2535528505667360333466458343937,30506398122813768730704140727699971,309516889110017669915691524,2436554958774456262798872365573,658573108171346344691575324174526254298072066079115794,10304702164986902995967419068762645,401544294285958118954904850168669475601480036528916604381171730966,1822462948467096125061457398297,163505185884777625321891858855469140529,19960258221071419885235932112898610,5397422868256738620907394854782036657358719541,3050435385071477768792365124150,1239275203828679883992106739692511242123570400292063804,2476169040031660489190756141629,3060328026086924428792954505790,297422908222984191496276545,309521316905056104458373698,29731468211940891001455741567884240888219221857001598924638788,696978715322273208257674667461449457388103,41523669719627984701112275387447814159955227010143254926169234376290650701,37782246776193080773212,3070244840157428127491185920605,37782354875779351005832,2030367959949299696257654246045,41181416695787927787272881794146321091112579045231267765078708,152732541553180992604643271181354560912524445436602,18644539197215511189876718700101850959715125956,22640222056100149116442319212866290508406839593169542504329259864719772374,4659163627484135618354418036256620144371101229330077633269,9143997068253706168989224262310274882979416842,2476167837745191388865363331851,162184964269351427125026186014701701903,661562243280060109304985046344798062985823710694263572,2416744296534186267269580081941,74907668584625424964680361210530468616429274188572,237941385572923511346893051401599699741,83086567334034467470168429595183434530,295005056259517751550954276,253892933046530587659153431943856245541,363697688584700287657499764548106314441508906713736819236718693201,85080734143412217483360249268320095059,37782354875778276871024,37781201910293204061041,31141076592100663511923,37781201910293204061044,3773387528916660481254734646137,20771623922597571179288045741722497,41523669719627984725620229592476669474307751035550831575978531280487631797,30255560931103988304823,363697688584682323244035462240261050159213603305868348544397528012,2535523661403207357678619347920,1519343299630076288075602462955068472580022214481438416155014449994943992056040417,1904733750486757403581765971478268736421434596827261324304801422037749636845587426,363697688584682323244035462226968607922275738441128350516664650745,309512165698576534438824956,27167835075916472533467589965726227641985179039176822270474577485184584703]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 155649202133395700053115488926728700707034595620474352495031376697716515997331356244838662520819590060922150378539906536718201636417866087881600883075934166799705875127944277644316334581800075048866558669287849068798725767661180061198450572036300121067032405991009143127807976027261887104748392469568596136574239749419617947733016760532690574807229947060914786232185913988061590914903079705322746341716257403717988670349975298347402649862930406521003575250852206071165156920606478438896480006192740179197095779416285054906722089457318645661238310159463349067193908511812485639539797120591807914171268112519405415454409628370365938425337182393642622441610199128651818751452876317561172110300478293027074094380565997772224137877364308948264429541833424499900921037955228612508497163319862985370340863818439042780105393434116123982891193713157418814702224653433008695249447042980049205300134800372217673265744350980465708771406163339960799464367054923200123011359918202912506738994452971822799978701136314836835570875196618303506701985856522810768430280814924463926094044163197379349969098744459741080735901971914283970961933255118612240904205335297033651874402134227083437626404674937630680555960791820232777119279783093010081786228579269797780377670905326723824231186851546160992689570814644444768928810773427018438687219888957492328062129758408629377557122537947771999809540990126255651229247654477487690817132688533242324564792273378571277465264702182165752985443127480537592008083631039201849885183977887054125469089973136544898365091949797735856877600998698265602722558099779178623028164604877610144304509722569913063687484432504218009718511783685394751597306741766375252961902044146884245503568404692655750010179646855040806188407296051242410388161188561512051770447176637889847360639607408365689643929299119588349551785862283212375902711068466084054914826904924553993989283517196413127360142809830378718599023518435693035659490585940763041885490395544951619236035578453863875410984315620744278427729516467230228139082255242507098683855166875427735740136012688183980783532133992829598115183635810200460350701731896802185690595154753740033368513648752955863813446953172973479576500924267265418411525000236949010623824940018369388459520527941918053084597982963779161030406409578827971607677536405192223229529621017380757299117222486081045488494689977534874851816253087994657753174657006919440127368720363689843526295675329235383931723773718906739978870090895600147485685615123327678367661435668901122145233458687986031203242974918087855990081176920899306258015493854340432214655363150735667951808868881596269203750649546616000189978283519071913981385783011782358685223299804735854824900406799169361443443178979872468451663516997168634483608066404452554089951719564485350019978890055328424894054346278403732574928784366863815824301780428459729580353373313960318118809155150959235432163053054374299642801874856748145596035007628162618369221890907600525098543025352204575084410487542749349337)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [401544294285868316621334391518032323445427696400311746101597097038,41181416713752341251575202931852840321861966564432847982840916,2476175089826243219730703010927,74908560619878547457374550880250891386128524299387,85080734143412213646149181190763695229,14929319335589664616330482062478567,19959772941321579456357981559213292,1881891328335020603547405012206,1881891320659878027793502325999,16632813946822213818204567008202014,295012731510395413407616319,5419517883430157948196462724014648913178976452960523832704,363697688584700287657499764548107937054086657917943916626300554650,2416720115656322377513605680539,44396690501062046833190889227063759087098255214030819833990565,5651700271830118459445164499096790167894846974196937274458205691383360957369649377757221337008517075979488732,943036711749478461172555828087090081959197546575402353107746903123848926212877510886337681301365467139583]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 45600968518671487344531155504910967378913750760000360151816104711004546607020932561988997291881636765135718089714466115189402334990086812328317519578808438447213313031930339258414688798926216112431818740514059931868643570663212530015430168412868899896515796647565882622982611182899667605862986434492666324462534988779177443745513908947872088793972390101134938719685541125445428029677651015051677952592096062512951877507244991615828301476622333945389619282005415556477191727784048736218086426122280171685092690121318350964929083185419106613347362722813941956903770810982083661078537605297287344925642465524466615653868560724344196115214259958153082020201794837809025351292215099923131577952457947763441515035796101047550710926816190680128597068584775194729761019883225918383032221598393612757193382920732322687851900713127290067759278455061400883401840561252942279070174075925280928959962806586412720540495985064763739831798009785479577916925947332489110005042599589214082862529390552855655771128573732599580370265916382611261742548755956986545159914150456622692229378448586285649105193377967944917620916675049137317090071141114271722617227534100969009078591307558489367877221394376234516543995858690920068985445359079689019838391121009045194144558739185810811880381226997545561091713388419844705317056489647142567123420802821807817156731645746286684686452520844602194030070901262107455392284820433649556913449510196929931725072896395407463046139517127548203638754042517673223085472533687482505349562260947299479630160014231747877538338343272382847551825624856733987638981259050013577577295442063737969004473246204986079239877541616392473136330292886757121341354693334639914375067897142555524324933374731864130344620040664997174701659164437722466329443465238007455377850549276262810693165291876916997461806816635999292486780841277794141814306540996702905166290643285148153585943181375165941590413650313198821363692894420231329932000281460375046597845309414847727707227385697264483797828780293531229065308165752866319259894106560144748737391956772429649384404098561538515461893372585173877630230457754361906672648126387638958089662069447631709911667951049041686912861840602158661162592203530938378908135952780425152017103177547820004837019907935876623373495485051037102196658318985996511082811206389951316101781453374924246979813333665252322783763691177441033834300703875635112588565145496985825765461609055362067127353794407261837039220902613017984802687496108396384734343320858314840404913403285656877509775038476294451485738698414159862584139029203596840737864335208536552647706016047761667494289124788380269968814476277504528332358173438866308008390518043312307107310757143359911898880817713583504206468910988367059106382841785924779500575935796858536417832757614884343918808498260666967596619377507493392330870856711855101451860)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2535603468218860605868668309035,5709671415985549354707040990286425612628938330,11463263677204340705106874959490401371073171036,2535530923518062800807100436087,3525804365470518820072444055186,1881891328040485209912439623319,309513052097268525870042802,1393932835706833289449406369104089433558712,661562241629657952660701016115069447409543018137440055,309521317013296446472277816,67237015188385272128125764976655795277032852344641,661562241629657952660701016115069447409485843264229203,19797454213142905830286745475501915,229723062540966451398528861,222464192907110905883676511,337365397455194812595494699325851481429956480020129315010420592480,2426592200061886076538619449186,28883785507585421141353158126358372,5419517883430425638817247220100556529186798729982473326471,19797820699010436180724915870388107,2476177507087226236305579134860,37781201901493889814413,2426629668201419634768034287510,45677368190949369993752153367073519962155180806041,1552342774254638781289449851991515280839882551526646730846279753076897675296047942057373650943]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 47353315372155140975717414700255988291559686421584435055654197292128851933083355538757655505848060711260814980782089699006316900386606692544860535116037312244244588829233169826371428013878130653235304496353541261579894354891787230780658796622280554469853637752773938626127689655473226820608969419693377689275311191347003745410840510919800302176384352544405929347371629903055792291864241273032043986948777536745440105521795804867918467168796876348041920905833467327780014076353484990777517298391634775589548205472111275826267622919951587847714400319422239737208804139900736380849271163788532392910152214356756433948434049003162285653332246778188299799965275184289823883385222677839450374185040809083889529583003849184130907031458623117956713478694495293526553422219100942183877207646974771615473539865146717215032451162536603586129924484113164934447972726889134931576202461410091359799513140401659557544802482696913302388055878384899336401877545620501193386983061879299137019912852702828470545069934775892121120148952499696863355901256360619527573562347256785069220878954138199711395048548099793979756100548413280819217427976591018727672139243269077529863502979541057519427853219530567961341764979713995821182329409834189732348447596662413346708025113131843660414341351229286928416826582809965956345032774355796821053331659489487252751808802001787482316182598473055217899066524597602646030655043355120803003098000248808980168354595388508508250893213359350381015707982017964677566384155519123946902158720585709141769538720327193022009869678981782177629698310055163733594607059684401164533530625761599667826155689010367420240881862706715271046379099364498873872633501338378397122316401204867521681679880231029873270127091911693120364980739815694518179153275218327690095184816995399381287857980663304434079039750910519431432893721379026506560276895129063793527293255880002287060985727971039574473772415686701428158831569563040478262129379792560853012394799469752261293452354160901484558050782694436706804422614201280150787161023761597341209099542305371502749245906451865299886201289563779226307988363638968838027302506426101180225535329322393199852462713518017426531649938222697526322351994595692925094342382519686484280310567975886281535448471501987035470964639109759118065060825971132200438948577941293752937658643425380741913297540969215651128897531848411607150695952831244908222425233429668397066348889695289220433667658457756054490039491600601274660630477769607295676850453941573808506343641674852221195446565581595057746101301683585994298326620440744677969241000778047980381114578788493677669412783402170133189539690027165210176953586819875461583383751046630452467083650452448764097225435588460766476911765634950502169593147144779663290862685099809910572538791939226440527236290495453548363028171146490124556148620408711630470155737981)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [41523669719627984725620230323227488139760913879614248857919400661471744078,1393922861709602211814303167871899021365328,30911660032862813945169569738182753,2367171069615529478855508906102,170156112561909234543367636710230610045,80757109573932855549401979506234063404478252372127,3763624253738522702411986784416,162183666086198067599822312576006279332,1808408306375169316865128781563040425943198559015692083691104588684070054808801454,5027028405247549778719835825999579837521588534328853188914,5027028405247549778719834203387002086169825450369324208504,84416120135575130884025257987127824783,5027028407440471344186426139142192422397492815148029497792,101962434907033225482850583415577335689735317090365924164808943910389342474370298822808063]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1003355544282529092306807596585308031178819742024851384769602577484935180849568957217853928919378341524795017506538640239205606776404329887727306766336777682042605672159715442557903733208073261238997276416885097876610492126127675609636515205438724255821276245434161222579034493848853324733462845663681097626857536061877667677174991529721418724350239091666632841603745657962901471273261567649011049925739612892490336961557638298747699179543430243558489594564438241352870631407341591607293837402132259265423234565065585260364011069227461600683633275743883085000946674091713612768896586897783095603993720070035505105173891816629644942915922830784342023974848892804251789575842097790055155240407604796402251334221166066100015584788681905837862119495396313560286180457269355666848814783791306446432759712697151953524765244060039894128685235660752398420121986649493020012285322854763789427588070408297649282215463314021369113626701504947537253997982099599299857934285943562292622745973373878049905103144612102994210846428140501468427219556442722503935427626188691434900617625961509802681067880997410333777175521954596354391532185144472131283871582861454617059318671769634388043997237937306752993910894925732874289904346266055680971524433141564076924515400684121447571126959885342141912353044985949512279171239907250612096318378191852478619939615854096444972572340232685790250107651276943359118904954746271608107918230582952020811093985657092267296817877450832510526216334293226011070227329887716665908152999378878854537519976000966446425728266141862028035994248509035172018272184106538770769618561800349224281105916050831142913959059024437100363534432980976770088389327745702492158186299992519562727169124560426387752487998351777371595125447562454401628961985975100633474429472853222095838193071172600686731758578738685429378995521856198426667630361698282015764338673439728558063594816852443518423637648594991878962800790325416074254104172517366095578814073157603508613637175738105797574373511249014417686193294589534109713300480856807861489584753365240799982339264722963004259369521459572320820876382921890248727577661375881072619601038597623682794590057206465943750376435213066944374971920583326725460653289801584767533354663947064580154581269491099065987472196011292844745366210879600610099970869407793807728346878485963835483994151448892752548422365731968520064761571784084399597379248734894407216117717017425426268458509124795459625466658723254117648582423478131390188742609065795335050035533839143499894840615564073173887186202360810481454522649126303486427076853288723914783609786052803040121868763252987602413330028956318665805922379418153177985094019946400030998484131508514991649717719477914979759933645092674571492941139762490863717533828824057981193305765012162858039225131071931637967821345)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2416681425305836529936034583049,2535530924109403459470811222551,309513050025372972871340569,114094821914,381782168697245878993182965440528141681068449965795550505236451887,613650928374945041347636011155639903096902520797057646,1881884064154129832964378743488,84416120135572709342965149794418217691,613650928642635662132132097063255910937193941256033025,19797969284458065981307768846701335,137392305316247615877633214547828922823373548704549,265987146843692323823244180,6277850093651942406001594549551224968597737705475480540067,5027028405247549778719835825999579837521642584121451402183,2535598631481681683525235725256,5983476242468805048078980813601610080122181979357737571275,613650928374945041347636011155639903096854142016869330,309513051142384443018302419,401547308079261194919686865825384404204716550889894815695639991261,112912152890954991997721493599831182244136678609888,5983509188005293492537765089278259286368422034629639197666,8544942319200340792869178104928183561977010416337025099105926393977072206372896792329654266254335]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 36331468556114125521323067973316915946567514345510762960076519305820277058439135671416249691828599736099622397016495358016416001746379508047336803515955201132818656656254599003463600705378345292869058177905696255080273969046330796855181349256455726962085586428132956905556534620768337090878841770677393180579892269756716366119669207677532091991615554410926562760410855499545525497526664582219534654216749359817465255441143006147326043056078976628593737852282023939758477221666971322356707238161412128604336540995980233255690739122163907741246057440392233545115255466025589846083587979230720996154297024737818545144084122963640763884233324718441171241025923497719074988594866491454877615793349308746921335795546090117454444824002505408044826370390972377470159939890256721570352342450090188385465323747320924765553747175534225210991928779280698706563356410453714675550357471137141843627467025472569628567550217218086013837409386442646490600367880843204981166719028277258250125488489971006778401193971963282009327585291097755832243224152326735061642170801969144383538598807050745013477093803636932987875259846417067725833119979470210017595531311627169806234930140820203097049814017779258453286620435053534042517726403921652700109714025455831779580142695090261977045059866220744795972284368269028331540479929872036013366643545791764875961544035321837585949598102598564222419636260379536463093298718907833233325299380228970189842341798633128049018825726512297176506627208591825420739746902405012729185684935995440409555255867161743893879340659614407077219587583445411610957731952286066484738574171428073721085107029132631972221814566529870131620473785978072427554014948087416786019658893301399110793269976853242715652962550821259229848137879203290600448274504514072406275992722915850032849239692250608862228067263224016254256384021703181926057433356122134036460342389434084885223680620747018229645559406553391259774360107084354112303724604461267276989408878821591264065061870239525696866414558654260638889863475010481520517381961947923461119258042017183183086908226037601970496371521658421527181917958545450935553098713838019476746692380209995797605984819321998515611214558631407146131559810086721112786782177925279800251047834716948247230765801961610678367604357651852575890046316954134867208965322997198817901553665513917753589237020518858286901590250822854113434910334121097707035322740092965470602043894357734797028091255602918595773706801538824011791707772255417913058920451671778623793692895670497329973395000625197451017997878562942128189916644713602984810274127941305680882144852695371755451585028678321799747469715149474848460009542059671830676546053355037032604038293498442701333840332246955891651467565443769135243276788780468147122864378272883092206110538113193173236878553325612033433155483081145473504711364383394831670926631525315327512345490499893346856)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [208698694075220725545703741108014208060,295012731240249820347257940,163513380423963068159845985589371524197,696981373615856914605422396938591485219944,74908560592644658367631349018022449108502702904427,696978715322273223973710376501420252353680,285340733216375397418685690,285340734387447644272874749,19148892548545614436520215792866561,613650928642635662132132097087434722513431496238224645,296214868171344270060180748,303468423089032045108417807,309513052187263525489169727,309503605760807985791784309,51427044444694763244168170417768344881583710698508573454685616,613650928374945041347636209228464335634904556126393810,265994674538539427214022100,41181416695787928277905625003339078444134058317369808325105128,3451235222567183154253232078768233034930550060978167028341523666982386,5395012920553382287026440167050092986682755491897671996915,613650928374945047994019606803027274624446352954676724,3316386122889359762114534131104468695330533970484815040690077515961855]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 487465014862811484479959251367469671438254118350642832596555802294915585085589002778580885774505272737864806358297767764772060025712059471527448297382236987894376761302542903307600564424088104637803132094469677552488336980532894620390797713486558322776647273019176932636093932797093029948008113058549400949334458234543232590449772621906928596277720173124226372287852704979972406236629997581235973161631686002651243391044374008331464452407011568639240489207270858538606187237416789549045745228936861547916277743070765840846478273534444661427881946826723013363259913013016922420813880450383937975249898434047642875616981172698440766108233769744424395074559956745846558994362440377555460755333802527337015637103121596683147889586463176246431307553758633068685525805289503071467853816784767641491724836718992960210180924578693719858419740769062944128692807509461271823263576963496805673794617374178793327951447340580664938543596912343805973966138396507045356889552302172100322344512475163909138083373579728196050441586885777700077743796687050888308063456563259259439244493284905917125781740379839276917316484978070931625186606177887431220630385415624283801314528489339140731292153979590740609990908100296984345958137648325940681065374290698387313270264630040430206226211941351356455695928901432220602368836892497573970285844632276079297109208696589804688119856229262711589349649513810352774826902148770362575854552454921203372430400953749296481569536813386698339271831215023206534480123636598809765473561907295825517795292051359851805758098874280750528908917690581703323418901880521515976765398800576812095277692414235356774086934172655173805005912701280061616041573765842906135910595185820473396828680357462504951307228825877088411282405925790535922885743052729532972050493598037891308417621487560466424690449167535671924487902137939108799475246935736894605657608247270289346970720536799321389636348794595103118195810062585588448107931084651026777855319309623952351032137553522991813472797732214437922684262090550310077304853695877799858187734496276644018568404984067225086027452884464129409190304273655136818990698343223519888404613499419810732243932957086868854369731745613118152204357834928056569162658537990851421271800279808616068646800591607685031543478364983057513946234040267557196647711374915341532818743063016427695784585365652070757091826350556809923901880529302569218509323607265433103767286612085448603424927458751122881076784710683555259205699222618333538785700739730376982171616456769874960225501712324249718659753386211636274344809743775432531115898568025773330288880596205954531025816453094190138443610705757496529452922233989998609000055305066650291223423039685874859345362072795784109717088040956207063978851608445786384550529964720466170564338303005713019793169411918465132107513060036313130459300214807806163779291901748795799594814054999556337527180039225932294259012)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [130944373988995464714593727855463257642,20771069325467645534804701317191345,1116224536190102374071349934012024233055998,19797969284457771121734125011752703,247858868584808738869368576,21842098019137737742081,74908560510966256239221212655066274515054163318542,3773388746107648353987053836049,24351954234409974257473,19797711760283732440404917138118549,25151445760793682226557656587098017,151274563575138950844657458203246544995473918056358,3451284598551764662666973288942015404443956368610564695177890157090732,15543204033796510675371288364700373460922138483111679455791514528910461651594272233418,20284747107692889311801239791917005,9342841188540758779340081887869549637084069842963981227992,5027154127638459204061461035343807145839545318850673039348,39315798475918004440083240459404315811451046669153801002071318069349636094,310731423748865750737016831]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 120825935476049993038941275093568874431397595145539831936630739064809672481426095791327896477375206476897798812671807524781101688512570728102254225143925321091372579130249794319825191237508282354492377727498457330056094672623839493735157243459813190944659003857030890802510634480156198201935884994727983244627274623501116641182525165764031500788199052069016272422054996346854612723359995741534574616555619904438309087910338590681345437479352698102260765939013273193239582206803218232786335347493597742019124869401849985028468760320230460077636855296397896208884379186427602297755484887949606842140107058462139256416261941311316437407621188881936098794691700597025320167478486615313657911548876410838264523745377516877872719521049527205637686936715117874248994703391569265291024169310267125980558952385681294543233193923606492160956804400883144612318656416349927016056994626023784954599338858646768937148986277853383147408678374725585809108811456436312024952623038597401425807857345708671300784474209932701687769232892368006933582701527601789705884728646670006972886743640654950928229184733962971064773819010000418341514208821960668398460208699468691408915389551257727843517228269569291481794767898017493543988959576778111130389139340302093127839127907668138405313180301383741319732054321246902727049328060234582583249976779925695038028868552832404076728506118114252538172002359359018379158124201387610477639736182977061052775755041847093152700573995383054941984294329287323303373971705699283607976971697338526286758926335278850451743167133454681343626941450303392148180405251288667716562713166259895442877223839630286091895616875590259034263792505448413169317759722628797973754339752281629065112821070004068071285123118853605583935276054420805323702227395990953284663348615750497248971664116278018148724149271247831356951262326086617378796465615496189596479386693462104312413577709400859668958888617749847950160442077481975105846547510550303937374030552072768662682299532127965557666086707681278083124206598460409371693869086026008527813473835569407668944363675779161082377304833664953705381942691713162763666212823738275026276277220036339618684919010561167294009236913288625030947481551162263516516721980811516946451856735549314567758398802849933047531278859158078767382348847161524837292694968376952717578260053010479916157910671839824672967224468332532027138188828743537780956854121383320526565763824102737913111288234813377567183101670060244893655672413390714422719867367973544244105189717997197249904277713860609430545672256376707739266668955028038357543380035583833885189171455641921809384877783779891795379167337670133455198711751930414718280941804130181158898610187143887156692478397696641809126101562998102754172675452679835018741186421022260644659457676372488582757680524034709586033743855981968941490981627462791058937657248609263521175604)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [310729357082812224192436226,30255560946506814904325,4269863279803914247,262367159119726454313375752,32912684726672052443145,2347396681642831699346761472012,2416706810682445571816013748237,273247491424369858109921296,30255560946497151096849,20284588632025491111771883128477714,3525804363552057436403429169171,401544294285958125167223451018362431590148027996625238689980536911,49016637486078871942737408467043705751782231188134182551214160,3773383906862090605970598877277,3451278008698829580900016826906695896415312300411439996323974356064431,20852803151160957552055063096744118,9144111390498810576052629373712504707783383333,9144111400469318648392498364188549534637283622,9144111400469318648392498364188580320962861351,9144111400469318648392498364188575922916350248,9144111400469318648392498364188525345112906025,9144111405787772401694142848714134541871012138,9144111405787934660970972062077526119881300267,9144111405787447803912321907723013792306485548,9144111405787447734576799375365186735383173421,11463699256581336045315503575483748783332710702,9144111403793605740890962642099945013857147183,9144312865575113787059233261395497437578942768,9144312865575113787059233261395545816359164209,11463895297109465237785682204013438057925499186,9144312865575113787059233261395550214405675315,93912185672430343708464187524539211677586227648824,93912185672430343870723464353752575069164237936957,3080829397844285758,2666397092625668417,28041753415712228661570,27156814204506832853315,22138362966560944576836,37782318842579989977416,37783183533708445112649,613664448469412271322411653090039819007131008268818762,613664448469412271322411653090039819223327979906980171,37782246789375407642956,36306507351438231460173,89160743988575576821000827425067084838489505585486,37782823236932497725775,36159041238945516771664,37044484954483575249233,454574999821000794426857810,247858720470340619214149974,9220106824777874609042992346891233349858466685944536684887,454574999821002981101984088,7650831390930223016495978437095832370154202890727865473369,9220106824777562371380977180995586767610798113825720555866,9220106824777874609042992346762485167921147938883003930971,411052636774753270959331676,430395450176852902573922653,295012730393408147817814366,295005055845179983930513761,222468621837166408423987554,285340734279229311820650851,2436546492603901612944371341668,309508622806799680625989989,33503250836576921082215,2535523669077701467862737901928,3070244840157482172887079803242,309521316022434159706069356,613661890841541504371872144506165344499636456366463341,3050500671640475441447750490478,7552751676315609043502472969526914215869035424558994839919,25151445780136495286348530270591344,5027028407805846753520481340305622563087021428342337984881,2089872509375434045409077254514,3050435385071423718998961740147,1267796895158452968055236778356,2198847497360905413836845963637,2248328834404449144540293814646,5027028407440649831826416512735559282974454365359283427703,3050406367162404153156858861944,6032516112931232576659639934640865274317991134720047372665,84416120105892372283584253660419348858,337358165743579112572422938357625984933822292844466569957805578619,309519840967380629846645119,24989077512598686292373216516954496,85080409585209414523171599816181045633,158196469005401442247471547499281209730,85080409565404791746280773473163499907,526602640740359690805859771392243193541450624637784693033713588612,151278711404868149090034268351580638156993426708869,5575850609245694561698136528190170769770600838,748369230270485459867223744302907686009261301921929607,112546599326177628046681643148717228979767884732808,7307303946921127678039929751021711137560342171572425939338,1143498622293032326428185247381558152072130437067790731,1116224534972999337896754318178385895807373,1116224534972999337896754318160793709762959,9144111390498810576050211374517370243884439953,17039108837282381347396556389648739557519088018,613650928597952501308553833976702486087306551512291766,247858572608157648552614330,285336748269306508534405565,41181416716745497140144790825410206445269969095843579455003081,870825558235594,60212190480347674466763,4139818997736120915357194607052,4199240119621819168552352569805,4278468282136083506145896520142,4209121874843355889023790111184,111410469329,116242307538,104432130515,855432395446740,106578041301,890616767535575,899412860557785,31878135707108065434075,28041825482103433353692,27155408843908717107677,26270433493932590258654,613661890841465270486559784058022621749728361457834464,18595290918178687572449,280504144097781209816553957,9220106824777740804573130391019420869484415857973271648743,5027028406709720525520974761397769387726968975120365705705,372364058473490014717532651,459410555597559907776649709,5027028407440471344186426139152095942564165827581746764270,274453317326148218807146992,285340734099217268121164274,7724391176892722481788201148934619123202577223109422537204,736391125461021970114720691951677178613632226988546550,3629329615715440812424315691678273064006457557934309988855,9318342204298951022359174755979279530639095583774396570105,7059120419886824217007519836199419,41181416716745497050930919000811794407576663752244397161241085,10385831779219156290539107523156479]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 2384424207903710067065370108991738449451089852843302432407216143488431775030354191602983603886835253027489718467968096005690795873826577045465415714445602386996092821394483870830352012030373720745417067144664508236941462572263338014326005515612034937658305239259134693591358523477553946749466613522856103421178748625631952883161719337764288926923719638512353358169324607092818550741109944910349680892613601985776396210104319678616126052060080813217586020574339455006265763878717158388332064839636452970450417321784150189500691668512921496667130829915480922854431663178342050175661801762876041854217851931244458421488431805237989906988636208400457393317078353144023064839280966210630089349880547900019093353422110406232003717707849593712661771977040894463959430801993787774555657425442600033351851975750109787767168245563882395426394575789485894426736904975095011140311320536160026162061349292092634905258135597099588962895850283358975243227915261878641564800727246885053804561466497022385983210554953240360782675498859244889185500337079509984566423318490855393099560481830619391004660068675021692941390242629325930279695107946571449137698812481706536880793838848292750010265518518425135185192575243820681820395540701132433707389676249066202620994433239706384993167331912495103739918360132145453333924229346908700447856439285666944015863383657171705680734202693236930345868206101750226701530883716813749423505453781186615084852565592330430575508963389828543919296544906853423386157554955466394243563127568022951421698013675742444646029197570084975083389225424634149780713074122966326763070605160863315256506766250950140210216983546065111531463294238098546269454118872649497808467825504141343353978805997390846757959049971948633094498994579829158265455230795524738761327236246140966094074269946125478896910767797550242828426808211258096128475675298235493865999614938068810921141477416648581758527673318389040054771095781117979625363062401100366134904041049306960471400027437558924031109705753472276732253586108715751697047035799371258972498823455744142586603666470051861771001911129390951407997150201700194617983698563377156579478188063832920079038508090164905608196031151626904274706388509125510602096127739371011225275507968272050693186092723360945946502673437860167531951144772932639060523306101469635906586360699107143395309267084989271527840329015114509939843334308589935988149725960085302407424265737465228650408692756425496054727524331043716530437511514266273529665095286210923439422673339194804343369686538274629136449638302530086462208702568879487237345202201428438012678423681141758290626893669308522534410965463912835688959712640319812780923752894919025602970122592160787643583614411424602540486717430847324451185874308676242779157930847853896893613954009352648239321216503936106090960820468000966512869301759229585395572698565328098303281557158209092444811803137976688089694332851908926796793875846024276175989259428837919091205724917460169808253194877108798171038981683854029004543774688962528349441015343248262624262952104236719879130407564417504140786072361783848954503835216971885781407333895791321843922740287473693639570490045226035295934325203315021515158427777411418496643641086377719745360977912717854206676524773685801657580062935187520180038086321974649927513935358980611846011188325199101462027063097034840)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [15334650573902816555840999462164993,61873392419357440797960567285506326075143338932417219649264131,76334584130709843979652664748072385163812719161048011541240324,618750895852267514185790350838191943788159652374313966436340390406,41523669660385602278036162217210927147947906643317287938230885323067283975,2763638093570532798733550079331558047206614574760254552590062300453385,3733781919437893022165328910858,24297059160539975255038179022528189940938971335757889177049499891567352332,430396040382586855653431822,2238449495706314171993752951313,613650928642553983730003488854068227166708095708486169,2416732204176486666456368568858,297431763182829821968079388,2416744297419720054783005579809,921966757362701688425207089789629935968108562933930532,61872141732374546281097596760528073886735771937526597752379942,51428000892537101494854986948235735411548240357202689304484473,7552751676314806129561044065039509794567263829889022319295,2416732204176486666454756121316,20284588632025489760645815428963045,247848536822702047173958375,247858868008312798436285165,20284786733866947135600613030877950,19473351662945168397257016817310465,1140481351538145740030682645361366135895017697120508744,139213472980127156596399954022987095874661098609489,163510459935291870470231136093296450466,1116224534972999337897049484047385954671533,2476165418419596213107202808750,2337504041660600870256363592624,74908560510972902622618787218005408123660287269818,74908560510972902622618763039193687764320159456190,166173297293813483037523524167744805828,166173297402752206494636988358867737545,766326700665471688436378414731263243650254191109004250,6277796222337196130697635671823106939144870452147956669409,2763664425861809423785651045489570833705501558609358489509328266910715,404843138498767235664417780343788404838258827388770431932221021183]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1797370532978326051769097683611576842831037755448946200912759234275818177553870106077227739372655872901324668834419166394835570912955972105173831000946649856507272183666319752516205482367099216247032496316091981483622885406433474619540171322573509660225267775404075215780926834150088665864560207495899128163746558599247352189043094173192053132650967079109728577916407210319144888740153169186882789932434279631992191546533385258094044758811459680803779932475191488628766270557829992060680833651095643475141972103793971050847735326777503638574421740422631456483945956146415793334842456697708535519652538251324735203610047421060405718884537452112551230453045167285641849783141271197098309737206115948303478523196919742578731952160447531499428845435878100706288498291371927064568845700943337094269458440619188002877154019652878623230482441613754189336812580104557674886764015161004436864635102254536596516732210968286727004126013806183321015375416499223886222805272223841410812624894954385263360226587709886807329697988891371908077862587235420724597608308791031308284183303168014787131800920135360776413907176228905286268678508149445979567217117862612319717946432089978199278125331210348460738692010341888465799845800457291174082538248853979835318357663472494435276663297870545051921696776973847047964101718361673047982991603554991808878074743786932587596754855631953127853188349362767429328661349276045968203420977655381221138970648981103757900781001329713553147561771711384123505358282356689170865333969111679121147829714651074068807005665679998219536110741486439385745370142904276028864350444279519945168175210869294372364802357894698952198584940926423903723476099599410615402057858562178279878264744069774913703454584360574473535188188097125135489443514494995779917257271710890726690658310705972537817608200203150317379415917657495374104195235757724640171162740522078345503721555500312938561791895495784317591058867039878984087023251414868326948392664315675184699631271355032785842744700400959622062230911034896369541702666204114143498752931970180993721219790884503309624529712597280364279726707167437015001734263778532119398451206687209834062046883429668430744295698927061272167659954813145904547160089280233216248493390494153803085152712193644376909646384189858726789117948551231765589802963436860945192051349390076905906937786354867359384001826674012121973659629159572451596334107939639630520875118593370494885676648861844694249776320772955760192786784253179581927205114848569731284794492858365180604995274426535738045944873650961018140042044189774404500794649056287998206738467600046185031333012926028306536188404256982666647006977624043621367763092028971079472658973434490478058965747932259386374300300312397136152240598128168438701687729788172877648927183472273285567817719140732760588182551821156479186771554671787256207555709125248468963237653230148673927712910196512812396617174941066635974694506906152548973829418)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [295009779274642124652567578,46606500201750878208501405409712453758758196509234306254560294,93545248900568285575611881923215933879865117170742,5983557078490945557009106658357848970132791570584474410265,287754600791243497167215899,694486950515366861846248615440523042551051874103909683,1361288994192081153044988557048164598046055,5542117532546639846436109196246679116080155854178618367370,74908560625311766403367564023105112546101146082800,247845437481410105426992629,28382744616096569841162434136189181250197063529901390369474170924877929983]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 224919255856120079636383869976989371244842512795917269529521748142827362079992547520747786128053121013005270558738842951488610405924658177872713217569900623061774551607395831273494625108295923194343214239134456943847738974504215742834555124134096632927773684184079905922078063533653109172269191816439992873192370641765172559776166608176583876561474159065633152777183590955111720962001107966304562384761884786546727366934838463726768665857629597795513552837710573156027731687679047056319179106129769845828496307119968650458161793650374957903180566387246633099274390947326155410800750110456585915973374954376881828340268736314861663876076919546355624985700851477582023607224065929771318695177603078489650271293555473499123286111536992702326340369311977624305613561217707118814649948821821255231336146256249581342538481558801775510058103732783359230291045872574557789776564382022042571967616755066119923295261418720252674065689670115164126163765375194292065779819714818648487388841748978833216607386862745392005193654975749123089858155456953729928692571023166893305156269633470774770015049829794350621347511664205193343692054262961305646981489475705173678837829045382172681733168345288666846512416376956662123411164310235861292048688187780401655071182301914680082463450839528576697525836874666018182845040177891425962056576048913477216764676539031189733486101265700029787115116503317420801446320752142305075141395639628901215020554216057724101322564982543933204200987554204976872925253959360300960518060383173679733521922142269905749352372129730683624925775491131073060603433640004479307046575375734467635553912779621332455566129593951740357429120171513111206158018520150157663077875692418545552859625589406134062312146587380996958632301951708583005990081225269738219505914326707653128590309884137913281575957873444360134061608818153939374111401208634007103915126175883272302607042752243662244237397940373988626642122407743854469506341308006727303052546832736347695069253732483091128741952663156288033098223341180348422694901240522811574989540547744453325271045858370369966011930433658195310379502526954461904079480012515490755374476140956673842422167234155477091029903176019211821644093631502342298265351845078143270033472935629170187397051150117581955654765314477289940961000215748172560528308876864574197703952143322240951883962972340677800722453085433888962345403681871443031764050360383823845192725624694081023292426147941161189716686201645198222948302588935570619626456944440767111998617208197373383468626091573177100110498860764575596757712573585700264548540261427457428854299367982509331245473427774497138169491239065607717821664518129548510808799601738270412022566785795920108347124721940771858138628288559136853156473618203512140212155540351791533558308335694384210300545257774364)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [696981374102783328121069743014836098227884,43593221478928531896807777960309667989459735494113273102393013,33507749037381269220240975587794614,9144111404457002635747246278137947887378554782,3109912123005168592740819754912,5983539119558825947757774155731023158204182882406424829882,613650928687269819636417753438819831354707932213075941,6007996171122971567361767410507573742546843474549499944940,2416720115656322377513605685229,730414678998536768080819000676699746796266520883159030,209895801465898134813771024453690169980023136984031162451217848381229834887167]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 39543736128418689648555428640599396859223646060971354964211750957130725191622982879736666643884314960320447632068972128462598187269189811666538874966783514181717574268972564275250933216536441448750553841145309998569964638156881058507312274765625612757167937012462283577695202197371374251931036958398863839321199130567819454324496994721055796295843482441007421894395911425843947687853273042399612443448994236405193209709748215843614894767704907729240693545978860223332204956497222138063993630100148475718855971231052804633003300530333091094978662565880113884526282196873886902488924964307671560364289618253355872807407474193837291654062377352828719352073520885777656250338711889412230144283769987057194897273366227111695592058601809649630516650537658117754424572432312256002647648753076308034050681560314105438906208753602979101078665499701376891135863283117534469785973959608764720582488568431364056590352552974991614055997276929880692917184765236950668257477077833704925022468006560565441986913961856213335363858072300277257420854694518481277116164608105890752320208723896809190484972235364074294029440362999770129461229562830759575078137645440753648445383172961178116286910177227376690471283103790530234458054595645483666605746004252531770142288388086578115742914362489372784138612308575174290479019157553224450187717873057216142209474084001042168308705909247566283235599078078242948308306379494150704667323675537661994626544678551012969160954683837558590169674783900373609206326570875215658939705237875616910549543426494976055891858008095603230595563638008863827017833105299518656155033680134011651436311666974689574747980021356675511634448172481518456879028116275295009616790328898479524980410695917591079088224339197942106021509209782389387848821540152665812919615243955791371276314076542306392337525620109251094149981719359470217725176760740088885763657663505286017790559459437457004064857785989332671864588232195631468094368457468468413793248758079922755901448491662066016136143382301146500417227286195975263074097910914888585677193025979687165151084802971112159026899143896596185099364480628794150021157250037256920082916553151043428763360549296968362314506003746166677138092406449471623219202760222889449246623407806910020249058722360817969976056832411327908174168678868079517086075602191636850612320850455372256308616544423486518421044370917719017990001064064489912163902498115993119149650739151899033948258619357178385598021675493930656687038281943875540292835805795265891154444705917692785158273057459485956719355812225487931807885280267728747704732862639540268484195319147960563167413297440358174592101889713095739816089163483661188527562981310665797058773529129551514534613529575261742439714157647691714374361864858224353241986766492473414238210722206664861722211449004817924748)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2436495720376169118737812447491,309521316328595360207102294,33507749037381269130138197520114013,136257877804321208239385923345628193269,2139408239520904735064202043896,25714074064434744971344268510286985555396695446186553972285951]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 25984737065638300354465542689336014159351960470787371945071643926151513364568683846015983246047496873834281964859545273667789990477063852774386174383163931455634377815173713139515705684855257025293645474353241552161990970718658063653116568640951895479805128053983563945299309817081445669365761990512724144349530511270183342302118516509336376412282570416252577167766747036710327663349474420945229632596344481885755399372711740437880090760450827006294393642869766139105048153453274872412163009718875934288068903595635696280229073355618615498609595297877350691640351556085237713432978286228245099413028519687738768549395686692245412499236271904127637264203978747528847966897388881518946005057341760514645312100673268695307522289679954907689557633513404671729449324276003081333769737573911683325401620878915674589396392946045996565015060527512747992708158646652041205670115393422528909302829075327611992841372597022888123878224175268645806735192453767325201968542518756374761413973932017460650462194545293342229222930755978922452671216056105323318895923565999106817878898640785115249278638424746159413208235136118585358519135861181740842383712507568165499541068393891745770432901043987602414475443746124061045365449121208362331289304170545242880309454608448743597358154900802829231545993038272655709854808392958159842183173463481239581342194816293827925456147513020020503588511681156969265453746136673773371283033081471587219061485538261182317009924857207910295417867838908248872234083330451515001595919722413349799481211778493052286160711860936474182671728611358611116623867244264542183672672762969753931676373761822857387256813564615366306029845363479013090538376694564736238431253768340737678823597901061795712175888231146697956087042247495007421247047488921556500429133935150639408313605390691934876027373058008620125933090204814695372851017033399914147640942233513739283327432489232182661278280813626077582803144179748960089999876296003685276066020545683702429745145939139193456266719045400472984568173330834477274156044272796910893727968202234258089802688573208281479165659861601311751055416301424394801311218425962873195670223530674257340469602903402804682908793809409369828050305424555043874992020349047108463137351180285596227205961554224719507716684790079827353433070571159057936013521387218870897234115310288115957034017942633496998328626146477657936057614541628036734747888173301658023359741518476530130509513653280912219262753311946068704530764296916144779345479893907090061119706813210551740715324808579094418211957224460908285515042362747529266740716558279741807774215863972017498165354826866218899212518570341258922672894099447049476918544578240784867388372425402876201252913891319766758816047893358778742506740105550226329769327903184091929351696252821)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [5027028407440649750148014384107510413222230346546933457425,3451228643561079987976286157748926123121000275163683433534184974377626,2912011598217988165988518473306790505858518728115635805479450369254048,5027139161861692935622225013206740921514354044352737502007,7552751676315653644992870030773196078379923260428941976390,5027139161861693039072053052485513493187318401519452087155,5296918253680981339424877773220776002077758194837936333778,26947343229449345193013352861593189186669819595419114444209657230564189157,5027139161861692935622225013206740921514498159540813358075,13783254491451796574017773556630353690426500095]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 323231365529563286574357238894662776319923840110515404678064853121875903700058427118914669783970165011157826259693193172997087028515782246108773572402547397336260479077538930744659090141107170109553926392762231357386353213739491644985549264838312812510997236990132661356000288351329249941130555336777629789479068993612388432493372622599579841760374195908285034643891905409315408914702699027438518321956959991747208226593633752339187791680310582922312051796265900733014898511116981388401548626579058195512739165904869682084184582321072730568572191948451087224230041057622608261141830633936337180993613081673278976716272252163622709551371164353760457912948649531684789830337025337277206269101215770588208101456754459844618199928828445407111609553721010951748840383356580680462959071920607887081378959524326949618948050831486435557342425771901644081270361780433431284274255805350605097229633399161611744309354846764994925264842934108989257254094310469816761393288063642585283427954495568608051645987413867804040951807148628402560001532670489779811686913229940066459236843843116181193491925143852326505560564264961080595596735740471141005214704822536652966536791955180390977460225262300803349550933607200375946260080487874106509294915177733132325709510487905245600858371103513218068415924340353005632110688373441046338510113494621629365024872727299745371441217874997558449695191139713697660531099528578969986441770789312196451177626194222327410606044887668645593353426721292406694078622169148146545498137059486713042188066505274492165286770002376472616656543356150028038647678053439398071320352417787173620253195932974264464350862321160768706828474362385692041148068431975791586743588789162486957350903705184038422227112922765373345340679943498190184302477998598429211635900195836483642192920868867246964631967829259609563161165852691763858196966436422410257170109166002264472915999860224817839912465463140723592360191299137885249971889636969498473552439965116176935438470893036127145538229381938263735133531687805135478463318825494717519037464800861827242670223752772174540250268036411903635322571837661917732691090701711949453455935021444922904467505640074043784986341093856179721508430912518952109707288754039001336645874979600449488746946673952491903846280034958426398886724786216054360284055243769288745057006492691369320481804822450939075070405159550455109790536749656900620106515780333663667624630085203038021075049183038524994720632036929923035088867307674216838079900130132514677194237425714940335570164486197449570222614183585711507104543774998865059006654840981966534260150773271540453632402488057265196240407458680418806758835896293983161704529938696302819504812580611171370135056602313227099941489319353476939521090199881714777300843629638649839781578210904607769995881415516358029365329917312312975139413156)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [253892933046530587659153431943856251979,62073008987910939864152472242816527905383270016545929900778584,2030444125080164811460008371493,74908560625311766403367564022809838540132226885118,116933868942489916272028058666112341731410678375935]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1348422154474355202386779585107614802890601516463414919660217252492751809872701128602293607054155211335210215513979858889025372721225273490498467556377162790169877931387949939549155440060405138459483934423877270581112620434971388963441162245565084846169171200403958837278810320548946369968423835893370502777781881157767234753566743644765654382338578391892448431984993823437157380233464229005264636215002016118106652001027202928179430078346231537204855616508398327898091518402164477795883618564166442849892701919077179272605537668240189814612193816681697187594123054363318973573453662100595249753850853816757842206553477189554657836508454032298962303040126418042073040292005511919909229154784140134037043208899809420534156051162505266163465905420649102755680068477406219201396231709323611037576653465597565018533818315988819553145371032915018752842092522077249156554485918598613206507448308181227283686777213407483049185384093743501111816143114598086578479527770212189326719986219152625613134304665813407859858172604319787804548408268537631507751334783423022065516129349388266673939701533923259058645823690756315314850992399175509274909291636726965801417892185707738670619737882655783845096535499405311514396123014494750620072633095224624310689946253670193561397517828190185928569925030119328819342613181430183484813875119186285035457950498249517358759745625559856015414879572119779969577169681678414832055227657301684742087218305294512343875813866472903320121583579207518306882222111506288544186057739744734199672273354263628847114274612268588033806281384488838108313931411024105261558223258275894137445942455354146242001246300188468952529917970645102880095863918878795069493244202363408719093739073212659424304367270270621005552565563245167926427867593005062403560673788236145002790370568704147512702728208846332380074129047963531013685178706051799461474735058151083017700687154545627516013770823659301220695219284572208584438394149488287636871749454092192873676477458770880596770674486761912251216699723966306865277405611204007060450103328023470259889430593744879636428354821819722566027264522080387461539033246294449700950189016661351499291456429687690853826221970811655376639522801847006170117340353327353379978513160507679683578639363397392957425474451728425534281496625222676834117392802048333754789384933080114688927824059056687439252836025289935204047591833531628085213493519620293156737729026288524569899926688786446504595925048092911353631355707438456991933523093955944852963988315579867885218052848136816523156160644594822402442249745781854450440628371400166373622430691181387495503251537566345435523041492519172066662942836296798150945606938671759664614822864455957260721641473330784257462081698759470344163488824966923740398441297974311100852029310618981816204800216532533836)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [10618087030104005717689111415827050538953965968881645577729,287759176592580082392262146,493258264685290105437906507,628659276348086949955720663829570024879864260736959672305364952714,252563705030938630862013098992948078219,2436561009454392650077930546952,2436561009454392509322188580617,33588878675793662202545141379065619,25232525919089173987878873849227028,295012731132145826366580503,37781165881482762676077,74908560625311765592041439091621610378591965472658,74908560625311765592041439092064386279556523157501,516748292432791871460621725648286070080411700177672685593857845247]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1706710199983985332455216967706407114436696854013073965868382731095714086897435406285792391993042139894260805932631800177665579230486599438652240064479512584344769540783164701527666021925315707941326136575296328346060155465983670336241125466928431539589711627463079471949474784893970378721495561724123642626538544153882002060000239064899155895122729996492976641989536316375984780327894195119494665467361692838824979229222635941510070239287281603265684261155680589427479487782289183960463220126261512652706675276656760582636506178406758350419418991477252386643420939501732798870039295982957447377949945967237035451332813580039815421329191612729749840812233945543203660178149616515903844795029706745404379780176370989500730836934472153417312845031820728958981092306881948951069499712274278233673329756175810035711717411164097939482102352389696816097428183796685682006788029049255656863007425307783969012580464058062120706711350198463733243756439272163370014640137240946674016552310399924664962426250729698607155712940919366707603931523733543620292277813171795888535893028980713474611256891133005163299197674336046771312819030426103374148440250065862389147192655117958517137363624055091107995292874157699936075304637261806833205321281671127588925544239615252175739833479825330002993340655320294766343918343997915775623603978989059196117229126380976850560064765374109148584388072643317515822249965235755859411184259341307868621615832364925508558205471872704384428216805252336517367051457057388318866576179017181925538062685596868983257223354358365347769170278028009109816450364251751636792353910157296813290130421511558369088203526694676675588729472366845441429879053159674988452448738816183698387536067715795728049378305092303818982794547291936158877156577005448926032295609675929325063458666112959431979315540378850287929805313360848055779719585760412108952996070219825143151511899475521584059059868834880906665196731617329825715522984662796613029666973767718111596371648118482340915878827672802552423736089053093366119524795884097320738557633630864475584894983924360533684429503746512340822710891822209178810572272714140766823201597573344442886481534203609093518162226704036346933109574445523604835090359310224505876573177488853742790638301911869511354870676029897620543905935586996717060490496051184503957045781309787422736600037322144284903464447425576902933734039046705333574053230934805488582814420606365643802555859459461733180761277083271707244909863455461452984864336196211648077199783100158998196253138923880457617721335144373513401365293901693490484768469314292435879445063111423718053786981644218759233666809612831572807768570773294294697020915959434640268287516464419210475198011174867290862548379862233270531876211820895281584151311373992924990663544046678379045946006246208227995437697597740422185)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [9144111404457002635747245982863941918459357252,2763638093771498181882352507264121746642199196127529947197568004843604,41181416716746958775575701889036229507766562761747668153591920,2436553755899456908317124454649,6277850114116489151289872950026798522343093105543934306559,20771663611648464424212892707154207,74908560510966256239003324326343787407327435352391,2476169044754063022817587915120,19148833116551808365263345770195318,5027028406709051486838776146734570935860666763407273159092,2476167837894927300203686226357,766322678993558851909024084983415385432310336474507713,2436561009454086264556117322178,2436561009452933263878083340739,158196469005401442246895086746977790404,19960248361063874521864165578664392,49418371889370660024385832251027666227122679499988656569903607,15603867967993169026092150569675975381533178494180765458098422297708680443039878932991]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 84197789900436116988692488096174110780073942802182116525212798489974589723653412868803981074601911912658055777711059593316048214004100795164628538346935901108057073439498002977317898893329223052298495827020803609516400366471682699729192970606068446480756502901272890278924636713316443135229773835702127865736399494323745858711326358334175124817639189080525059144392430443734978445081921497592684964027156632031277938346667969405345563643526308949353507941329914234925645086492400348471070786609550921407653652298534161792441743908516990475918414782106095015450152357963723833362402533588036930594844218566413496877902733615886389544958804923599350199451199395157924085522015489320786201895152966275711916478731897114324255326008585903895052170266406347307388208226490410648678417533942558594494305857364144754673830018583718261529249709062102424270513424402614967628256802994226378587980218749407307746683547088783370880944400447133522863942670687052901209365096078961146711851740484638794719956724610297900526541405211669730478765870619461330542776042052552797844178504802676781844972547063097363219108269658969505763040475642211848098726255355518478071620804422939074458938815552906668514300640439507621924930735375888105701868808482521302613201344521497389194031781270422219516017518073011092524101115593006811995601818438729525215336788812916074210264692281932425209185146022253434855993669529701780494521145861169495652693793047670904091047358181803305248992168302106991735607619893856333903472742593648181217234094655792288848955733096016738320239430752015260184607364792097540574531649012753831261194071072606369626327172940988075252317597865153769191323120479864250271507024825454895406278320416619931623117190848020577618417355529168863190925813148757188839316614723994978964657868827699038523592594436767261470401169632193957705277983397907624391147861447377819280050625445577806736932260563198788038524638289574418822895175413106502105667571516690009451630275210936065993512269052660782720989504623550562947545815861242426490037552021256416823806112916404588923304524728214738687360249952355461197055023066511244945493074570230700918822508142031776630989616454847953811521200170833086129522888576622419118273786191589498503986153442331825719917375432210247657521890753942313248925918392984347198974563724278574039408013282394134803414200696990928169674446652660686739111020387111797223882667869577310682260772194889148744866336332861858636096740332267820135701947546325630264569158948818142786110214185379669248072730756622559988284579053132663639022026713528711378767234096189020402206139743055263583155705230032756265232873660866598386609819918612466418962566562854901558620879284010634501281567217350440502852231932798646372824735922094930009861100218189621513629921953271423256435418241151215492240)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2535603468217941781359764335148,170161142599512709235038012847466801814,163505510452893620888760570232463223460,247848389573074606466755241,9144111390498810576050210489055631511223462589,295009779743183609250081532,166173459780896679909233674677873634062,5027028403420672808281451453897966724728382714419239381812,14006229272341383121496802403646021176999373675,9144111403127774639962330109960134858179013533,9144111390499621902175141677283793051484875775]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1739258215969276994368009497287631647172907780273228948813152806899919871407338599500456909379592065047765370259790390721131545855043517942624913885087683131267465017869671830254810083947437235268298776043370778257101790171802343788444421641821950254784170049078502519947850072472509211111431861975785724627414667550768308926985453576771449346206970592176687216240716818035174505484914093599453349934327117569320098385474555621525882275606927757311571548393887592964547347718711408795848097069310480986335891498072354495662655729218507863151421100356780420015756622274651406589749437145683759381747352405888732641317940891448111395786962844609183369256918259106251748423453250559699784535961084816235827199726526442531087228512886956225798705245112496210790704621056096731083432057173552089580990177631884118320146270972999087217181022043911139429898545699836902361867365108033745661565042632174029503495944026955707624570210160308304612294780430538103572384346293387481940434062901703513478943589034094049381104228255604687326315630139270710521866953810385883507160605051883882253828233016328100977316732232140897794975482977333944558028939219520172053731668218464069427535728282520829839202138291041851241894688726210701846794557934362080223225611095961175836262424925056736051837860020727886997811899315079873632525711670853920919164780990949695097993044122112473682174258425478290744129390345235748895596407739032514844103026168624695845112537531994021372605859021310570386295336459189097639244747301075219103885949241673577194969502639968717727254636338843230989205194675787617336293847074483060845501237913452358709376091231755064013620975993665862992655601736834093774013450237074370977954737698210893558252059182846345224997089940019009711504168754480526600003591615159382929185514846993154931089486218974968868089628134107518340279025574575229494473295424215125421781840412896489368550407553688243699822341391409818865742671597330328018599246414226189760375172689180148592151738640059536244979363306561469058846133084507892094735241338538407611571052107924275592691847101727626270670705121379041407122597561113022138014197431956714432743411875496575057300372431565403131584276049045043310335442874946569141583281757317701829072323161895767562948231560023931574904432607194664238958091986680496842795264011858021464029795967190473821657681963686058169035463610606577516562689904926832121011678626235482233946404416207008322275954944611562941835249695275419349101054096551215280533968226677993034070941175620761159949513904940375801278078834023206501030827362506411559419165161892150109601414129305678723066706778057295512200303516529980607886233512161582249730616766915994628174552765553672632104376721074285336400281623101198578508956434750447507534596783135040455664692867661212568601868781058317167453409)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [1116224534972999337896754210065606559853633,9220106824777740804573130391019419656869139285036256521282,309521315283769035771767876,309503605760785995021446214,1137473942797032655976560757254335956509578364835523655,411425557702316602128040610572587194189967620345370786009229225039,41181416716745497050930919000811794407577401585978548524346452,16632804056600083839237239046696040,18421112516689625494037260256168221386678561964,1236219934611221810150358181034235354762361511324445921,1236264515272755527728561633639090366117269122737335536,559521772090454879173736283288559787577513908768014302768228101370,631630688097115623025456898603203865155551232999222523,2436561009452933263874862116145,2535603467923658741049421819318,74908560608987517873910842675318274205364322758080,74908560608987517873910842675318328248559851204063,27610166998227144668831864930233980723244029351172411676226761645708209647,68359796311234815902199267143849347695714408908884714603727565600278800670353852792376085430685068799]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 12088112034896204326318605850367272468102487691895869765558518224701033370580722417392747864759087790960903842828537638053665739964196618531152451408957057980918868842881044363022722393507213507035498686733929186260262387245214973418711073961931161540889857850697754907492929373019583533729287359185487436355971970932451550719842101956714209596590737240698589189860903746975315760077856100715684430353694475591766112553725332664676019844436039401424678762342629080257551445091906209991434240161240853505742087553759995390617586703879763448487074706813187703937432881928399719560087306796743134086720857907407467686137349125986655794376568263761341343964829481196032221602207071646362742285498397077212494139713981108334337515805331057125567590576478336970275568815488791081928563033748326543766206687529572566662375263393204011126683512362061553068647301050579112118202801217002189372708227337508905983007700122731680762903626867410524394012213181218373407024615667978059713044526022394953023960269447428729746572048017429977659272629172901575212098584154181217799222696791895522907902401670023410277155798351723478063680580015506778034230465036643463456147187733537047641491080583896755454499322191431496002031338679735268680703505813709358014055809120467836002466066474543500824070636368543675654341036366958102083737694527289112067852275977924794828716382436084032059435052518945461615684264851584610290875767675278077039713048670256601915434614520529218093948130355596223530571360202460204967781943210713282326659976735032829849523253961656778439373531807975206996150747061475856738194869103893281205754529903584720896563900867865085823112388879359077132117994051585538125213537317594498715211844125804726529212146568051747064505645011604829771135999694858385867751917559017668027074885364192527994658808721545197727514596693305238915503974915434016903679070567308032296680574862196614137007846792886070030122893940031700100917968335442090670699180773791664223696729900270164362495968028280173567960215639486370840164542778974103467717842825077406012487199067178098473760234705321547158213974758532232361714312266721526275444881330897563343822490881764568611929148179376389130120190322126912138718538606963121046335535286249630678901577100399526207158966761109762217493798234157993821487286780601105244060834757081208245578658213131537481960141543274824450641651452887929072873317343083457388332385270910182175019747737192981906953835816595827376095105000930848425288302124585280333535336530483365719665718960424638127937072207004039578255406003796590725998392001772485222963895323186049762541249500637485546440613436989312230803340362100338169456712698087608673717923825931399994157422753614138358078504700493878581413683484772750695099673025616747907257513621025309876950752787294311074611953395142954674395269650130719035660971807229147673031960358)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [9144111402464296615467632162514404781176319528,60265203688112633002280972862350543518956806289266949860814552,613650928642652004991638376556916601089329742302080794,6032516112932570811957592333770333190178879647556232310618,27610301848982572505822244321947529992242202874659963026469722355674312632,613650928642652004991638376556916601089279164498472918,694486950515481212674704077533997144310772570887483374,697480105868718565637981153096395724489909678120038394,25732474078174590308032096864114082086003470715953267164068221688182763519]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 216444983581983084842651565524865584626728076974548912997266987221052497482028473703093320233474342987213281943592132784791842806298662053935073027204698426646849941910513443458359914997426211191527018811992534649705494878974811680026075329015179590814196718851380640267092674168726400961235561692083079810114201250607259099969192435450321393805725536876641887667573879598024331182337705517615731434178625261188786036967513881475065353814236862268012218784829220267007900017626953371810126817117951754212052802013919321590671344881341531278296128144417679020708152193111332746613988756606286752979522716318384326411091978590279437667843561878106753752503336618903204398899691988575153851159753892466750678842871970600544518434299919880131700699935643434029486893537578496159127378104578111705913524654284071330870309849408376893768116724859138244121349407170453151741073970001822370072489657935675250792881330641579058065279108290008728837552896729836359423868543476692654225764510445083757607497163911093654523063422220627935526897279339826032229419561601838951998777205441461033466639712918983887897447687133215253045621819724137940585631706369165814175158226346533539245620242741624010889507357032186324848337081759397533611425852283328457944485806142712970114771175718440551074219721873934340144002985526651671782067407400427493337286951865982921142129043978555935315135696152712488234434021695226073943256612890358002208303862637503389384190330589320282153122279314593020085365252660175310365491032384634625675355522991235021905792593377543768511725884143250101598979430862134982395274609507796822508288848798265684772318735982806283424953628950655382038077735663395149449298164050368292958346345786562285337984437572567243270605883848337637393281245417464760773165889865975918363214687124558773141302039311239716522899870324057640195708928564216103977171333604244738119053363414597602018363981213430991192684116533933250332058783330065038011074063615737444343654391518872893058781695681189793388303278196324787312222349527002620221540666806013278829857769018840726555090081430349622794440239693106152404587240210389400351605282902871593593720222020764376028801406727170954234517975931212730910214662041729559022683265409284867350570070403813300567739186396014134474641173797270709782986891459810393286437511152198509050321493259880679923710302646474901295857018080728580454755278813771585450653758570705939275629869216107517718653239257557784638698353218205223901631603633251005342209300881687008543694603102875917985759292262563765352795397269737040405800707840745440824609963210252832533109662344968107132195075245182422760863502946410932531109703279393797368150068733326212754566068529386912653737074644980870516340188646728949848409798042603188139380082940716225407426655437516)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2436561009452933263878620213266,1116224536433629957942826191713181493031054,921966757362701688425207089789629935968108562933772433,679634563590371847386413797721251031491216549013773255189097017521,6277715386315011107386739998170609390411828024277164028092,49217504633839017615215285107025980799716505473750982321959129,76535451386241852522436092662131976459160064932164506196308197,135406923749274460909170919,508502089628966420828638689944055914794682269303417915018912395541,6007996171122926954982334607791257421987967684973222097189,93545248900582244903644974299813983401938581909882,383443743272533802595032471471689606702711934413732249346899898794,766336931176933014061888588849994107101222520858014180,6277832140201435251194991319859123919193956118234359853559,20771623922597570891108249540293115,2535603450507842447528074899967]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 44150323788265480559517562217633998783660087414207414956796455487791451579754269251124582964510075234332414368264233363228106900108695795153938171266371361077980004662726130888071189173393639199716471210202990799069227069288265063171477718983009320285480716569079445466731434421279236442647911796740474140556118113239511566412782445246642093356086090228943603343341804488961252388352237947622016514890621838812677735675615326522310160502848579384326136963192303891651004952985840223777631015136348243661523408345546475396369756468116728457501999715594179944392795163821138913459587123208742054548468706079926318372819390024085151069492740485949945460082933212785058607158801078239005943615580132827815043623073725577176389387281506872025627131863740214727503318017267683334986217637988937016230822252495617566292099466675429866630649418074809476458744067044300552619479458816060320929930496055951707182666594664214275524812919874865823269536993666599843535217717985089849211864311101553786202323105082632947572119398625002613791436058589143552150900090266961816776940984416091783397160528798018331277009579085152254441595750498891832099157975913717914302766162683703246227129122599876546262353897107135241826127031520420362354820835478093939591923423822552283740639923693971541403466978998677658689926674149712995960685080810207736052570063337756240523779016941192424661122331156217366283923793619438632263745457149125822072699862567428715548862264352909419314902080639439854031630954570981434458783117751824888226624081834654095060678887078869391996284989888178873506194618394966262757467347681874194149054209442578475255521460526828630925880099919921884888269023448282757502547113002256248408498526871445492356660680257683567448799263083382491587977919351206876042378621764211424510891916421920442785562808208344513898501906435847560134579207811709690720999357575145404700809975273484032372200548784710461764717477595671410963089584949414731863154304969596682320332072252397915207807173340305605940065616174588466505064478143584002089135617662385439689764689965637419517492462500248258336376458696736876890973482210971171436838721594471310432539491805039015627689594765572127551528293453539732574394080752657632233459813579286628791230749784991377552624819006460812958278095344267631164464967171636072230605741669559924539833868441162816801025397176387469521596984609672661995376713006476826907252042252843761434922052057316707325145890616937601406969187753323703867103781010309931875257321101227821763442650828949590636198912536906646887152760265620544504492002543576654625899580161673073561720027878307725111398672220435427396997549962823518442901722089695437824653094165055729304566162190598847910356915485148022597158802748237523885002102791954486642395729273218171487459550622428692060901355509200705760712865769479438404770053857)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2416739460830619488199595684356,309521316436694951311274503,11419097766183788021201944498812228738061627962,82967494856094449565397930636747843243666048261524813457748579,76335589717196770735061088097771865931117249492748961634513515,163514354573912641961539791053739881086,295012141214675230493143739,2816385683947050916077319911626472066844202877759411986332624124169620976078615239,295012731618354259771454178,33507749034961499083568468100477730,93912185672430343870763078435009707237961009918760,1116233179174287564561427169297476893995817,9144111390498810576050210784257606274383803178,9144111390498810576050210784257555696580358955,9144111390498810576050210784005354117447611180,9144111390498810576050210784221551089085772589,9144111390498810576050210784221526899561394990,9144111405787934700585053319209694916653282095,9144111403127774639962330110068247637514974000,1116224536514620927729776624764184211419953,9144111390498810576050209603485815183598613298,1116224534972999337896753813724649826874163,7552751676315252231579296479556649644376925252354031907636,9144111395152406665252834872429214901533078325,9144111390498810576050211374625474227127382838,9144111403127774639962330110068260831654507319,1116224534972999337896754318191580035347256,1116224534973068666169421125102827725583161,957884621601811292757429668423451013307610202832302906,7846990820162038110268863843724910701016231016376451396411,957884621601811292757429668423451013307645387204391740,1116224534972999337896754318178385895813949,1116224536514620927729776624764184211419966,5068807331590039340580586208155630755121325974176750168569568276968255,1137473942797027211457391898506685263779147287383438144,337358165719059179532904062416409077671537425094238579736835814209,337358165743570128720698523082613186636620810729262068325663077186,957884621601811292757429668423450865733653214840812355,74910389400752920388574368744804149474862883074884,74910389400765549352638280863834812211046661419850,74910389400765549352638280863834812228638847464267,74910389400765549352638280863834704124655604527948,64282548849658365694141812786098026376822708677553122276471629,1137473942797032655976560757254335956509578364835525454,613650928642635662132132097060837616449951148460897103,526624535688051506663796515440025482146210507486949538659421582160,113275521004535474971361624746591339484210705265489,957884623430581304017161523927180883605341429658612562,337358165719059179532904062416409077671537425094238579736835814227,34239318913358515434393,31141076592100663128994,9144111399804704650500040427718657994266702817,297422906277429148981687267,11463699256581417363140147409793269358547366884,19960248368328349839979384499631077,84776239076592173960563259171581879965050775467003,1519326109533244331387893269193585766860913283549177758824497488671465807331226622,166172810664556368675304137600646640639]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 37677854570562626267447771254764360214096353221777389473916293362047469776215263223680233153232032316843055200935926572255757277755112342712329659083970714202447558954436756511873457588946922634962470076210225070164890550380030617514640679911300704945164085153903572947072381444817137319547328474103464386444263521878899912158266033688817533178426278913268095768872849366930341238598053037051148224516462440431817638139792717704040015308613497322396016564790277275864008031320975498304244151928745352371189596681757775453769312076195752285095102404364235781644137889980765097728174871500322098660089465222719621141996615732389945679950640546420818746806527730648435186272344329781158787874536128757191520752245139939280529253248676835145349375151876292934575751178476296607249049031159220045120259192785183588727880217301609879867329548679749945008741420087783281096252185338814602730597550296169580188633191749132416926635146179096861750712798171467605623529181312752196099749953074176255082049563060480227323566984045277219705448666856774967409521557958532072304957483975822280511587339785205560558069671959194957928463326103617299045453920514921321500348551673102866577524122650463401832627089660728294122610032045487264123697213357982236518534935785689252092531650236005223610853924721620098377709068457406235398156180086868945971921561469123483937834203884027601913267970399671037346911885844740349572495242570664772151152346419130245070837187707099667771895499728077788719533820520374251101379490405312759958665207161973178842042350793215112461081855159630172488320456070175814448276275348432681033388286822950201758098788758084646665703679503629561505687103250110666515760078011921333889162742341844454209836592153525754562190952254981398048548166612122814772978221940053692097739831346839046007282576858259924754093392020676332575720708141546171195017630992094637661320489839527894401410485693438729689548510069887241276947221766559150032577415295914040706397984217983787297918199424471636150143512521860494028224524041398808325898579830666412294876822927559228798610444148244767555398825517869457845976340562094479898733222208103511649937802287843582046230557597915718576219037380110203733479485837804920085078940939111005467169798798908368499718927971073882075330936209601714916461021391184837645310130910777444877334535123543631637806165195300740740586492516507619934586175496865108504176218267262564428832218296614151606810753288808156802914094091950221073731864754017878521467559459930687968077804419635498514049827592998908418098574494223126716607109259745447157115539623175090008662784743537450006281341325172963697341036700920009295907755382684774583346364351589472492857648069858981218819803484151155741495518254195157695055299520250586805323121449232117027229548361119417541694948356722799345390904055589052454439128989845288549413585098114030487948296680814931117439771184765046977088181247996867376896405836509554713431645503310237880293094999095417622168608961476507345853646428984869831252466972749190236642883977372309579584941821017743101836221378429486692705119039483135964)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1116224536108972735656743216267646999655498,3842701296540315992504983024715,1116224536108972735656743216272045046166831,1116224536108972735656743216217069196178831,1116224536108972735656743630618603927041449,1116224536677018873186646236800548508464590,1116224536108972735656743216278642115933686,9144111403128910613372179800334720713341466111]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1832587417004008779318645905589437844154686021146267422965826397971946189404626983804248748319190694453718138865696930884751618009900968041572190957782360773746017589967322002135229895782883536310230532701094137141535431023240013150504830270020136607353393826764176791581047614361278036460365810983392251568570069533813565487988467103075357486917879751239921112555935314799867453124184426996065293443357505819078657967804909631874180490316562128490755042800193335978596691150044636528554113444489845310839568469657336464159621245731817930484872173386472468043893500104919661174630501922241693178677672666650473180796142824042997474686097046373800475999602142264441932665697359844448139526918702662508566844710672933049387422613231501783812460401333084718908961076613432304738981293363433955487382551608445328026136790759699287880662187988378877320563582297669452399122724581041888843198928087016991167244046001108639240851202565904376945165900431981446454701427565834200384413650498166727531615162883461758996768657495405147534781495204809931677659765176760294236944659927403281321483315856418735381572103562852843069124563203823562443907008410173883985024226370441863843564994921175557571249302635258665661793441153996537195313332098553302376921750266634966249582740566317942206839754700054928817155819071048933419667035529162699819608081170195123418094492232569738548994616826962542061665322412403911710914208289919541712715721432980987897243555269058109490079616118502859912679000550739732348039763472006852509757170596490776891037546354435956390067088853526383478438190240679344569265318210686833087727017525911869775854770036765421167082369979002102725406790694519531486901240591496763719350017921979928894417860873202928836815181884248448451775540647306981142239507063918512740967422660995043029210655469899938944846628696760733529994241202169817135292946526163762839931063159606810199495270336945085100955050197694333351293473677556707223957710099150363151284012240852169857480691772410196637394851195852836175357091253366294322469811941703332918436390925951472789121536762626348670643808040205185897589196667093243231606663541134585330700273880137981425671737258083436709131339053572159374989001835472686048558946486354005654667663401658730748792796743759001723853319541026718160312005758512188692364233205753441968776482177197939110108809530794288081634300193698028438152526429592671760584108664770567225917088744424028896814084328381696527518716445060644404013692878036177161422846384031347847570523413661436543082670278195793563031922727559223714441530088449931897441758169092103467813463545255239336004684382735338860418799491106734754376680829864432077023641674756087452875975443189393451477102852031155377704048978510030791347706234538066295221223926127998064064267532399283521675699959630960)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [136257877942989835895598537135872734787,1116224534972999337900148537102346962794175,1116224534972999337900148537106745009305447,76738893404900409108507253960548031717503189157225119840401262,2476109799123571395160243337107,1116224536595750566144383720793337957906360,469079748112831542053763001,74910166393312899432408973052109888800848803198939,9144111402463160642069875567835279063558060003,5027028406343676088396415386649465473939675299419052079078,7846990833681820399733166415072765551988263954261384034283,2534683432819150738589552400320597727464292371422321319007889427467394064013096950,45612038127636206707390980936661191676408316196915252467379015621505120255]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 2127715282312854585864034639519119239595346214034466270274361435236747057967198878734923255023932017437978931057045216107179713994554720523410393640356781642294115666035004891535867648830400220931514619490701764408737626323364915662416987873566653003946859251344201417460033009925324523254617569371865752744050422957907935938497157078577873273347065825331775364879985426209536499569221173645427509469572956790288582213787901607102481713335627870090218503832731719951689235890961354169680094104685311886529764854260652364329775728283018383030733551051821805531965772104096585780734569393518045391313197797624359443699160433501616299026648633137863699954510526343198033943324520224595020604556049614716610293055871111042671973960559013979284710086338899336064876962527687280588797008485808503612878682514950927035674353570555568774586277693573307559363519954436559983726608546387589088360199656009999724008420150364581125166335009507743653202677144108920101940284287290683498506901367464962856467511267604210946820981873003981856048312255417162938817001968966565063331351649469163460363554091260206657851743246279855251722488381197989618352764470786723458134906214365797283010306081068820612791841270087661204489674264635467952854886069802843054136074934079377864681737727358560552045364700315755680265751637336588683923873500336186799377381039093126671806752494443907475031575679342480090881220949918885512041961310300958401695535462820119813166848899355295695784445410275642400539156154041041769218719001620482024326245589786274645178909208808468879679220941203207753799620176629144930160529506024160760803378643350040492330366719688431434755409451709690567599797583084149007825314608894516707777474443940459537233568675521230967332337188597534192219137669637110709314682745051423177986833194923849710788776024167192500473651872226533808806106646443795900833306473664333031053171665414037882485215721639232316847550730589255532618221629531922838025207946208981190940112974899239811147922886059592767825873860291492672864633138690008638972005611312760590121382350221304157011260798158711407692519466910504238848487907617705030640117664500222821818523668980082131914369273380938846840520198174925231126303320156556659926479387611743936243091697130852043007101467836458260636718819493532921425123393080975417921777241072775064202084424647439309665800411224733278082560864160489034060132951206226666624632750570330849121399066662321217676700845389253865266631761492929298314593830764830099142364823103237520401306330539180346898369458453219141761440794420223874669286082855163451123074561348290513803721783762348169090638294432915200694581047259450430323321192724008556320060025750508175126008674601463510897853418234787988315739752774068261107590706809748944646797229364320590120518528051559119677362809338708537)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [2436447354487362119921257052312,136257877804321208239764225714327320741,337358165743570128720698523082613186636620810729550316294269499559,10127344184970436217138607158261156602599886170120531146921,337358165743597072966133300804381831132068845213730784191263471788,89161413348557442216764608956911260272995303487710,9144111402463160741108705783272410539946342641,7577271604969641671197794766946456284551849076663287478544,41181416716745497050930919000811794407577401531935352995903811,618750894969490219174285593203658143919303530185164819966087428510,9144111403793849129806206462145023584779565508,62073008987911304570452334730825369883048747744112041828088272,613650928508749519185203345625643887901045815507712487,1897363773435863848375886996053302514135744435482901670345328436974154551051352575]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 7764946618900897161006499031453071554263740881908610652425990444407972464659681671732446469553960786565882405622340800898983991409641691951816972457808250682321456980863145220019494424628831018286692659049284278271563877430881101524143135764975662094894139048035729073212838114135671771173763202767546697454126394943783161519584693944829345400308949443090696687657958008696820658857352276147270125507916721497585492675407405787835852406627453258425308222986936480688893056912906279752131215654674584740057558023637831312736414102885383021674671392587301540015903804155040041192370668695913052888963500414001078353637801468036865366309012659684110598480319799022126405748628966224840688612434214321715955462504511657698007679590536064640465072391797740144976561081937541017393946081561671722032862291701767928109251178564777538653829986054704267212359707940904002515090819949059671402524220406918900753207696882306858393711682418977153231313718873201732283380612214809335292498533145611792086314557050088004398194098452812668315353267397995310533130694525831619539896084235143985092889719840855775672469177797830486329162311728067066331160417862240434825322237171162835360853690546125140466231415215888698995202583949371091653909968437826647789068364816931486887083465572676998658681663256701786290471273101544471573654010296311222065879920333676148473991464521051172943411827132293975821150870915895418582687628156152445519403028690719292256212390714112184487874836424382056616713614747702378429328734782036274083261549458884933744380313065340843659713943287040517936915710373371001764749208747430874443659332395444307970057062529233033906667095797188799772366254610479465153313701141338488692117186751703059004662959275775515307566864439562496687823213540076346092610946678649126373358934996232038089802314263208660208926113151553835241189042863018550068078465982090616723854094518876560546443244753130280876513026877488440500857727206261514351370485874915397286960343115484485367756318103163630134119426414597343802572815917430960775311554936023949862037597651173434836925561146542038358459640844852711251553179806297928147452621730400632093091330269645314112935017078672808597620985266678267084219480994125411651949340770162040735301180698199859923258024434638995100976774716868406137749255026149007239774606293363407272997166984734767341067122131044259855148452558830023077806810673549713584568653332635440334230489897816918439649097274903900781593985988912152058509226964362411758100358476789560739660033880691416552076329499527441874623138062784960738534543793191117381125693748390869131317251426962066136534656896418310683259735236385526477397232082701334603441873777030260862082118340178509406857280391035253878811895090374853739062038512638856393868436846020389126571723284437143956)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [613650927705917248184844175407400995283761590679927385,5027028407440515945676823200368666034763392852876315261557,2416744296533897946716294511366,136257877982603917152730705932644711184,136257877913279274952749410538293754642,136257878032121518724145916928609680148,16771276613830001601772756895259623668042234700,1128494476737162685459440320747109714799969263095315287,74908560510966256239003329162637559810396919757659,3370330691559524516577411779604571554265413928059252850578985342401405,5027028399766205009438077247119029470452697588890822441861,74908560510966256239003329162489949829010224380818,658569088105212385039818874401970248492194157191691156,618758730558121331677186958519088076973132628237618359678358289333,137755673429828098851273345694589080114025378806724,730410297928064762514289595646906662260393831482457071,9144111390498810576050211079369432078914223093,227296650027000007771978743,222562880981444520683967351361907968960714295293484563560652602793624620432383]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 2122612133106496028051065434204916436564966734417052823771717103784562925261987634506824951474616400620918705905129388406933506652477318001411211349510360961866564588355850331890830725494273768611096606747938494453193418150791336662216609852359515699684225709969881007431853349998296341549116825920670093159255321609174368815149290879124000236159091072680825199701643231813630622090600380219054462103752365826189880393936836624204773019035409488806388418916534714082153631025083529641037576112352563770529311217552277864627318295787648620685184813732020252756503998808701832435927481743080369388763294808428063196732047940137761218175409985440998734524066892780410497995944894227225814245768405750534493926989874104649263436000377221419230859364546646684321902630331210589731281776128673297496014812862404951434488367811274011017814544405640678186463637201311591227387295306308406590904226947182248990322287245615896115897121678861564490712889385296906598171887673706814917727023279268917661812250778825441253618609859571993205667877433760868852464787787186086977821245181548041814469021307971423302590450882879915699824437163840600956749250019623941464257470045026762617727330777740375980190052845245820957065841037066985461693081880918109515370131972126075350071836321361954497697354099414212729609156541489269589555462458574542345002472100670225787353500048439119837579152750935962516753302030598876396184510821014679922713769864833191685176619832943803491023163269448853866896011549310383038175689610771572447531472322255592346417666712642703558200797211474871280640839842949626676921288600323545595596747991119696192083550499518956033634776748758376991291903675765269175781719019324725742699099294530091286477628732938171539849298752825995638653873043933175162338907635274905310101663918525397601171122017324409559379304787117450709611560628120394938496829746106828833386746066925399739826371762762583969423925165559838832047412681955435531455726428712450211757027617092685678145859112903105882676938183801292352539242950351206700624540137381150488788963747647461385799823843985969860814661046815795471869695288266550261370524261958758137333422868639645434984588979292550915054321937590431345763744357423605910548813213358708935882081525638659937938882920486166467315198109643845756537822901996200724317585868081070438328803849492745655519645376677665864391787083143256279996211609820417099786143257957180832578884267389299940867523378226373070167343707887133599351897940502521445186032635218253380663262684510890778466750554428669769737679015582030030323967238233664368731322470916898406971188834446780540143014413557223979027255367686564943160275162527241396960921836988892683511781338314699998719495716536784342717295491899122540638954927419423960275464839899466028423460543102026516043056169450417659387471780118995457401193217049525130860804269872500)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [1116224534972999337896754174034610517638473,1116224534973098376730363974244818467356040,1116224534972999337896754264106603065048539,74908560619877218229378765964082443308742902316543]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 512 s54 31744 (Replay.Compact.unpack 512 31744 62650735601384688324252192186156322166017946580862616835735553390517769740243040169000684470633321020300521854483867408693793895542259232310545328446536934306764142754713689702365589021847320011715160178465112241748686923483494665965134638582937986461157187872342581028256546802646301029378496307956446961259559608543527623182649047280999978298739790583566295745053125149609033270707490948228083734661379454762364136483626286465631099689654333551043583040355315420232866107857783139069417795526240794321261767652572123078268195768549988311734488984103009564378636743827751012567148884208961510062823004299592792816088601173145344724672356934519168101613767185148429587394301675085176040904682613815233604032187886627203373756704004749994555462428689259829192378027342636432646439093301445762585496603265164713914511325985835448723041907318858925426380988384915733941880012944224869007636015930906633951572482381164260854970242165497897479062728074351052033332213027289548458288638885351372071049280058469044223505893668952435586861895882443366267101222018727780927750193702776357951610947246309594897587748282241877562201580636005519391683609504288981028894670548260812990258482044267731792268871400226082050724518598245371714606703086718058173942976594653116039642362976297088587957378632238454556346296957185720330289491649375847126435279309020902693979660973413467207747855591123980403236275345396067572362873633525702064656123766967666870944943520305960836644893570961312689872902039701612339376090936195408570736299725684237195060057285784837328572357730273815058200780785116778197795237508257119852540104217014680352473163779070718491281067830262710393813534363109833296862921524680898769542792958361372237159247829847757957306215966037008550491715227797805629443696299414645263979775082474966028111293572286380012863640680755230943048670291262571056828203794323293065728741428226579335200059768860197239641555269171521831038598262398691106906782576990269143471249756461494716543340753591533746003721413702721168735555264309041833928585535709853404324073990790917488710676624775173127944414485235742186247111222990250744692469829615786869751587954196326018518389947304245528822706488829947550927481022834213258546061987357727251655663090207386192156009706635295564311414662364693142401093333128845290643157558862311913212593723285779943096692320231686670665834406239217029766813331784235930033872147492756997445397216176053214834083629162250376211944776366549263209824029926104034272557557723025784679687599942577542833646306238061418333425822401695571587858770828224312530525912772948864322841924643354300628702555328415949314233212699380032426501520966113116065322763450949470550815927267852264250097250904385341090158409548880763721169982796690657714128889959315656073646135295157847363319173920867928)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
def a55 : List Nat := [16633041724160303740155007834455834]
def s56 := carry s55 a55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok55 : fits (run 283 s55 32256 (Replay.Compact.unpack 283 32256 321890482582211391399487693848924108814626411130252538237834602177437783702578089183778117219356633224139713425929679081106214786120407915385197836005627427404573583797983471498323279524425442615727290617381799002569822019213587279219551110388360259713344232290010855078472000245056235612407525206618308967237885436949584885906196609692808782443424309529309334554866917146950774661199341171279730315350948600641551584960379398390750686436741198894164691477961919359622974101422071444619043302202992609361064889100960001686674629015846868409947020518535553616343379033227262112404453757892353090335322153040315393897985590781975761114102047063170709494299849307894762528233882426555791000070147472931344640000752330057511621017701247710941046925883098965479158446684015068579449866308785917678077464665802330230383705319740411468334028720575837159137602525311522514842278171996142353135418338473030108218667141749384690124121275094183785981740002555832950285086713212853945305574106703102939198338920877054838949088765291141903734608347257019657004107824893153988884201149386255325524987424129272948263699449212797836587344496221181967926498180360508366037711337124300404597239469604849970365243085546498912111055049155358670812432140449248335864036411029512929848377051360161349847508630122308145279286403843768087399799332908414501425971559126078553804668729578995712063747917099840779589601240965545088293723559272835108987780113233152358561466875899576967597929379911576978926100813935514140707045174034896598344650213652551949)) a55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step55 {f : Nat → Bool} (h : Good f s55) : Good f s56 := splice h ok55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 51422017416287689174154710131488304576379143652857773129990144 := by
  have h := step55 (step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32538
  rw [show get s56 32538 = 51422017416287689174154710131488304576379143652857773129990144 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have bit6 : assign z 102 = true := by
    have eq : assign z 102 = true ↔ Seen z 37 1 := cell (x:=37) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 45 = false := by
    have eq : assign z 45 = true ↔ Seen z 44 0 := cell (x:=44) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (51422017416287689174154710131488304576379143652857773129990144 : Nat).testBit i → i=29 ∨ i=30 ∨ i=62 ∨ i=87 ∨ i=90 ∨ i=106 ∨ i=148 ∨ i=205 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (51422017416287689174154710131488304576379143652857773129990144 : Nat) < 2^k := lt_of_lt_of_le (show (51422017416287689174154710131488304576379143652857773129990144 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (51422017416287689174154710131488304576379143652857773129990144 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=62 ∨ i.val=87 ∨ i.val=90 ∨ i.val=106 ∨ i.val=148 ∨ i.val=205 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
