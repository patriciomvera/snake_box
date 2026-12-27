import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
def a0 : List Nat := [39464374273,43759800322,52349734915,52350259204,28589718409222,46181904453639,81366276542472,151735020720137,151738241945610,310099059052556,362875617185805,433244361363470,433245435105295,433251877556240,46981419025,340889143185427,393665701318676,464035519238166,68176969437207,138546787487768,138546787356697,354085430464538,354085430333467,490425409310748,349686310080541,490424872308766,490424872177695,367281180872736,376077273894945,376077810765858,389274098044963,389274097913892,525614076891173,384874977660966,525613539889191,525613539758120,164945268412457,164945805283370,437658516033579,446454609055788,464046795100205,499231167189038,446455145926703,464047331971120,499232777801777,55035858995,60404699188,64699666485,60404568118,64699535415,64700321848,494840100851770,494840100720699,565209381965884,494840098885693,494839563849790,565209381900351,494839562014784,565209381769281,494838488272962,565209379934275,248519425822788,530028768432197,565213677457478,530028766466119,530028231430216,565213677391945,530028229595210,565213677260875,530027155853388,565213675425869,31947657294,33021399119,31409672272,31408623697,33021464658,31947067475,31946543188,31945494613,33020809302,33020285015,33019236440,26577834073,26576785498,22281818203,3664450022650534889795930886236,66311589981,67385331806,65774129247,65773604960,65772556385,67385397346,66311000163,66310475876,66309427301,67384741990,67384217703,67383169128,60941766761,60940718186,56645750891,302267762492004626020765804,274910391472237,266113224183918,266113223659631,266113222611056,274909317206129,274909316681842,274909315633267,257312835670132,257312834621557,257308539654262,556419732115575,547622564827256,547622564302969,547622563254394,556418657849467,556418657325180,556418656276605,538822176313470,538822175264895,538817880297600,279308438048897,266113761120386,266113760596099,266113759547524,279307900653701,279307900129414,279307899080839,261711419117704,261711418069129,261707123101834,560817778692235,547623101763724,547623101239437,547623100190862,560817241297039,560817240772752,560817239724177,543220759761042,543220758712467,543216463745172,279309511921813,274910928015510,274910927491223,279308974526616,279308974002329,270508586012826,560818852565147,556420268658844,556420268134557,556420267085982,560818314645663,560818313597088,552017925607585,552013630640290,3723878398533908730531425292451,3723878398533908728332402036900,35421874411419402932392,295012731618624758158037163,19798008903380193011783305884504238,24989077518643758166367118157287599,19798008894916531484673210390745264,170826325396298505237168364133011820723,2545510611620262916089027629237,2436495720376259463441191571638,33797930334414243958970,20528215268028465947680331072147650,295009779833293012843761860,20528215258356764188438848204869832,2416724952097614850520433430729,27747218134252147839179,3723878398533872701722326700236,30992789678531565876401089637454029,115170185422,110876004559,664309614093530952748518178316784275427538,135204780247999487831008955497707008274907452805332,295005647204103766481146070,3525793483072124966550763606233,3525793483219698919154666082523,3819169040028045532,305890850151293329282339037,2476144861367694263810946142437,3525793483072124966552911384806,3459043806687236327,37931064005943440937194,309521760167618547120083181,309522350535486500937535728,20771713134087657903742970188534003,302259497341767517918793973,309522645683402679970107638,309521760167585557207355640,99599683833,3060335283479269315645158265082,5442024358654124405543910168334980481301483774,38075268793209763008768,3495149591802810626,38960820608330601992452,3603213990211227910,3603249174583316744,3675280381415919882,3675315565788008716,3675315569814835470,46712951058,31583672463447323906323,31584104822205691007252,27451601799733551108373,32173968282603196322070,32174472690159508328727,33059466045735098388760,33060024498686499098905,26861594246142497984794,33945143970446965805339,33945288098829181194524,34535439789602838221085,34535655966782998515998,35420937552734740287775,35421207775309989286176,35421207775309989155105,120960507810082,116561923903779,116561923379492,120959970414885,120959969890598,402469848453415,411265941475624,398071264547113,398071264022826,411266478346539,402469311058220,402469310533933,411265404080430,411265403556143,3855521139105272113,160547756871986,195732665831731,230917037920564,442057099481397,477242008506678,512426380595511,442057097515320,477242008441145,512426380529978,442056560644411,512430675628348,477242006475069,512426378563902,3927587530309964096,4215817906461675842,4215848693055983940,169344925602117,169344923767110,239714206650695,450854266245448,486039175401801,521223547490634,486039175205195,521223547294028,450852653797709,521227842523470,486039173370191,49586865893890972717393,4323948278252310867,191337842970964,200133935993173,200134472864086,200133398597975,472847183614296,481643276636505,468448599707994,468448598135131,481643813507420,472846646219101,472846644646238,481642739241311,481642737668448,33060583070399651058017,37487819673484642947426,37487819673483569205603,37487801648089943445860,226526510551397,235322603573606,235323140444519,226525971583336,235322065654121,508035851194730,516831944216939,503637266764140,503637265715565,516832481087854,508035313275247,516831406297456,37488107939049464074609,35422054577399292957042,37488107939049462239603,37488107939048388497780,110337102197,551988661916023,37042233174465932136824,4630248007552471418,1137490387857496048809680612583738525801581997171052926,102284038528,3773381483992306403339210985857,10385831804612796554405292660101510,2337458099824385562577063776647,37783417923231691837833,295009779797257621170950539,37783417958417406103949,2416692306525116194132773704078,459429742229202728121930131,20771653708129330985201923576828310,170161387157183600294718227028892684699,20771653708129330931158728048382365,20771693327047029373729149726495136,2505892907717904720897030984099,114634297764,110875611557,101211935142,3733769827966429944173468783015,3426765531565534653907016159656,295005647204108173386060201,3367337155829698741366789116330,2476109802223597328820529336748,4558164018255499697,101211345331,696978715322273213097510593123601095463349,1377609913728114161294613526773420278813116,28383391822681348523432149635005582931600638802256631566332356236049027567,19798008903380192885403207074451954,137392037979602913309452565247773716846504810680824,1017761982411774260802821235849014089840842631197364735]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 24829806420681837227372522234423353031367388008264471898006930068667432499045324690557442189699831049640380736713716492969461376584187652484798681207601971028347977990425620876591435343133747811986834437016235625062642942787639416766619324025042959065709051078291056512021108944684804104111774848026578213623379978818676998719887415570311954886012323636304856297634679390616354836825265389475229014998701074160674565560075560531601383970153157522642619228219998872911745084917172442986322720826231072519408253426034210234325921282158653132490640731000910057975116579437636750312511804452876131497580513683192529205056838799797545697162829119980792702661945527554194579998522564509105533813759880141237117860822714198132159334397100606026030747377245880379047354217541204123095422038966785838932893077119157504843518709280037892653551079242508231538986030527991204621635875227055850271852654195419525027666828573550832839788431859097368780889419649632959143878348610883023482274152421479277222220334356401501048950032193408267187774784172833619637047699094371358732637840279434598474846470549250118669277078230837467244318513862860734375139306910486488326672639874362132166545969686793459234529601205123170322750544238819398112020605392958592145165662127211956807953521580064258501041096420015178923512319460396621685123624703910623752509553382111590253501655883413473923487302175757556342672956987274865738579991075346300070805927988509300242948449848637170437990629502925438550159707645001309921167849767910417860444082801359097073527815999850539020506675915198567475778485076903909682411616329054146694143515930503863836225016568873147662198668468679461596820393331788194451666559284088215921493974070295421788323240530344284280883781947894063513102077595125931189510105893480595487610756327197136675730092061418057840916250203122067943527320469192181446777909444537404098412414351220685602785444093423483527201056323214476004125318974400900064955753995169196632287236642913279909043956568818429783680298483642984041671571950408468002912190913437446818198774463833803638361239407594531702049721074353213381611161235527601146835314119490021164341378129062711166761000879525941053435997518794191445182858794073719643103285448336190458177863312221315076951499235208902497404723689678080427579493595500524817295209794469344925973199174166594706074238692958636099258920142371302416277040085068663864492758462078881579138875927552559533149201076804293290209622809529699104413123363200652181042134177224688535354999008358284212390867161495683828981863204380577822725015688081097049747574684052279121713493341384557384906063159271238946127155488817273156832522321576515311839140457429411119350413121577323556965569204657372431296173561671059488623812775817403494399292984823339364381092668067832661127032168048658588723683668194327366473975185480749091267243037090212494357133194535171566200843685048981013312097995337841091372366037694105177075784856140735556928518643257253578197966159784425700419761635604694851649254871895060922145641582701120649018458735427971323063720465005786151152060740512091621788550194060708353387410949947185212974225151676016656166449882524653826364954529929624689823230113296881616794047071068120486935713636666115257713861979266212790020964365482989126303257455307943178434212542823146161300252668341468168810486841818157886001515864279745877928710073960385717804751158975712333192987662070995970838092590165330128627491633965518069085166326286051714601821351503747995137553374835602616863467583462889645372671797601081585935997557692256094764630131725469849256246832729046047933548603153935731651638796475739723073812616678772872030572564961345413903564704080611924404458227415010811592053441548730347293152525240392870539853227821949737836588904114662672146573000770764872679591888974818434335163096706820880553721256667449378134941025182910740283317076887977649602191870447797292980100957662462408532069553105859005977922482737289343379832993470669956401160036467650288048487183113178078121525880706826518394858019944403870289624495424247311529003633728357924866)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [402469307617797,1377627865365445133047878256378329244537356,232516745811405612728312890490165515211163198970953055439485138095954287563312,376077810602564,305890847827435921559163481,4248757717651027156438692467290,111413072611,101211869924,696978715322273232442685178464663237694182,696978715322273232442242402471338898133736,170159358411083247937815052924868104937,302259497341747723753034474,95841587948,389271950136050,3188915816285049587,382673269658360,170160413096382637824875289554914743035,297430878387738208871060221,114632069886,91546620671,3367337155829752786761340818176,658863766345753137946644446753577419543329,3367343204000643734258934485800,3410844678550916067416034229648490288223063540624163310581411216266054,33060546916242468639559,112483799881,3060299007143878265346250642251,631625222361400860412625312357990850499404,37044485240394988852056,757356368455954778541091824998173342853525412995044281,275159607235239617199951386381386388413,3367337155829698736959615800272,275159607076763946997125635692680582099,421299992220438349235583370607920761781041854465760304061595161599]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 20715212658059308955195702549325422051537712544215204534411453401257433037236032881492825554855804706025408181398994982957001042600880923794445101723489244107689431047467339836343340312687812292393043551969423427624146780205319568092415702179853596879394926486221018979156340830459187311141152687111313464461924285755734858746218341929278523493438324877907150187116176377587575319716801236172520888068958226856665917357090483086822592071009521764061808048707117781607271213547800983307068227315113114826502321056918781206606084749806303015831532474441767475963916220148045267038401796064912770179593294760003822146283960922841906453336319905387845900561268713360959083791128765747768100515775760248571660502204067716864738976540112228204956808655553598804652036644748335536532443896520553662509007638293330861790463159067502531744703772308016989898022834527600048340580735129263732423141460521181349841365512077794881057619291598882185816555345008497530660326552155085576786147307013559249743776235694214065989868209938080390475386586040132489936847900332863651121070934828089942616185241530621955032818163031084715480180077440702312780755722034985837066882658311881525110334023233417273381159739394013640330418353869623337496711119971297970247062286849293133460914780347875552296637005022944306068469540090250756396918551954665999848875481447024539716638665664734332438660295829470314669910837424554219100438603782563593523259542583350863653769634839275541525810590106775745116620291522597666111346824206509723521137919313536328690735257463247733663776511333412855619166673151588855081557959576881225069255879579198218358183343409099553065707721434229103024583863331197823027648412526945345309392779397033375482740586906891218541423973720172076975075687477545930398898650363286011741112060733679381849520595373230314637137872817772164684361432347359534633982502962069636784180581353782108712734707559102507052290744363037534940793881805548079350418905325923311164376511263088939075898023481668207704256258026145024550791834965686707811939629504200953338351577975491628910791993174076095572837258208634725466230685294591454373630687528449177310488753760891977745059158545365174341635466636512539501300008958141228383158801758259866151445690653188612713462148348926117891655201432016898841940080019336074298346797809112066231819144974444338226651012699085075321735100623343022138957088720386959411420482926978319619338791073565074086398034535764378716746385330450032437017294104688626414730760177163947133932450551296011130459667035237184740359916066911241262428279527771005880650278941580825322973595690952755415274458155604800342038764391444482093501421845768999970191071121884483944345878497350108263249809795897393980828753092398621288532705199442830177718508505264322768508047622708912655708269882557164093574508981081004298014760054353796717529653524010539572041735634884572502073667392023043069)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [20771673451088921181441041186231300,37340479534194119316486,295012141214655439283819527,766340219020627838779289875664880334575350430336717845,3297006606999294998,28042366043830084113458,116242682931,30019174585553181907322048366580788,113023030424,11285505692343544169766191274552645283064911021,10385851610445385645422678543373494,110875743415,30506011840789780014169704448693498,302259497341758688804050179,37044485240394989376817,295010370147111172987032882,1911609144309572045046792852792,3733767409819642805337719969127,4060590835221856577763650639208,6204119697838009910517287874560339427579517824312070280567,20528254882109575451477268050908539,110339331452,101211411837,3387146614605106005597965981054,36159041524856930899364,50824148564688977231635343229730257835885663492149768268715459,3545613823508074340164679439813,416351425041932101115824554038191018550512898968207570405818275288,85080409585228759550182895928864970201,3585227905355520340315736446426,1377620548850154655255303502232947535418847,6130691610711990407612601510207437837123242747944148178408,114096838121,50825399090030520785934918678658623509496332418139871301768702,4209149684565038167510610023935]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 744520801896980248651539753056125276786794966276711842842838123298348781674118378798747136667322765937016916602034079689924403038964918531181029512753190046705109988788567230556682068238539190364001847555466097993579790067709643195333317658706747096582383002401414861830147357676061439798096442959365358252106320219567770248115272992363525825553898629535358741529633388068002807189587065416900617655916820206545852038085184775850555748854737127311958247040770153459695500334279606864040948898824317501084654581188873952531327610023572799228320372460701453542436092523777701765552948840589472444048906945458038932222275727960268445111927472025795103239986280120188895669782571931542920357670040910620657637562016075718049685213316366289351198662049763632826806740873383976581088449490978406458144978786266125248900065222479828683004510960996000561667360502396864627571541013027769184130749778017998201445539960792969013210731551890805876920725081761661305376463005208621602240243769403152558718577406497847152975788230257606179962399576538057310666264286320582012922616338902619810916035760162380647921652804108265889247031828022048077617760126395070581713823709128854953263124145820668997519756117314230006528812023195942439943157241532476012237822726393517477606699687123187999859203278751255718356096310731762110407847140059504108433631656934662181770799648683131162510475443374837981826346353709663940984444583990083376662239103614195629973999737036723163190227797666162873739898197421013247704655054599529930979314350587267775182141042224515002735395227143332430848983494865679638966521537390668272858987156045692519726331475858698897237455041686295940884725449875588219104579078666897698660482617530928963155423901883467404842154846543691625874117426635797612612682707190889603380637922483372671452135085092496200040369154920484057264034635056535256244828894331142669318653487227828870941784092093864866767133445529438460891843060937551136800514331356329435532369837973431659429940012096031654641991059224157900129873014746064040166819620433832786335423527603734089695154261274392943881388721459011310284429870856536040805623503737650276995841502341103139777243401465274903485723655849938963393701189599437352918440862847042541494468531247514265656436727436168549605394272910433868707949495176038929888465441908790112063610214433238011583041304844440472909083548299402097873057715727875775104224575289884628181209006405104776400518401625519537247366310332805991929085171191287711130738653218936407676240831828397013253636171598143816424359826874266382302861288054341167280074667887821678453984894493110689764303301417577318418491160767425924517518792046310012292545533496499383658638783818556424345531378175460148574012412186333478473068217372456499269244581211167580825966604772341156004052481027180593452676435231409771284137502757419324636732048071278436747076291889537210885647960769218285537578)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4143687735260190231,1328621886399743802755765945558942977005125,757338830302491444153238239033284738915280855122220674,264782796933714012697695875,3773381483992360453135567820420,3525793483219680904740856796806,3723878398533872699523302987400,2436545287220325404174139561609,279290349526967332749219467,3723878398533872666546276144780,30506893365324092436534244784477839,2416744296976998177241022371475,295011403236843491831715476,556420262860437,37340479921271341323927,111947716248,101210298009,305890702469599640033040026,664309614093431890942956027648264696370847,664309614093431890942956027652663548188320,309522350427382521453516450,3451289532052378789370648660969792961180484466648073419856173220140794,4090301396164705704361229620987,309522645683343297752045308,92448408934396857598928566452570860276637904803601,231612120114239080153095535751329446808226895718506966659193668668060617971519,111410911055,6277859087372059201332926147735469894582527045878812677975,664309614093431890942956027648264695846749,1339490980556854686692234003485271880472464,3451289532052207137889046098656013829504200930227185071690913334335452,15360945417284358289549647422538961183493065218653137439074672504547332880810701002751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 199474217777379149786297155843139274936256268115604359909148391724479281101652254511919663276841985527400801311050992988888960099774225464763234474894289451702324204873742481096455793103437555344826836000342123602694920194572474208232980574552633695280729737109016910980795026212318099075145168654788851637076509308058191508516178475259498513852563427171709906332399671412518828330697645562169094314286217869561602145648202560716687360128465436819295440459405120166930796205102401623158164705176998179724984803497206180602532003723962598625118824553220553854846208813796988303007566209609087403677697405165109654733122389282738866208290491321796699981741337700571237140109395860085902490916641816726228302286817106308463931354784298963266693551164910813467649274686698108541702506616900977899944783847648467411551153374755463128983199116387138651552073497035154559019870145836901298612081675502524490014678458032451657772958653256574507328415938440711965191562338785422892244860386518683200193288264101005740458093591950381009548786936518447801008700506524417037180589883339833663945498785568428310160311363223693491660480691190233305072474306523382753248805199064719294118883894454915749996235004612536692360033770216602206156311783313536276252043940566001236762327301289035629748708781491038625367717092466171615599744188575126296686113712632036707441598892365764515196631089687163394442768650487599179188932108789766471612531734770642900925483121009943271633997561530554861073792159377919804021052416615313976466368459410762016683671950516025562592147503783490720677857801426740405847327270662695802449941121781795822219259947412424609916079526044918600586039389237886243197938673635623519706331484585444334854414590202901872584004812365016233490632551745601428403599964813896272747644119850022937366830120728317511300825705917103412264002567881189676088029168224369644134719467279214616839425940213275170071621481829591630454228130455781931191980025724795319638411800814865896139768357802441834640766033959299681600120982228634626189586848337624275393902764721163566644145880151495743091551958812510124604065413566349232809687366561437774496314336629524190489091632672093691404656413774154769374397730544721524928981116026792752080372676286624103896172167123186881004095531370398827950005169518407348858608069716064420159837832626570879959124078993304317343611543643195039539440514235241659536719463204978447562912160962695532215824027725668752997245843477352494911174346997536314069481538275440155982912385693249069663606329153245897764187963660734674030730082809772792418585722298130566269234180157727245181181308449324282897636832090396295283541139071080958714825388671933873105261863047032765891847455572157138197248611563323674322652425488450044103260668450696140667613986206417911297554573439033261611781199161345895994890621)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [35422054577399292467202,560817235499011,3837530919917459461,32912918909462147307550,1328619227943752234133832572466012485130287,20528145930087048698744510937176123,4125668937894860860,309522350157131351112620209,556420262860978,2436545287220307378778097260723,22717497187232710561607077348382901,19797929666753426852461062468540599,2505867516882050368063757490363,34388856743289251207357,110876399806,305892030166734806952057028,295011402660312362194180293,111411239117,295010370147117765495494862,111413270745,102822942938,421299991705600671102906105197576253051575031077561852995597932834,25151445798270825302425736919587107,51428221643747523267927510872740456525948339702197592802630070,308304126421806471120230839,233350725533622075967347128,309522350535468912777796025,3327733957856800478182537337274,302259497341767517918271931,229723504830265335642757569,86177913282,111950076355,2476109802076077461208628730310,308304126349755473883503050,757338830302464220234656568171291796042879253384960459,3763491271455589190032745699789,229722915021081259393620430,229722914804866687515204052,32322497081878637582805,20284737199339529108391023922518488,691536856232068149970167837660586129234394,3793203040733890052310565657052,3060342538362460707106332809694,113023687135,101210692064,3367303305168825683815955044834,302259940099654083966474723,309522350535433726526888420,30507289554499599320766981722610151,3050435380791761079496077875689,3873559716936423915,4486097646648498668,3525793483219680904748104554989,30507289556917450959996240072022511,4594162059823225328,101210036721,102286268914,301050571450086497807178227,302259497341767518455142900,170161387176995478397756489813611289077,4630256836665088502,30505982130228837687531035611109879,103895570936,538817878301177,116241897978,115169991163,309521907741522755330185724,2535534551182082530048075471359]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 340712029461261472701749960242086292994069562057762074833181454832187582676530968084681981484904866004238023733892754330598402168409396823385002924293288198607074407293718620166838504223759267315363170961386578136565205975278141385214798036203568634887434479108777723184975031125308455967199012076955676183151832168174810929727563730780156767892627918758998101877084956661467710824203942997616737029744549573551580642765908364273930202149325423863236833146997760207759872781909934602764879449822330892524573433654017645730510996660584082329692516781043791295345129948860343012731627619755386744427569222636699661425072657764158306324126310923680883137195014193559072029331557984407861723506512424680845728207569855688519068061323893206981423395289271369310679197201129642147536462621712892209668767261320201505081704329027516067918361422217129398494182570132000595977881844067497763786812788319069205344337159397022415516644873265332984494534011772682896231663127362779432822474474715956622243815798698278473506394836751916038119141886402516785723486651127611297520694111111337208082896316352568707613461575950727426580814500877810450400363870781883348469117856611554307209881041187272083848712539890107469611748101636413948335745114631778966253001184686830548646190281408846841883771998216071473864321029669231613863928274426044650324806797748198944830977515612586113293301824511939902138892069024854887289668943347293876069198300537787003468336736348939832746383958045627703715211329885310796391831835218318258267910079045358755675021088236123417677014549440699343566608248466405588183453402313613023325228931358049453909934826990210050313860823567280269221963428521935567782326871467983635490726373350229765388769150699949543129889702975088830861007093263646512313723993804500058589142778153694012693599474609913152996559426623551028612332670837417817985280984735184122825274425887058224612594036338766389365036013589264862943129940928899799889168852663516149907284592214408535604362729218696396172344955410357945593151271678770631530911386442303452455854282742897551877753444229975365201726811659641158777944111503981470634685112006708403438326649213808730914023682384277704477811516141318967483629248667398311991687790867860096007641010560305342928035876444047920810831006755189612042636310202564773655583116387784769340515245213460359457180324384797395814487219266115452510618686111296706020115098276168844753928444396187145836859503735663357505594251220138206087253421115948117656610115644735063621156486483355253610275857431001240478713295378872470711601131804331510519652627547843254114257177029573440321504335031530609352555376061959641498814613705133230627091108252411532646964439883038807429159541679768159441002804714690239164260985841209305406726667714072412938133626649354990434589129795863574940792560670835647116362507715558624757539212900407011693056755377606554528557087165411325855414001198911449509316630899433392473032196680293992044540689624761339194452220902304520850662347740854291917238686326845945580220181001352378335756)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3260977809441561088,301050571450086498612484610,525612465723916,4558128831200369166,372358007887384040822151706,297423794045288006176938523,114096773660,301050571504129690919705164,8474756887048546194588623287005730847936649832,309513495017344054816709229,1399409255779554689429230941960204286827123,3477168186423908980,170156843362579415745483772752447838841,309521759861312199807736443,2535534551182082530048612276862,302264220284761710151932545,112484326019,249904681062567996982391918669844486788,479409889450629,152214780576929233297872165124455012999,3477185772706830987,556420262861452,3050362845242548135563302148749,2971262836539134603908104985230,309522350535433719812594319,297423793991170010300226197,297423793991242611088366230,398071260977815,2505877187993333316507334777500,114094938782,19798008894916531484673210388716191,3981525156077116064,2416735828444918131146063747745,162184396035037337925051031696498924197,3367343199720872966578720348838,290176290326257328072137383,27586543299884011492598830340905640,4558058453864946346,25151356648453666738968737533434539,13827855985172577886860988621878318171516639926,199404727513667444517200717359253691065,309521760131561170316040891,19473411068359431344913098601667262,110874041023,86177979072,112484981441,696978715322273208258412699375977610353347,295012731618629172310710980,20528215248681076870153557364742858,276875449492844469414927051,279289906678977981116521165,4486097662754626254,301050571450082092241328847,1377625206584855772932120388746023237393104,19797454239742374013706674375662294,138853539312004253908136304476247714649829280750304,398071261108961,30992789678531565876372492133309154,30992779772593399954101034590903011,547623098325732,295005647258153567937764069,10385792149421420763507960182348522,4107661106390145772,37340479868448875387630,18498825362681989123129800853232367,162184964378319173952458463128876817138,20528175640647991043404181798165246,305894539626554149828205313,170826325673629719019530603120256785157,162185288936486913341763872886028016392,13203435082390955150362924989260442791627070218,170161711675737259902396982686874737421,20771713137713991721917798349019924,309522350427380325113797398,96378526487,691532202716999668798188919050690333285146,3060334074553449714211733904155,80427868042682279378929997840485325599,57997752392816078756663,35421784280022890715961,16771559798554946729451851602696545087358540610,116242750275,309522645737406291200908103,309522350427345136446741321,29045579300823467150449069700455242,19798008897335121065679019956116303,538822172089169,28042438110221288938323,138852424307416091686548127681707782687872733059924,3367348039703904180576147086166,138853539312004253908136304476247714647630257494871,295012731618618168333966168,257531455787389685208324953,76334780415873525074092259571224578432791621234228812850305899,162185288837445663945639202531988314991,37783526016220892437362,20771713129243689511078347604138870,3545602941995106187784695782263,1949307559597129923700308479763719740758911,3525793483219752968948070620032,28883349741809341921746410372471681,30830530399284500837716260341848962,30830530399284500837716258462800771,24989840239634091834669517110909831,20771713065170178295593236398021526,3723869935315031414004725881752,2931641501136716885981953989529,282916241343917505790712730,3733767402735228284338795322267,3585360887933799914052468939678,264782796933714012693470111,124238924657035037933445530778989215924212600544166,170826325673616417588599586671452363703,568755060782115287944669996123906595099539413207325628,2505892902848324621792047930304,2535570819399428864287337061313,33650536565400670444483,37931063907024174619589,170161711170597271531782439770377952198,101210364872,696978715322273226391857163640258417695691,3723878398533908723922275441612,1393964742534258963756700154739577395616720,170161711735139034694778279778997410774,658865096222746400382963514737704817695704,110875220953,2416732202847744537838707055579,4090355797825615492788354882525,3060318349957280364977865235423,28272923419817122873154158021890281733619099415010450552384434028984015851,295012731618618159744031724,295012731618618142562098157,111409929198,389273023880175,2535534551182082501458357328880,4161697735454432241,231612120087247868697826499460317092210256956551615456932377839769537489804287]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 398508796064955723169636897890537478066942000850573982755076244430062265429834124411082461816449718685776491705765345520975052194272456316384285542340744834405201742005924699478974623955853779549606328015429784266510712107487942373232027763630734006503475219789361707525866119019658839045413033841986297329447283835392145996336404512838151523744138558954864906569886210030428824921363340139211960120466797245855254888852695913881841415525513639826793372435391973970418244468318835370233253237997162171972142682120882050754782197699344920602463882662684637153491921543543975460721360518995291972657681826736719957939008498957120702340839023534897882907375747987640314070233328553800899775265512244260359481581319149787300136261461984033932502314564897382836043769516593977310677958328209188732186249572569189566944102774114323266631975032902771309521854712538903315970505530585217678075141148952597875042706204017415003623629873288212165108958914149394308231617216455789813549035212486552373997076325111229497929684950445049703905332664284912252735341559734003118827236447317714522209334336097284357587605211063765258293920749766642843182716803380636272864428641336571172881805547223313751460666116146446825725476691884589817965027633102380856283363452149933762164104703014466075877645609051249493520472997822573219989254749471083403661587790634379400020778089285085914007219802597956299551360939375247569224809520131829179096597963877485393211143012128902831478250144425385420149749820267186364820914104682501824469191403581879400687607009603246055755396114668560406288951639515460213415403643158440133823725348494194577663379730275470577368939011600825495244251096890058258018817678425386860366187512418734139212241996001971311320899833846913176218271589509847465306755866422402051183237812427434788700980463793906872812686241898941000758840248480686385200686148620922713198494479394504848016106239276399783320000745622359588139565404159272910898897574764038629775002165426137106891440640704558938062633066689802624110085598661743998292797759572476300514198398339026916565304224004304849807469374098131531904200743142252497562778857629743987114559402954636080999515895178869177830034977459234258527924933782850893892994523170289254953802971809074760923759978086276599746724387501463608365182531367783654029018012132780768612051468437191240549162195579317823375830789703453466228196455870707093910064182526440222564837411125098318291689644967985512624310185095203082609941562544279693265392507379873665968216139259416813337992236847785848424179917073568440056378328037632687894352395384462571919233375110754778795686807671584868981475173168195252292669752968748028791535515723115947001802158146223058045465848532892929109766519906156447411065668636213234692033251518923468279020795812149470403855920169689832272860338184112150918417816362897212052254779926675737268865524229606495282129317175529414561959396150808839512867002744876733397452632615119738208591706728278341937652404374594720590768352004840298520987667918767602303858757806822354609291693491117574637580242406768466751164129615282153712543421490761049868495284827036555428242251932837980871640981934649730122011664207681435076260205841940141177805307935540912685753310265110199540734)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [231612120087247868697826499460317002854827002862443567138724054363179316059144,9087470332275108326302838331415563,9087519874057114649233279112322062,3819318589715684367,309522350535418326652197905,3733774664850516185190281845779,112486947860,3763604910925408868345191472149,30830530399284500837716256315317270,4197788104585780247,2738379896786754584,696981374102783335374034364892250561453083,2416744297419774144177620950044,3733781919438559667069225147422,696981374102832885620882680437318565534754,30831134517650892392133446923099172,3477194574166563877,308304569197718433746852903,115708173352,3369068596664081450,30830500685095894923902849618713643,2525699947904505646831986744364,1306836503757139109440037721794332248939565,297430878405752606573141038,2416750341606096199809630346288,4341991255739341873,525614076337202,658865096222726593342039800743729032371253,112486358070,31436801094388406164535,233350725533635270912187448,3477185776999668793,3733767402735228284338795846714,309522645611279106643565628,276871759855834542973262909,525611391982654,309522645611279106643827777,696978715322273215515804990182242567003204,85080409565404792189002574067319741510,295005647204097173703236700,1109316390876112628080234273885,3595125380450553594401579932768,93547390327543215083769007141486209886586293460109,51428221706616941475781333420188534801110253820066493553876142,309513052259448690256649473,757359291325414077458707306406564686751468218833870122,280497946928769688545795371,163514516882745764719829533313758600508,28042438072833595481405,228896475784671549603881501304736022852063067873100002991534145289749527436625,35126762484450406374739,93547390017166484225997474654301666956527407111531,50824074998915243237627402722286841726064731881778669255826807,33507749037381269292298569625705861,280497946928769681029602694,2535609513438380640742497033676,261155133526670056931204557,50824908682477246712487303586077344380664254488719915530231295]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1768980692310979985486072281375769264785181038195234520036435431223950926778336643154333515426875237508407565684243024536839170780687028184929095955630186638768092524630901865101925384169200582948843737833179272408888581113542775856422708728318887623892140284242450228324448493960419658879086575953076391740458331855294800676853501812242231338396016212451666456764106224457251012536047897915441890284124305761597899104255394659579924633453345460949993545746833040703577515473753750147714421470030926069943860457161828811312290452959614705368656036484987236310210758227701950918144136023553569277013422327268342271153425008980558856406562673577096526566705334799360129069870355157627799534286159981758497568406320718517830948512303669781170113654441062335360570203632878383193918350417280820341861834957764883864107834838052771118166487097996335395657069638917692175308366865499007493876316146413933778437710780840374390107055923013207834145304417959080091061925202050186166221382348095369038095655871427122043027929717210649814154641817967146574476063148937550918754196500566781911834692606793588452815043025610623050162891069378518255089948507691295200848485849287738132353472794703702741530447789111928372955523979334213777361382933280991125202020297975583095299441987078426058610551773031079588979245437190933496902402022006387133296247315862013692509217140426524475308971919925562611079821131445790138431594763498400869859174846999948728960865506316670830957814194059717012949550800254722720997488596095796832523643875145905839842273743421586075270828227065698263082741356739661431129863617524583271895270612086107977095006714190705381628636711639586793599074356226614622456147837653393922215591830409527334815545282203201379764622979181932188445812143181165982234370172843223045177877123831102678718544631343784461093835316849531039176698735732057329899680576161776334311554389283007425489162895660751394539926956281529631543954922044359904659932361178797909832851407594629523327267432760024718988129690995425788111783668579927180306484860256030456871557712798818491231555605688073882265134270663951534998558198789780306085054178244311457326602398430333139088302428179075495287624301223279774817852940207142898025248904485716463453465907765484458700401227936046866344194348776478989742068339269051053901395487610748696158239238292266013941383102022355474351997546584602763022872265112911900991673595273086157718745793982699354424805928673419315525920845790451613152911741449007971668373891804217677565341108322649047422713162379976560095200062577873551886028864138655856512531420325444736196136433355787533803236977237319120136193623992108995956707913047923244067832386741941544059240752529706762615230880607516964670855520319088500656626627591193235268859630472854962249742324687349982118263238522120285628543449091219634927136632796747650374393124390270945362716105804564656362741559435726800718774262318516587927024218098031196974550550292336135800308461977581361054144)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [305890849899091750149594633,2436546502197433750092363537930,115170057739,295005647204097169408269840,4558128830395031058,35274444596012597583379,170161467781682027711737359003116609048,222465965343991384744140313,642511599809138600658772494793726065516060,3367459260879326734260854464031,170161711170597271531782446370132565538,50824148564688977231444765162508151593378360107797056460856871,2535609513438380640747329658408,4558172851124182574,297430878405752597983206959,2436553755013400604274502835761,6204110717641020734238005364948585429964418973529302539857,3332778084201668180,309513495017344050518040149,280462238236165932908216122483048949222136730163714264492146714783905685085786,29045609021056702000208238735564379,5397422868256738511929983410149545717218877021,1393964742534258963756700154748376978824798,1393966071762383539171636484377970086583905,93547479530516037246098150981759872784423457758821,37487819673485448158832,28073360749284037327021974102023822,309513052259431098070605455,642510937061181814068339217625901857283732,83493559957,3080135061992547499192058257046,50825521821370795600613849933071331627645209077107725624581792,4485992062123253410,24339961183164980600140794237689507,27747534806420633693637208460533413,170159115022168004117679893565305265992,92450550056386397454507704150315031603097063530315,50825546371232832986768498074126352282023939303128149257002828,4485992089235234637,1677079671731478863020802715933140145741651,27747505066844438047993996780543829,112487014230,102820978519,696978715322273208257969869420820796481369,3793195786736214438385439809370,3783299521305050705862248570716,3763492480381408776064148610910,302259497323733325243653983,302259940099654083967000416,25962752021863695313052502594985825,34536448719079703420771,696976717179873870962226688604103273815909,30019174585551263409874401182162790,309521907741557939702275943,279289906697023172663091048,2436495720376259463445487066985,10385851577802027062339493645983599,2505891698497297526441281986423,3410843030635755511409520943056316743893685713331411584986406143827958,679669915736946972826142104879393230301992627454477778050320375807]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 357855063181538448215663992842584515191102551782422319361787005938887313568270662946890927956064598041199650562623991744981995431960737919375718244053726172514349593006496362113262710710998188199676452007970544675598232655449772149488093117279952265876372544208188854705423747871262555275648957739995457325596171992212028104627415688772243908933275564493974441430222143260210165607273580519551624321040717747981943933279072860133751735126789412410091955453322183871174614290093096732627113138123594689864926291042689553696479307642909592944802450515711100523864017814943471040593024683215380244593454352911792101694211057484221501067095873664882559513096200236445734757281241536490638648311359843954715990787354447100128277861661608256934137837824147433132958771518399588639200756493107252135648273161629775259232277980164668220360269379640119493808787860963289090736627243284867549602380939945742168193919513925081722218212799751037614648018773330805007760436336579477758689156646271385234866369400704701175299190409451340438645835997337550981111939021388490818085684623817089401317933984553895236922690504312338840904296441417678014209191095601296682122733500051817995350584206009623006774835218991349241124848777056288470937614948939072563425360048187925241352199955910752931217628885983472408045416084309750741269866783846593431325138021492950185513332311852783446948906195066173328330681938873153695942089714788522226357750240824558090590383688949185086411116411917206216775601043190442777800661766034608270577319276993592989034427102426622036808246517996385670630463113446489364955381609610838757453336875711681776204973499065517841025612358012610858750833036359573785495712481399239504391563168734644490123627063248877874852517706130453593604857757818964408275654297653627633314173069706789431246027015517919096776260904558790570158383953572500476149182108450842415228796923994407646806201144487075054201237966816529821445259190634268977737800924644404643792034686146890163423304514994861179460013233721078859687823440108621960909210374554621662052060457575749443582269394646906750967515898166321880872120749040931745200817303176492876171862709925429125645332412824616461097422612537154575087370041621890679850373049937403606748460130350326798745708326765231547276759946125024358013032223946637330373024233621059887367750692946342246316133362746111133275197632200975850588867318607081926439005503599984661648680696435143892601544406510223072440387629848920640277587301085965173856936448182346084747883711635150216998870622521192415959994987636297199347560976189146531974378219645280872003454172145912732236083482509568560427152644857458757620044658595451720395750459744854900070969839966063894677346480848383978245463679664375523221830852598514580870350632318832323279622876954203377778299798716815234116626140367406130246527189164310406549564949043975836396259715790497145239073454124485967071863779905513056440630224059075804300001016561008312062382)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [110339465231,102285156368,102285615121,763345969905319180997004626877776125535399675288494255,302263924956694953518244078,3356826042287483988147642102149711357100099878046787909959368389337518,30830500685095894941917244101140911,27499698592082556408009857661293171963520346498648005517410393531949687236,3383883083967893766744397314695579824170162450979708961838245588312539,23193174272381601196068139559407989120381659055018197869453754590793510556374242337255,2466271570397493978259209200107,2079975988007933062611572102413337313190385,470413461335400268548968131103236907039411483138240803044682187892388557748933499317261752836914425888590645768921599]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 491599898300366470534858979043053886247119359302450105180357925950441008585447902213673191543274030622870094083514059841611192695522300106444110188062227603454970381349660703515966218244458931558572511086114140506557235850594723878180689298644646630853680873028658271775445768099482959131613836724626388471694014979871076240158092490315749314868258732172939322916096224229890249548166642045020730306784996293033133706505077377824680066231187053064635660060466500743383717152491844615801335208628568299854239634555058311918587859965210030909374774376451999079227703888065024884290635577185318140584058365615075005454905448351255484853858112090837465808991300303750673636272556309383318044139179156380823171460718040581281528937416435487410770662852012595297293172744050818047046959623980204287006103284375524972874524155908061131518146951957997035318550154930340241202625249293729481027335036241472702926905770537276744230466453033979895520152215808803081831338693511047135029888315200753790724986739018287523134727609794462336473588819485394314264153813094603737545518878784629064799484342194982632630463530704508540030014723376660108264776304800200809979384070883577659721461164485238180308710780706906801926128244048070552218444263016257933882339968549215774594384531839820578287987278789376435119318131390361587669217960853081144562581994803461849560196762069251476312505121522480066411672916261636239042732017121817894991871640992034519377804373264794326152179939946986968455106148867128197040795061173768025689535047396166988865026952620712570031998528539880445568075351686614656495755937625741282074320911730127507962826131873418452113515231128133626170649924080948399874692264806038017690488162889218787131543202678766407310491410375395160073670445309376744509769837536264142609589523800720725322873970808263412750428688041177752901648208830103753583479735281827437787200545702558638860351355759185152993033820217060405186757083687052183899992948893831199108032006737033739386430818890023843324429375021722464070293157036444413900874703761441600103446216741911645348643276799756616653215095893273821051999013524013174630598630195884081406169711951238487482024275185378533254859875779855426270473834223179795087447940416872393737196239959450808425706578705443755517611360987393992111174010676047403403459239736695207105801317904180305761512133316660403811824405282203600516714171222518915595240630242595640216783252829143635684267791438680455869809202677727035305379301615484957735183945224784581091131249473695186583361448232069943701329131123516880599598077062826507149965601963025398197866226038318857788914976959108189760404402449519588051672988420063298871169534419713719219773320042378224791621745779040803053104355966689167620858197006470219158299032154704352517156388474525044048765)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3945494161643086405,3945617310974354101,2738375498203308763,2476109802223759500195539690380,166172161171846009017239628406928253838,3783299521305050677271725024143,20609404308220521720150790431384466,631625224633317973171051116414002421965717,642511601837438983355489249093791047623577,170161711735169264629589194559416738716,113560757149,409768803990171385271928967547572187146008282057424440884529636256,38169290759838528474703386435271266736723683510184179588309925,30830530399284500837753645079897002,30830530401702795198825279295759276,379969739789179379173814626815355754478341093597155504460075072532467873129402,2505885644570463920011001799612,3525799529029460675010841682878,21613999829792274483553645651305226378634328806485831018938058471203344537743438816223,8430699930191922465533353134152622122594968552,19960179023132051111268490948584427,1808381164733572762020625103776789223016689724735012246363056385774575839494448127]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 19483440852625655151148207775332667290227213174781246498911325062225567071885839411821248034211185721046544561966455883650490964333877175057526808585542664787730932006913399665134026219278064376219808662488903420452506230843667845252055771782901998819361115241372419051653966024422868326738571561647311322499265077080602371167785545587942310894039903630578582072011117178138619114117984933932426570272121644283841617452630804984088311353693614069704471508026270877495938403161569916629179266113377451239850865914231117380480160068332395491116448040009815311323463346253004579667656201490172374214754444310887036270361692786067656054725756168569472170112005450843754880947982040605686810932194501160686715520938496047370064965790464785931163987716618495211646852269753270771518496358469596229745724135117621693370891677976767807000036766412730902669341585153897487834617388476033025360362641085217025838820767495178295140002631036978231413174268433511983997484735220819641381733301187757142855079820514349573332504128714915207513651944813427158027677834841652070266577644788479780113033616659565327994441501048611216815252829233853678321879622731047941841171902510318676133344066381335695465053019194146030974500381277452019165773659248645945395842324404947028863940398668941562512164146673786953793238531819084624554535084451352079026234853946519191364331276137685355153686753214870246942647859930076036510757228945337495603928614926326081174824713373889278662018367142991453024237554046841101838119456693465108563003582250199105496670271069400544489057707528633342921639384189869543663534262211396032511934491213966984613694255883120485115342011350361517889985478556443677135979398635958306511543360199855575125904811730122951825844746296351684068560182048082759501480787704594943063324689325727507903455161564396177301209431432616852203772906053255963629033892313028825943029629660892230734624309376686407959659885386596491183226284407207169771226228409781146030450849476622762823037134907398614518343123893508189812327148476758784024258960037816042753257033981692079092129394032481517400388483613655899476524265034077090616068475559415634573133844804013730995417174479541363815646425477891232360341057766920933771711546414710872196550642119712947079810329184015952250098761527169037903233422806178772075994031775044513447431043763148480451132151982986933384586448342353756753210855146123210038626711544660267372035025006039442325380681976211203827131192629963745327927246774435853309466296026743480958291190197629902282096022019592736856816243191054076437871077936422454165468423668391550370802764076431245439222038906737777286683340803805047101784722539311928015294786512251825031406078583593580459002606467631420418365654109291080564051534765153151388381450130948311782305777285678523175795975897708220635134170540)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [220752414677564699644807152701689784640284927367336641846459299110347477001235,27585315147302701476153288563500080,3801394362704340017,220749653898141206301345837863377590722057578896881986266521256291678389445748,3723878398533872666537954616437,37783490022612003595382,696979380179679841139998367530663976445058,3451289530244303689525144741120093398699295192783928285861128078009478,309522350535363323956405411,51428221643747523267813158051741134413825021991424083088024753,295010370147111160102134967,4149722516869668241446404433229,11285467536179980158020958650670505839738267004,763347063667374123012082426095369020168705807114741241,585851050529958291111837763677938824192889059709742745963759052287]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 9944995523970472726108758708091794756351539580092922959257865841530399656605512083245262467321521077317606181002411526192403291560355971218429738486618692994234953474920211623291622409847798548914477158974270184762785553013994360008359346917656485423592651631388170043904110030941543595696255946727263933966245548534189025465393961878964024402471653744711140660814470347853859494392358362263915379319007848593903380414914697485380002591578383928727823609415988106142983155519926062347181083327378228245295011823553182703432881656152569335743627498492558801727773237723484394492986956899248600467753123846472596815540123459999483892294383835284358122516603541939505769620252875443800089257644480804685221867208403551903405810988429607579723111261006010177018138867348697483990095491588682335556212981276339412593979603176075047990399129587427091674068495088733320463767004589877791939619781967099859486939511120450557167736188874224118650754741415023353114315483609737032337915289087645437735459067678608163284884836817564133565982513202096243184783896377717115352529833878056023138387982620136266362308181763006072554491532685280901176706387628835639410921389300766123603088459270295801448178177306714005410336511004869883130718007911295641086236151760341596295091343432402009718743232698437275028299061273239647761326238739429261531245471196408464105870663430706013811076518917638058281853638001588207363253245050902006103587888669131363816949046155911280529309429424408493361419754254966309066334504276606559437898164337825164057312131762048795229288909558322189000120366786093739307194697262680839613154225082173952772338551370872152078961062774860654997562346518975290647411418150893438911199428829188599296497652862091290800717897931187029851342531002330954422311961491461743210712447672597256729436227115716980502178165166505367683596551749955878189538550233122446321825347077300979004090427197480404013385583317254094505077088370670230196132194496736828596684363444910480204830453730160900211109517315762451814338721882673051227175814477470340888597770491109987136013664904647879252841980558963159338616964978134520530273041234659151583648674901573583639917845764166359420674753485958297301508159319508703709471227760590626219826465111626498909098940095005712290756544645133224230702925978483131425253946297081643914835967336069535934438583309991816672569845850608919484279824869529404099943762963619962954524751434892917735722150122880397622450379014155908608033966951473546781302629849497800508832980526465028914277318866151527631413280737199879309156223214840751376109450290693084098243874241201377757534215436266131514300100769841750112677755732186127535306850093778207344893433193274088629360006833050494219896293738964989825025201220438174485811083178954677847097977706670723069)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [36750238127716932396549,696982703330798957559880169818921497077254,29045668442178144994629058490050104,4486062439456843471,36749823435862002280145,309521760131561170314995411,3367460469805146355487904245460,547623095969493,85080896125354205694685131956690921176,6277859094678139993249545625137002146510992619915520681705,11061997270267706689821433832448518973616531182,10385792154261699374935314304476915,18742768934307858792161014648579867,34015257286514142084083920604798003069253486800643324236270154808891975456,279289906678977982727235361,170159277281444832740711441588470654758,2416744297272200191594118555431,6277859074216983233478606362136472781689432141113680897842,3477185772704245555,51428221535985525042779855151167083327100089892449760471590805,20284568800803837126094873089157018,51428221535985526336446310539193261046099772661230781009405944,110875092985,61873245338711885886974868114359389856407806206596558393092095]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2776390263414176948058797358176859524718940820789727923203541830087706563032777628701752871848931357863470890818319544647842115894030137681330241300502636714600086894345210164569805543699946466886752456090066594135517313742894170841273679514942122539375168856739841723170067178191921955795151795389506436382866705212351091179548372618659856918316443979823769458134853830042598338956126032817085287551940948248199800048344714042378480496340355613599553190338110716832109159957602266025538205187747184981935461879095195179964608979377857349084958619349172843218405042982268386351212407624344636494450700584527233648865408579414012846688383275039521485490071220478189387743762498098900925845043208698291378298054466654629757096153501795493841107196795378677775526908568374194641708905166625385079694322749860045006309741932813869721881277843325366205656391187532427120678247506437118740844873883894470498050715613820343184509898624628207698193234785239288348082187210546367671260154748598804718960747785788088961566946037958231645945450035843472435868713609828870100649372381403615898969642815853361555813875293507006658972032012162168173514036045927088846688038148448247794979592146084138289432769536065793171795625877047172658123341326581285353077058541408721543247652940786005985238873832493461478315929074734262410587749872299191903697816095189489035089151958717767042016370710863154561884614548535676945162534098230922943849136965926781536840985965733228393583311057167071842196838619615206242569913058833514675786062757381965963823844771547286523417505375052244044695242141078840085632573112521847636302487318244013828879819093233577241507565838060903462559602098880820089575902410017560844658771652796536715763801794892821852806322882382012970875229155922680586039812927907042284267514361619388693238137708166658418998548531753963082082462115322760929693259054415017061315641124571541536483735697656630024444325689200820511037712889014568001451610576765448587051228397159674748795490971530479735777049418639541148624610061419230905128960804820495132149085494737831700989003293502760341934463133234146005667078178272811607219070716396483227091293125217333271767431590823214905334148568923259224335080764399593757138652141298725510064455012566739486637408476798944894071868070243968801320683316893776395907137776185564445432147144523473099297244621969931319846756515834424199425100122433636917914638894291785830530519515572195855580254334705388751971359768158109121648315751861690151307201309086155340441468829560582860893106856933294711884848090990084607716438908866333826557879812580251305114922660034765748912903080557548387824377615621095131965870463925178394081680908532407909126270638308014080978239425551042404337283894944092133477551955944673949286463133087181338044407655666809923004653746422682123185473154609823243517789575807259649596981449)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3723869935610143290387059746909,766340219020627812188563572632771967792961156962756708,27941639586944657483649517851607673221872647975794140218872301307781097579,287758586387105641174181998,24989077562165678022353925388544111,3603317359603591281,416351425041932101480932250962091802723776589632116830110091225210,20528175640647991043404181793941627,15361034333847874778578066133605412359011443058488719965670937694237602518644126820484,10884048717309465636845983480311356788608641162,255111390304730586752526478,11330139849847424168029233195932877995197540502,50825399090030519938332353297815053472588294394788496439945552,2129499888817248675023968479570,228896475501592109598333826983671653962544351451915683798058568888894236731807,220752414677571282868387126211349977185490148031797088031289251806479232444833,416361670007642930643418762238550213124251249902017000426005506551,166171187616185033736987177361410173432,20284539115630631654817051710466555,285334240503034159461444092,19148783571140663652603116223605247]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 116579547229014903487762381455498121670407109854714274900753335166974915963308228772290325281269957794773399038200172409921016425568111749399893118811937598731162652481835169419012469353535171365723142560034918213812826073007931737952087008634928500923778373075709547350571678492775707087000832083831396443700886923019880483993898320712889374503301942167167712173776680434653932000405018009333417664590587097450506372559785482463226460745195349141516742171380034635888512278878983398334462014626550941553397041925326090948923914769332588158597820255337772781742331189195015345414758640795799936589320282186351162427984904471594019670798808197979798147039173942591708549592847844857678915506873577397414621424609374837844832943781186777532963429611578521414228414787728931648166816302242539702094295827804563432319630442544403801905649817756750737849540411560207882091331462185007891446897628700637737426151069500333713249167339585754929729768181338283313720946071646945647467524901357036822252189330902994823240097407109059325711836791236342627879645457991476421683030030444471860719388523941647644474182927742657387012567373531833897260085428646909394239259178464402045392659085940590729061782180367144642039545205063798777571965114105108697154327755581118208833165976850291212173328673108040160857836492430942901278484119870432491413482790959486004780415265754264145749895069288533601383991079846864727761571184995689729084248609247405425784017424285402909612911309072021171783447127361242665826154961008819272028832418660466129752069320750396192404443904016915351324589434273643347718140274937158636643975266785350132500176705383719058255735162517878785960348731259557140890528810327772592546909319446821620412249148420994741302995356366099732139023748969509773797353212307312220618028676378136996208289818768329191779046724163661098262349069929359396845175069157557728273084588350526408199759428787735633813216692057981458465744899002078413776814013954169978102006962849985730745800751903057468188661854218685532801379840677667530793445304336167084772593788334345402006419474713866218590572905355064580775246668503755022400268018906541768296447421867169710246055115751551917814539926417194556873314516469887646601580386767936948569040333886323251935545722220533732252855538257534357958216740755255132052713902360020056837275739770580486022803020524105848931218091909447159211224051166431725579404118331241424220686027639915490857886489985072270847488697040673615073099644425715600066015371021790801819307824613861921053795055295978300876834602962267699641097724199557665244009480598575218137696205798115154903600575497314496821212231053031624101072986823429325722250794059939962790706143228760117910619624464954780391261307472896623020944720785833936907265233700754425570971493137405249843421717942662752056057223595206)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [156866835014797615268952427585772333568,20284519308590003088732653324479308,757338830302387975048877903575134377170913025275636671,50825031312053896660619662723659779556801282613648905233935322,50825227471483127494393532592079254796376785812256544735013864,6204275343012594342734100280532153895765622581743481433087]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 431334261045299288244137223908784119517646168970445488544101068701999547048173706609654719611313074590782435359935975191492183353706909855829177626434429391967288670225326719485203780364433287562820846765002493639596327863409134358189484824978121420002055149766928294107911777002253527704226179623291223152977827681948425479575066723080006521038094707941468822986569981270366498037302015496415100322987136905507389497439469237782743676703940584070600142363055744814721243885443687467414544380738145522031566246776382339161815907570721988077722234941883198495041367030540766784232872265253659421343238507014675035097724481959702817046589924631062482949864580307451532123025544969338178240970557903014529951522396923927071044474182130739014990327693988718167221722798037143285009549073571875723216524359392683102803729898701792249803441117273419734113077570072206523532527913498448528504917189656882805463422752270903161311941802283671159258470738574227056897737101086757785652720277185111217598301325967418439752647830374592823034426713102923111749610444911710695084965704117145469156568971927660699217687735586106673043900800441573864657924677433854857521963729028711356622515411392965955102841303733472392613100405486967085183688974384187810413348530064325016666768293826764134029963938932976880470828951414881049777413933066372056602642508030982760930114675891052846955069027247891266347791477825681355640457805974876643138664238608725600518954031560519869952245079791759854019803782691271726466672478723297756408824889679243712979026120631048316754366664085835605855181174327857267889798375434275533955854332484055731622932327340054899177612426478889450689681068057477836757932363514927888707101819029456534219176951971701647745877535409558836313566388404873983275197254640786506994267951999214875985983168790357184454197095795445626809619149247660514059918035945796420604049218631843127646781396739795169961190699948811627734533734835056771654458264374714191742766459917982496756746311689407325722040935736963153956622443681581366731150182128579411599062282272151499386224231449871143168125099394136532493446467879864872140826358224504599434600241521454254222405116141909435875128479814843636824092260145946853723074320324414628532892941320403235959629773401516564728487240458319520178194137637860593140078402620419490963123375355531081693507374868491185141102795777427759590512356607144950700448599314631944427885102826351699106706471193921581539589225032813158298865109595257336435335501585122499554427414559823260397360814395117079726554771607239572719292346063429711512863393809910015098385396573018283033420652582004708896788741421707750093120025154355681347603526651394994096036322835403582079863869998247675268975866708493680)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [757338830302300862762946143328487753271410492613504167,15879491837113401254352266877494351030985731247,3367337155682124784364033813680,3367464096582533135183515364635,6204272357895634127533081832783629601080269176826649030070,757357829957592082853283725650897692354155795553627576,757338830302273612923363800001544057960657943043943898,186109120091663261662739281865320738268,127827493566778901060651933190255312615085550728250108143397690376481601083349231429529087]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 32623013843192363390896291690726854376001509316756203342598882528422813128154708999778644276512234698476052353987489155015013422398305462108088377436401562833981481762153406120586713213812769139481667972065853636926954532902280662429690119972182599581841904673603527410766634616330409932029467185245495889070130317413894395215989771080790080025416397354375882878774998613470411655246078094953011147906199550456993235224246502762383144480228315007485160340843440033855625682775516975932590762948363545878421548463258698546650346600835013017535632278167915480677310498036384780005877532023357841486180142528848043084041332569220430741246279099970607111365696050803843718766006007567275623420429496777416301833310104610385066929359109873938061264584538928395523509181025704823051429861004706386860429047083091519645454251273386570336121487824667329403959206314877729498218630066000506923033741466269667831794266341624382159012398551417302015507474655516024686282290442150101208483012068009906213055172035274352712034672310131286619814685954402530213030649951846931644576607554048834238344830783856168085038356312199814515840099105625751774390464459474546695466645800911002303831988931415017857900285787320832758778386784601192089964136233240190736612455438558072797646758832270925778255175485755147781676358511182980791784729748439700914897128927749065614084760161972361850288329015898715776971391385210297857235971112544101944273746966010428665528260146014348552225147956711784926512654417857576406355990384800393375919224151566273109633645295088730362336067984902927623515758259136886947535241541812540924026790149279458535194985417006618796503933073739358339894832635057042741896782418816392853637706203896452768050883923382302412189239079571807474733282964835919066872900575817857114554018664716456259790456194699261299978847292151792779722443858808415848876940882147782085091671574108977307410171412542300389742707067211155492701914975168098499002280238520069739329349724887106517662723886559805014308382861620118167125892989845820596686031805852273567284262421727435633203520068814899461494379103411722298173840176694399010920820958021381037715418536964540525718839809332871566677731742566668692899108009226122542743074131328159038648419525272227324345197006689014474588966411422295921910640812388029808313486952542167896574342405994331972810970188138154712319701363332042360120636823909264550303335278436164315870798210235944319346733314323058247370992986300821250588077648510304028207530592734815094548616962441134104281613146394718437258720296673922928463237382400723731772414926185905185055196148490894268127937586540432656091961544150412410108179063856714812673583905777501692210476710968196459802195135924119254088157096525735989330934733000487997258)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [92448587683383009390059057617375983591595870957156,24989077512599129068293972283928165,3070215825937757376390993587814,23041718632864447039367595415973479,4485992062660521577,6204281328227085419148104494388192100083324225190653505130,20771693327047029139418804737715828,15361071409029656347620607541470281501275065633202370931317508972805324688368298012298,20771653705707346338470061759671948,24989166711986083212767897655881358,102285094543,85080734143412212908225375046047018644,255111979915791469944417943,270831999689199201240919707,3981659311526522524,3981454773641162399,4269898481625083552,4630221644776746657,4053725682061684387,3981632903651667621,3981659315284618918,538793986895528,270832001112411451891297963,223669134248026608568676016,223669134248022210522164917,310729355677684741332577977,228505427822291087000514238,223669134248026611790425795,178939470208971165494161101,551988125052622,3404994012746755793,393640733716178,3404862071351422677,551988125052630,302259497341730101502029528,3404994012746493657,393664624668378,4630186451814723291,4630221636186812124,290177175409486957804695263,309521907705524744099868384,309521907705456574378946273,309521907705489559727779554,309521317409670403855232739,37782823437078512807652,309521317409705596817256165,309521317193497621741448934,309521317409637418506399463,37783111678449780797160,309521317409705588227321577,309521316328595364502580972,309521907309106805178380014,24647768764693959978737,223660869926533203548221174,23319405004424556031736,261155133346521670568652537,261151591571659518334742266,295005647204031198442172155,464033369698044,2792555049549377277,538793986371327,538787543920384,51426676645764225349138420365160025851764614280410440171171587,309521022117447701052927750,309521907705524752689803015,302267467199971058545209096,1328619227538074325445190980894776087555851,4269911677911314188,499230627213069,499205662715663,499222037278480,499230627278609,4305940466877280018,295011403236806095549378323,4197854083873386260,18418309811444052360123961214021404,295005647095979992025804573,19798008888871312018718887296773919,265995560072432523821068064,295010370038993982719668001,295009779743183624014016290,295009779743203415223316259,297431763849446150641561380,302264220284761723036839717,302264220104600132871073574,23319477062019666849576,3405114985064247081,4017696893364416298,2864630251074170667,2864630235773349677,32911783980348633689903,2900667821904899889,2864621454981017394,2864621430015536948,4053730089504812853,4053593750059626294,4017560546137943864,35420937519715295997755,24647768764706844880702,35422054412444897750849,35420937519720664706884,35422054412439528910662,25238064575066624405321,4269828108046446410,4269788524017233739,3405097389119647564,3080820601482784590,3080809606366506831,3080820628326788945,3080829409655304019,270831410744534701980823382,3585291941550206810,2436495720376169349639012364124,6130691610711990108163453518867212917032941180688046272349,1137490386564041931608235847858963338906681555771371359,302259497341483809823371104,302259497341747719458074465,302259497161586142177210210,309521907597407567254335331,4629977527157010277,4629977526081433446,543192570933095,4630230415368400745,4630230415368269675,4630230415366434669,4630195230994345839,4630195230996180849,20771663609228988823114350293954419,4053730080645263221,551988664086391,4630195230996311929,551988662972283,309521907309106805176217469,543192570343295,543192568770432,309521317301597208548683649,302267762383909433500446594,3675247393647800195,246650385541165439238975364,246650385541165439238451077,3675383749735198598,3657349536662007690,3621327334833532812,4269845698623713165,3621327343691902862,3549265342749093776,3621327360334901137,3909588523349061522,3549129003307249556,3693384928871460758,29074536852686927867803,4269924872050847644,3981646117386989469,295012731618479604097101727,4630230413755821985,4630230414831398819,4341991236141723556,4341982445419245478,4341982440048570280,4341982445417279402,4341982440585441196,4341991242584174509,4341991242586009519,4341982445419311025,4341982440587407283,295012731510465797989478324,295012731618552189046370229,3008628865952395192,3008752011254706107,3008763006370983869,3008763034288271295,3333031001673379776,3008752024140066755,3008752024139608005,3008763019256344519,4305953661016813512,4197722133886152649,4197744124655579082,3188915817355161547,3008767426697637836,261155133526665655663472589,285334240503047353600978894,285334240394947768404553679,290177175409447373775482834,229723652944902799149248467,309513052187373504032681940,309513052259448694551621589,280497946928765282983096278,30506893262559936794384230951694296,290176585041610207894220763,298623421516761037455208416,4341995649760178146,4341995641169457124,4305788723266793447,27747218096864454389736,297423793991231611942416361,295005056800169633320153066,227305210901750399536607211,37044485240390422310892,297423793991231611942416365,297423793991231607647449070,28042366006442390663151,222468326815498380091076592,551988126101490,551978998247412,229723652836627264711307254,3981632903651864568,3981632894524862458,464018068877308,4053725682061881342,4053725705952636927]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1219253304667584956250970286342141445379879514624977726781813433511281224496971371617950187748305452471637001432245576342692503456496276514024317570631846710010886903131417641066200294951085506840011911566937000948359525220434330425962019042646643028293249950009480762318080186251755642848684831110250094147283014662476362338622106116558846646216807710442133383690936544414629017239467688166260286485269231367421868189070284466184020205228678321060311224993510883718502010718811369008913999592335703760342674672522244927437314358966519093525835012181761173021357410803840098370068111356063224640887748691610836342227588843929040930754379792273719364506431330400982707280802443581025913310195367675332053747790766999346729899069393477772926078981693153837867946023827530810742686377764635644350814853329073413295230139727814403934300464585497430625962871275030738262330249678800810076932818617527347018960699607456339726342583706016693408737816312712620941551469773738863378795426225629889103709047881437094199478377200493558143628649344680445374850478396378698467940595086101264892629226469245351524825674027822811953930541630109973431116940514505325103826815886975082406434922680809393313492688411473272675722553350249717124684699259969837205883221982594830105667844178120804405494301004436536945937959515224081141873217010401566167681206418400454745012842168295807917163730753036350980070906049753271128460556784341882042160560506830051305590718145818896272739419555580321622905663972116502445017407329747445928198862594682028803307075854795800482811702371754221240871750722105398537779451598107164376156570468127145087429145701506828150125598632332728701471454605661718498907360030977524314327345217410612463378669818877641890739900001420873215390028011174123726822003247037861733683947691934725743816905889134011865866536753750397832541261118220986199912359163950789584555323173110066236041750697308034523722345724418534177519847036934956596292128806423361949625922721057588387703300318856744601710003216839821768805472738976372191460099216567647270627222542823234047524578317619820509950792665554992896264795280278931434331892248668925316099952353349619353391684772666605676841074116594647674619051068007453214609318516011398597195904910901623375059542483038068570811899055951021953700100994560017550733056230769168206252096822500431036401451942377080506248375712090606407292240413923979213013973670333573860492866803758217776174918394949661130324259073615757355742302875928466799073995346597990149610902387166437681080586294848402862806542943026327241126039782367917710527465661980449917824313580881054906264242037546885290437176746000473369508741889710898119137889024061650909431919044892283037540043614986937457329638952268586607966501984606670161105398471334141920586596618481178435013826793407778761078200448216301413678863226274792073294191351224489063545095908020471689296753670719664358227983807982109358621572268749185649388924360062623721716183925247260082489003033256914445648061038979131565391460667374603707882270582487056301281709147485810234049774851943494010511206757398322789208132649703308649516394168151664265269056516368140635741893592946893152384373074546547740654760575416850661366025708220209702285467206449943228821310443766222035461854369257336810445062567239074300516431014739084935401709104223729385984226713388274500429140823300657181932662488575754741290590864928106996164916366807690659356673356948124073546022143332325921629481977149484775223904065178575113741759419403405773554471609826745395601654969307301756498416763987215174920727851288)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4053725672934879232,4053730089503633409,265994674376409847071125507,295010370147080373776560132,3603181003517243397,290176585041610207357349896,4053593724558258186,3332927624226025485,4630116081994838030,4630116075552387087,4630116079847354384,4341859285082583058,3332804472480739348,20771673447461848502621154183950358,3332804476238835737,3188895999033880604,3404862071351160863,538792911581217,538793985323043,3332927621542064164,538783247904806,538787542872104,3332804475701964843,3332927621004275758,3332782485469409329,2972595670350049331,3332927621004800052,3332804475702489143,3404994011135881274,3404862069740548157,3404848875601014848,28632319499235529207874,4341859279713873988,3405110591312244805,3188895993665171528,4269863279802069066,4269685152475918413,2972595670350180432,3188924613448314961,3188895999034011731,227305210361250248761159766,2972668251002515544,4269863273359618138,4269828106435833947,2972734221700182109,2972595668202565727,2972490115086299234,3188689285479149669,285332469507516692287598694,4630252435397292135,4630195229383733353,4630195230459310187,4630177654647828588,4630243633935429741,69061617428364239498195012453802542408591368401006,3332927621541671025,543190958157938,3332927624226484341,3332782482248183928,393639659974777,3332804476239753340,3332782485469933695,229722175727949905548030083,393664624537732,2720497445846659206,393640733782152,543186126319754,3332804476239360140,297423793883118828311490701,3909531336394420366,3333017807532863631,2900650249314644112,23319405004424555049106,3909478559836287123,270831410744459934653264022,538793987551384,538792913154202,4630239227298984091,36159041524852363833500,538792912629917,4269863279803904159,34977260665727725252768,4053716875229278370,4053716884894920868,4053716884892954790,2416744296533735757756079845544,393668919505065,393668919636138,393640733782187,464046254600364,4017674903131861165,4630243625345495214,543190959730864,2972734221700444338,2972734208815149236,2972734221700051126,33060582938425235845304,33060582938434899521722,32911837981762722181309,33059466045701002932415,310729357425085795874418882,2972668251002384580,2972668238117482694,2972668238117613768,2972668251002777802,3693384954372829387,3621331758382002380,4197796888597246158,4197618762344837329,290176585041570624938750164,4197744116602515669,4197618762881708247,4630212847609852120,4197832090420261081,4197796888599212251,4197796888599277789,4197796883767374047,4197579179926237410,3405128181887938787,297429992853889096216686820,297430878297604634275164389,297430878405691025332056294,287758586296972062819037415,3909478556078190824,3188911411792457961,3621195377330106603,3909388381897634028,3909566502781333742,3332927617783050480,3909566512445010162,3909566512446976244,4630107283754332405,4197618762883674359,3332927621541146874,3332927624225501437,3332927624226418944,4630212839019917569,3332925425202245891,3981492168308994308,229720405705209957886210311,148890087796595600361562812088629604619,309513052259184775252422925,229723062036479717364347152,302259497341694917129941266,30507289400954952147174474691391764,2476109800747425248427363676438,34388766627288317178136,295011402660274974500729113,229718044089600968066609436,229718043981523373639610656,302259497341694917130006818,295010370147042990381216035,302259496729007455714554150,229722176953126935613747496,138853539311969029122829371145969497982540568244521,138851130853298890241783402906520887787431333376299,20771069284356492705409569872195888,24989800474418070210788005243400498,309521021757150937992016181,2416744297419719823870529909048,3404862071351161146,1567320846757507387,19473411058685072660197194968871230,9318141656680150082498326880760681759449475259750360723778,2535570818956670951328443281731,297429107121780425292919110,27586226269958409709451942761738568,29074987313809031049545,1567320846757507402,229718044089622958836429134,2476141237542020718676136309072,309521316436785116633444690,1306833180362531979692373342414268229398868,309521316436767524447400278,227304324917462142935249241,13827855981847235821748609190906284972401307995,229718043657255400617292127,19798008888867769306870518056890722,229723062036479717364347236,162184964378315537728825239904514781544,138853539311969029122829371145969515996939077726569,2416750341162257288770757079404,20771623929859685746513995701563760,34978719988140865663345,551988125053298,309521906696472109850931571,3801394362704540020,20284628258196744309849920029569399,170159277251727013371112424793306870139,170159114992455022814199949761973105022,69427929468987990975089023257351179709673980735872,4659349224674390863200078862263368380001427549075935244673,229723062540843293210849668,2535603468217977882749517640069,229719371822828707705008521,1393962747637560176325302601899714329522572,309521021180690185688592783,35126222004113118540176,3451235222566300430833920494154900292773111014425890790205318029554066,34015257232206464644909310809795336329969891014548140274360515341522481555,14929596688559682801506912696447381,1677069032714096548783299598226756409569687,93547256185468715192943216242132253355096707707289,32025709556336937316762,267202861029015902468354459,297423793991231611942416796,312681624308745169271526560845646142159913534470593361497799176607,2476109802223597368404826993057,2535603468217977922333815288227,220749653898136267175884520074353440633161391648773338135630454727345322242469,35274444431052833534376,3981454772835824041,302259497017237831866266028,10884048717306301521517017722195604377315324336,255111390304446878120161715,295010370038993982719668660,20284499476161636622177381389349303,229723062180555324095410622,309517774661832786191266242,35421658194631855845828,6056991145716289646732147231521209994073249158863009001925,231612120114247312095378731021273512722484240008561690103476541937689847312859,1897366487975913983976351679186654960003811059474753666280838818864501092439568889,92450549746039573090687725830889818285151129055743]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 6609988082842597571572045673698838724880823344824362217295254182447877105628559965435565181346124122248640736298907177328822174413653608267046880752221267661428116418207619480737247160817500527389879200780431138654508608184626998762501895134274914533063203813412324394715716323128540395407183809099407468105845504120010481932750674244669047763799361497383924866476263012349256482210375571820817845184830975477807725402521783771211381527158059267798946235380649362377679077288326249171554938363668625145410691171967157490641020407805618813026936972990321662721143218173999157023583135639842377271866710798988134910134871331160877964341421749320307725173031035632148771297453608822272384502221528669837767705367248298335091723485434563268469333523826627019528891078515534473712028595343196650316792471559754948109741192030702491989815975244130586070710283582710858336831711071226818427542863454712186992462682171517116320036510280610227314149438783562403103758682769804494544306908657117793967109078014605213662540491424714736437252457829630721496164036827819479459443104852548879655714320542118222644884526788327058121106390918595524291996216183037856055065495091369501187502803049171409219094397741962966362823387991061587580929115705453950809729077688432532709726883431156002072704526766756898064165588591149987823119799321096954988620508174597467104480809519546702805126789022373118715772954769820094421682222843758576632089039691964028220262849305381633555518427586161299982435245751831566095952833147530484817357321786085860997506714524664897375086008871888624019876835144524015540513556671771744509903494507234745132756781636196506119886169390159412894291573259682765219516571974011275484052618443373088925087913646542132527936605849672517586415225319785254123764913534648706090886403837952653990948953456207535722077975462083520936460148428949155804214358148069916447643896773513489962579473009965225236245039568335874387607407714629128774077157573185563098256669699521557715035373121495328191466167474138173218354827671951451740931895253319833940904016972772674835715099527167818391073023707034536121728894036561143552660717958410840088251729524092440244985842732009893062906530790123529999824539575035580603293048800215906281692860713065597913751448039454938919058495824492216282066480757509055445989659943384931352659098573394001608046529258305955896465761730330388417232806188675887140291448895578316262020824585537317972079059794542338639917942413581879924288859326345807533365394981127445148638768241452776423689690873451738609398191319510330602850702643954182819937613139304821149965417292567019395035909841627035460020456468661611451704281044296784768476142505332179122119296500738404750489932611175784171447108130737102590876791314836457580435789182803982668320419446379792984185632451245293233833120180992772187066312711729590471963136906634851149963110859788295803974715421889259683115671982826636425516330605710753655125394885965191955615182616602469756694062814199801939091981737397825809414466763873331120136784092999579031145589548010926638618720248528522737119357231670086918035172147320342835781784430907875093693121418480090940652840478177114472648182647891777469981928882295105790445580732182961140981805447243574870010635232549488117155251810185595319674680230211055855992872346057532447273858566046664884396620484751315228917996713967544885180163549438350258134737872364365834865193913834064248421240660510178550958545786786526476824250126004246750296601105199474421104546161752739406314313332376057183026514917199552607763767068043885684536920912558945318292992660790291231399932983800150840925048538109)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3370348800547600095610557237616570062603318766255887754827855828005459,231611788601166023457905634989697552576425291127790547927071411309530244362889,2416744287382799546939723788941,4521897732362547858,2436495720376169354037059400343,1263277034962425999964769902309172545761954,1339510922384206520964410241282033331253934,30587745525025931247797446598341297,3603242577510576819,268414002007379775994016436,265995560072326953523884725,2476109800747425380368759009974,1742368682610666580389324516650974104793786,22876683146655525810875,3763492480381408773878010753725,2416681425305836516741895041727,30830530399284500837751455720813248,696982703574227489305465317472948042216131,17710874126709763060426,102286078667,696981374102803172645335557707953472090831,3773381488715303467134850052816,3763492480381408725489834439379,295012140674153098612191956,295009779274642124650590933,3367337155829680722554127004375,85080734143377154059456550792464052954,10385851606818608204597589185868509,658847813743574397842858034550433634726623,85080409565402373894641550811883778786,229722176664830570510562031,126291102358994293170886898873598391024,2416686261895963906239368540913,116243084018,143572851354316145296964711159952061206,15254135027501468551163363710087959,272037384977107919432201046,6302295193422946550955775820907049275998735939985191383999,2476177507087226326479492035530,4129922732009881355036944905177,696981374102832845722641212280020828730330,6302295193424730724906533556193695857154415905979788866535,297430878405620639407944680,6302295193422946442056777856306863071669648861006119482359,30831808074310760708531418358002687]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1732103652650069494869136925341127834249751189622889952004873009193479048979705548024428041808548600909201607657079955207469848013272541899795956585482559636620087204524834157362704757747445612869410478252730322783040722682705198136752418732975600954794309357688878715895371839434575902898031727745218752137912548883678169952734431882827657787432752060696937616353159004534222929232194138209229021138366575839616513567171953660087435927546015695604214738903177256464266772111267714432724691108662949920991357180148654322544955156057734298582664856776146032876947275628722675163109683105497323720993459031021337445266150601089551226254920856783448896633117777388586166027784996352898910024022379562477017293995609119053653199646187361667703352189404853333833937716938283739224414582295650883004607436855993589509525759104641635749158009276680538742889781380160566306645245519734749953443131840942561981789428142220604351376293294179346434246166424042451268695155196521240796317886253852825995340479187452563214856611374607148920982163455060540647927554092650078906230187265277758998008477765623469569423111263076291995702184242209332478093954555954136227555349767963444677045420165840588642905433126886195745429553953705689598487819474174502654998667023125798248048053392891816924473741189690645371839044386702743410144536515057707509760539260231963186814481917928396048436532096736015756613593770405490163588446376368756385073839957986225765170875468816848992531777789611337177245294572925817004989205416042198296528572068603873242329451302272913568145373259280383429451194214689544892582728143486233480916153929703859852053825749320190275456824223508061488403861991796773557331977756575104968500877923274516493094097533200173191390608375432435289238606881098349726232372231426016286340883677129267105598252957947555851441900208590335982871997546140708117904315812839053220482672710597278177232516884126836912260188172634403909679858531369237345415959492684764817660340851973380396763663602673732919098261106284201299057767527704107197044643349273779400683619166925945565431617520838652955543257123926955021964451252088391383826653247665471410803225213598830598171900640232915994805106343057656460994710287856330700359997733797660166819194436826927014629848350645045038444947178100871778449743900307587288314482358239928389356983400149382968866609307696630713588409236317859500792747638242703604674397983357235036376631904112980561409459026867659479404019077902060797004359834167756553493592520789704034548780389559082912284605016532784985824856232303638917102933870942570339378881999290725067432115556191907048429394353032506273996915331832738946342313204700279503208448921019543531053980951579723465084491922747764990933008405285927717306215337847228190830463509268325966605093660064112912959642005300036485547358987876623173045147886985539152416490996436802355074317778462877274737945113989527430835723275209012)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [769323143728387016852634015629817578703822191386866724,3763492480381300652298286806054,696981374021406104120147189494048882340912,7626356384454068904238857409619887199167561690776392086609,2198847496917679060544667858019,3763492480381300652289695855716,137392082308816233767595726495869074719706107819123,4100204916478988746560422622393,3367348040441701879324831823035,6302295193422946545520563600897187362925900998169737475290,295012141214655422101894363,78433863403456934176259075675624453342,115168031967,31141526850896518722784,302263924560206647998690531,85080490744589824357909921782606410980,30830530399284500837703066202322165,31141527145600532690189,101211550990,46773717448180928096181831048704107696166569587987,6302295193422946518288668596496989424807123184296550905110,696982703249649485507243746690790423475479,38167917482195119571180814267984270719261037266531474557678885,2436495720376169389249349236041,32470161110855148254542,1197937504413057736552367654319810304292180,3675383750540506453,268414001088504703246742884,696982703574168039165670383395357900748168,36159041533649530729872,85080409585220290722954982036606334357,252563705030938630862823896467777959318,6302295193422946540076045730162171947511907279261446092273,27168320442182685274451989102615213875126002289988077078823608936090383871]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1906771983095938497628301150459108821438018728340132523329968685621899993070449109839944703293326553665535237892539006632345735517086130424379457209808371662465747822439779115454567790481165659604524248389154251241191442530736818660806080827093486105046429502171557277353141323345358986415985823896415289731015860192551068305715602439097693283179979803168561209161991629289780261422906344175141253460958929085355906671332385002066986172531969797353738256149222154300059606018447119211105694226214846003592512914515288925202884938315956266266901263938328613711097613429749497098542099872739097972419383426697874406729318183595669550515894544668432106722896028762272887768656323281478103709602023565722697744165652282732237792035994817064119646659285718169917226894756182019002747332775651019387018075385397785646694487958874869329876496004905566910180394888765820402686100778042374906615541100493834017112791713018154262594836820056621937208913854979753767184255463764858770072568113359870800653278802972181765575247752635568348647467071566426206403088311876629883003271195139074872062154503544900767230270516024384683783462256442366334277697504831674878477200708949994504708742417023298931539998396307072527514071494684396551443678431478825371471341961640409303844605136385555519813262888147420504416064814101920002194248132539075534870262953590708905835479585297378058902561472539546426353284814979210519039563922088162201540727885346955928246113722087476931835972457922853608475575793095347650598341102748227899577976756759689071659233255917249837052455915827028773420518297639309220335024630554968172025041652178851818807328773920935750698309112511597518887500171536160086501319471356794033508297285707289152437827627806731883046091411438633782951249128286751761584574656852373034416162240290269036610347743881428223010763788519219162516465857051398716000094786745552250428906423305258239162751975430667654525902055629344972009797885103418166654681279983083889573663185783952417080695364149198780243848884283138170222896078421237590620193766054590064487127444032001598019203400335598578070091823525905180555097795772204014128288386762466372600307409920837635983570741014398678664549770138787169664044499607026932562400422852362787063549236424768642520177703670995764043777850270830112352400246927667537499363250698620579039527944917850623767578650484187700384755877668107858460262809205863277413769842353400140718259673062960646995517636052098419594843434266798552857312557350115852831215303759434892084328288115392380622192375176772037383575879117605151512256346995774477234066124303212728455847444755837005395862897845576680066834844724828440762845377832704740867612841115102214864900676949940769706787577714890649645025413073961472653293382115737079809597802680227114606112431298598302608850387102655206165217257458645452878009790938737185371089199660407330990614397112265087196613007322087478691361792718500447965085)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [401547308079494670902822780372370582093999886007520936069271565831,166168915867436953552791589935794533908,523473735339212687660430869,455773889440793453876885014,4110115691676463180220791207534,25070326071847426437350425349240436,730412486746091662756187358713362194748244648770844303,2436561007091750057628170204816,49419328418050117032371534914612988677395806392936899425482394,285337635063987575125620540,93911516568406618268143800736061716106388186249033,3050483746679072898637832468298,13738587661523051016015466404740540512679311179,2014630467737182861723515551408671772194638,37782823236945384191823,27610018693837906931440082006799426471858028175241291355910482534708721509,5442024358654124405543910168389030275242571628,3060328028448395935792596399981,3675370541366032238,2416730996874232696703294224241,37783021606457233389427,30992779768966032001308203750995829,37782823377703542732664,20771663543941534219578954991089533,37783453952021460957055,252563461612305571216774341843488749440,691157114504274677791893788232708556210285313405592728505192200114,5661959082019018052709928312473550898832812604003516990424093576574923,2476109799566311212353006155725,93547077931954287642388265039003636190277409716182,15433150248773234081083427085327572213164849115,111412492252,940787398853475120444078898798333837749657103571466609909226125367542154041659404583119708205537559492607]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 53924134612965577027052838757132034687137028902591426441017584642352476316247907072560155628127804153215453412040906468657018600558750576478558376367995459467382603712031526940381116905262483471429003004316424546759229556759729223431315472927102361383850909357343702681362185240075575074499971842815213377101649305332307051476345584243975874056981992259448021104003467261395785641860093416960181110932920403749073807166040039415922734939042234021685146493661076277987380264416557748243625964709802212382120299241600039470564778533363111258010207766851373686425299913816264978049408123925281906297404895412186282023842218492829690806877375955860523337989205945340932273082929639649396428098703217699300265802250896415933070980424708682177444766568144015576147629833445813412297850850048271261625174907927952502883567094110174427383681144207327392523671579226469441469086803427199749988063975385069454271605040937523043119737473921997014379431684836525109042988703399748004924865608251425438793353617930341551027450859939349435776182059968089685164072173209737100704719975921536112901606633782235069861367147014283226025098567508260724422680727802973884706693562660938512726130882224579546961938764993148520766409555046680434023561898115527479853382835652556840973101606527572070204529661974531965411164826456457260947258856924494126012792800790164693432035290495877435002257885613858450817431701975962299151790281709101250250613927113441872168702023291614366783457808129272038023691427140113066641209269372811469228017426536621256971898627301056142516830069258353510582652694628274445702047470133432865897513289355669179111605729323846641634561382537612242462826598453177963156783889272192176016075732515676070696911082246513226580092748349755497459022211544378801977756549193235569844526105358140133058702479488750963060066720388548780979925109822904001653143745247830319599915342025868333667192199708731349430442461777311902969995694882689066204987775514846791178178345029264096600486370592362039724203885973707699052728021300218848552411854374640279151943413358602311456701212427631531163331132769420716358374824735758739797466264727216505537987059711257904194114645319277168217285484121957512675685901811420883377595817307673969470103035804366797754513206952910315739327817990836936730773016381536014159781796981959279838964524260424521300989181739764373197181907845632812416276546739506032713020806241968475899043722740942358827569062722313585770194292596622831792880302938101374324977401520413925446596618463407322048760482053907905863566885549358099338839784206477864967112881755352891924970260930517001804083739801788066375142133399611761284679206793171876713435574313125891679866873332352856288765879807882789931972991927623095854150824116495417264617097706457284543818887113472164042717708740682813495527686893702623241039759075705970744510753328078128592479551837161432113501716880)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3033306675651781710038023751085729583035726171953978133151689055582240,16949595447847491206862208153594855487972489250,36159041533645235763236,19797969284462345914264404980545573,2198847501493588624271323510838,10142066510860137600106537113401404,111411968061,10299043564001184682673950162972285840453127006386140395643,35420937537307482044540,3535696996449567440354935978110,25962128096456232308585561372670145,631625224633337783837866845523132459661508,26946979242195561053320804182790935721920003625237595050009475692603816215,411425156458204123612141440406048123269061144335086538371642603816,10299043564001184677229432292237270425039133287477849012589,56964734724688343873902,5517552713869995104033858350093969419907393759536430889401,18821272471421081353807649706485458011786692737813764644070144362682618266203854911933,45199791724260637986811822872024592424330295699547342035139035,568753598209949622067929248813659921710827220765686236,204716121522528294740492227957700344289,272040925490715853989788130,170160981439642705806057450119459650022,112547045417312820890183100298800999248794078853615,45199791724260637986860832173411374838431555765082751666928127]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 48464496827789803329757086874610467140837126486489186025920737275385764665856970196772231831756873390823724493129964190570030481497794390313833343768656576239807373114995382673614673373567470195312914304035990867041827529959584514639476049054252386913310133241110740962448911583032325970471828663103196152556085331618600515154828139883736143306673821686820727200917917386362046677727932598091568873673797184312570382248368213575161414546842003480487730437601747725445431030907221184125629160907061206235516373602215544800761206553575296945796530789810126939530006713853789987594840445847258122127893496780896347169392981390860938800329468462476487181196945183647855134717744231715715645925959043422626778922075179884374469726919898732363728893210690576641814401398234260193593537435160593500351979783601834344912738035006260464921040309982892480330137219128181295721223301571170694892639939553402575212090359762374279418958173888554142326770102029058920872089967722828446375930030247138700873330106877113363419483797015228425945295415602125648640618767171083853679197715341740040645998536326632244293537154115877430877378398502902327060599173518662255743983986767340585455643814090060830558531786604020135394015145719269709530373280595822360065176645235768573695487275501234273786625599964282755913670343847676153297732299443806503973049174051772749278987333870085720424254201615250940437280946387401980046435878851531281223853894237485921899308230397700829986542330998049761459866443786298737572716504673467703703896914026694370469757462942809681658507690966491124664725514216739249222114286845044707858293729861069758322468349852403507074484516622550202741278390480956577374828425267705428476327611299261821023611541619707714746926138407558083406549059566545042529881130048616171132173040030639132892925750164368121910335372919416868497861075511880212514513113500605616826618276304519079503674137494178441859850657489585740575945400758154494436520016396953762154465833779333123333178886149903447501311714362692781494690998814419628391998686932830992846691533528970377377364344251549871824933924754381752319082526890139866677230660595865494949692158520321232492627033903230291513879772877713731666289821911386776228759466289380157894924273589619186954876682272911822791536349197167297192490823957470639019597166480425227894107365048004262547165526300260598026360548297985664568274310621890178453015024451012518625196360485105151586659973232142677629520210177212995491740583568580692446909315148217541813030059545068170117104067959145129924188356018405364391383440679769266330158969255124473787609650546207945682672447142085019304406895217773938515160690266505193521981797973481780387888175560794539782536766990951383694924601386566148252601706317302743948558112992579663560173097814822337138696951215479181084745937403143713956998950426634733313294958190498026089246932893)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [673529382411549061340269787192711121206386404042390040,1693703887820462085848111168042,5517645503878198424386042606214895115953481345701430344243,4090308651047897095818109205065,1107561027960061335764775688185915369264844852772289148,25151356629110853625134670737816393,3603317360408902491,5517552700715409839712117226960213741711907410261247441819,2535573241531253212169670245276,3733769825604958437173826894749,696978715322273215515362268381656463915934,25962752096817538851017276966026175,370283122587229024097806183622256693915459864225251793713236982740,370276693805152127315523851368054017556410471035166341126205389806,170161468098594676291956028061229431800,3451243456115668753984757652664293610662588218925428108544389235522559]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 847362997210901561879820200025753726868926708942092867660098209184382338404321926702749049297189848779512314380799852698824589057622524856757790605235956289588089767197897179831997882515743075265225860626775489535072744243254046917446388794490130914762094278375125720602004433390405032692065430115369826015793238032370695897368582705769436720082147474049274154101371844417006015375182332785051353200936274556767097939075673218976392358867905356561236698563990766236665443576666344953444544978430351901976431243775355211535698361611155875610844157829802977134496942712237555488340371340990988568460500672052745555786251411217397057963546060272475860199478340734166246138081217023352576927029332503485742724147829033410470939170023520616474938057683081383604852596690460547553792002264495315777630055437927965185544785365880095917513856183337913781643723556928512147999371009031350221275094263935858419248418120284948590403101509858833096837638155260683030445663387603756234713365834616927160530201191570283317177071892631012070929690315328727921341526064264378525167623568062436946574291130545346204587701549547929988741553569228476736516530419293622385282586812152947541828085301963357059048626100873811422615142261855877473998998879591538464009310206531374532317837710363730315714572939672692902887128803711971577694901780005966318472055992299504015641300961784149548018172617445827751659125290934962286253250749051509086338895967065027365253221785308550906511037035434436914750942416340216041853977794018477357411522917516348894769502670674403236709402949478516731257485930261318144995606415446023365660009457906016464763774455599708606685648939862225580736682198881892578488177412103722038785080673691934810042752721288214390648520108149552292455769844937731107027589886233900726168577336347286800564940337456018630053212145630729265311612169273498699988367991448205387939008082177812650542364468580202751677879221390603924605976860700056450630662439721918972654017674046963098378402384223863885688831474476763245538194713786979095980784031277048749876618188165007043003388900263512183404980974009910762793163770753001418611229941731742913793948639862341609118174579297015835637445322382539350570898274745757632422952952457941298079425644761461533943742721690844191356202789393997695790858890163483708987587476416052568361541764344011166758661815217331795449889785947766670449883785062341793767163775911809793479953641174641208721102217855182026728731671568853973871566609381299996579783945402350381189042707066364604633741654315435572922108938538717428390920594817804390981725537831986229851343985328975286245997260431124563177349362387606108195640640504927138379246294201185546266970524882587179002668868049067421498810049709844790928916028987839517556429286172105383215293809137975595988284048739344347170905145523230)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2228558065387196072780221922396,9817587571283557922953987577658463,2416674169685748170642470747232,82217942188909796472074348136189784684963705044065,24989077562165678022353925388418147,2416681425306701300229326781540,93546007354588080982933212703584788934342948994158,3733769819996553682239638682735,80427705803212490794168719457880063089,10201218300473376920909326763647431034658673347777375386740,162184639800244037890757035745642691705,6130655692845966993375123732237666250216867088118185901182,30019174585553181979357648145431680,10142403232972954561449865727884420,4610189620690503477140160310818755245707504408541013130408,3060342538067312797524101577897,673529382411456487254880664791708629447633782675782897,673529382411527274627750119870005060578680403708001636,696982703574187872803109865008753275747696,3525804365470518820070296272259,8251934587222270538551401505409689902660959669,297429992853818712708562394,17039108837282380971061574783131665621480357340,673529382411456487254880397394242144538269360910679542,696981374021366452557762214508074168532479]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2889285655889125883534159461544655589755435732578325782072364614734405951995119169359941390620541570808218804627766828947896532562896259487016729256787051587573662622864185038978900945387177531293358915450995043782768867560613032640641494906369368718017262226123824830005510883028170122016507819326941200803980175650109645820047579098053673251112939391179921335789747895436082536388359136666995847387708825877187674153021834665655577648936747185703112728900882360807324182560161318125074090601850532706935021742906275466585284321993295530633103990597928452401605130413837936721211963030020556765672647022861788287620906120626208386044630333867768133987546030204734341062877789821628974596162768580837013519619917360549605063516546331812415353813885257039681629483864482372787364725769825737899003350118183489962577374898884799510829587546826254847210759185403137782737201300036179442418743933098119178531631642476568822818575315448635722955133100577768142828962226329494013599716689573175253814394663281510647424963887023465354239992040398567453344729748793865385669068090577629837983091524777847110787781100071955179915027869634726497915816242394320486754095107154269352574447526972074364076534966151648959548532585867577626356531781158183436805782147912422556449541269408779247853868254494900504827669837327530478938795174662083955737557357482925843560671094504452315816500173832624033397839591096018053219550327340017030960812432385144459085547316701269172462022603387364424962836069401720281685038600347240000796458982775092921602034264098963010745047105340456092555636099748664151270132826132910278935304320933098669935259461483239288482186545709692907557057373972398848854819241735415977364616749290445517242447352449657532435649016732098920014780934341881757508688489766350888052911254742407723148506367136393442047758267226544692083847053267747801278588375106745621046914744672762719592591814551051820927020893647336999461392875183179423315701425646922598689034102705076543835187572534896892391639222477645467331215096656812227478178353445179310209712110559290571082406174840494081175891918297080576947264219608183219869743510409146352516942580423486001260814619463965621844463949769037783306213336489582397636844872694247250283145718030293848323412526543282297615130665965040044916588079691545197976548896754824988115161723548052393041546628755353310369725688052859046631891390626827407515167171377230108270567231876972315306739706079977981345110655938645864220682034579594145016126939839297161740440384354455533039118231648546095199854201719204181647505611956084341516253322345541718845232864171231512576024180122968214664136313783140310273730577295211928779953518368136287068398721044638293022642291303151471475765715924657583639857308736523593260474380605057829122687206171583646507658336872045220474448582131475769133406590117648832679558141)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28072063234584859884795291159739936,82217942188898496979355517260039324240475975499396,23319477073014783131269,748371056255611205245986704483788968752329485989101202,5517552700715499042692911593128899635813684459472300195481,3585227905355520340315737505448,309521316905196859664514732,748358267090504727222439714501073431575507910824509106,459410555597603895490002612,27167835075916472508938681845812195829426224172768585891306908697607585522,84416120135583594250692664682722672374,20771069330304235193670305037631223,309513050025386169696141050,673529382411456487254880654888188314750258218204446523,30506398122813768730704140727697213,19960188939952910881536812889390975,309516889110017669915688846,673529382411456487255205203183840051216401273487015887,658573108171346344691575324174526254298072066079113203,203565078921630411730242068294417588557478661607263541250963120964525781434367]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1292668439644648979583981389688345179552216921305647025908687067119722737977380040206204972519894844988964032642607414845442598996930642809115844285427746339081745544297223046279117337772885663410795120343786413881680042471630818961948663196551997486598495909928019760908794115777288222472950306489382099407220049848771375681511347077204961393692664914380899934149362264743403243600577844482013669345145021299940780957720223024913307170585037779672458574527617556982430350493680981333871758235906868263612782700215525366452687729662626559660944669406195555514457722241881276108199196416026944227526499361384032586133219656883247038550922659967072553928558957983679880414128409792065559654843149436707769259621443045927682669247923069984043400618709964277286847723798923236867495873079348566840197195740701308905923580815740229271793921488599297702450657727762695956946268104285945994812317711137454307798612854794084125547113773656628224850413574332289556525286211442136171521457466887589040780599227950416493796893686359773416012848205387629449991274158509151966249856733152529146204988763294813540873195560988594188787621697098347751388614609476922986310984947728675938932856319559704882698379858091787056060783225160663423472351766446664801801673321442443560361561899296827275186031732712332026086206405397396574502911820804673945627221013203327658300508950441386376890398949520079549078881818977841393382480700388825495669353778258549535980836665146650627963206274322594144236184762894380103040751959132815227098644973737155653004000539167478109296479500802065282389295440687281422979658224728608421816978937410689674207326513723796974059936709636401564829932688976817725679823007407496737227809423846288184038930504379041499151437321146519882750309974443765644096907254847447306012443253906455126730092031047387612263250518875743844503255367453650287746785551565148175681943627410610793998563125260899040844066473652090715700136380079796627739676157045522488240959596717991046265435079137557854146010796444046663633254137028238059361908978691221202738471765173370360606316465926469700620982353470956571032235541711176648076938646187715329123984851581873171882352410256969159056341594257424052508418421027385739585886702669540077500928895515262442470212662600905273150795767075718975619907142146323271051911773941375623164054478734209705126371928127154493598167116565644874826894529916056171532636986210034574978685003492585840781765734844272369956792926655488463268916562443895051861799478432252611065031691575576494691271347298625431706666902723235480294690730188969280172362450227826649711367768395738038743366313484494412866163443177072216039335845888210117299620487164157433354406413840163404493669253740127487259753340585310811950937711534286767973582472554325723019770428623407713560290995508822711462214039106195426337730843526280)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [10385831804615748646023603472482311,10304702164986902995967419068760084,26946979235612336884842071720296469699037316378526930793479452719561228371,1822462948467096125061457395813,10142403232972954723581644893732982,19960258221071419885235932112896119,10036369896105773557050234040532093494520365318,3060328026086924428792954503432,297423793991205193598484745,1339505602713875144689261292103374764589324,24990355139255811107475573187592464,5709649635920062122046871318620105915516633362,3723877190198439000239320613139,3773396000105323967916474646805,37782246776193080770850,3070244840600149985260215157027,363694676483167518505802278258499263078432950797841238088154530116,10250096494508445854449330358128078687323424618133685223767,2561438492361356185089380264406697304368405853650531179966577115054432,312675597212079608417869800938036413898813700131706957144768954744,378154524719751646254279810198619698437882023577850933902478900027896831295872,20284618355882403935119550254498193,363694676483167518505802278258499263078432950797480947918404632995,394968503432029289314034022443849668650511166905766760404009009575,22828642149210590082774010525647033082746596467707743020008308690584650930718149362090,20983304139300873215112846345726288799925404803274244097986125823820612019,20983304139300873215112846345726288799925404803274244097986125823820612032,378154524719740127119556076889568229104249632395763299739817801451290433077726,363694676483167521064054635236524710944592049457722711102603575786,343786037037757402678912842599998694286278659039424223808871195751069514646010,162184964269351427125026186014701699582,19797969277199641411516069994709503]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 54877850642684378732614918082065261325638202055687442261331778801759832571936843933561844939706361510258912039158856360232042090946593086388731017807176669372159343836379369933813775036744430651563615999702877870573221395335305926338698632124112777447222416831914047999695045682700662959762579658038554803734872264305375110279855703200713613902460861920081456262531767642295668724619526433447731034609280938354655699987171956764482027964278630357972429693889902213740534422994938269929040366335007319305929785684041933169503898357422644745120501550426627324061625420464227976172862820820806363801471572385268957950478316174014979872035296330886601812607474304009187304527757619142853816052067445566416103559462457725344698689253083760760602426298692024034518918683331251942651868596809435734802494951412838050964487876254425031960868571141685755062492096437940085938174345751131037724029595740846521939206851208887039852972166548089058289176594656748466390413314084524864476624879318899123253346549001042883817226752964702177612626106522083203997411802380839146886371956777979245234713566413472740048855914226277760168816409358273493555154384771052171164110128334183342612536512582098506178857405604066578061300245812965510409705869504930284195145667632880491963709467604301103390268641140543804931419688289512906734661142891796520258044216729379644703395609636637476968865191156126870382023251271305627448632452575021430176903011878580250743028796479609201247121016088128265419442318526195462490006033523162660069126342559093592926678903007231798052192951568884929856289791185348684805890865646911151589905604488250820500973776076956585084373879036596060748148759484160518810883798609963863235271495465050333413620611365178570464197792717832015004635937506192307167165947789026612212431705619754221757353071260396013831645765840827364670899086886715243164540145929533333503289839370664588831073925066756970319791803593200172470111540555856478690226461025699595255661251869365817382974095625254206562330480856389148337381082145599602536583707237260840096316624688303422227321989089788329895717217315239279570862283764425692824336934986715037260028000131956504125614494966909980913256765093447130122626701502392843231355276073543942485823832364342234498155281251996732437748088804646936136469091606677763088027839744344167823330749677096155743523432801643375887449282027401889859610453985026312785317649880241675002159423324203798879611137776865402081232664463559267265401050920233526719463172032214179005008304654794689574029687392624820557852156050943875373626668033147501288356293701776452872052060059817433223797778906017984211174787678066827774608512904006841123797526196926899158014969182024347902860937787905114562196244224745388472241719894807627650932484417345658356730766063710002448893060001624587068690761069706556272445681268219655008313823959014026913914107934503819515684202603801032991120080896)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [44396322812886659973852817170226960825004022314145623525212728,1408165703865407298871216788330918504125335605907827150167880600822278110059610687,295005056259517751550952004,85080734143412217483360249268320092763,37782354875778276868700,31141076592100663509598,340160245924069221136971936480527483662714821867096591213141414406989403832928,568758349294734422096317333626710601723536889432818274,170161143708827887200401932223318311524,2535530923518062814002314625655,26946979235606310352251609176337855362941386108579176389507284703432852113,11419321040603603778798250189558584885095187104,69427929463543473104354007841937185990765689356961,85080734143412213646149181190763692707,19959772941321579456357981559210687,1881891328335020603547405009601,1881891320659878027793502323394,44396322702130046142922685100385654357832718920126385036903122,2297877869818151944528931209975,15543070618692962308901332234867828522317865548699002169518108166431063687385794233100,26505833689183830386214662121259163867329369136208918431931367027488244497,28272680702950368529546515341404783894214340072473952325736425476496048916,5983569058057747769727101967263168380690091967366430475041,44396322702132239019870330400103969595723199730844485502813042,20771663611648906497642487428891523,11463263677204340705106874959490401371073168301,2535530923518062800807100433382,44396322702130046142922685100385654357832718721968001432601597,363694675575849338002822636342359280499365633836397203991200318462,1328619226888878737624791489364621314409471]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 46268924276575475433665903328880355977253550360651868683080258595584208487108689226761644378129721612129840348774400042777302181040212573906970973465030158027539497283085722307638750643776200996928172407973520994973824238485125716565687031397116156250341811544404303195082438391634104866629797241404200749551809723965764808105592048612550149427152773193597359736897464917386559966079343463822125844059568612042283225172777887955507788883198356749988046545411223330952181813347488138222534354806154447156442225410392438538240882748638389207407792132082293407422596857685457710794808735042454747413640038136957442546553460014636114219190861821554158469314320912840483815489960285263569628816112388203869783374070515764362919484341308391913220347115580937229378136542784024246663739886248510375805780303793295393205508569167101844452402427690556272288132160714236531098830669716252170668707235480101281312206772236732027014249697946204690919043428341396229365566941196520796205294654103788639974434496779345761908169989497042316294578345870471499037461471406927981131398054756609163834386170278096403506812674443078688400036779959457261964250785407506225332090846946501105089467223171329022862805959644076472823799336927658911390233021443525346224646657037288505376063663654714799109975328512734591369403752295873317670281193862819880869524382308147947225958693298156259139616450271529872514332387098499362995051544651852145943550601195469170638728609693226675476831208111534922899010057286820615954189381183315835969160600548987345574898459619251828920212977622631270853028953310174214917867917139878312699054469299552669140722850578240675958422495728920798341911127217707575457488068391079034248255551803411307844663141677033352903735209420326892971469948977173051438395543131865616819302233863368965532151137827325772396436259064207644272074542870306430940233022788194251913840699106073997166643502066412559753143967053421073088721369858019428223508894825085688120193721187008454130907007617951666464936538063581546023532976957577898115168861254886717415841959256013215966802170383362577937275771604636910400399924470297979782262251897928921886485134667277359655822140774809217004146717527085117060450870867704291229754678168853557998016755487411456476390689974783424675402690704236040812181776787957596786722493159096921942468759166680377645306866906611501852327972881576973944232673663572337560088716012995341030166507950375624433343052969865988507929179951017345964032956029195021484418474451494092978429116584111702228465700176356358423532520673638075905945691259115950447785465412508279614184334939944229683389869904805728870832032605711782790285922817023655630823924057803312668022826042316852031830431980927040902845309148717639574084454773668076454556846495177665525911183722920314302448031817304079740895434741605372675173867798151336269533240706962966796871713448)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2535603468218896788607784141832,3525804365470518820072444052516,568753597540927266112010584278149316236387785089401893,1881891328040485209912439620738,5419472986099859148305991833543170697977626777323756766370,93547077964624722723832677872781006816750867858595,229723062540966451398526117,222464192907110905883673767,20983789452896879462992199748386787937206858827577978440006520919525606568,2426592200061886076538619446442,28272802022710370020744867107943200352697069411803361391027709962837836972,14814599426883158660252565869729871197363650798352936632483561233498237366869582169261,51428049887497078815290149267660144648908974901962633091400879,220753629802810777334999063433828638369115626696950033894707443668551918863541,45677368190949369993752153367073519962155180803256,2786592734609975059554074152688338453873517627065491845792708972083411082082534592,30911660032862813945169569738179779,2367171069615529478855508903108,401547307932345167425852593736455662150141181596092567061843985618,2020559958353227350800201958669,2535530914958341218236855108895,38168407862802686574446997184818898181007531736344360907621701,2535530924109403459470811219272,309513050025372972871337290,114094818635,3733752895034952956850417583437,381782168697245878993227566930925202927351521402340847228248409433,85080409565415667355714291141016503666,84416120135572709342965149794418214351,38168407880766734529557292477257326979825890471208804139582962,38168407862802686574446997184818898181007531376054191157724659,121358405377434005660739912429354034901885868960779400171474462051094770173691855232747007]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 582183814458828033027299854094075286526333741970232105608144219376444321477882032894961462073019516383549807128631591339444834233786469649183118119046983986348396592440252945593541635453951215073890340751267917144607241240216806268703808764280794483884377656640459262698844065345776616378058892762462505840552612790550002773033480186282105700413902680746147425116086917462516476601001466386515474277090090949987917814857242830041239329467068208858711951419720238437534965253936054074873543570967079600860512470521037653873311835008074740726352685567148317456888093296700723366752271418348760388500850890779627342859971907671472693003344795494313590090300750512323109595606927714290043595134434586758141133808259455782055918206146958911535604653242161757006155401256712613012651561121360844259378522904917414499557270416716000183366650990986226153386496915031006766994632200340654812648113685781570177306902326658734941214191668736742192379766565108940350661822653376675070336583193795789690672541136100270998359697067958421327063640152978322735862947713971986394653386984660200957184953757941837965039661095583584297604895094360305231006264351911218886771533672211470697724004014653442234622302767810467129960822065505812709533231068709945469873473757712281772271396777527120730252775107991641015450941874383917358398293509942822887123583319830837005921639950097000969340111504962469203176847984714412904784776752208733128399060732534850068423370678446568372745487918820568710100907603234692921239921203329991031204153336471528920149271691081829018147111590979918343054450089034743805952299111886905010952035636117548300665298870227932833250582163846911075333834969181218224606961210930507192103084533474664461725320700256527595470251318830546299474270571587656718796152311377855358032772066974914203203358868844789967236916354725882602910157738932589972940324729220686533851784835667770092219726159300301440817892988797014337149885812821834284681211272231064644840936299079354713903942051493178282704095068111830054127981065385946356883162387832657005061297888629452419952303208244818332057657779210279091297639847159243155460252462234065068010014283539212097301211865911393976825150408253578473822348857128767722449892398283828187175569944201710770754582480384732293204794900734561721966825262146926075237669716056527727971061180283047208596521817678191215006251902938947826942305513188642825961539696199088704512558751688052223006766338813210449672848565410903694259928198559000098217639286877324818187525290142089308279180513783824488570031817423653251263250278548443028536710726914356874975698069487165106376287504016147041191121866780663567555375517122198230818004122357423314658518638630738659033286576164036288319305501500357439066725572844633847105577518584203754388830929650924605688965495126999267407139758725440149244351947137572827679716397968416753997021091436597202614640333448828441609528)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [265987146843692323823240862,35568889702121206859549,231608475533760011692224079127308179459093123060578248669999765836357429905193,295012731240249820347254570,4659229475439781075982299461037463156861270919928490149677,3535711513152898823089660249902,696978715322273223973710376501420252350263,2535530924109403459474570299212,5395012920553382287027770612129103406055847326581731411829,372373503224470152516618123,285340733216375397418682263,285340734387447644272871336,2079954478262291212853502101427,19148892548545614436520215792863159,1465822565728443731951062108133,38168407880766734529557292478879959364617428042442217226160119,296214868171344270060177400,303468423089032045108414459,171898540630472068023361622011201716778256769929535518769442428135775541184511]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1075038421754336528406056587422364363964651210727128474376949451318642357756653852112874733337331979335351461272270594152600266366656091708566880723417251464478864952407276029893123326640863948464026136877505575154989052190285911492752282096463577419406069459602827662445157308052634749008269430853553839387819418645121434190982316511039703361434521849916631073220522588229871949696401928770447496759484208770348886539805908523213018450244369294927640490870264503878252294675702457889411125808691101633330517891104634834224260692420482556375706520898182230884079272390370995188545544123599440984812267640506170193296446061959954298162311663305554533054881897216480348634461645086221965779378861930214500140838154273743358993832782813172855147626715071678660463735395375420842513378389839214168866305793664987683572913872511452296849294257541320080474193835943808224619699874114953654104746825050284675966248354279305139246455349814544594677142407798587734421614931737137653572999651753392784397383338151927063099313926509283624490839695667028719604619964969921707121680710836165574359247205991032193240834562180981154554090233519907434916018252007230246229203609994288487645342162976558082469342585637385846610648484494464516951979234109897603250903845173949876454480393632941468942953070149883489837361197985458969281732305626930398912709527084798405365744933979434970282725509710830709488816641396505618537126648245308059826056228568511221684787747891643620167852107078675205546591966543071364647344027770469771595688157848909810844712911302716532283697408295689276267409647799887084992711381304139433274244431441355950336414833977307848654266180518579297212424757013341180357565627887369592482935384771524332994916527160081314180149392974432761863444042960024849114278682732434383707206664223012500765504378385405048210289251680262676120805653514697006768240345993591727253262874511804200202660228102657777499172738306757425275338837611938356511515368919957168846587773365420325448806171694473944165834236034451633318489993711277561839276343677495560519291544911298610052766068652491931101924085838045507479146948879508317815254400401263272676368733307136831563854016982045170293118537496333598961676598675786774854533884141760188010980870405837728859126085624768762505625944457690211263397943232687821369196719275283639348950902185791355359979014275576640668039435263734736464389262478575051074367129833815584747220219191302368938713473580747686402632079719685379903519729473541043137363768373750979483823182903604070788397090055121951346783527355848043859782216273874472935407378422626948907482351363614907273218307596651159791497326991455143923908944990410226320850683103134245465248413801551940531101389428091136494251896481798742748700373896223122679691324768205959582380819465815669080018492513293345050164952353980688064498115410406924663808)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [309513052187263525489166365,85080734143406171230948717427214665838,48213536340705608307691437747685828556779703384273444961962176,130944373988995464714593727855463254285,421287335964979605853953139674092757771118508830162552920679926073,696978715322273232443127900230069263681899,2337511298315580491887725398407,19797969284457771121734125011749260,69427929452654437362883977011109198552949106592216,3289508457878612093168254395745663840649218482420151758644907053337054,21842098019137737738719,3773388746107648353987053832672,24351954234409974254049,51628770023450585958853731490380461304488918312123516893186533,568758349606944854875746057616673433858169297880140264,5811821791462030757718139618197659206292212137563203226091,5885372597957533569290354244733593814052451989210631424492,718431830285721914583545956876624087154961835304602093,5321423218384946230478023730267230120462689148892663826926,667543072151187260039115582565795082423421444440377839,5713754049468026792978454745718489573753776879060957186544,390028172938805833638305161655680569629374940108440290851078031860,3289442632472642558640362200605065766336857449916446276293423782611446,5419514905621776230179626087760804033907366361260274665975,5419514905621776132169664189129392860352788189597070707195,3235506283691523954498935511829400584173166220665802549332356673489407]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 77738879848095503030247049712878636566587781849303028435602956175292671550908227256377960529633015399122937825876478464539110396438681840403409977943282210069051830128454728761400985194165929624988781628625398781955436259370751506998839867253902011836689033563966627805489562398653276908892162917388850121033300090199471024447381770869153071680361780350004948712743982233043742437037725281606850157117472141338836238057802652926254646652331228311506628609920000022018288028081096889338805828521974658309108111297261628431702293131474204661085207894486119944910783308575818122026576906964545113152927581748152314248784116704723700938898135386922866690383055991222284811079524997665326375823838064736937238057011141566559715374521797428230415619586786327547745230516971167410381652428755644899983757387276966871986884647452136557686846008042091003661612060069262258471542312700586072716378928732355431250963294619043494376606652626925329467638718096676784308638270754842029783982768981664979129679009614691334980032289488972483567339152397668087006812403479750309942451271141150655107671770367478770788694464684443940517121071186510999341131753387442704549451401927941214936906895142663360832137295858913684632625398015475224207374678236940317052372216690637257153464087441590535451519382331587882090324948092583548095513718253661117345442877954619794998241450786494881369216181655644336149513685557427028535048476308848207350854676869640010510223727891129748486050572759863637841616119965807275330834859704555613497560674740040739365408590321177485053263337165026580111522977362730176992480482697912465547286527555887239461940646845326072539231652470794141546900274827636993580924281896138931514364038926624727401557896319756714732652938174257453466308970163717116655121499375420938310909790793927141420626930801561304263029534515215187483278239274733172503923022846383969384888564244959848322830613617850254486840977661499301600351442162277291888413186393913478855351832613368164276364168148708136532153219480323741634520879550723358475520667548771682460219092290464242534516676686104503752942046614879707956559854178163061798193883892849049995871179000404092620422872536843987407553078356570421191890509990890076569319657391781216736625028563285775470328983069335546484134029253156162785476726528039171838047681850764142463152837904163979362532266774090083155536332352518944637161095437289117695173263349263897889335181149779180277781258948729955328799793303149616222787290330886101084206404859681740165135443382923693136199522775346164316292335039012267619658613433911831448232594825077473603327780945136240847047659318879499086862989857960938690919047359498826061091237419019717288723316203295169677270961454579481097444472610086270170809250600849854644486762781680839281172689520023846310340974397109560860754519202432144739845997052407827367984892110421041297899940662141914645681431618912299642397927019364532708)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [667543072151187246745780909706685523674178986991077888,371923404595954286580101296446066206737956379127592048806390057476,411420335276308336889992994216116798366655449199648153313777469958,3289508453860776506120545353228837471902677444939705138280295098665479,26946979235612337301743715829388798724238822159086549924935036635383253516,3289426176222209092387948207994993347421483745386447782085552054913549,411414308620992506493958250795219031869897574716361354376488208916,3773383906862090605970598873621,3464766217390240537861018784736448773465256317175603744929825963297309,69427929376422546622485902118813992250688291129888,568753598433055093321109573222380489470727473274472993,568753598433065982356851043253211317458165289857239586,769310353715677995382371219166645718600772401503324707,568767118170530702449392573402637966886702419748342308,568767118170530702449392573402637967246992589498272293,568767118170530702449392573402637967030819807384488486,769328989734936340464306830376402293973551363556035111,568767118170530702449392573402637967283021386517236264,446454606187049,6302340090753245345413692947360232991726271109509166320174,6302340090753245356302728688830263822554258547325749086771,28041753415712228657716,229723062540984050027022901,28041753415712228657718,37782318842579989973562,37783183533708445108795,38169315180983189554088913324314659800126604169321854888888892,38169315180983189554088913324314659800128375218884717151439421,38169315180983189554088913324314659797708752530092596539476542,6277670503600977522536416004433832678606850730592501156415,297423793991205193330051648,730399334123276581608022241028438034310556051206752833,36159041238945516767810,37044484954483575245379,430393384069454642135091780,454574999821000794426853957,394965289850239793634394553411346744380287294196359679846789335623,394960468398451171170270865003198828650689786103642403883503766092,3387157494937482537260538350157,3723878398533656423386828163662,432814187241785500032518735,411053227052551430178753104,411052636774753270959327825,430395450176852902573918802,461828554846783757162072659,297429992097044644074670681,295012730393408147817810522,2416681417483714467943953648221,394968504118587291621952230988389136813849681166961887142262786655,33502674305455872428641,295012730969827117337168485,295013469380017607924796006,33503250836576921078375,229722176160273475784428136,437649890538265012311771753,430396040454651061793344107,38169143541482247600611641424239604361813497401599065005673068,61871773933447661515669521031297632973269735530020359115524717,3235555653247470331958134849773914581234854982928366607743761674586735,3763492480381300652287548377712,28073043722995248373801636856679026,2089872509966198230130103339635,3050435385071423718998961736308,10385792165138046732327299279276661,1267804149599607110458292783734,3545613821884706816270802406007,3050406367162404153156858858104,3050580461334937879327292574329,19797929663115727281586552215063162,84416120105892372283584253660419345019,20983304140945574229879080079329634771515637633402500380412910523363805820,84414659633743162039783881108589169277,85080409585209414523171599816181041790,85080409565404791746280773473163496063,664309613363294855772438741512761229232769,226182598275284541972099411859871982626447609328473280905122734131369990867586,1137468463950213633117471543054351776591397848848714371,5575850609245694561698136528190170769770596996,13738544102721141316718670392890527277299354245,69427929376422546622456191557871161138489221630599,69427929376422546622456191557871017023301145774729,568753597451653501931161121242080552280693083625933451,17039108837282381347396556389648739557519084172,38168407877768463697565493154769418680744291031524195865217712,85080409585228760140478706287570635441,4139818997736120915357194603186,4199240119621819168552352565939,4238854200878951337349124541108,4278468282136083506145896516277,111410465462,4149729768505872310988493048504,116242303673,57407456582457373117114,31878135707108065430204,28041825482103433349821,27155408843908717103806,3426771576194632727052889705151,280504144097781209816550083,75530747309649444857737078824883096134728039094008443132889797,459410703171490503998753478,3783299521304618325109353958087,459410555597559907776645833,413466503827186209398770379,312675597310201231958424918299584550882472360226132227721219984077,285340734099217268121160399,312675597359241092555091881472957248367145960195212460751097383632,4659229476901907204962147720458830139436610488987023985361,10385831767129455318485248510675667,57828314449995049487958794723474066132,85080409565415668241176032075117284053,85080896432366962657640121990038506199,8430373221235706532855530884670704581012507352,41965907214662849301037979040882123871512093906256605622652771990867200730,4152253080103328203724281104711344766842007902277910548359403946298075,156867727460613916614762632059565132509,454574852319145377717308126,80392225118572551842233315934550425564389353769695,430396040382586855653427937,27748485555251137242219993560304355,2476177510334213633000581778148,4659229477632033531978653838323180946864924109419305683691,295006827435302360934664940,3289477193292022990248337169553913121183219284483017513363396189145863,124239058483287623425694902891930217694114993556257,38168407880761618693969132243543498320344383337159429205052358,19960268175372817058301346541947849,27168509196370175445043843789751421089899075258316143365371983276180163531,3235506278869827041432702013267189314233410923703062467918105821498322,10973273476174827403229743978531705311156554708,3585227905798224174874593938390,38168407880761618693969132243543498320344826059017198234291180,36454189438824588594158,1548317441497048134421568677380436358175159119377661697425856560505020624503000549837561973759]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 54990444663290267233962250543183732665485078682435241099646055452440220655641496913217692640924545576445457475499890615078535827824063687717385011984193648902112504906763568911392079167802596637717460014337428044907406563226089479220324497882514674714049020561253643308182426762208032224257338542632349813918749467982633993287630118195757539301863925784326019059308306853682018052883263102035033377763634604910149871665700622902247562067422576855870082950931489480125731571871347805016990575994899196716043875622364208649959694900729210962747588843586255376689274792151994596808798268604949961493157577353020290884059557471943337029451769108186339397435991809621367059172839425695517629938781001993468562630022434037821343116101159352733729942848079425825020602945736035484424931777511654301535148712005049459849306171520231709780184893307889870292294825986098328433330578860633909144393149544498239255678710302387517121152446563811100326428526690276857703055125040975519422412355454370247828879128044719628567293507513775298464822002882019991183658079475045645203139147706612008312786959057729954807942932915480551181935001715718999540510212486277912874315774573517153987829584339928468461009903532371970148003709081601091630655276131401314918316516807988104001347707578195066764413438868561803295795999833356640072544141327522624730729593369109556227760979870566329232288429460506304634057326491976655407428997603496580436972523418652537402736098874667457771616942222270231413214347599337958815131540370488453492971392441559338498541535247751125211734291227229230136842670811297817232110967824997079840885985639742914510346394216680283474533994400543789483022821115722541234805437234777591513330026893970592713372334692238947836764846270233147271411599766461385537331975189443939634924348749619392805848077539222589720801460331413347462736561306619823623432072238509544429465243585671059455973517968639585603743082708815148084675997387519235826000429406427835645042662336357526845714372182946210175381533475740794969351206865085642315878765146398394176825755083523289475977718529976852673693816941982738796174708231396295847274807123543487758787350644673449161625492986725718381852881084179126351338817201215413304121780572384078870649509049552593058294103609820525974269218541396974116009918149713062257381866321834991472603648494077559902176640923972489461870422304749176347715187627554426554556302738974851490697930014396202699113180750168777006434777441418226572157870155209057036219256026305026342943372527062032392535141905786474999182334331417287080434181350585504344087184045341678688119885658698765025965404944978879818288777682896548836770585810055676569906131715015612291304024649400547691630471516719643521121195593853543672796411715683946054460243165170691222757147522975233635125895340590370718438126015835744745123123172846615280896101129629734978800955220703814553769170903391894645367703177291681433643780855457700338032650316104650223443465046951215814466954814881491077165543136025677965263323298602434959248240709820510274796263676153505920565454613749507063908960025519969923293246647598241585378322398292307484834755725174708301180357585706620443365985163379731953757647482144225645522078274493218250473763910342098160901295503484300516824481938232407169097225309307618)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [18699996514073961401153201494478012102028122441105150429381174892123555740020669991953,61871773933444738512394859225461225606024663360404330099035242,506853572062779297893538686774978360144743376761048878134795881580,10385831767129455318485248510839971,231611125453840025990941692131408926081920117524920681460522484462495070080289,61871773933441449553853358633035692646553136277422429537193310,69427929376422546622485902118813631960518541233538,48213953149561170296924019453265748035415804764702860412636547,297423793991198609413721477,1140481351538145740030682645361366135895017697120505228,139213472980127156596399954022987095874661098605973,401551325841492018635726249136412439054025460241644390212392897943,295009779274642124652563867,766317198362320851725795999477273405657505061307076002,27585315141253940271372237661687203,103025555524946259320291341131930586547,90256201412013137430486587053071723889963471654326,38168407880761618961616201537614870291952699632095121747398142,375994821654145085757935103]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 21207881894105861332421560366857648348333991120370430437604352462390181616439566739684621431246732282528092496290661562512189932959710412234953859928107047226794512721085176904778774720185438273910597752360890390553446878620178944872555448576129914287024403809371057619630242389844050251326068624943220353673302576750604215777223264995617898358943759506057997717443228823173000065583549367430361939408760303563045467473320595940321487582777326626459601482159132587380978902064178174035277990396473531472178491437027577945013505700252716054249242564260936556516525372082740147434730430108570233509815730046636329460098796992656062277562280473650680143902958172143980562344493128034499760668618017546540784807008388571833191049481027585371952204655168435052521133858071813676976819535884076918856991630764781999509517648809743433765528520808546866771664705978264447682725836221575071062060171545845253571761753550243465046021269035561495512200631264682637866409333218372636505117311767096774678886512743173664924841592794051133774071354586901749414865237981576698925297368080278733007547371961971011673459627659137839029062853745154311442887415612796895054044383043095169476217904792354408792151434039477129770178278114570257706265305473169080375523147732762378994545036314083048836917202019891056730696547194407130384129787336217958716353440984771350761579932049263263183631236071195332747522162771185507696288727357587322104982134713494835513355082915163887928441186433545056427309844811505625559470670419090934864551081986593386433064167858882023745486845549096006925573118028066084172069052910901006747473872636778620326771835482935189947917459438053812417382036890091775831424121151910391273452778136880646931177503774919974639116837220359685514473374131940213524663025676055390923980277293545711969623056973042727878312530287849093847484975461644140142344334454814733344136541787865059326303127843916632736876241534210692653183899192955920848181634070159894767786110485630573842883531342249331275878494387472006887225804492339622957661453549668019906967715969917707721047119497593857072353808322643468835177965996784304675155637524967968690162267745661950470343726933608909247965842260481494603488307244601795178752213859193309760467507183622904755570846523418522509369470553421234914376441354996069493353578817255367841067989829943551609192892194466772677834150022338136942416688398929690648004146476912820741013385126631683514665932562930490992262493616609485313414204084150895138244656144937557984347594260964918459355509295161520124588161715893893486009268268441264157892530387608961657207122564351604482214998596786570145937954469822830508939598208784229955351766818390642447115202146334405812223585426863333366321215363411191132211110636961148467217187327458560540591078416646920532603944079057524623597802878971234988001334630746735428)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [696982703574168054883624878086969122573848,89893234744567835771048044759817388200389831347774,10385851593519833838892952197582457,10385831804613682916967308915265146,696981374102783328121069743014836098223741,2925466888982933897686519735633899296741356956392800032999878012358278,411420335276293371113226725770234392633968434461526876564537397009,27610274862710042615408065744211889521162309965911021638938778085056499474,27610274856126819059990404063614247650695889902003451834659991762347413267,730414678998536768080819000676699746796266520883154727,28042438037623453110106,3451185848992150679361423015767721039518116291811223695632283093356423,2436495720376169118737812443041,69427929485321544587294069503593160866398854893481,568753597451653501931404510157324667581772021051084738,309521316328595360207097795,69427929376422546622683979778949790745220589998025,33507749037381269130138197520109514,69427929376422546622485902118813794092304686829564,69427929463543473104354007841937185990765689360381,229705351432610773396606975]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 29542558520472591368373640428742809161979127772374183175801269764855568693316992891464013373988905329274842485160072885904304030134608362917409407416939288740223065069211519164576023561161366998286727389446211317216398729622413084294816163728894963222828058591115863508612696582334750997090615468685454795604871526678842341153806884562735149873728694581716442945634515433763869259987257239775936710313020988226358612811330566475412360745153950820767155127641651078356884006892833500505755922701537358901044380883013979015274485234997497747207752768756634630066971059438903463663853525742914731753543733891209507540756620957407253996300141827576437565852269475715437864121093644236437574318878125268697851386055004808668246822492120778177372429606091400527521013600096166284416472424872812070318714763312681110807719050956117429254046674283502818823855656773996494499023219413890956455654103428089970310995191654302406999146780514878237635026862131911408112896612291236208894876537100377273742461404355603949237350548988272611979288196538780257423716222055189229719338160656380584667539733759925070712509051950063710121177506231763381032606798397813835731673540630999883361700273151909347492136512377006211856246513569030931911544093594911448494225670398039485597501136158849787230405315225885675349629372922102404710701184570345791570539609839279073210453260215406225499541174304901706823226873105795460060411049078629975081267181109479078814220891612962668459878830563162502119725026408593615621052530439942699990726556478395863615553202295135811454113780022851133554565694977075637660140032516952334604499170234080535587445516058314688346110836551396134208099208578284570606836344673529846370648934191761480869604492210127396157518774234818696906381946189079109028895945033049754588737778266434548369817227782317178230512778223416915676876614531155347229540319958908487992654165773922549306528213199799380605596444369541343081769878369982128386022620918666813071886163850144437955644232551753615195202523423180665329438474248841999694244508958776581563411249639193918796731068346704173960012694995674736008031012459972032959591644775896267047833159628355234241212303163700394974357947238211388905036369188271510904003710726130413990842690925333666999957076213363161383526847084628267861306227275879740519074823836567400505391320172003433052204771824826581025887960508888797367624625219731756263852738607395796970673936589767206827949943053118325468417670148980731598188151385241214460622040535621498389680014407515374996452321856186243360216550893496724985580657973621760096385986381574374353216102064608263465052876037088266167971966571040773537102353291150323573133272642973097679434895831500528151080184658780693660712348523570815774509125673058006284338597870581419960682440918539766908957962699380894030250603548116848454189018)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [8475089035207830398252673598487992182680506465,38168407880768196031194623379688713216462046214992138408349833,4248750463800889492696113762468,38168407880768196031194623379688713216461308507360976171880654,33501575310587557204203,309521022117447692461953289,312683029962632247759483547161126010792746451975351802664428949849,506853572062806236291717969977566690483390670695692104569338122601,312683029962632254336553158254730446607971672065036461733089038750,355467153696561490487279921013828276216260295908925084933142008311,936326227193401237909089419885977623522294346417321484318262103508364147312968108713574589612622483476991]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 13524091706306520049701400587540844609490263451478870495915268073980169835973129413341728857586918962013788196896700308267308225122205554435726778788957561715216933632808740446630056615670438234656635825499060485093794943322148714396323658067195199546328880969511210838374657887236917845476067195007384122245952768433902130476520664696050341055350795639677983718938084129439549664799573599043583305740392342809433222973900302655809591331524969012166009240493090460701546918153359239194442060248072123294266512499860810136286633527428072405109025301257573473257260685292185466105844950048392917686399982927144939908084045267870931060004429652697849439354461349463137022781634747688911340310024462613280132359737155605825184259558013706372109161050976866437035921610598013760798273256557179115705997479580674008059238555652631775813943477439165124071140329130832852626799773540689021217346108897339522562149590823967483607753194752762461070518191282974079351692589301663351817085418986375949883506482846106853346409187797229442866695954069148001269591883624043585968179660565902528204192957886183058536829551290990235509771198038336200923606766729288163369886497027577795836626355544922667232119467477915160533121576758840766518021868117415653435556986281273753634558602012556825644859155107415944478285344258775979344159760378454317219661196343653031140385994847369933688309100577299740488409370983517351540900474708523620132173381965532393733915975193258123341249645019412107222271677408573997368559612305478344888205327311844390530197976148327970610603840270670377336081860434505906544863262946419025692786012582294789876702726238160115157427325068378581786625141594463915772135132516461005746567946586681379724007712659121653724009857966683099086169139745776118327217507819510685147879431064749424413392727871811871139196470865267025747610654377812588987182310495168252390970992075806816314557074652103549080794269378776426234119486939860950364921452261384754868573011298408820033271806362017288491019146218093283334651020769006617379318396108087900719578070579450361769920367404886712975320379158046899270750090033782875298652017559581879761345222031398261691730909557501512396179260435817456650859578469274828321791043740391915649687415038372866467870395301035853144504090470963939929976899100254710173583158308963029545120262189391246660242962224965495040775396344606907396042840260869838869394985107593891590937653973668814333942183147942632909784476263273404075947066522341221515578561218899615553003280016678013337737649950322692598239651887049153801160446363207761286411576483783263369249352719342301164575030662806747109591210319518222044615387312898013300415715959874849556327053361259015409841828792772966201061613563416548582028508425798111684236487934560770975206387640660756562118250934686148949367721861)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [31879288672606024258292,4659229477632033564650415226700204181300468622894692225887,312675597359241093285842700138408707736390682431286931625327121251,312678811750266072660202824833633396953592998193770185672591594344,27168468756448366570358671639178938186250792164792413577917212139382035314,117382005299926695625667838080049951799439169556715475767042579317286001588921148162102137,312675597359253062253501621565196690054118883821311102561257706371,4659229477632836429589187424278407375056239996266947203975,2416686261009979831313793176456,5811821791462030757718139131350469017308007765227288318858,2792563845909894029,1881851425813349385793595954062,236611995357473429665434152799663444879,3195066355654636455064978660478952571687685208411749428816378554405859,38168407880761619050819182331250565219357935524957037150524413,33588878675793662202545141379060735]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 391715475573268752410612277756226914641249896862490667710654644355286642534290639620768737043091442864483599551542122414455618244442607685157807846929262160232121365849906271390337874470978785630313223043008640339701283261334134540909921684932474705904964731051413133827734163772633171030111418496083824902449572558434152672531352474014005699890312490431795714857267128707062124225466684731330561264075849173543616233522013397178784487684107546321175832580283257903974426118483762666977505512131087663672265921752211872524231920188116870505676577155599331515068658749712045192928197521218887650501737394336286493396637656360292433946389608780952171533385279810124122109343528586019996069041678780139699842034056182742376671020882378857608537955956915846376147802394135273716672153396924946749541976848353484484706075632334843972705327089890544468727735709381966747636964511823082252951824819428588362237778323449233541602887682807690108198009555989292141812737029481153857225374237348578536021288295515902249546114936052604942091415568224594489238840448512001026621717304681079052694682907276725875631455838131120647526122499306903852037207193309216616987208068442684578279058574399140115034096682922186665617521826350748346039979544889032599135807229954737704283003590957084885893740780196516443050438534030405164374286104667166449580753023254896168951668973368146052898563459864326504098758934893907456973548711169507329507359130182615235418034940659180035005771385587529433641197124678985437775095467084776045814931336040247267280664565614234543345381622366433545277866655486357688067484859516419820231743961612293475789861387268572975358956331375545419817424365971978618459401189778872804822145781866692624541834946425436012126590592349160999307493357141519383816860090255013053144870294961308596919689154741704903550809430532449451889169469468427494695156848251751523708181638058864811846239574645766625319108913081138915762865301009993064997531644733842308523100952850900335269025487300477113499410403103543375294072859163486351186202298392646670895978742083407072092462876255379288787566412500815824598391947499277670091791952615346819742677208332060908067343301283669589791614108422232391188381298232784265883773004622461035425805293765370902783162422009758077407336386162002675990797816880484782834514293379076122008119960308723186819180331732882673194889090253320928863752448600145691310593641637007683503810705960025467875048154038806924587864404644070506102723061249740965877479396713345925054148472556400163347691437721752153799826091259985976288844676825903802833542054487084444163285401179185227829891122965415136831722692360557208120725200985292408769812531481147382332534345200308900514034322398172197347756213095337370693632191261829126347368193403937205976893265438689556175500909111131240187166936326165725973153702317143425139469223248824)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [295012731132145826366575617,231611347037748649334863479449810610203916207713462687114087884645026466026570,568753598343754093259112957949895289068236162082985092,696981374102832885623539588053488385709189,85080734133486928239318026227102831756,2436553755899456908317124449424,421299389520583053281088703043644939709703835218629383355867518100,166173459305469665462752720999245567265,35422054438827807986978,2436561009454086264556117316899,4110115682525761090597178856779,20771663611641675337846611345298799,568753597451653501930917712518587030203896505335469555,2476177510334501896353759450612,38168407883761351384448312556169859753864256131616326019896827,15542759303509697988139476519834339135304754664154250323557870505875095946236324140543]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 878807308446331767374729563039286566625210191112734387907434515282241481642823569579516687195270357044374986569505270722988147097989328795311601890697793886276874581257454097219570199724677338383436020764649807355212234518280218029745963736510125598205618748518348511780328735604322063680090754927997643242744012732971738333264725062951622394681065136942348087829139158386994193436999717260104624239582410079953207457664829844865432416652982488215299170869255266018743343485451377772647513093147064133438065188468377256296316947230844099099081634289080053391193775050443090102779613509174002099530931214173697223675535152748395851065372452083486470342855323042583418465267220438967450384370814348500187129133062301505436903124853586633426909160934868064767720757468561025765677254679341495327039086910988087845691923505418534846233653538996468419288128337094051414215620597475490221655201695337377875061065287356208509195232821902960492581710843003583534381483512452740316793855560495458522721270597480842702215516552753311207521944640674427440464182506383916677991021737284093822663731125834671105628814124344175487922353767535486011626794939339000415356400806099166039125342849087879472287864977357181571667122076652226502704225737359490310052010156233734822737301056432304972884822836107819977876143118917454793373418073680396332546187534106504081347607604914133830852817721883554108060527080824223304814078939532627767104371959468867881926829375195215799527491306813137755443704697894013968789302337675211227137351993397425420881076751906371066706009839438481667616962169183667364852565118216861027483744658937812893669620021899254727386508884909698800851935206296472019724803915385557778312583727196902041499132862229854431360650015797857561888166144214843427992251433691549405618304591421355607634768116862181283077976389733416996395160971369194823483395645135947780951946533818219721895764830895302226340021338850937173822078410324273198673255487762520281905147981916731176114324939476100560826105130004389612726001294208061072702777016494644955939003496330525614940981597987132828123250957530947131318036901345800127472860914003154810001067953173130777961674168084504241015536488434739165034784875558064645959510263110666506769736435813774016639790478438736247659739576895694417114208071343158168445859285922833242047849972618387434807409574605592219192767533485775528573688290455780555226567946816632456336560330861619817005264267214335962571847004197572891580705219087600987264034069847685305981621298768518681157411343718918309262384192378628044154856849706001825153516389316337923579891620217497708155891710147481416526319675621375104715017551332972889604492274441718983171118371537197548291326019038771336169775921326318040089047230550065038939229715250625578884176752406714020797765692181675914751291701315849837617351304595269444586955011176660622447775184015375394)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [3451274723113130780977456140002606972915415609147875811686091456435822,295009779743183609250076373,312675597089479968802665121251987012600359745381062258846967191338,568753598254551112464990465383752415977642716059064127,4152195484430813128527198691141324351128422211436300033209247548233538,4659229470324302370543915329450364660536327040999969707961,3451274723113400625915404464448098321366035109510045806944954860099516,4659352204674400529222129399102921101102954951876226766781,231611126020087769274223578716930237475718616428240941001993825459155455891409,5689192201291631128399876957669128248252965890889335363573,5811791844560902237068544719841152982942465020664023537663]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1272610212950576630808580466735528201426827999913177214466445985186745407663873016141966140858061510846806832195530633512074079410920829147551702599064525521101941124956928403687537063883825532707186810802384047396398694242725545927391199003548444382687896690139045217453622457274848649354756324297178410947139025832992871220979495289224980239309003905385006345083511741494726926583542272993776272583896463452108202204846356055819741220299056757598776674627878129049691567246582537337789545415497197885328019336079675958841393534846158020847174670365705643784898481296674074085110249287941833546521796788040747545915932440223466699842573800606822335036237276924073327374296859389788411679791541593014266035833249168581375835838211268238201293969800030660211002505376951181613941464381440438968817240412346475364399108700583294697907034513135115858129250555703238921277153404048767813733833260317426577640583154388998777607109473795540867510383794254229826877775728787783349224164788469012325103216813711656610340477222009265852679517796383286801985615960320474437352762738651936497566188225270325679970769751261280951183186619340919706165833839390646934774486980060570069998483044291832768253267686446151441630533212770559034452556916367320725104609059849997090239516379606944536121704756243134226076083982989572973039121469277602170227800089760814743802177948865686449925055719443287640468325013211341407832478783687517311289701504275442274283974875249894131427282938122584769083883813422805537265945199472572250484166616558569312752104771734732657432480422051839179704604397317876951389092449336902382187287377799104687356810568425902335277828657896999779235050326366892489696217092035406113569150194501646985206159300690667346324914760172332588555748509842649840018372526317762392511268157884742916417918910265579015780490943155379141261650815141625427668688631840825004567600192657632636690308469595313041086851018927256434755251083870177481855168976614627568231822294002855954567047415809842464216253142647098413011499348706241594587719415925068625645525293943560535801983506770825240175979784168916447071530378147903617118324650723437622439883734762645940579480455517052121174546467642104656146659964515526933987594845448260409290193902125445208112334352903093008567786084196048722991370067160094264033423906748755823736252107801830869367878077582725397590383140838965079112062534184229279933959197684584918241854478909761944502516412708462080601625151342989096779773131542438693884859859870682078812248276392946850434334537584027011526445656357028673722002119931850419614502557011104901078708269606590784942278224672667334348125696633601380987307328029678121424662038974401038525150576998039181636330200495455441584375490825190394329241194319949611694110860016261658167311862622884305917901)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3545749223199817133236352669818,69427929376422546622426478578928882657261503043750,75530747309649444857737078824883086196148580461889054732769447,2535598624249405080715551987917,5419493953534303356345428821103631039719418402148134607154,422942281430340600860521135531839148322386015756824232484976646472,76334216331780036300131130600745835362489137598983648748427616,46605862512986157771825554738743110150075670141936633987914178,64282180999837608430619795072889859649383704019739161454893508,3195066355654685548806390815565654894160678880606393553620550430939615,1690929354900306516196500247019260266516659500067966813748539301186536318703890962145547835903]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 315050344483589715433178181259687528232512799471261700298358552609950035249854332417497724750502231259951582682616108204891097012745823877010813273113388819010289828974047641312857701583580802976609255325511070201854422387405214861853078844079902218013215322500686676623066700007304845776294469299622072644604918468030961704650569907306602247520560168071021687642603270853449542306398236397145792065665641460443649094279159467593245103142758517937297539811471436547970795299505592239686148136105809578673155844295565509703713902058740669178022342594700044282526505303390336717887468911260714964340864565408613738473816595936962853316074849604196344518600485930194599025761442126355923413732252303967910581372947489523981308444914895643972324628548063416621279825700864147911117572631037738721732259231852831544283156875486452210558575782594104188094556712543267535982921269405563507992160882810827572159906735874188649840794704469842929550531804775851965508828586950559627659283957656721859899839365290188034793014676606656664174933786921414740816070177828495979832104502332109654160219932103840259187767367645746564758849903264371112922724984347454379371956700930444796649877216576635969271393497361919252494075331487376282009126463689705828237077493090515410258001136089733247472021598557463648973236249843311489344730555217339891899266305236539883947614657832019807773449135690663413572931817481540469842592973286058614392625955881244917031575738738752909464310623822053521262090077234525648227146506693517427962040335409452072063389043826790738438777043195073292063077186981747499182351029072568369844042368442371176155265677787994532170670054354523975652993479281258220769565349662578715692006332947200550899849634816242706123704059887145207186632873238326494468924524737937290144248294473975635062529480590908684894699067594119710384416743642194825193377086391593195531035307308620751656413208533329991304309397912698102978080141389954779066563646503621232798023326329495838105635725541929955285522056719085508582340148646864355401759559257416150407145355660454619175602684370487535840332019119789175643018294029184595552850935678217713506353781218568870372058851306015922554876682963711015196950742687367918526596534732932735900766863273488205819763733538255086643681162112341607007292739261797654390972002390032660870982784837994022122215397234605386182774064814339139525074726101417149365991619263366312015513940213866449769441656654859422490016691226222690565615057139958259683139229017825046436346254254552929362573788200150886210345141208219126134782614768058501521451429138713191568841318722661531298073780565622421271235714120485889756967325851005611144983633552925800152343010188411831179774000990470730143584616981255983354481532933507039105013282530530828960695824239899470864391721965184504651510)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [76334216331780036300163797707970245487622914036955649170922012,46605862512987619897921866813866088933973817641697867656518279,324202566200149372457430784097807924634685415979370264326839392919,46605862512988350648740532265325190776390175783207695622789838,16771358313502942347030266220810410968808610513,312675597383761017920389013247910181087233226948334119550087781082,26173983585523183991302024907393460302183787869036234172964920534219283188,411425557334391951025622563959468767248198325532377823108014201596,2561438493767770285743686878898958167492005738010197315132349477739264,421299388147374250252433214703815583488561981911150520244200463112,5689192201292255587381049162444227313241460774698042186588,422934246740119307736778719503815866572912911502808669628151028573,1851290281426547458974125163243141908421473,102820928354,20983304139300270490755590171131137269231064789427621626157428886620527465,10127299287640137330131198362542898511430208965049379117960,226183592746909665202312008220827247931728048254038100953591912707350636452749,5709682305685905060341420011986984233476905890,2337409733493432992984701623262,1871972089624493958834545318881,166168915708933474808785111692478798826,388377243935685393779808402536725697041698883633913067465849363439,315253630766632053547070906150066363682527080629040710385756795647420167777973996553573307437095922511984504739617791]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1117331478698574245757629450205449635026285821322992158055812816001586979719934815599612449251370061317446396634259668257712447680212425406846825387705848220829197433295012788471199116501288162437473195140818345173100639147826871529863478368870421861660642028263818758391697355832655237113305922124467492224428025704134638591987174062160396255979259165230707655955730441252623698350740222933004742235988649004465328814106178338141722871807734283946722602884565731935914509505263250113645091384278182562959484063106808031667419071258112598523226897345260092321769569277748906693616473495963016501723100417024290464866553793775984011237991159668388935358123314057266389958775396246882522856468229201104614576128583349345215110596647972304344757701551377084578447807912917539738753918264674392321602439316177263264973572998681461896372203534115135145211138561673649221735986416000744001279124706301855810410987853616456330434393968147065805566233994962827519170009524680820231746649594420207618139214170120163556838886151363950908365832919026118166065066035066148690583340765952196530590614537796673428368833754717572889023219910984322042345518996003982468757610597871714892768646554678020784179902407073991336341992877415803224730648939885113372615268917595273900757226196683480770059066136443001428936173261666954224460058814945923781357029498103260993338257164439473977376547109370379123613522538360048899730519514821067464410272297122663906550379255717235053967010789460479406592573422769417769746210679986459581584330396872124288125232959242063156688883138776689275423609150183315357283886306555058503994147624250348666035948177143179030643552125565934097433225984491093519724900533120980244459714164554951258452753673178888445528908820135545130594692969741493439089107153729563232458506820738205668679840468333843545065219768433165665004939830550616318048909911992645587703227754105329612762254760195784248603696062987593818403351485783057797186119487868987107513741709331890655972848363758137771027771183600676646208740788253934666192529432928005789635820546795518349988598291896367285777586908201382241983159118332166614085217234945072975473988320445326453356541581522246005390446538471278139778772814855809728411429827217073115108137491712719383841754046280732825746981274735148750101570117874234337530247312785237116545272781827950799130129518752388820636962899413883167120001488862944548230164154989860212226573330405375112230934085442606197530808763073024781361643187681372755118659046422714748393049535562782931295630322062803450841715973617166956577204260731547876203926904115185432474071586406960383226636431859145824937019155296852386237892573710949812655855439051955873119268121357162804165403581696653486870905386162734838254148846745864515750663335042273305269886675791113718592083105486404142386719716184567802531389666527436545224836728361853)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [4659229476536487194143013181576256550315187930839928200346,82962835764348371275977372133000033756528582181388550061087980,2436561009452933263874862112075,3289426177025678114514885316487231739933992050547366876022043482971495,46605862512987254477911039702823109701537223102934503652253112,38168407871786903094386892221597518998212750854426675613982207]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1563335653277775020051366332864818466397614204316963322800873700883351610426664291172423381722101382609419253842584072448867406180709877767239626773057796925465222879104923686487196803465710436715701730802417156784135836351693155291872811235576083016617103350641430963603336702495863732489227927568928444136069269167725699790326500477597233753603677754127828945109306198637044689377727656577909596361913689090945126953989582028022385783506451944143338799614240583940726098066681414978535542330768694106085975686493173736204335988288430897520892943491396949130926234920171762502488949964210287165885720583153969132583662300161894877887216011953455905298133912626610146403470642741322793093547278315732377044459306535130000998037641627551632093515129208167990174508443265976644690758437422607965632134607417914577429612280275108246249160151110872304255230670955950777912459890166679839599567305718857015556893389702135879901076799202642297800424606587490904325128193846911313379467395330365370087957926106016871620191770208815786550031164169319740321171461946820314638280638610306901017950323391533750904419247363987970781424694588139829939792426917303557278325833523271291149858444198760032017720703227159460703391053227644127187172859553162930537384148758529406270603925704413301743596848372478579462152231548652141312167526972346212707023114858967849709655352386576842987316404899874426679577747404616642473143714095192857771109281078637191641565517343498568206234495299549379910558649596297386303227335612468077557940780367763197606293417668235141996750978896814886013964287707022251806731666392019558877842485954925630799401613346482374295849247829343796701904646984601950081186469077419463254603635072456395013870532231669901888878497488740458166203976902286132532801673756046391321270980074987062623141565886250509911294037135815167791513545527167051116440063613285894560639494951303925919045028502216642041622604449991791243163377457494547543098405030595969587445003694016888811990420116498128067499548227331334856853587906487821257709768189343622654966316098593879659069759903397133678050573624827973545268055203287691094614027577566719781230678102757238020722023727512469862857954899153500545625671648171972703935344664412566002359481988475354603288289519530629056518184905393239095623469614577669166389063708952157206961881540640216141920369571287911630016622303086407802623717687500274442629601587314449986417924253252193243824798459201070820928599553623734773458265138954987779945348711256720422762012457851155128961820357625720206480122374320685089347632702088578914563920867913380727803971103281619503998694122008001289107652201522025907794624462242091196134116306495561863644151497620845754010662257752339807284726119215331833206938974660937375909361499677139166476753267042747487329877043348001962853)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [679631550581541857492806692411873404785927077318348265496203157013,568753598210020409440798941576443895400699441806499355,696982703330779128757996500828638848572957,526599627756046633852947275715827804354925943889565620925021216326,568753598210020409440798941576443895616872223920283389,4044304675669489289735970027949564700404519134923019055485347748044550,421296777927502049324828725731025852375641823584513137740486729507,2476109802223597346412715400997,4659229477632791898886163232754632707828228783535916244876,3525939781690832548971416805263,19797969284457918065105802921926544,404832290391767550183265001962689084301494428105743096075237744530,46605862512988350782615786841613317263399406759183914871218097,47410361497841505651776775252731426470458847010725522991669213,46605862635715393283439288220877453624023406096888669345341416,1756544303697198060578540962900714534512169039701084958418380908505625788114984959]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 124721960899854800311411612066153658606285327533956746114255303572164247213041237879908541729279911884922042536925005528592431657794135085484943711766941234949865307652624667283761679724689044989464624885219031162288609087176155479794591550619050525223220457359848521844233977452417823639846405850443137756953461821694185624353866756414013884869756458444048031500115857778087216043639284078956004355219318979360232958763391258144334574558203807847946775035129171282650571794192518119664187202560139800146331757003579932355728641306985775252509584081291231498149963926464934366926447110699588128295766075957546081185418775787876426367056318673141486742416234439093834631040800919278896983023674328694957250387637035785796091430226322968908289499603872567176037872818583682245722398322872597223649236853171127398313117183024938105862252930773150557994328591467313453353734980276825522266903513960205343861625111369016229913790176903717757300635096007722101253526111077410132312873713874028558514158527747425470340592717777922507371941431731142223131534655651246304956881884944558134983856353041510072266150051740222141176858420227932781756945447694627633431725134217845623651616515015826177640073806179932523146729911322001693970325612423341846441307607953227976942185689395109336452730656715282230543731916914831070879584051479420710247762195561771094167035636226236390591247214373884808351209159337327814341951515180943670130845281610563759266195626736029532569659956105003767053711540222202261242731262990765731165514931112783618861870406076159373299903225171481797375605460303575123285997406942695593465347802264639548084330722243099898732543901843400237218875551730051869453188815552367957603371155848074286680205233691593748339843146883541175550840429565640815419565841305697933824159916231188680098039327538225264204829567991606292924446930418841363295406129175550259263685401540317653737318884746134614565608421666430489840273128934522180873990036799486219956586235725611969772228612628957100552175284602230596473860523978357445888000256297147571287758239396692462344318443681536600911940897570320451582373846759272882435783704117958922012746935593356373153648577765916835677611534969257055062433154344006204423888900968825985237361643732385637737703976337763277724146339822958541621259197286470064837588042669242829576065794345353529034361215118490195472691322079390210307205292058815106738419683948870692760319582011510280195156366771920303274801008571585040008714583162619491059184630965131593909069595352905074149370149125709738650220730864967055189207438260458132860744234621920280002781246588988726073247151484890419243543314126688678615540504542761971533530556226397487091450030720276353569810883234016808733023172331811748504876092138725872331768913421080328626671853377670029675165163029806228620610)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2436561009452933263878620209160,37781093775510749339669,1393962748367409985219038062998486669648007,69427929468996632011816277047905748932688239059151,61871773933444738512394859225461225606024663360404330098876625,10127299287640137400912589138089668743557934924977727791348,3451278016532652489778025863253915226290428755231977340944597231001850,6277670488985024588716421405888092074307626221255500161535]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 30783743919934272427997260089926076013550732106868546956514279336242341618210121213198332554932649443969547658759271533122048217173367566666566630407416718835297154819137279435988604350827088283175230531005265931559937633834130556260975244937483534243036597539054618925223460861162055573626617482676259121155471408217629710368430380548236488395219790390881859246625333648430436255954308427012512355610288343856848845645192703588610363657109956171002705780336665925604034492147430488649961191660698098374691271273547483485017650816932387809090006263880549151455720033018865954711814779530485700117857554499176657719210504576507719750510301565976831583927861375649732981997183003845264022356720395715096891932374724526373868885497622211680581419349378554884707124768647449515377016212596303321335902288200769613295417565737888286009303856867629361235526215957672321904551431120203811774828262042246247508115408025846114222420804088429034625042142747490646711963296758578714614161615475283363322221270168989244267548812632544155680579066763930195232929416530069215635951937736088589873808208523456119977090119573064649652575927401309109130479031895555446611621526529824156193474428910482526570877974891242593854087686165835015855084124528569871915561946080846092087209522754555991703864477409524151340950606737503711992711910555573585354865778170703834957631267741753924715444870910929494775167410148205942622732090053799790076946175255327131501811072043343086705984120332545262178365708123474794889763254910288690576736674960870226574753174062700302196353515688483468550072431872626913133742099538628087983288356989047036414418069575686455849897506109895412896403519248974100332535029001685128849686656749655314442471847741852453769109152419858324651799133250997025406647584087221171410700133430089639229557045657751353758201976739757783562519483620823994761620945516610422600907275564711294201687756981853300849198284286083095340870328972043828177672991757219356875774913590937105345253544636603989024896780877571939298915228694466789458738837554071946272554969024748030356090405600720700899449980773162893757737175522101790114458661576460588648976509646618182071151295671953592898491997926124893368715689285884562418399655792092781367240747409438799655082176900365916375169277671486648353028294658012643408903748708528614797019284451116535264633188694296022515950908142895859242199192606606126810020236098839666538646484031648191059574076304934702083021273363890310348510321747820669137298656739234199602269272954969584627283391476065050064623732892085973569453074935373865746122231243173218634773850095595309329911480624026879482011724231466528160644654088881062248700659530339420816277145104968906982866029824112805447595685348766658923925477450459260859213582198225592984)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [3289506815588323179339385210014469807022440177889355732993601998611118,170161143233379113564547003594820084421,3235549071229486372148010312795213396024496238989214503836066962662117,3289495295850335602443421646746841835384602777469404976470743403389672,766317198362391639098665662529496436894567451977507602,189004443835549623127906075833829302938179672852087823728677699517460457509246168657224520,568753598031543660479684233968395233467331883113046924,10250252158321993913095004067975086011651406700510560478106,26947599393378337555607459238673594644048788114283062542089878187862320034,401541280394255041386297337327744790065087663707025007623032202222,76335859292719676877861557782782523614155134959117603271795695,33508788911849972164056425696945138,62072641188979305129183759390147965305863553866092463585682424,61871773933446200014032190130569949336301314759170689462100985,1047158848166652411916671774984663769312070364852165027050188420651773537533404370914062918655]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 33140616296713021677659255593346589134459313310250270807578650564958757176698677251937303623991580874329652122848975502288256623467351477762016522941295255357949477226181292538853919910693409550713062453429948731900452980703749907821581061943521858283111474822112890881237895215458050961607042738465029525437106976409880859923496230360300847436061467376776502446096728193670322283551778749823391721512646501687665313859625293847520724851251221156158555566055309987403342792576158982191954418685102792457280087343230793461814655588019012038176880733290723926175637602423437298760003749817938686355065172981014188006855344499114286100416891058694497428524330307663617235657027472345863677469616996802310371447942291211099794334033068634769504446755541753526751516250520368134604008492845627823620924962181897172575955334358993853935430479566125027039161368023212332641797862279659344574182169367898109429761898941868753334044165432700229727528785021750439698336309291173474687803947293531362961033516761118884705718291406904064751615563778813775462338567113549499971779711519699656580112911385002606521235775529266590186773714000788766712389554741564900623747997968701953291366359427723877206307832793142118854803228137788878002753736534023078289767589462197004798081473299516165173053544013611317856554464901473461709183938684716126007983541654498975201226589965141238820909312909530611256634552613251525605352372041717124433085752980042503042619176189075586985375278096316518872286602442150647151238265649251540704614536808168475044450863940673637172001524757602551888562245133278977878728156768428857231092190696750289723932622794438921918966837938547008672276857908782482806411043905798773463025468711632501843550534322150054612053912364045789006773619907174340549946580881714110494398881534757894590757696462311543244934843119993358961516877364115701262320127203903640450716118001212737373058308161709011580116352719503083099368144137872707542738445764495916877854672518542497918967423583303941506720057118586535854685211980466413469812713582682146972650284539548259247546651064224281720233456279419785047227373760130615477616106874020317492137779716522475227420385915986002629926350675802429893961092986416182421122472713292600082933698400242802467595537011303561312408204572435073400322682316038641560423479654854648858674910236156388361380717265982326731948912007743103491450939351868807852917683026976409772553067841924915658827535481857821515621108289592840901301524327900937928623770942688404583077046496235358300527655260197478957775494535829670845236012730877676297149163957063682981129971367688111181897092775796841069974587690261302519559729203864556037837526700584632583306391979194928608513104857369421481523422124935998263353680555553829557363922594069118187891979757444570131860790514384412659334136779183746263270037574391568334)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [6302340090753245356305387144821833654300066161446309782577,69428509473504010604949469922877277531813226406962,568753598433065985015307034823043063265779410417935411,568753598254551112464990495096731358256123943777657908,69427929474432508845824035045987714584694748013621,568753597451653501930917712511332442268540602552345654,568753598343754093259113007469914859948830585206531127,69427929376422546622475998598499763251684626588728,7846945922831739310378392953253434904256960539525280359481,7846945922831739310378392953233625445481463205501116277818,69427929485321544587294068294667341251769680192571,64282180999837608430619795073052138735673021028023672207500348,69427929376422546622456191557871161138489221637181,69427929474432508845824035045987714584694748013630,76334216331779670924672793226495681947794613873337379301811263,4659352204675203426832663471855786267374244471219046769728,7846945922831739419277390918081402075814557589085791118401,34239318913358515430506,222564868886634787926109077031234502723716000455582982702163089620570456646767,253900964890643199254840702306580653193,31141076592100663125258,38168407883761351384448315216978630645970330523596286556169639,411425557334448833401927087705327801973615047604557657090500257192,69427929447209919492148954341845085197890885707197,27610301773285144509471205698152876882183537476677087275848299016172103103,2436495720374007390916674610624,5575817922198751982117418063354489607174120899,69427929447209919492148954341845121226687904671180,4659229475074405666649575435189139196646892341769884591568,5689192201292210985886663849283313551310703970086621570535,14935993972519202694364510858472727735350788011998487324553999571081589817150794393087]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 49111250506059427117655838458740490521040041641887722373039460065055249175131395511184870805705160163085359953671155084663173139942762372342850941923924037489269304369004092464369424345678109994540282348637191665638026011210975617613696021736329740535352943963342445685826767086885666370927281056417935918433792222079302939765019914874311141686099066348745574406533577896604791465828254727513576120840070416587697052725472416364708162067546493643114714662716032708187411435282442446574922060324307539291884386881132659573496646342858961369053093682399474528316130723270614408300857391883733485043540457543373973122688618784312948875688689893132594670960471555279121917296742578748723676030191960705986426153784634415953626541188560262065621297949174205893801897810402760016924147394960930532830432894153525905814962652275560185065359101507031590997342893177196090844634713550983163331352296105460342090121306990853330582142419454750533052189121056946514875886063552267636758463938870552307532500864605290904389666989397743562070417917997108042720912821661239130604493946416668320942935238589359411816810375030335452742041691832090985800885931114531180623127734121499663234091360864769389844400763582811914026579652362475269752477764490097514597002772652743423534668174127464110012865978761776620690238046481436516763507003475861816144318531509096813612815626743699265264978546966609346559318131467719936636714642231585359318711681901997543630383600099887687397383960623361582209461226605880919938790869607179456712701834264608868169360873034689751702178371804927235423397279574245691794945125543583770049544710986659527865757806519221129684974360108470262491050518965142585067678612187437207816701539208618689155411083692426685817774156232582337786652895838829565350259857561488213218258940409069716755598092115423516188393349860145776458026807834826703814858937404683473010261272692480128914105478005270939675989743095033027339700566743883146678028387388047545076050926102718551675595932001816244016760549438688453398129219405451153726172641545969370711751475450902073831367181581251097952482405536024159299560321394538896927428215014573986083464450553868823182032248888171729149929332567631681826761165374086442546384324649714787202600970705103554750937212142718893969325773868284825615328358528196134082422191670401214679424249902394889293715019547159973046277800497931573868335836296740359696645570032410807703680060919857761273559019707956489014560359136878687233193937214882758495523552255087238220045779840524656878503751126749886526677303413344062136378916690028826626908077917016493507285966620508292504888283946361250541794964673111516253338613053613685316169057188073148557236095835629288284171126655900689273629007060211035331554154732235665021427547304436879891871878175763847990443999431193320928108731319190115292722636604158171157433593505601647256956536626739989298941039560279294781)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [8475089043848867125506464153057215196938823299,5296873355985307173755829790277248838029152789109041555078,927947587438020067255777853073492692563945300972988041,125625920423923577723664406496713336469,1018640344254869210203781517120171378906127317975059940237698937512769306507664789573598865053,22717170371062338806881139238266526,229722176124323848435164831,568753598433060528533329583084293562305669288728389401,10127299287640137411801624879559699574385922362794310559558,19959772900210131208920861714835334,8475089035207830398278061040699899395349342095,9244581856100493247119480185483183579666779079139520046994,295005645690614989957916564,1408201891101866274419007375156840084460551322931082306560355098832333824701949862,2248732775722984795545793968407536010422186,421287335082106521466974642338155402064337880217475081907592947642,3451185848992616623857456760672341493029984175268077119426940690687958,620393386517915573115673614971663047010491229538603562302624950236,28272114474948118033497629700081312758498794154748338919894522526520240127]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 45127616948092036671107511923488018367899700628152485390722927136907698596845293505609570939303539084985989872084461833705824068412051570807421598284096114928462854482011702977303227176887767095977760625602398532487903978733377751938660705317933965524121558814023589165730693589160455258108010552184472505004776689714571590831066819127183620174853216505510813572838006338780076279080261132102109263266615018277238016311567408751401045462811823437636763292308560742692814827688375611532083562493783595255288448922245790606589241306758676624243985196063128581951906867055910447480396474887129644613447006411791256376226979497406389413668480806240622206526938468855826505356124057290301747718102316354543240195198181889327578960184347727824756099301670139141317460424356805917047404612589322821507284038712380000681037596519530140815249211483798809501462283159047321425203292929169771867005388012011628152585529109484064782849863753277940151055878446515910349303783245961678799669801352520728521857543779616481715586218275987662311579164370657406795444648165487356771799341143892843177910559154375479961308846093764740836951560094148123861832975608145261050582351443392352573073379461489718254431504657200386230818109214923413059823974388270087023954547746215751811968127794105096693780374991349666727733664551891193350324219865436098294362311495839996013181834240406135104259739418285218957026171924507048168023992634671631872286103802058414902182719989557323164874424851402427218277141342441358808313883650494082051951914778400192800730780138694102551008309494235377886506894358938665077550850810421474015549365414160108275083616925383374187844111482710752224495887360104643464150782242573252446687293070263865277730181840906877856006376906823459187736880662977399876461293161166820273441200972579098028981450673597930566323950500059720184770154095393922189390362125106067790827837014022974566699421935136553185561232118366824270861841208198736256600813391219000199011890846650203032821512778467238174302838561644941443066853537729338862881063278349005765093106784063208342034534065569432536509727512258966099754313541410960358770449691366912834083232426347834721313143656808145634352621179654640889620134548887750129889234088438137776188779431402221307075724403577874297004420785259332257013579615801989289865756839759533407426460351226069643034060780647132908035932569844553861457675730846683546906137846309814599790613424492350685592935223599670506894006178071561486345612619112163695612164533743884509173019961333107736683617156739707971572855471025311907195488555881581474887315998809203763675243411052916777137568438394205524901617461820562865836952079458682647929305181853557287737586057098297655490595602577987526489284784518322346369220286544488892788269255835908873536935914060131549995452218762904036)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [5983521162455456963557423682324734838677742293372296292444,2561438493767770285743686878898958167492005738009754593274580448504028,568753598299245168306404374204248424700355701619222888,371922198754855048813273810550634839106610839988406543178187860332,166173459721432030938356900265022384493,568753598209949622067929219100680979648518775160891873,40378977591482570454111344654914757124290383155021225862818274,401547308079464739348353432489911148731342826716619638740458695152,24296708579195748833007013870747657510888137196772214395796256146242431487]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 753959984663813067491999980447221393410655032301068274800609292785505772847353148420046330805050219075149417765754497693749060585593951276894424331514957897105796280353496020127504273294863261091816935332304531772417755765201021182667288357265486932898420521013672170517220620254317822954262159588635043458502670888090618551495363322889729443284792324652418904412736275176561646892358052290468208378610858757303112335642512723327678337009471888856133313217942608532344046193593598607045797908006334574807971140721101394890346407120090772588965968292169014774396422148428968406092644898289728245240909826671513049244324371356946839325474086469229672460113667705798056909755194722361457396369131853298613933170014821219941569377023354872786059661299650247961879628495372651453898410865999138770689937074987064551095879699512222528943715026333356433296778692494195900955452191130618855588175950957134060882963907816748740345137876449649305666118100255505901219587065302052041994293100720338621980352392821890469443601058062480683292352744124303252308560011068017254559987111366440299233757870356713320009258132589970370420673856230425508772387815520297665523249257751504478047546025838821061767246330239640815701424092843518019178360306860662087640098278151581332029499292380486727084018302126978333945134222885390874089858505703983485843382889389805214368754234045848245183159232781995567604196666065736507003391169430029997588884245913917235446648510465709652881547691437396049405103458502479703747304304745177145353303519642233715245110799658965983159316186825838150238657292520458027848523255407823439448082865775374205833226087297659550171989868900220137250751791112043162883056484786304401933986354080683416918346510886527234677619112817015223505111937045230326530081580511750547723033073287700781988767613690537573632125752950568914553292067076457636778541375573638536294298165997406402249346119247806702594654102007142357805216990940183533217216413727210466591925391915458382802705231735763045445127635599145197828686521633652447376476810017335616062025395377988293397232128843379075010168456320910251094572482751953177294910769235565294407667978682642356088900408271196013851631812142932624758427284679321897961245287473552390471820288832411540107910520979809841912805471639423091835003040194757714583356979742390370799027167807840194742275252627508548833121610990880122886929897161725619139697032247577460133045941851914933167314383341237940637158664930643127841277953446399821997723075493007226094868452100833817123362150304278936157828897085553522409846912279352216630478903451150143520781840587568327155527948877085426912373550747269085289068297612286230328472737752082880428312841213969958772765829995481085837576066385809485027584058715351118156584863847293732991304211458034474557678485640620)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [4659229470324436180459624383924229290112220565701474937350,3289508461896349522674922502754633410543526461886322863464861764873011,8475089046507323117076295898864829317499513741,8475089041855025131829090343701504606518307727,8475089049830393106538585581124346968200375185,362049171018543097737701582674977758022315283521948813803702381501,1137468462165778314262324290614732088513641477733018567,4659229477266658122645927621974619792713131818704232704977,404832289508894454833775382913862127171151553897664669398321785835,404832289508894454833775382913862127171151553602282577038345694188,26947383644679344931201951945129956462681481763776674300392216764678433789,2561438493165168525132875830632020054888457111656823529531101670075391]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 350381479063843671753375968004323928072566799583796292027591449571306916030086620192405210907034035791021431787336364870803471024429094436550376749004227290308813310931000373405815506472369267588487140804395997700191828908988871256384652421853021852753930777481227648935103398846327723555206489198884627987085871641292567771360850083839268812027509500764861678411956036514822208262249744418867114502658121224250747093811844288033397462460163359802285719852534287831660939855236946836896777947883025102731248086378710073376237123384208832373479317383372460532861442229677572607514960318177963111840844660554672315753808829481929054566625570278425771953588945737242164464615588900268286984442385661750976685856670649426973748333119283333091780357921311065787690661001094531559712527781009070696011777733148376488344520499581047906784506148590175844075232646717595728957752145582204599904428869127658529675012885844965508105467610758069942024744860543315603794888148763835290225095055748058918871704800243329249388607381236774321043753379688998091489028420881144570742440240600703809195129910617758811316324365703310490499392706834688385489380994748548794349308586178421060809858231035215382669109122003438404013527314608127143306716189133128216731340584571149785817127384993202448242466991344955919462045001573491930082965918286846497916889018185820371821995896629284191613393170413256830348450446048195407965333630613774381610379473956594843762175437066828256988772100007283272717353217188292559306592495459343026851189506916182945131483494604609645880676349814914284859530290561699686599190131939253720438002428772485765183744791245510815882193797839114087017619851820530760579744569810657782124440726591429069557092069000266084314527601291807893929508578869717890760943958296079265493151190391374151791595365262710105466536326151899130661193636938001967873793784713148508860736251787690448014695849270500721519579406827880708300594662478267356330952698663566887398981176464090654940181141366549442620694714577954735670445326205442761139831149085375549761464373032322862921583903622725629143145401171378225662323401179526842167176761175970741340199541373437839554212264897820182036454221904643476547345837092717907230117957773613523025703486575264441034317324209180258581307082571695314020718101125672394955631371999621278137899612228460219524155902355221336673083178053444534921372463629778371145104447595078608245555794293223502833367176874240295533860628041935960225297796101561902082917130473607453141852824627102581062490402245824244390659023162774778513187361180140809473148406656270363428072895350867371515253307608096262790407156856257392770755288817419928584403666509474046624836901020890865215251383715781423983373154297554892720344332526186243493002727801191186850141465135112615996412450165202492)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [137389628998140082141544619695078593899122150665243,69427929376422546622426478578633716737683640741303,8475089035207830398249046821029148295156395452,69427929376426534874608506735907769340191493254607,69427929479877026716559046834328813324160010743295]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2749408762231393036095265365442722329421204411741245385941411101430552335101834880952301115825294847842684875087350295866643459249130418019215705143937232110538033155572455025471139677118419315892161929875655220421239195151474020151836461336566320240048736612394789472721720546554418062660023417265515478013185019946147452946139217373496659996861800427685584489064151579621631040625238115059064794243647943886284718166227836641914677326079077802161830652648160561571175719445360547825761833668904986753764979914911387013160684646951247613430230493602450923686385871948923365416737656440542375177398250240863513064625939687816185893928921056552415928005398945419056243229136171503190815906756389898592126391255301776137535893169531992290759091878755326232828990013689271280346178381948912954694128985629177002797638719334093098454181043575727802983651268474818101028938026254294995476983740454042524530990923618415789637188516807290085830419553756930551651709287802884302877709228559302934393957724941836834660644046649151512825612254946502208590582115470344382503267208496486370468258450996452449359355852249472409727561931077466725125859678447647940442746322073107385861908275250836877796736413863928770194960165065898505229975021343538547798255533268839407896682954881461160194909692981057306160279951456657405854531610936062157176285451286813454702981368941544161341373787721082441008103524050077642126273490474299834840030134498144771158273298026742900961144399355919289072949230636304940659305830466903793991238740945032580521126642276548915045790142305383184618420255215227051426274597395600310126489098794254409406283123118397690844756834796926712439269710425886512809370784861780083623538748484853063275201859342690295061646948444431646873899756827896875438783453710153579063703179434415103750770390640733519251727367712847742718714694219806998483715324306699370326426887926910968308138582291943583995677350844595547610831818949047251090296545506990492908801696308060930406591268490952986111011454706362038877339736493048819458641028867223012393537047700291040825088017634646550755669628247204848333333988060569996014313495498665919285595510869353446592914381763308770600445361736591925625664936261119863018358622773307724130935850373483734398951302090896735991035296625792121662489806098618130366328503202491672528459998205425494929611461511668313137781590633724284200390730985581633080918165224211971227177335231075803025519449568379759274362552345256904844353530686943629898885076626649438730310348335266325488123121543300171074213330698377588133391737536098738692466984939699888546301711982910659313301232758154672015640327078552258442055826830489671128491044816270118567524051215880208820763647794298277729758422776249995269758186334016079220198037888407412885626165206255817124529218202071407524334088439768186655292535090887106463984496755575565929026372)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [1034556766993143359160817840330816829189838]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 207 s47 28160 (Replay.Compact.unpack 207 28160 3959035354300970625556306049231626913688784522587957921914916818956251326991999179535925292186983670058572369584815524468105148433522241622970208391114507254563548619456791132297941267372350905881099087543573691079486307628749311229622836222559510463485215841404755205169608546647441118765198953806802694570463825397611695948936300076283015248003948269459969976366100505455140874729484687660799860622329362910871810828904517445150239727163076311446587271285829881208887799682510192922291630310393947189707297543338495606310360670654640473367297252383267129849192972523476722804538559936638753246564052917017689091809950394254616657720250440437615867033348032450492735640484687387672154714682075768090008203092110809017005923774694725798705974413346646557722908956146558409037627334475396157247456061350211120797555785757559652481081976358137102472562523520977626237725223646137851934398442781933552436401300233986254962856368072071633856886769245888223894591978531262771327965685093780418868066838970241132508232131265616085453246047880192693070461845434160504480448120314118235405359539176259437084539696090540399770024106323828353368529476088676933987543094)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1569275433847027002882124008051419787865151671388031942656 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28366
  rw [show get s48 28366 = 1569275433847027002882124008051419787865151671388031942656 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have bit3 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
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
  have bit8 : assign z 53 = true := by
    have eq : assign z 53 = true ↔ Seen z 52 0 := cell (x:=52) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 95 = false := by
    have eq : assign z 95 = true ↔ Seen z 30 1 := cell (x:=30) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (1569275433847027002882124008051419787865151671388031942656 : Nat).testBit i → i=29 ∨ i=31 ∨ i=32 ∨ i=56 ∨ i=58 ∨ i=87 ∨ i=94 ∨ i=107 ∨ i=148 ∨ i=190 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1569275433847027002882124008051419787865151671388031942656 : Nat) < 2^k := lt_of_lt_of_le (show (1569275433847027002882124008051419787865151671388031942656 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1569275433847027002882124008051419787865151671388031942656 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=56 ∨ i.val=58 ∨ i.val=87 ∨ i.val=94 ∨ i.val=107 ∨ i.val=148 ∨ i.val=190 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
