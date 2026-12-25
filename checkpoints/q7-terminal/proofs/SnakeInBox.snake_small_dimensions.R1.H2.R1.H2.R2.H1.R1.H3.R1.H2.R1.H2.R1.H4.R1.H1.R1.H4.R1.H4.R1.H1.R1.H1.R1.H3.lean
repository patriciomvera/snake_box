import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
def a0 : List Nat := [43759341569,52349276162,43759800323,52349734916,52350259205,234555518615963271040208902,28589718409223,46181904453640,81366276542473,151735020720138,310099059052556,327691245096973,362875617185806,327692318838799,433245435105296,362878838411281,433247582588946,433251877556243,46981419028,332092513292310,340888606314519,393665164447768,464033908625433,340889143185434,393665701318683,464035519238172,68176969437213,138546787487774,138546787356703,354085430464544,354085430333473,490425409310754,349686310080547,490424872308772,490424872177701,367281180872742,376077273894951,376077810765864,393669996810281,499223113076778,389274098044971,389274097913900,525614076891181,384874977660974,525613539889199,525613539758128,164945268412465,182537454456882,164945805283379,437658516033588,446454609055797,464046795100214,499231167189047,446455145926712,464047331971129,499232777801786,55035859004,60404699197,64699666494,60404568127,64699535424,64700321857,494840100851779,494840100720708,565209381965893,494840098885702,494839563849799,565209381900360,494839562014793,565209381769290,494838488272971,565209379934284,248519425822797,530028768432206,565213677457487,530028766466128,530028231430225,565213677391954,530028229595219,565213677260884,530027155853397,565213675425878,31947657303,33021399128,31409672281,31408623706,33021464667,31947067484,31946543197,31945494622,33020809311,33020285024,33019236449,26577834082,26576785507,22281818212,3664450022650534889795930886245,66311589990,67385331815,65774129256,65772556394,67385397355,66311000172,66310475885,66309427310,67384741999,67384217712,67383169137,60941766770,60940718195,56645750900,302267762492004626020765813,274910391472246,266113224183927,266113223659640,266113222611065,274909317206138,274909316681851,274909315633276,257312835670141,257312834621566,257308539654271,556419732115584,547622564827265,547622564302978,547622563254403,556418657849476,556418657325189,556418656276614,538822176313479,538822175264904,538817880297609,279308438048906,266113761120395,266113760596108,266113759547533,279307900653710,279307900129423,279307899080848,261711419117713,261711418069138,261707123101843,560817778692244,547623101763733,547623101239446,547623100190871,560817241297048,560817240772761,560817239724186,543220759761051,543220758712476,543216463745181,279309511921822,274910928015519,274910927491232,279308974526625,279308974002338,270508586012835,560818852565156,556420268658853,556420268134566,556420267085991,560818314645672,560818313597097,552017925607594,552013630640299,3723878398533908730531425292460,3723878398533908728332402036909,19797899945310675616858589046214833,9220262507225836201680484721893644080099473214212092465349,35421874411419402932425,295012731618624758158037196,19798008903380193011783305884504271,372375571151522777557373140,24989077518643758166367118157287637,19798008894916531484673210390745302,2436495720376259463441191571673,33797930334414243959005,20528215268028465947680331072147685,20528215258356764188438848204869865,3723878398533872701722326700266,30992789678531565876401089637454059,115170185452,664309614093530952748518178316784275427568,135204780247999487831008955497707008274907452805362,19797553283410212199752756032049400,162181556497696458340464649410822934780,3525793483072124966550763606271,3525793483219698919154666082561,3367464101453068113964715118852,1377622547479747857947681376623301908238601,3819169040028045578,305890850151293329282339083,2476144861367694263810946142483,37339525026180752970013,3525793483072124966552911384862,3459043806687236383,37931064005943440937250,309521760167618547120083237,309522350535486500937535784,20771713134087657903742970188534059,302259497341767517918794029,309522645683402679970107694,20771663547568606898398841452433724,309521760167585557207355710,99599683903,3060335283479269315645158265152,5442024358654124405543910168334980481301483844,38075268793209763008838,3495149591802810696,38960820608330601992522,3603213990211227980,3603249174583316814,3675280381415919952,3675315565788008786,46712951126,31583672463447323906391,31584104822205691007320,27451601799733551108441,32173968282603196322138,33059466045735098388827,33060024498686499098972,26861594246142497984861,33945143970446965805406,33945288098829181194591,34535439789602838221152,35420937552734740287841,35421207775309989286242,35421207775309989155171,120960507810148,116561923903845,116561923379558,120959970414951,120959969890664,402469848453481,411265941475690,398071264547179,398071264022892,411266478346605,402469311058286,402469310533999,411265404080496,411265403556209,3855521139105272179,4143782301851160949,160547756872054,230917037920631,442057099481464,477242008506745,512426380595578,442057097515387,477242008441212,512426380530045,442056560644478,512430675628415,477242006475136,512426378563969,3927587530309964163,4215817906461675909,4215848693055984007,169344925602184,169344923767177,450854266245514,486039175401867,521223547490700,486039175205261,521223547294094,450852653797775,521227842523536,486039173370257,521223545459090,49586865893890972717460,4323948278252310934,191337842971031,200133935993240,186939257491865,200134472864154,200133398598043,472847183614364,481643276636573,468448599708062,468448598135199,481643813507488,472846646219169,472846644646306,481642739241379,481642737668516,37487819673484644782501,33060583070399651058086,37487819673484642947495,37487819673483569205672,37487801648089943445929,226526510551466,235322603573675,235323140444588,226525971583405,235322065654190,508035851194799,516831944217008,503637266764209,503637265715634,516832481087923,508035313275316,508035312226741,516831406297526,37488107939049464074679,35422054577399292957112,37488107939049462239673,37488107939048388497850,110337102267,551988661916093,37042233174465932136894,4630248007552471488,1137490387857496048809680612583738525801581997171052996,102284038598,3773381483992306403339210985927,10385831804612796554405292660101580,2337458099824385562577063776717,37783417923231691837903,37783417958417406104017,459429742229202728121930198,168832240092942513931475275213832131031,20771653708129330985201923576828378,170161387157183600294718227028892684767,20771653708129330931158728048382433,20771693327047029373729149726495204,2505892907717904720897030984167,6277859095045790094953995450757033963543100989828510683631,114634297840,1399405270367841012865096154156657800417785,163510703383654836381505426718898950655]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 224901155281486073795637936666414135844049252943260722672937487571200579723462197524872531332223995570467938187849503818657571530568024785786093442560131378767182061802102418309414559278409935579302888408086721545673023514187508865146007940192217164203281735227712926005451316248463678754824103805807485961464943748147303129586361932287160591413172014459225666107649952732057086244781480420149290914722991622629425116589695454983739588877001811684322745767766390580679593657028886406795875050451230814187057074262764476149050955607225610352531040507734612353700007361270541144205033483715635199511512461337596570985456425054086392979316632783146666387754173706314448103852057493800989516768405052466664762668081675285892562024898245258609502315107823838794453567790237287410892989142129197698374466707458957611088578574901866671248454756939534340240649166678361632182530478052625473213428453970958119059442606358878568046043764057499850280505808320382024376745689057505929326214435802752583046660654146997420079619803465204217244998814907505897094048256758806189939577425657070307277225624141795085385003905831572055174455607688331758393513225555605480759593736867779570474020339257318017722560344436473800774091397402037179259415518584281551546557576111032814709373902897132316562776469842283297311894560967071416007065216818859040719763294577891526076226272030360764750735343312898044955067627704714756613532058898096629074860244048071490580458628750429326437962425749216435284632518783401527176016552807272755493276096280632515867390096245726858851877591319836851250173138909373420901779745113223954869161524518927771712433154679437154934739040303152050707180648341721483378739864216504327518310888577285199732761752850426384639950946385756911186302450338659363983239819399683133757814540655184852567141259377091069231980650958478800274712201349601515776619991542491288691244261508670925566226104235665136976418999027436005557289489405152711172391498932110879282649967636801505827319005249737422387894920276796818986733919507399726152129369125029311190823057451853112311784155734117548039430901585989385119601769429181812288752062668772943636224723853451393586468724679415346460290282270049213175816224886172980471596834903707029680024349379905511804210495237579310357470643688034389292521982514698332898062037066407029338323677097809851600742849562465187995825038985271232646686412501681647368631295793224120750313979011080329095773175199726426805925839674482732513502739288246890448787585677059501460550662935845475326374664171042921024790536881816425178178000784541919694650097856498102821488661449443863860510300139541366368815596850905693937853480190153524315692391603312335759038944747009112084806681999375330389676304808759399076287337643415665453836283696047572817050684659021436028958041194506380210249609898271848933360948941997285948152992279705813397043405609344557355721474432712170966163342788507131827015568283839700447215270497350793231391159186444526400259306665735722304253053307349954195192813890463594277649556324243350508700009969431126856539003479355738831201616619087959492770512306046864007309186042618364556051555041146553536913721331772154548841604604322651775488231856699459154414837473908967659788239611458763691094646322812925791526713111214481015549124934200723228092755242364048598658431144887101761934735575767230451266782005336888754565249886927193664844587395325992486750013504099225455793817673506428246972717741635620995842749955600793331011072170258712269205958957505322633025481408142569379053163612562424032241450231254044274190175894590290605115490271946246806731271142278145463960458326103899049591733125719178856857678937864056026582769293335587545515199028463755919451767243376169123940441101458469568723022142130760746255305186608838074440990360631946079014195105145080064943024243638661642669649695866356330619341970841533505566573558858688679528981253856632193846477453407129309169444343320815435947777910750391526849600992148561644709688368180385818603250616323844598206878350988506547368224410080769452203929025384390371228939555832146331895525801986)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [110875611677,101211935262,3733769827966429944173468783135,3426765531565534653907016159784,3464769509604656802176776078491892447948515255272231193722150066229878,227304030166014491901694587,4558164018255499901,111948763774,101211345535,696978715322273213097510593123601095463553,1361255759597547911805004421529551280870032,19798008903380192885403207074452115,137392037979602913309452565247773716846504810680985,1361292978143728781569580381441751739339429,402469307617958,1377627865365445133047878256378329244537517,3464769509604656885986222185047947096990990624602528358181403311903441,376077810602725,305890847827435921559163642,4248757717651027156438692467451,2139403411345411222045949891324,111413072773,101211870086,696978715322273232442685178464663237694344,696978715322273232442242402471338898133898,170159358411083247937815052924868105099,302259497341747723753034636,95841588110,658863766345693713197981289656494737462162,389271950136212,3188915816285049749,20771623933487349766230045221262233,382673269658522,170160413096382637824875289554914743197,297430878387738208871060383,114632070048,91546620833,3367337155829752786761340818338,658863766345753137946644446753577419543491,3367343204000643734258934485962,257530865491579326502671307,3410844678550916067416034229648490952837061433082099762484941356438505,33060546916242468639722,302259497341747719458067435,112483800044,3060299007143878265346250642414,631625222361400860412625312357990850499567,168165516694704442928420559279629308915,2505891697611493489949565228025,37044485240394988852219,20771693310113359990954494083666943]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 27540645917523697057072553462581437670827737141872712586956497753820925392513742514976872675377646840337905735514783509129016790632989390351305315596987379865988339608966504698759256179935009209824609538321110776732673418584992801988986279849281052075804098533308956794130746716225617331767598157776316975294788135264283379693207141103431086961884870918290156239353835811167429764251026969426345676559541071387792352257219130267039449219300007605957641014092837064743803729111355685373232972520218741026739834645053585215617442126554156834074761129233190227415850560141458795703005714286228565970133865335345405597394611265085307844283200225505539942995671043633750644773407075342458586727750978638462482405007474528028528739252583853414354453610979481126842946525000718148895214291586701879885253263077817541362834961792299707399691138671765866321199057182497877710956836964153389663411039652713803004206941746207055396537897366875751202391242546220810125283236598055895065987840533158036084639227043657881626982716341768544339795813407833884706192118974862582841707439426093874026790332713183615586216595081071300126152709123317632230930607560313373112323949462513837463146453916735939962661117316504787785778226947353216320865187685703777956668615800285378325668787755952407557357648916507513880341465133370554801888140028461184798082670898379109293767147145185819524250912900407611508763659052060798338717226990620367164544812387466491438367598289682377959045254166154686369846606405831009699326712608189767444442060790296892442429255029259636138159634921191320293203792384437661127994031360206539976153244191453330600015365707330314902642905065919202608479191136979423422393592440619523200698834996890771074439409737181396642598122751987166716797463387169968316312814689685793432761397849160314273801902326403113997637462378145992676976443769456987089547017262388460104639295677525125224989982825460930693758951757149827076911920687389818702690609139482189178164560908710654091715160973546636193370312723150216171214577001773356530814066913076308269420409945517929085128728312723294290702941038559884535692341081046369415925797187931444688013872695422087964788748005772022471878191975890467729263331457705811604991096468038664025108456416450552447305271348358561588133785331640142869037124896723998919734466963002726888516994691300962490996112278211492627749299000513237598845985067405926734896041674478208171993357487054637867376429898924967530771795759966282187423716967067323969179558863918159624350238025477752125546639780859521821323383209613058423098034146221043800110724649259749240715089062198929628869090523367152598403646070238302785169410809675730461220592507901742618802203515293603522367559248826096639584308224520368750951470130928790216940897744697784948426391315078675739675645310630049876551593399566548312753828374002576552803744058167154210538043956339587734828792635623958070247624357385032563035194879806407974)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [757356368455954778541091834901693657136567612188038236,275159607235239617199951386381386388576,3367337155829698736959615800435,275159607076763946997125635692680582262,20771673451088921181441041186231475,47963552415404532176054,37340479534194119316664,295012141214655439283819705,766340219020627838779289885568400648858392629529711815,3297006606999295176,28042366043830084113636,116242683109,30019174585553181907322048366580966,3410834800902938695952679305778301837385962630103131505929282544112969,113023030602,11285505692343544169766191274552645283064911199,29370187000672422627866527957063008,10385851610445385645422678543373672,110875743593,3410834795278581975272113570730436737325624631756877104334434445727146,30506011840789780014169704448693676,302259497341758688804050357,27941558715332178009148585103426043429212331342549297617786386123632580065,37044485240394989376995,295010370147111172987033060,295010370147111142921770469,4120019211105230444888230467046,1911609144309572045046792852972,3410838096532000215609360657899807967567815077826196380214538642822640,62850280054864745545078618284077354407187478910454,418008982860728364064896518537406997428529510067546291524361491967]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2670688669171926919838739557629471255777055866794294408571612308950321094341840929842855936552082876455752781020098377558823891651336155568946663001586544788721550494653522779808744028935935014977573044984600365632836727292696430405532731932942860426604578859652050506945692173836468282653135979813164866971980928734348235351111377554168740487071361184485568107607097299696979107037407940275031753526438253507081961129435836612822410613443084278143539205933911761964496016146949810494458094926751506753961135394464589716735213399905888921007787536762076220958067491809136088629762300375511485333840817190801028387039638032979710792596450352635229712706665373313756660124110565484119784668549111509682008337167234090784267297965916377804023160600330191968379765196784151152408826814093202857779993706878878985200233792632203300622292251149269186934657537419743329701674741303645689528082281038349960707182502473498970547848847963793072108120971394475457214578639815307571272285989168015377751717541143361086112292416504525244855313905754550027243345884305750681074614454091193622277252139223980699803318999216754497559096833331433254245683039526050017814125969720322722319827965654414028623609957864697445878018062886819716993706299985472643945899118157865789343569186827722018391762733782853311886647248880183406292649947911402336831331286341437392089141062196626714548838569775457593827291904061871789016009720092994605944402516938714482895543678773783202859796693165246514044891847439231802982457034521599598004856263120040727567492754029390982214587049828437578202690416625854556868702813250092721321809676769470627209512864036575987029695913863184100279836783589460256462252677158684231514301695217645940434825141386829779542966170288079742648506265440864962602469881249730023752992065053182397098992320131198913070779964694254086531907535747734612838383327524826656478665110881182613045069850929633160076356039955919805193895780649112903030667867787854580309716320110954043353827506389419418446876765490855016762133289227597226905784760229374432978957739451005292341327678663033783985335702820235189352909410050284806366465700643331838762383952513697042757075074343411498345047956968819043795849397546216998540211603423839919766784172196597881901318211010520032143094278654078375464405805550788624616003478738303175639078879570399098823231386094953891721621695598439434635049706373807342609941860401766150392760136056115421070371609066950625462922680037181708478103914856123504062003589583691258282122805418696496831923125540108910184253826448731646997335068083482562312924857717445076500194396409144956446037476481604655864378354525914687524919306104674449123615986240337648751470657209242574989043352323965848979542244878600197665499356236095984258191662820574455472840770175767696171296707580875282463088460146290067685013659689641538963998130308)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3733767409819642805337719969323,20528254882109575451477268050908774,110339331687,101211412072,3387146614605106005597965981289,36159041524856930899628,3545613823508074340164679440083,85080409585228759550182895928864970471,3585227905355520340315736446696,1377620548850154655255303502232947535419117,101212067566,6130691610711990407612601510207437837123242747944148178678,114096838391,4143687735260190533,757338830302491444153319368671699345596976644127365037,264782796933714012697696174,3724005351684450394136693708724,3773381483992360453135567820725,3525793483219680904740856797111,3723878398533872699523302987705,2436545287220325404174139561914,279290349526967332749219772,3723878398533872666546276145085,30506893365324092436534244784478144,33798524879930579916740,556420262860741,37340479921271341324231,111947716552,101210298313,11285424011281255857446498534724092687455885280,1393964741398493572571391573540635504547827,664309614093431890942956027648264696371188,664309614093431890942956027652663548188661,309522350427382521453516791,11419359156883755713065565757025962237458388984,4090301396164705704361229621241,309522645683343297752045562,5174252061458015399805196285168483574729021439]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4633366140684288590475052610183680246984013798736372780562117843670412714974213717690237997693528853570641625429230841447832935085014540420276887881697345863545906213865970326404083290212557450888428048778161281665932472586502811457380866907841561787505728429398050570321445105094656721531488835939436246916879709033696548809942839480561665839340589865216682633039714503978952157053109412263849163539829839892995931148521803478496195611460473745229458426982116165603562678425361622016478863678683086698480482712883893047268167877067413921467407817406128634112149953249863627147155083579347141350459521224309860051468024324915097422471129235054402194874375657048540025484962532695990676428336561071907696739861193236261012629030160489096061073585776084203747309509007704281391206176653410939909044010375985914167232155113715825022797794029807669374154202481447911426653475414963548889134608125418506371426663285648485624003093344165430755484935167862749720824099127351458110525136346085638490261050577160940225938143984871585593366069369381134446841835737636970489149211216686581657476023375203310170884313282468442611126680100048995999361516284964429850332735303523621234305369445811186578160047488942671773817191193793752059596054952221312160672298981996312496788553839845873991546584168154062513214896319967475793187113594354891901221867202759247642237740213561573111744245291431690673747897852414787677643937843874112900459634042763772547200932917414429296668350046525451833222704593192884841890856492890250131045183639917221212882890052677815754653458489280287085465355229221834990553700058944608898933774548844244566813121469764250797521733496754567394894135823823596952168899826234018756648323323283142963864369200199317974259626582980278807250506156723452625438649596452833127627541263078100144494872375464838608360569790568299582647752985927669395039821151248565497793554240712511198277885190431913871946652407635721654250302887050140741194923550018163164826863863649650670535193324641451481412603891103325499991868931127237199403678851505904519108287980977319176213297549237986397897167558015719059302544863037726074373614870689964349589899853120799226131008973981344987847908019169994435115588276290257782177573805672977870279845463860636962028127802769872269880950248405101876102519871008888839702525334350754066381281435678415246742229852514969567775681523030443716415645744192085050959284932792131202054740682091057422903177472661365883136727553177929456979972662220657611333489963353642420854360601928960660413180020366276411505244401655484806878917869912628126301586108153173881360975311407547213951305587641473260330298230175938011160953128662970252393685398382291997729773781434075863381785209482820990056070248862515752273206395543088680132722137359675254641650794628767250835985988952967189493385534275524798250030157607229954381476869208691638998666676)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [92448408934396857598928566452570860276637904803855,302264220284744117965887504,111410911305,664309614093431890942956027648264695846995,18337378265199348238056383733438551,35422054577399292467298,20284727293401215450129747753408620,560817235499117,3837530919917459567,51428221643748985795513469742518484327373878590176145190066459,32912918909462147307804,6130700605523995804767041298908349644755807338656545642784,4125668937894861089,309522350157131351112620324,556420262861093,2436545287220307378778097260838,22717170371062339221214503979587879,22717497187232710561607077348383016,1361292982525214582860863865667549520271673,19797929666753426852461062468540740,2505867516882050368063757490504,34388856743289251207498,11151646761348331598317585911633837668342339919,110876399952,102821304657,3179184782133857213496648735058,20528066695875772418876772320418274,20771693301654273436540653080844779,33798524879938096110063,111411239408,3451289532052231657817699105340521715764368860108924893806936630008306,50825546362271637883388162723652598947306569235789086735374847]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 123579532934645285092098761356786351330461084355720760043458482107064011566768842821478710557871460601209364038170257937737757458375367481593639582029711283889351884858215548808643594887906861720158988733883575281406765062000295921598834702289793551300857339951623860609879753828863357622275879558035628353654269841063480300277496120407028882660565687545050658012486432626009126312914712460731745008509701270442028913351989492982035727427281348795927454451799790468345048649549292017042061496738021429839302437401971087878023273597144868490034952948774021858677332509950241121832275944684239402177273498909729884157080849758065215404491997014619658294370498357102338820727575348503454308273917294272260766548807617097332994893645567879435795727159234549048869892770602834092397802441813383351602647768114512169728073814472387242309460602381510695287632649455665121421283909351180107210194090341262309364584327857781476259935041369674856070251886670777990509429732010668634690971885792599615595947332413566024726976802368827375050869584964894980130416194071233623493308678156752606583597461889007909586622693277558183795405232686332760974209373571797285246972378996331465351384615302198309978827153364416260606006977458395555638943207776796040734595331192342207296007896175712132232183911317923992484224082937381999615484340196463644497886588219072385903048265034866116583922967616294264441136253924133739081873676598416555820830663704807919592415633592290526145869304573636300018497512327668953146903895035725730853734147514198204361095949956390397807824989112420554800000468914817919627782273965226903030123959449933654906511905315402096944380090113852466830650744933900903851430171388080211368593765913857722936528797728632451609184670612322619193193324127237046496774137225561722636909269896027638797598500247478384817431113079865589798405244335665678174719263488069949115751615956928158485001068184543334856063498164777411107198444488427543135351899289576913034496881128787910044159546061184513867458426987238497914109134190544831545476105783493682354164942871830360700555220898997871592800230410610702901434337489456955088959542159599335183067494976617748636021741191370688461213831343072018827259786085972432662535498228637874579902986816219517685413838748527036120702638053107194662188264281014646345716995223619053231305386518217800638955579037193653343144780372697282098624526155842834604210700094215244258783474285146493542540586966051377822734181570581995995998688850991189034145172871514178568279605451971684892582338773720116972170143227364376622233381380810927117180017711307597852095810906987684702439805762325723578419660658154217948428973222678606868900896689406560140872920828101911281618410484821283015350238454011527127014318336402549672860936419944464666242665861113341932238505631871726935748138030376163100048)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [273244834714931881091111437,111413271081,102822943274,421299991705600671102906105198240867049467489014013756525738105459,162184964378319173215183153337048144504,25151445798270825302425736919587449,51428221643747523267927511537354454418406276154101122942802680,308304126421806471120231161,233350725533622075967347450,3327733957856800478182537337595,302259497341767517918272252,229723504830265335642757890,2416692307115412004495775013636,86177913605,111950076678,2476109802076077461208628730632,696982703330798930958641621352487905663755,757338830302464220234737697809706402724575042390104848,3763491271455589190032745700114,229722915021081259393620755,229722914804866687515204377,32322497081878637583130,691536856232068149970167837660586129234716,3793203040733890052310565657374,3060342538362460707106332810016,113023687457,101210692386,3367303305168825683815955045156,302259940099654083966475045,30507289554499599320766981722610473,3050435380791761079496077876011,3873559716936424237,4486097646648498990,3525793483219752962342142483247,37339470982985224526641,3525793483219680904748104555314,30507289556917450959996240072022836,102286269238,302259497341767518455143224,170161387176995478397756489813611289401,4630256836665088826,30505982130228837687531035611110203,103895571260,538817878301501,116241898302,115169991487,3369075193469049664,1862074615858022669599455451969,309521907741522755330186050,2535534551182082530048075471685,3260977809441561414,37635663859645491682119,301050571450086498612484936,525612465724242,14929646220678252659882457786391383,4558128831200369497,2476109802223759511185823538010,372358007887384040822152038,114096773992,3367456857047645353179303517078,91547016087,301050571504129690919705497,8474756887048546194588623287005730847936650165,309513495017344054816709562,1399409255779554689429230941960204286827456,3477168186423909313,170156843362579415745483772752447839174,3098610698277526471,309521759861312199807736776,2535534551182082530048612277195,302264220284761710151932878,4060585991253355815747913456591,112484326352,249904681062567996982391918669844487121,3260942620773981138,479409889450963,152214780576929233297872165124455013334,279293744178296237845060568,3477185772706831324,2297839181240643429174569278429,556420262861790,3050362845242548135563302149087,2971262836539134603908104985568,309522350535433719812594657,170161873994442458800343588710858660837,297423793991170010300226535,297423793991242611088366568,398071260978153,2505877187993333316507334777838,24339961183164980600138593871469551,114094939120,3981525156077116401,170824946321165830320366159333484272630,3367343199720872966578720349175,290176290326257328072137720,27586543299884011492598830340905977,4558058453864946683,25151356648453666738968737533434876,206049000827442283630419737829248146431]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 463349672484823850310890701684939364456324269237037556756359039382635278252026751504190397356042962417982899226994754725016918678817466913215345222109546737465110636744750218042857495982517053959740040895263315250802476957429130295792084326461814352215305989989053879922477487482593030408689212949015976837953382796078652988503471574371581968581625001923606268968924088188688365741961376870302967775346142359727025779842015181667449321807918236372208164953706606041304013134274332219695855206414528005730073684766906004280734130852174762113344618723941557499172620779719825789862921683636750139511337923508107324435000664958049030123819922909552319087523157720223504335161155684113728881985249578066485546585614271613819413327806250229451474207148853494641583073186803828804381965215957082001311160045511151907536142223910453557429382751393016980760011704446370730408696060628454318758656783028711444821674806966963593946224611111647226175608879714176976023814305862705458667193726764360873588730953814543035157953388353637239981408955445128013616427687332193143051016428777125565225009689018116733722656293812490812610678918400315521427460337878269519018970958041721744503990462157365687816535314996958087166881819735224784627537221565549890098145086909409122814824039531864308496545022165910890167854214085527272276997535771288382151956132257327773294362884217823543506866342851059007748771253916337575705508111268567572663233201514677095488651675214754103065260079150389441101823206721421657210801578746103678990744019200360746834504767660825711844614723554634092316066334647587864736269785712400602605068309652694883963432383438681858728467473739688863791414671633099553534873322269756298379458105970582766780543982152254547534378771994262425322791009005104229590390491868273527895314506623248058133793570167982703022082409064467235340415742090668008000737457161908161191856155826523349623167496075817807931176732276818921018591738305860746236663154229579771300474593784056548771583009609325761880572570455458609751792857397139105208012984258015318366473937647922341727580938035523707513796244555299425822936280181698633396845286190816175848000008895034387849157934030662692001568062670940686351552274182562059754681680199017936239271288184265426355549300301473008970823399996590386943069370859147324836534376923372943852990204306759339927132864151951496043785083113086421735651565007510980558667986343191705075494707153667946637744290020780376305481643448623058888729322675683730506713207696359923217203493218849474495732013879635201703316471051934845676554420435167396508909599533743899468202601065645040649369877940416822941859752217806634562923584877242139184071263984385666916296860089298344927591183272797949749287421899375116143037584830355545403725110589893198607506555327052064461202269576643271375608483407243394913535865770902214666270769563028749188141212769513767315857861597637718493432356745117225943299226733051600036637117178614857577853387935206753558127612478687665616221033139585803756292009492702788421443260932099852854908052656406607276584053799467787961079230612821509324974509142798341245418771704774248953501285220788)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [13827855985172577886860988621878318171516640263,199404727513667444517200717359253691402,309521760131561170316041228,19473411068359431344913098601667599,110874041360,86177979409,112484981778,696978715322273208258412699375977610353684,295012731618629172310711317,20528215248681076870153557364743195,279289906678977981116521502,4486097662754626591,301050571450082092241329184,1377625206584855772932120388746023237393441,19797454239742374013706674375662631,218841106616696555875703849,138853539312004253908136304476247714649829280750641,398071261109298,547623098326067,10385792149421420763507960182348856,3098698659208010809,4107661106390146106,37340479868448875387964,162184964378319173952458463128876817471,20528175640647991043404181798165579,305894539626554149828205646,170826325673629719019530603120256785490,162185288936486913341763872886028016725,13203435082390955150362924989260442791627070551,170161711675737259902396982686874737754,297428516916231213524130908,20771713137713991721917798349020259,309522350427380325113797733,96378526822,691532202716999668798188919050690333285481,80427868042682279378929997840485325934,1911609143276103911390853274739,295005647258153567938288772,57997752392816078757002,35421784280022890716300,16771559798554946729451851602696545087358540949,116242750614,309522645737406291200908442,309522350427345136446741660,29045579300823467150449069700455581,19798008897335121065679019956116642,538822172089508,28042438110221288938662,138852424307416091686548127681707782687872733060263,3367348039703904180576147086505,138853539312004253908136304476247714647630257495210,295012731618618168333966507,76334780415873525074092259571224588336311935517271012043300029,162185288837445663945639202531988315329,37783526016220892437700,20771713129243689511078347604139208,3545602941995106187784695782601,29045609021056702072276827889769675,1949307559597129923700308479763719740759249,3525793483219752968948070620370,30830530399284500837716258462801108,2476109802223759511187971022039,3545613823950796195718042426585,24989840239634091834669517110910173,20771713065170178295593236398021868,3723869935315031414004725882094,2931641501136716885981953989871,282916241343917505790713072,3733767402735228284338795322609,3585360887933799914052468940020,264782796933714012693470453,124238924657035037933445530778989215924212600544508,1399409259918265692885807814021342661614853,92450862571773994210866135141348891605734812982542,568755060826716778341731242406978031644836136219286803,2505892902848324621792047930647,2535570819399428864287337061656,37931063907024174619930,170161711170597271531782439770377952539,101210365213,696978715322273226391857163640258417696032,3723878398533908723922275441953,1393964742534258963756700154739577395617061,170159358411083247937959205496339307815,170161711735139034694778279778997411117,658865096222746400382963514737704817696047,110875221296,2416732202847744537838707055922,4090355797825615492788354882868,3060318349957280364977865235766,28272923419817122873154158021890281733619099415010450552384434028984016194,295012731618618159744032067,111409929540,389273023880517,2535534551182082501458357329222,4161697735454432583,231612120087247868697826499460317002854827667476441459596660506266709456231774,9087470332275108326302838331415905,9087519874057114649233279112322404,3819318589715684709,309522350535418326652198247,112486948200,3763604910925408868345191472489,4197788104585780586,2738379896786754923,696981374102783335374034364892250561453422,2416744297419774144177620950383,3733781919438559667069225147761,696981374102832885620882680437318565535093,30831134517650892392133446923099511,3477194574166564216,308304569197718433746853242,115708173691,3369068596664081789,30830500685095894923902849618713982,2525699947904505646831986744703,297430878405752606573141376,2416750341606096199809630346626,4341991255739342211,525614076337540,658865096222726593342039800743729032371591,112486358408,31436801094388406164873,233350725533635270912187786,3477185776999669131,3733767402735228284338795847052,309522645611279106643565966,525611391982991,309522645611279106643828114,143572851294920413806687008161421499796,696978715322273215515804990182242567003543,85080409565404792189002574067319741849,309522645737445866371554716,51428221706616940717610441848854717960971818783490683749178798,295005647204097173703237039,1109316390876112628080234274224,3595125380450553594401579933107,556420262862260,766340221563234017966235706504263957444732127249440254,74444962808275883206897397428308286975]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 233772651213397463990604748265676633503939456308627691263395269597892005363231758091015672258390503808621687459267808698798521882766768725206950743240622332476287883123871164872601391270936155210292147554321586903508413085335436519262634434056938345305855026685046077992146369530214569508778370224353267351808075557425019799208861930373734992139179400241618602689851678116337417071574045886524906911362339680774379500935872969391561481621624407903570416453635080877011235254722226314617101472896157632041814727650379759948817089025445861972777899449366834527282750155106170147096612877617422399143458633077891774643608171570030826826218295896950205035477546766404948194324172405104119832174942136427647035240143362079547555131507094550758181598776009479775718399876640176122492862315441785199643085548707656922312756471843980219670136518721038630993127454602178532761035684835057860280546671522750940408272192128081788132388185596001664000118374099377687206960807704616933297525639287872878458945867536922991700502537642224567402468912933957137414858262884698394449655163336089327156086956176062874166343715188009606755565872800367972190385012702529116794719040452662665728693043106420239697328792506788505009774262395301297323211741219120398344831713100671310471817355706606072112569993949961060328977127118637227470338762498794217557698577991541675896472896266263312786421654992098681338428997489114721719040660218627470489560298193680058776866499016880807096115814997442937454435172956402907749750005796261647062385604051534255650652671823469922401230018117349995640690826652730402107602763898069144067564755256808965064960629931852513182406087800313162533097118404802043245162154345235193576362912528900400125117668865033964690747179959234144167411780910613052270078765222060705130018036697211076577313794765631028620649499205110015081704763346405188351701588272518379845517371064533265027747546727908754496227196968848352893569160719902668452016790478007589776655947811512218070584282744552857200594696274424973332097882257848074741982074880244390753203958243874892263762452414852134868001494321124924578398661698682505835319586045473065854740243075368697556012839197017515131119454925369798339507608252404163367631442607473624208109570888152495985668720421145317359127323221814541032810537422702286458999817715317872687336799157753457910540988868519721983861111145098560888700077159661228559150626412986450754252449307990968912156547154837990648577613983390539496247750915531771021282323582923825322261178928810706586764471169054074438552713213978208701220536805786823427940288493548729691313423737880186089187212851942605586099921869214134540622534295129266676923210338758516391343319099136518382010387876434275616575839452485563095135344429887753411966147778564848268061485337813342801768341972492015275786968394997001149143922597011932369988108316863223006597337526147858302951998132560786648934590752751673563694384332086733942472473012321993190988043016611990607046800904899551725114034440791028412722843782887308547572223396189442425188647165764287880857114641815728201813731064997277531727268947503582927857626067225781055763206565733177265011828886984663731766651838740240956352662577038107775457873948317466621)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [9087519874057114649279467459517952,51428221706616941475781333420188534801110253820066493553876513,309513052259448690256649986,757359291325414077458788436044979293433164007839014730,280497946928769688545795915,6204263369294966093048923061655606342434098539753989119833,163514516882745764719829533313758601052,32765291012639431532382,28042438072833595481951,228896475784671549603881501304736022852063732487097895449470597193279667609459,35126762484450406375285,93547390017166484225997474654301666956527407112077,50824074998915243237632847240157576741480145875497577547210649,33507749037381269292298569625706407,280497946928769681029603240,416357651926853605068696012768511153045111745349701359286405210065,309522349418450825159221209,3451292827882307558569008140088890256559449389988989919853927271833589,280497946748621297888272374,393668919435255,2535609513438380640742497034232,89161680968392187777643227813705583186922759823359]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 232230649909711184799054796544481364167927760339504649796762802276562546772335059559372568595480493825719519737839479061822353806732689160043319926952749294300205040558699628320943238311459140638388425087446997466864656441982023440704922987597779034046746414104062824935129895504376719660702050807056394141436773563428579120024215876638422075432820254460570535438927535893360509369659639511446990840721222252213391547321667275647685290355639774487632099343713547354209910140785902125529055749591498240437162302158325619885921040252476461329149072590074633549057551674073266304436703113060600571182804488882780281135609223416769560918876623335168496338559091451889055550385558322171947049452482023825590454762523563266862686561339455828844521617317111863937857809247791511094990015266725294628975844588942447433185476212361222127252404623508633914695515308447996951962322153500912246903860634504973885975911508091642052142672593526671445944047399820007157015168137061190831676243102571532690614394103728070557749600451115528261449231553326371926415569811765683114397782701820792877029173795481340194089296862387161456992191074753474852440957818481871581866761749067736855951421023731414071700615889463534978349837928312543506072044731058675586969133135266539161553260318904127225066065047450194058323227987954055777451212847189157113719823601732561831482457814453076093067425537686998479332873675616981499615053642293384017900068406346399287084905313576477899096641889232468304944469224891856370941659661895003501319191198753548489015225119733616836238985758445522882096872275455695817473335801677141263614605809321027974619638341935576394630942568321616319867915656779796001150915985747385691969088727591688057050629346429510604851959763543340159874443542712190626089722700173945893457739170188818548692721889399514327059461527726825574865284203085904205016152706469132295891315372007330713676733891888714078384124927230884594760169554505941535499058347155914158549820717029008532865439711986706387037408761304861593860435906861634378062191457079547933278883132103061798519445577442050693848051744265961425074333751264797348320900147677525658326592409037061224647636320917523591818765998092649536639149721046933486424190934162724384166124687442336883329382223977595571711139126195656935925074769525012052927307186425593232016604142914649710890582078923418297698592720399700312371115362792769765966995860921781831519970405784293350176761992960639990761473876481179758480161463583773340552720392570265095589573661247889064846998550492244646415467120887223169422713697539993261676080786313983907488257596822825169011676203323932141568941142412813677889557201549293364240838419966345006382266201063371391159606883839929632799680451338524593220547282689595017967513822995189758778626429041968048509496)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [305890849899091750149595278,2436546502197433750092363538575,115170058384,2756530658900353171,3050464403865959064571037163668,4558128830395031706,35274444596012597584027,170161467781682027711737359003116609696,642511599809138600658772494793726065516707,3367459260879326734260854464678,170161711170597271531782446370132566185,50824148564688977231450209680378886608793774101515964752240814,2535609513438380640747329659055,4558172851124183221,297430878405752597983207606,2436553755013400604274502836408,6204110717641020739682523235683600845378412692437593923800,309513495017344050518040793,280462238236165933109083378015422733664881991706359589807422089006754789499102,29045609021056702000208238735565023,5397422868256738511929983410149545717218877665,1393964742534258963756700154748376978825442,1393966071762383539171636484377970086584549,93547479530516037246098150981759872784423457759465,37487819673485448159476,28073360749284037327021974102024466,309513052259431098070606099,642510937061181814068339217625901857284376,83493560601,3080135061992547499192058257690,50825521821370795600613849933071331627645209077107725624582436,4485992062123254054,24339961183164980600140794237690151,27747534806420633693637208460534057,170159115022168004117679893565305266632,92450550056386397454507704150315031603097063530955,50825546371232832986773942591997087297439353296847057548386764,4485992089235235277,1677079671731478863020802715933140145742291,27747505066844438047993996780544469,112487014870,102820979159,696978715322273208257969869420820796482009,3793195786736214438385439810010,696982703330798957559880169818921497076187,3783299521305050705862248571357,3763492480381408776064148611551,302259497323733325243654624,302259940099654083967001057,25962752021863695313052502594986466,34536448719079703421412,696976717179873870962226688604103273816550,30019174585551263409874401182163431,309521907741557939702276584,279289906697023172663091689,2436495720376259463445487067626,114634498539,10385851577802027062339493645984240,20528264794089861336606986535084534,51428221706616941609814493638102714295962454478200807133880831]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 215399047776332272730172812403687710607557143599443822482377437704880572193910752338355705280736403688438966517884908182057722683960691469161270210384394873507073547647544285404623781481150739163806076632752915056883938103199195519019159232983922527685530863233393392376358989636162417360194192337589867739893469274740664414125999545744004862270970213014676150486266798539300092237754703912487587965674369699224214730899815869365557546675641532939702263956567366664319862792421529569249322419837319120866214902470410327199962348510368544761413771078958584088107574867215520969996125643459538419287092973446597918226405775866424640356578734028102825869518186526081483564348515284741689900402142972686584914841184362781848367086614728380236154313598589546409394122731575193805462886167090247600295121727920966404444628817528612467011855773864197033040964443650097715240870000016803060386573517798571559169327796759033521350386635190886617658010740185672390949283664082111846174141825182266782468853703351652530053893259478006894783995653771784688668265885361363937384615196985473635239185168681347220889868804192996734748902116993283188343880124540235805361873425837388846285696247265361751363240008041887104151974972532764246031872422766177412940465639020681502449258479013569862581090417218903378593584497901453372313443100768777455859022878256437396303059012439619816445907869458487295422690098889109326087079530576882546896132952555664035252234789798222730483792072323791499011209003059930178399927461492212779574143536645038821183395245977133396357756201112528567189570748592126919694696761421112016908739279547412041956111618827663150999132866880354303466064972405504406668229364261853639853882580111021386983738132552172295701099694364038139747671159941833363539430965176735132650101673234811174789408437672000668882375331424504284759901976842317069075697097139382308243142124089612168993845689311987579296950929313150522724234459759718134044427472882693189598637284272145415555476594987595094127681106349764285442566167419659015683972957074975137938990837049956524225521219945105943660581154395685290445465419052518118825743477274550756612126810158117401808552381117562831069601082820973462750464109575671554291556514046114179926360912795476656866745981233660614477228615196729314307310015485403657234239328992338802312136446795209296783990227940251191027177540504277501783099580502054577410179840313764699450627898775644586241035905869284426986592323708142910179207620001492892345489541150720789888577643462395962623063077591824298740089131125916927636368354452200951796502205005899904053383986295815436133783086681508444093048507908543971873854909778437830326483479267682026675207311927872909871923662922673001099186579826867946523835106923351052671534310725235940977222657305471761176718222373645650547970386501776148348776132969394103277840906461162732266854431045391883858212944445901104285114927335036015746732442852113667796044413408865)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [27941626106968109149466795565517346766641687361503381640660542661118042810,110339465932,102285157069,102285615823,27499887380826845916431176523316530118054142750140054360557660007184638754,763345969905319180997004626877776125535399675288495026,50222380562476727488105783234400898089571154508242395544560575,6155070858871677001438874050304513025142223240174823711699,302263924956694953518244820,173989355043301957173276954834156294218499767013741828193880985547515718432087404754487912233890964994600765297655121391228068863]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 188273609303098736639577579675468473464784623408737007294366863439898730693668224045190059851957627744699016113751267761775392589323323686020155792647635274577122039647504121709854698495671907356198101052713963857498788831517577114667376475357479312323802361617515527807979442491473538582352307309161316265500763385894430478461211231443554105258783712430769535503836569909881266815902736548499078427125998402370009066636345433237549882359671402840539131816316568814690760892905109564284342147492739622332044703680455498484988705653443226045426673520688410179257805533391232686235691682192132324529113679469062340575639946942768213375475648445399718058788509213573901749724960113159263378244541892697630363457161235332080646396618475315194652111674518520919379066505915278036045932108512392211601349795384253372863470256766372153584519479525245515311960979029923287185314004262767395610981843410341597552810913649996250924827491783847977283183984426440941101184266289967215152231372227567375624734543386432106725087276250075291044035713858587897524036242049905986348600353553930875920477364025766250990727849303410529847467207693405821646252009378120203406755535217125846024784293110349612787064797941111047114694155623969713821818216125406274563101588014373713920944756272051821100606526385953894609403414627427317843542808527202856479369010594740253290075606732623078220886048961859958033881455054917891056708953685574652118407085597061626551295597651167622749718296626342888408267020159391843786363454360705186634744827229529824599435373910889816499540123574718261201252686316627255581772512213795785138156890894342848351558791567280518352901638803256914708363150119120631378311174348423381824097085210216067597744545129371547441693183249905901821444684358158285322931199078046700704665291694668501925711016416533090052490161220014384079722891167321665874271783273149973943786321440626410920695821968161024784980577387963219462254369658152650034377492237405174152020367191038540036889047529025315895463693624826027204982069477039585459926488659270512837231378027389689714764753081893696677321256321286857799589306045930830039330771302699111207739283926127327477464098777591507888334759421456946866806437413200705224305885552354454412939876827990331131425877719760693946091712843586605305776580803993391430470910953867038041333277759255905330823405013986370038660781062213341362774455243173048952909373170369187331180849050998723734344090748158870742236346187118986520833690337738357204852296244761053182429412215085863058761133612496441784625296290355174363298896416416971837980213591252741917608071068700309939670300491166206652974008012911285850634922786155863330082850251611251236888502339443077451490862199904719815651648777589142027802022002886803212101)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3356826042287483988147642146751201754161346161118224455256091401299085,30830500685095894941917244101141666,3945494161643087115,225272782343529013268946648089772622144142545756552680840949883876837650507059,3945617310974354788,2738375498203309443,3297017598357251460,27499118938419068830911476624370848671102207862786095378475514915755828656,1845486197616820086216336501530560022289332986675453397225771768936131135173207493,301050571450086497807705546,23071097871457483262829707203726098074254333226352748618381474685086727125576532796881,705670396224168652401347123741661199157644565296769075700030709028622740199938236345972016256833004457006315595394008241498645986022647055763226660751451647]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 826608571446828455104165523201105836260387674719946535584362760734838681244585245987255493399785573054438296554078755790127653992205361660544076084969037213138222777649666249032720601709192097246148705956894304673543461070375987891840595256987765202033773982570113910758873358201105996276887995978261987834829823905158313688761378347887476968240031166174707342978847289909282863718680891536522718681088425800582150033386370121426095675676817224096597440393004185885752032593220238874460723648787862982070941603954349785121420086124940140143294336798012744754439759749548897782075991125282222195663781232718150775190600308682745785661018718616151797474687519426456120641943100744836238687806420838629910927418820309937937031079640647859901536196947346025637498645171053680839824948665587683497885278559463529248690034925239342848476666181477929616578510278419776157709736129948706163016243815813177642497770273584504945732277150091678365149690256487464869753049260550727543958185215179642189900846067332326649299745324936706912760966074214331138992300213385180578629917845624322977456574722269019669633552116849710499482794894669981217002571158630453143630999163911325869919463129107185574796177587796232020820734681235355380385928610746421851786849317494198408585208950707358947296246048387363455694708367627626154327101454642682490888931761934170398008541329935372906248948085654129465826454984227125470058719664633145722958923290141090946127874643260214432346161002761020721602645900655136097567059003977336146626100446412934897063559205213533567135126252753604365753396919807054630646514452748148198214979284237845961122289436188667287423986652494829047782093434899063929411320339052296265252952706389319217635878177368296335872087906459170859133645329204058420095173274164538417846838813821512930527421932044743223534099266999126736747844298453419652829035266481613465219555735266159934371558155917697223215428838207017801943753901214382527059850377789673010769229728039585879152868094455128498360848562604401620391544920883969840247135465637813135044018183155344470720990372882216492169834808196534627380536404762824286390292614623617044075964244899694257326822840205572048313895734865113450207968026862485510217452670124179771469380504444459544395383539664146943583822506973293389466965385721583596231770893562591843353452446040628395175755105807514426058195371114479118570042467381485349240436774625782814349542414618523155264082268899315239718373156180358678324942720113147149135732616033725738242978408793956517678438217987637956268979838329299430530023562736006008137024997935558709567418713339663055941956207399270955071964842910205356627433762714103772184641698101879749200991711390519510429043002720373213461089595263595372841250204721414427173268503805357048273619915932962557)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2377131424497985585094594012721,2476109802223759500195539691066,166172161171846009017239628406928254556,477228047836767,3783299521305050677271725024865,20609404308220521720150790431385270,631625224633317973171051116414002421966521,642511601837438983355489249093791047624381,170161711735169264629589194559416739521,113560757954,409768803990171385271928972992090057881023697471418159792821020544,38169290759838893850112719161000817657931862580939093571446661,2476175090564203125058901190535,29370187000672274981851931969136521,30830530399284500837753645079898025,3112712111113736897685232884186232652925138963136846944305537753977111995210442707,25377987530959931290286469264078629094310228724485602976947651417310537761958654814207]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2389252022712631318842054541611745220979765876950158049602558382827296985636550187135612903472046293944953865340205860866512709093634773513563825894097805758375199938015271765836372742077450322377238523202634436094822676924969917276112503798661884429817400608214001650799162075016103604159413719322636303937930200786047592138510496807549800559229136056973345112647101576648744408118464850252132539321482241678605882922323505665979264866922229643957010417927745932970290966491678166222295693008857436365132458799474211019127524675783059000799154758531816528313814936724713093059039367203358727701986550440693812993056360530268664124332483485618790910224829055636303400794991280189306676674495470874426852569743031747630817279266316041592404102631307890166976546172603214364188726678764726162048760924671760981466736355001228839049440448251900610712640594589912279343895368472000128474987258550991943276026268810912207550444018895603653005538779621135186557510704522338572715609506541590805597005016096911094084580548265470257250563213916222656662232849051968098886729536852305309308586117384137720662559571757297345044297735556554463294951309382778986766026536431268456438801781639851228549032622098547343370451646777523991511819448261262183810953185994149462838878574367409019298124002069226260622029069963708729834695774753502027841020036826458636093209036663751688621190668453594892172186473639022201681897376679140295097265286209165770769025310306423852417369033788136561569386035084713897838700065865553909121811548560471320888385224003118397743582446410197045060059195653790815467802172997325360860040820864753174450230761444082981765720689116252910216058292025121605155080688152248629319022109993786110237697683865561611916385404098655544603769957409429304108699054965305034970237126782217364091311513410662397794649393686919504991747733431573229474312600513949635509338058322566736664071060922012608055163667773640679336659525325909116478899005292164831547414186081444291227241860263872343720290932699134048088311497006121663492247945159067068685960593387760849215998244834962257233074751654472797061608304655353576878477788973388610016681600070502917157519392981430802879187147435431798750047651843291959149545470281191841462802208429846011363249363899556099845131574177131852288648891566214786484206236240840169473370674484814894613179154905049708153987910023971961424948873134981932860093157260935023707130690884131896657118144451230919097801360690885944579401352144824135119898463296304393929579039025063813785251615908128153977992684376431904525238825114093210087114670910080808474728166299868355406506459259137931968377974865437734861957136832045124189008554657278724191051104976192257779723952130975057452465233148842573079897823027520547935074687233842394969594688262842085139433322423721983838753790845)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3525799529029460675010841683971,220752414677564699644807152701689829241775324428582924917895844407070488963124,27585315147302701476153288563501109,3801394362704341046,20983789507208775163647690931641786094396357555582274484307531507969206351,760352814284418429838828994917528240469971541531174993,2139381646253133347252847028309,3723878398533872666537954617430,37783490022612003596375,4080405129847539761555057649764,3451289530244303689525510116529426124428846113992107356616042061146216,309522350535363323956406405,51428221643747523267818602569611869429240435985142991379409043,4149722516869668241446404434213,11285467536179980158020958650670505839738267988,763347063667374123676696423987826956620609337254914513,5554170313425227856811615791365874220582740550597688198930121349835227,36750238127716932397533,696982703330798957559880169818921497078238,28272963879476950641914058681585822759937663130339216782755107155360000508,1361255759597577618739170046010437883570687]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 8781923763436562569968012853807229275327705701037507593018074369629595832150152611364439498978588293547466899762578174509522213800172858426367199936890313813651404514199105319127150126484036012669391468742098928711633067856499196160258242186298631975946433724179799295802586610086445547580769205750625680715733339630194367571397093514590931971851246262602666828474460831692102997808321439848993817752680700239436185591089195147452331401159389046045965572050313435750397511682905924843018473904617811733664146863788260446618605262772193376274815899242632790688374452491021316320234898982678440585200367300674862694844669663027051445286414130870995639062280783193273751336815050917425798750841372064997584179913286293023545248791037860599272315752451234787022861857506038918739195586643670924490066595370806147718211303068002357571187122663784314035724147810997607955402778015795986261526839311236413120798968067217836293656156040328418056347086761512408177984092209556759338343324203818101648773019645825100803989546017214591546477887940730389696819663586763845986946502085992000199574780713519726894174792201369221035046545545251351124506580872113757692268340523170080952712871950885181827639445827912087619454507039901906551822931983857348655943576206454498883907171739062012374323463725195490034302044081385562029501371864538055574932776741224105349610586454187841025210366114952760323979167421783485377764642697118640562254313787166021837242770445771351663209684878843307986500858146211423359588419882619971618470333317492221797467725037780222541780202400330908917103391948191102956095105212383641921404403217446187529123072705336166502472345047983592534898944178324558593500110008152868113228794985226706393313733032633530506658577451093883012733598644038679262764818214447449793029904404059264926817035753400641363220429912933241048398850327927332592447500442466859644901592270434329902889801101666473972394364161130379671756784547512786796345367299582298352830860487872225131862821191804660609965872846405071262097874396612961059005087558086011181911625120393507625526660181064202309354521344871558284540187403139224923560564222908195834620304481259135290311121594167439273831980125689268671776386690280851505821966485193059459088539556529370911206369931768947322989118043012728408629118934045055598152652841951060258302786767417280091426989736681007869729875029031259318500497700422468151516283907072885524177315236199493095879606910090236796093763609753720017592547852235787889093124508309444398878024417160985564045875596872348871684359744558597125182210970085550747084879798349864649010638497091339345649538295601888966609145229489690958212903612662958605484851503288383733760080562867698917089060270637709357048066230699319184563460962024987213017825461039376752779226907795962592594352492030607959283861228)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [29045668442178144994629058490051098,170161467781682027711737359003116939867,4486062439456844472,36749823435862002281146,309521760131561170314996412,3367460469805146355487904246461,547623095970494,85080896125354205694685131956690922177,6277859094678139993250210239134894604447444523445660854983,11061997270267706689821433832448518973616532212,10385792154261699374935314304477945,1328608593064991703392811674775628544551720,34015257286514142084086913760151256758429967947180727183894410158739991341,279289906678977982727236398,170159277281444832740711441588470655795,2416744297272200191594118556468,6277859074216983233479270976134365239625884044643821071167,3477185772704246592,2476109802223759500195539102572,51428221535985525087381345548228329610171526437746483483552676,127330109599728721268250904831292409788588359894361231997715186827486891563831810203757567]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 17256460927055230437938284995443718508599183815659817299916458934834640206837306486864149877724966596039334239578806048506906662382362607098848846518951929193815711834986917190198189750469425172361125388884019660656776507771491814862769675612317753553592685988913262752285489732729760010472762043667693338651271220772118071086114845953699112080778739045398196586217722756133332028730694204555371765919456439525427906082055322765810493353189440913163965223636706010252956764869004597337958774697211082263388075394062393365264201482798935056758279773815757759837830787913362024825588788422122180189924070424459509430744115500875555679576986577633851465100222773538724802267685874359964701616338836797094163065328668761966833186618161574735474664930892652063607898493460377168362684102912025184524987741929990825152866906117437135787291221304467100582849805452363659339013554215285973988386131854984921896370661860621659534461029878001880428653952503395586018663954095715057425848730689602989315628052816761672226374291407449431274715652564340447083793165056544055267767308056697257853602934533071440058118602747980939359763259675848117207029287791391781523060164097623462694314967663188289378238023200022873064734689082599198926794488430017619564523446587891831579010143090280402572461780349382476118741121996683643361637031032138150148954272882064187931458924987810756214458125210277675874659759468273723911416742479237527942648445521527598240040767706363344774394330726425389009575909457268288429874816175690432946593057605091517507873983934770101962027844255146020350675854336144762870828501514351394096816051618132026439942264380110211955272845532899074923885611753405737454419133729011134449383454625624965775178961149129045108366310556378491643789059296035424517787488781362206779979332677959505501305213336670536050522509072745017360108773113572706715636953629193635075612655150285640375239956897804734139464296734252399204049173828268022061379168259328489177112532539626718227162276969684134806677720997826554749995742931867634961573941129837241031704144424254918182302533024923598985563001585502172934994159817370585755257651588678542765583948442097167487272273680813731676513569741764889071415246931304934227781365609338642260297888080669602596993866405014673721716680653343525303485838242357766202945447359701704624761141750212929096482419619045915072454007903226644424024604159031957696835132025463166459572873222081233586975300904392916761675864994857109874902430586720523149390531566287839509457221223220494360092702628560959974509193075130866973810720820100863054448570839946316574157268427325607145356870103380205123762133169024833311126917958918468670299140712296629409159732963383739095077666610604524803210377692655165419276750958671473677793463118322495015053358041389441132536024981417196994436101167574025725)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [110875094024,3723869935610143290387059747897,766340219020627812853177570525229904244864687102929984,27941639586944657483649517851607673222537261973686598155324204837921270855,287758586387105641174182986,24989077562165678022353925388545099,3603317359603592270,67236212388796002448579178283105525177158678490193,416351425041932101480932256406609673458792005046110549018382609498,20528175640647991043404181793942619,11285424011281255857445289608904478058281184348,10884048717309465636845983480311356788608642146,255111390304730586752527462,19797810805165366242174784928132199,11330139849847424168029233195932877995197541487,3410796948673763551611625790234298861310425782988068675946453398367533,50825399090030519938332353962429051365046230846692026580118834,1290496966103637104383592736926210720443707,2129499888817248675023968480573,20284727257128865654763462301920575,3410834800702610887830886857184489312531937969817071670326801749421429,220752414677571282868387126211350021786980545093043371102725797103202244406677,15360982438182965421648985781708440446667723935778439859325891452893370562121222991272,166171187616185033736987177361410174377,20284539115630631654817051710467500,69180148836286295111724157760784438850322347403014840631572484697362036847827373985962972786944028135,1030861564252376073498900915718718630730275826993032990963138085089976900427853336718194159103]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 43235857371602614477707121143168209172603509560410070402797915290996654240454466335097231356140043909718373750938800084358537628323381592682388204116786668615673929544811387219084515287089144642742212790378764205263446618104041947120317166736967542271904532923465598983678889228165761888448314142491511646057004751033792742924068574169553444399227251445144590634663775311740053271101439776900038720879503231121632970410595284937149186992174605070394835532810395124886087162162519948488012713326055874662513374907800051414906733452804812659454036243476322268741475344365275023823535355191889401929427045732620196853200647273001706662732868602722843760352843658400594504050628838034659082960830966200757097998559562235667340384520691845226271851273531759764481594939708179520056667538399956080655129583433687908698402983221643933505163945450996097329462239491635862628519427474220702102276870967674563011016399256018409941562014717803822971758790634383456608470261385561023264155087573798350748936812084471130338851266571469134976591179954958667345846696061030377897142402959362888438690557333939496310904434352422745493958707172054326702361644490832903912905796253900810310845021058122457612680158926510697923437954697035693650285571070723705344206006698640214779229548591402354798556867301896595154857026645648745201633310797863789859396458926363199360041113685531868296060410180695600984252226794412933109324101575312954186382979989180853631583414150830623700200031510749634997125067556320264396947761248861740542268866586165865197576418153927609450827041596522911718013931903797401670872639819030681200061235228940314224979863218520001269628376627018028314564189163903602839890281092528378335401458999248704711590951677380645058993710755527512900531429880049178031495962167495751093316467175632433085574006815327346496906758439228003725397637930972391712543273154122343284124274936506098845930138619703644596597736457067284211708498636826046964385110103541312348995557539476180845523564608550994523208296913626221509305090364873386636457080627073343743413528068361816445429404787368334045064241502883655637663272953126376482527997978119009900636601706355363033665005255483066212979115288324583241167560478179667656506672214441056440599076109236759681532966196312833633756573682718197486317293789613663984010333648102198315234671502758830638749078084769349782128436080438637801039999520440728514647311534530368039075823802389714379235599390724444761992019991443371280759465895500778943564929408760219009478186413830544233230057492374079504440481459474627841074930473732443150642498025101643894621880872882495314950546258877777968941324237802889780417856636835073139860736977329642359157538962206550817080947165370313374235716154283505483180112344993676381378422614775712130985213288295204902114208849300770597050578705976724451107848981924)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [285334240503034159461445141,5787337779943092292429278167093292489270271858551527747102,15603934672380189169591523299210264762952064449279153176370132451563861948728607682559]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2123684685875566497337689864086681764659498517150368701582868301382444974546541682755938207814162276872432821303527022529642888314932670111133569319730599390513152830251157623068437845553001362099812193014355041512842067245536825163625665356355886796905472823471226199512230333157918212549568544263505572539621519538901755432312989145633245032711868232552908847249511492290125050084693026516957723988324970616054177401704690944077784883637161220800770017015165422453110774923780342305425611047725410808323113714083198454267324743927133879459635989686594514904795878518284174341171955538214236181968832498152653875433134335154324851840136987516119873873956358973180893639937774060533583410926340830441108256663308010129593060774280134208858614572622453570863171746713112419336073899833369076248265547043040563548601253366087234783153461924484303135875354493646108025695174362156631398624963033279081908389824399809685474692240040188527856933425497976475796753961039741455938104732980995174370659621995467412529327151688174673378279999579103433118327834594052707866442951017520034144000113758655590544255974936031114944529964248352231597056826190869107869395656118442051050747597483895384718206989003447637475408718458462214249735641328414328050221411165998455504084062084610486204352288578818527961680272673438706145106384003156980770372888924351301748362337833213335755246774466774638569257578493210548973486801825669103526719340703600096737929183337670577760123296044723432016044134005090306498377277030468039609155262624237048769630601925051557074295324240245280965392405273819162687859224942022168137653307287554154281284746572072055282538980818770914193812223961752888751852521899979368173163850361130896435529674304496629894548221155439356544627145871545395300130608314465474855796279373512083630267064000632118081240084656290777335832678879528667705404981253712038173067746369671213951729077671071913139275346572036956446720494102283378601681832386157899135295321023781141895381954734591565156651125991360939714665207514978516009065841595717240673459112764871314152212212152746191359436423563576773554988763654380703696394889916327729007100599675523353117911160538685820201819706051621974551003279788952627870857738530677196200834924852144929685699349600906287646610299058251077995951053807648643255827038887558877582180976734518917286115823803349554158403491805105060208219463066917753005672495702139760068251569252753720119090888916522089581150940987826789309767110361825077082756697250932666967772862784894910693391197919941524255714043025914470917790359376440103856741161123561080297130487719275923932582733263806377397452408861697838126439024087064697045316873700881439202527645325384763531914796104536123426218710233)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [757338830302387975713491901467592313622816555415810152,50825031312053896660625107241530514572216696607367813525319811,6204275343012594348178618151267169311179616300651772817583,29046688515652914812053868636319928,6228810256079591262602577222299411855252805479567363158274,50824835209494617538671331726252823543297198269611821136523534,757338830302300863427560141220945689723314022753677690,15879491837113401254352266877494351030985732482,3367337155682124784364033814915,24989077542822274594695097619362181,11882458751859711225864523788060743099383011355866605111850658453531440655672275921403089098027472,27941558679127261270226933418841427660213419864458779860067411287163711997,27586176753570044172759066015838719]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 8767164116236817181629911442445651511069002644575667529354674084251202434753735045830888851084087116026180875459660840787973826566072814463835903886988930014428258643959773416922512156249076744546917806991340772519347134349607636507599637053636928955493504462346220797744653206143505112020860639426276134671383776561368738841564863867492178161097395822726833662652358058343543762823271055488308987219186300918581789286359818556237558814091616203370222159986380231988593921160055237082283356603879783865403849810839199929358253578791072562249818440848693557794433275418778385539851428551585690037287218494087620602775139515646995157827900494525674060944975193389083151068151773100337169322630380271694071560530984565557566471528601776940597088156374241180937747318304822921952472595893343014802781267642085764152861330456899350932005549868692346047158218488855893549376745141111004590303611957477310466312005847655401941681550389421172477523638821635791673570305528291219072963270997131819615258726391849170859164467200435539070105463101522626565423580210506354732130402660888130285902927259230069436637483649935063226582373261612053819845749108611279003888393502477235726741978840536392387437545464902788526949009863918581363809522998257010185692859464407396615631186255858651966177280928572077240126816131444065422015735466296479981059055387264340691952213295026016664413904559916168406500155464362859730973968257049141568913529140116040708684909100015260435276525306318372653213651850722201154260488444624489525379942298619412272441238966349318171841133456216267767124622199309656382037789024217591745137770610458949814109293612672127938361739513182523268695760687467895935158191270695761077525401110757637202385863007301850862185359343763072914572449562696272219892177965644237680510800140217667414420487993842623406751001021779050531295141335801257964380912414881846228481590919390312614960518016862951866181213308633306026363522939697387164833747942960046566810741022193197820260561382454055204273476934344632270073541456937868472474406363922470398594022331007492712342701908921893829103798811065726927751503309135198046141704950506407043622258551488220584689365209584076424314432013011021348903713763926434005513593958954776091756386900782658627386286806140743648079190800934381735223016372209984956226633535339833035602786585459388091227728015970784983697688352675386200577422626128364476069693964420556492761481287631649803476950255364689081496468435651995017909708585320032373392164164829522953594465851715634494721824091449135260875447721812260366842311912670920035886333809152075853694240002886581411400316277803028572389387956397486420101182665124924027544877205970178968192508097449985151331754660989674709429081650377)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3367464096582533135183515366007,6204272357895634127533746446781522059016721080356789203880,757357829957592083517897723543355628806059325693801386,757338830302279057441234535016959471954376851335328712,186109120091663261662739281865320739786,416362875039470773795114144031108581707065847048046492098113745919]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4289565295147531733419807697073619335513009042396161588994636181770939666006538662230165249742911396566501104542024241772768130573382961320125836040934465760415801919148074939504869157056084919702860942207984650029468708373933516609168137754686409844187276441308469635229192415196269773617063697358303247791767915092051089165358226950798973477684037041860152561060503451150764051956603831452077818771815531992211968610704880856348573645195490862525697730821582194876580404614011361523237607506613862766806691047434313537485497441540838924791771288395143561293305024751390937317044929155098004485596500052903322711576763610087049965052773654810641250803326836586481023656233138071234909514745016046282448987410705411640973026201195681004530739997724142757381059883820293049911208354065735408621400672966437323859592524443070767716923537801423872727328039819095223534275404311543684815637349301096783264429929254847791809072930919216943117916056158340399873646913283088761536506682929930571774489535060521043784207543090522588348257179066714215110358848734188969971341929353276503851820448538937083283192826961997835964172302795618779042735386841175362506500117815930011272747337815227013778254974127701466837446509996210305573166216580434390622912673984828657737351083128988535001870917279501306902070882224345725947022340615527118567938333977626899698844565971260938186700626915616822646654791983150255370165218639673463737852531680400980611651464836634373718711311709172534710677448414454292428610719195015242154556643523867071640409062843384343496538216857731100514508362188153771103189872850047104829199816617137779376055475029027679217838815160212323623629844545115206124749096971787615461178508498053038649733547321268669191139750322478817357814626827712616336845887028615601259866240904308648049005333019418341894516279177883514706853946133952254321622046433725572000068347538942230796242143564526223559716169842874635714575601952794424988657463037944552738094924445004383417263289230061154553337694964768872536114568469826439972516185716334570330699410505146934645333636333483090854166389801588402988719895113430844550806265403701596758268987112276148342205273707338507680247496312552443144309682786648013497002200687202254804658564594056743620661122684008124762359109793592977350667871717794706466606718151796058577081835339217453281297516132171263690787638856293281575617419943506101958814513688945330813130064451599346674385986439017895781293758081296328977290984499464708232457374923130096158541971165563316601011576717752542173742776684803530528564559775420620398033377045718602771166427516611906013074706839604262025607331265803028550011596674066202800722329618065253979317190344821351948148164006182802951165)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [92448587683383674004056950075312435495126011130988,24989077512599129068293972283929709,3070215825937757376390993589358,23041718632864447039367595415975023,4485992062660523121,6204281328227085424592622365123207515497317944098944889970,20771693327047029139418804737717372,15361071409029656347620607541470281501640441042535096660868430180984395443282281149586,20771653705707346338470061759673492,24989166711986083212767897655882902,102285096087,696981374102832883203326639481998398862490,85080734143412212908225375046047020188,255111979915791469944419487,270831999689199201240921251,3981659311526524068,4414013658962212005,3981454773641163944,4269898481625085097,4630221644776748202,4053725682061685932,3981632903651669166,3981659315284620463,3981646104502088880,538793986897074,270832001112411451891299509,180151495297674999057134776,223669134248026608568677565,223669134248022210522166466,310729355677684741332579526,228505427822291087000515787,223669134248026611790427344,551988125054161,3404994012746757332,393640733717717,3404862071351424216,551988125054169,302259497341730101502031067,3404994012746495196,393664624669917,4630186451814724830,4630221636186813663,290177175409486957804696802,199496669594750504970532069,309521907705524744099869926,309521907705456574378947815,309521907705489559727781096,309521317409670403855234281,37782823437078512809194,309521317409705596817257707,309521317193497621741450476,309521317409637418506401005,37783111678449780798702,309521317409705588227323119,309521316328595364502582514,309521907309106805178381556,24647768764693959980279,223660869926533203548222716,23319405004424556033278,261155133526670053709985023,2684468656881677569,2684468648290825475,2684468656880760069,464033369699590,2792555049549378823,538793986372873,538787543921930,51426676648757380702392109541641172389167561904665790019187981,309521022117447701052929296,309521907705524752689804561,302267467199971058545210642,499230627214611,499205662717205,499222037280022,499222037345559,499230627280152,4197854075820389657,4305940466877281562,33501971603159333483805,4197854083873387806,18418309811444052360123961214022950,19798008888871312018718887296775464,297431763849446150641562921,302264220284761723036841258,268414002007485336626476331,33060546916242464486700,23319477062019666851118,3405114985064248623,4017696893364417840,2864630251074172209,2864630235773351219,3405097392878204212,32911783980348633691446,2900667821904901432,2864621454981018937,2864621430015538491,4053730089504814396,4053593750060938557,4053593750059627838,4017560546137945408,35420937519715295999299,35422054412444897752390,35422054412439528912200,25238064575066624406859,4269828108046447948,3405097395562100045,3405097389119649102,3080820601482786128,3080809606366508369,3080820628326790483,3080829409655305557,270831410744534701980824920,3585291941550208348,2436495720376169349639012365662,6130691610711990108163453518867212917032941180688046273887,1137490386564041931608235847858963338906681555771372897,302259497341483809823372642,302259497341747719458076003,302259497161586142177211748,309521907597407567254336869,4629977527157011815,4629977526081434984,543192570934633,4630230415368402283,4630230415368271213,4630230415366436207,4630195230994347377,4630195230996182387,20771663609228988823114350293955957,4053730080645264759,551988664087929,4630195230996313467,551988662973821,309521907309106805176219007,543192570344833,543192568771970,309521317301597208548685187,302267762383909433500448132,199496669594856058086798727,3675247393647801736,19797553283410211893474991456007561,246650385541165439238976906,246650385541165439238452619,3675383749735200140,3657349536662009232,3621327334833534354,4269845698623714707,3549265342749095317,3621327360334902678,3909588523349063063,3549129003307251097,3693384928871462299,4269924872050849180,3981646117386991005,295012731618479604097103263,4630230413755823521,4630230414831400355,4341991236141725092,4341982445419247014,4341982440048571816,4341982445417280938,4341982440585442732,4341991242584176045,4341991242586011055,4341982445419312561,4341982440587408819,295012731510465797989479860,295012731618552189046371765,3008628865952396728,3008752011254707643,3008763006370985405,3008752024140068288,3008752024139609538,3008763034288731588,3008763019256346054,4305953661016815047,4197722133886154184,4197744124655580617,3188915817355163082,285334240503047353600980427,290177175409447373775484366,229723652944902799149249999,309512757039468324679857616,309513052187373504032683473,309513052259448694551623122,280497946928765282983097811,30506893262559936794384230951695829,290176585041610207894222296,19473351565021291510603353076970971,298623421516761037455209952,4341995649760179682,4341995641169458660,4305788723266794983,297423793991231611942417896,162181556497696453617683797966828353002,37044485240390422312427,297423793991231611942417900,37044485240386127345133,297423793991231607647450606,28042366006442390664687,222468326815498380091078128,551988126103026,551978998248948,229723652836627264711308790,3981632903651866104,3981632894524863994,464018068878844,4053725682061882878,4053725705952638463]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 34653263147321949766449344177269779020800267849617516518307769770510214561252899160854143336883006543659759480062274621740563762021997511294986318493787783363837747161155703169640331474370611177448234517836497254564278663008906191604946271694381529597652335242897904241472260414418449173869364551394567218915218769601764855024926113410368843123646454424795297622435549335498855535647695814258548466451375261273519204106373206177016547692472657398227507551144751074070414516390288617857213542472907029721155451604451395757267948317015088523022017218906116739480604850652765532182159136696151430446133721100926356716000456867218717141222116988276370251368122767430422944890840354451555329348055348207533315889278877720525925518239373389790956977645943173648216453963297185009912588511680657745702873422731100053545200816853332713250633017054897869687643955038154778923737270921870686386182538179680862818142376136394128786150782185008659115013081381200407625162918412724859900888791027499381002301530117981505501453468262616820364093601392691886185952321283243329103922762296802638813963255273907051914651836183846025041985585675408015064358033567647379566339313089957945144104809633395274415143970477728658591028746192005016778632653568887948938271387922155381149362839934398293843203411259923102172934192398791916276694440095261960524848583833218184813386057118528236767379487998192961602017812908658851475545886199967185628426957106866192080266830937558370559766737778975068793375138800964260523227062971183464829289782524396735924878734913561570141573031644301177485004883475365143981380268287592582543101997303649958055834226111247721024728719695280238033710556314880546605303200760870050548257173676555803211268273794250733920064356732465926394051111444074062884032406022667542537393983199692173269455957845070624068174457043249104689203923145398070830494332417441864233096929082355197041569391732549757820967251757317666482107990848321048510111368843646348842595756919027691434596499035681567026202524789746125080243621192570108440498397035807332169167369493816291545742592421646311450676164557605610172997695098532264898644429079523753304275729373459224536590428403515928878466453949474065541813904677168033808635619475288768939791412857565116541869054945634937950963191783336490068922498965432431604712396344198366224488584172757979782928885160969362977576446915772050298205083848629456375983220722924929737278392730519579168995686958005299194885904969041101254559344860196585849089296482799817110869389926787045105934092865183421066958886403479219663371120910577616587405502245667808379136418055134726979208364724988331699521209968848381376746998237281406517115066286224177012444450655551808396033178123195453761272588338492305164291437126038938069502525430595373226261094777154819496881980081000217398069008722470788263455165401560884363574261699560571811663736741473692273917079972446672049128600397737310516572983358361095669325118543789283313431018002689098102010730541869847190449319119355638183261738848981610998829660716918008894612912181517502099204317116383039930280473310242851175770750030999955041199185715961820670602533917461946782061049702980164288713559113910154588443446618424522362719405803040338668480054742547809556139667921129545319746268731894602671499708663105610542094800233472888933757739252384734641533018567142473147384073157352766657832363428547899437450968242547455801111681514358136569075325621618672691163521641836576111216853710092934543057362889720278028770506461700330662357836816525497337972565011149735033238120237253276)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4053725672934880768,4053730089503634945,9813471366382761666715909312297922225490376197,3603181003517244934,4053593724558259720,3332927624226027019,4630116081994839564,4630116079847355917,4341859285082584591,3332804472480740881,20771673447461848502621154183951891,3332804476238837270,163510459974927715343559340634187511321,3188895999033882140,3404862071351162399,538792911582753,538793985324579,3332927621542065700,538783247906342,2684330109825725993,538787542873643,3332804475701966382,3332927621004277297,3332782485469410868,2972595670350050870,3332927621004801591,3332804475702490682,3404994011135882813,3404862069740549696,3404848875601016387,3405084197127861828,28632319499235529209414,2684437870556100168,3333026603089933897,3405128177592972874,3405110591312246347,3188895993665173070,4269863279802070608,4269685152475919955,2972595670350181974,3188924613448316503,3188895999034013273,1862074615119720486289987221085,2972668251002517087,4269863273359619681,2972734221700183651,2972595668202567269,2972490115086300776,3188689285479151211,4630252435397293676,4630195229383734894,4630195230459311728,4630177654647830129,4630243633935431282,69061617428364239498195012453802542408591368402547,3332927621541672566,543190958159479,3332927624226485882,3332782482248185469,393639659976318,3332804476239754881,3332782485469935236,229722175727949905548031624,393664624539273,2720497445846660747,393640733783693,543186126321295,3332804476239361681,297423793883118828311492242,3332995816763438739,2900650252535871124,2720501866173314709,3909456569066862230,23319405004424555050648,3909478559836288665,180151495297745367801312924,270831410744459934653265567,538793987552929,538792913155747,4630239227298985636,36159041524852363835045,538792912631462,4269863279803905704,34977260665727725254313,3801471333081691818,3909588510464161451,2684437861965248173,4053716875229279919,4053716884894922417,4053716884892956339,393668919506612,393668919637685,393640733783734,464046254601911,4017674903131862712,464046254798521,4630243638230398650,4630243625345496763,543190959732413,2972734221700445887,2972734208815150785,2972734221700052675,33060582938425235846853,33060582938434899523271,33059466045701002933961,310729357425085795874420428,2684437870555182798,2972668251002386128,2972668238117484242,2972668251002779348,3693384954372830933,3621331758382003926,4197796888597247704,4197618762344838875,4197796883228538589,290176585041570624938751712,4197722126369961697,4197744116602517218,4197618762881709796,4630212847609853669,4197832090420262630,4197796888599213800,4197796888599279338,4197796883767375596,4197579179926238959,3405128181887940336,297429992853889096216688369,297430878297604634275165938,297430878405691025332057843,287758586296972062819038964,3909478556078192373,3188911411792459510,3188915809838970615,3621195377330108153,3909388381897635578,3909478559299417851,3909566502781335293,3909531335857551102,3332927617783052032,3909566512445011714,3909566512446977796,3405110588628547333,4630107283754333958,4197618762883675912,3332927621541148427,3332927624225502990,3332927624226420497,4630212839019919122,273241440297825318705837845,19797929655872503819723293088954135,3332925425202247449,229720405705209957886211868,1361292982525214571979941085162141840455454,162184964378309493100609975650167306017,309513052259184775252424483,229723062036479717364348710,302259497341694917129942824,30507289400954952147174474691393322,2476109800747425248427363677996,14929616436357486114359244732938030,34388766627288317179696,33501971603159334401843,229718044089600968066610998,229718043981523373639612218,302259497341694917130008380,302259496729007455714555711,229722176953126935613749057,138853539311969029122829371145969497982540568246082,138851130853298890241783402906520887787431333377860,20771069284356492705409569872197449,24989800474418070210788005243402059,199491208944292270360115021,309521021757150937992017744,2416744297419719823870529910611,3404862071351162709,1567320846757508950,19473411058685072660197194968872793,9318141656680150087942844751495697174863468978658652108637,2535570818956670951328443283294,297429107121780425292920673,27586226269958409709451942761740131,29074987313809031051108,1567320846757508965,229718044089622958836430697,2476141237542020718676136310635,309521316436785116633446253,309521316436767524447401839,13827855981847235821748609190906284972401309553,229718043657255400617293685,19798008888867769306870518056892280,229723062036479717364348794,162184964378315537728825239904514783102,138853539311969029122829371145969515996939077728127,2416750341162257288770757080962,20771623929859685746513995701565318,34978719988140865664903,170159358381370268552706420794781906827,551988125054860,309521906696472109850933133,3801394362704541582,20284628258196744309849920029570961,170159277251727013371112424793306871701,170159114992455022814199949761973106584,69427974070478388036335306328787725006396992698266,4659349224674435464690475923509651451437972845798947207067,170161467751969048326790799286890411934,229723062540843293210851233,2535603468217977882749517641634,229719371822828707705010086,1393962747637560176325302601899714329524137,2139362302849597357913981859756,309521021180690185688594351,35126222004113118541744,3451235222566324950762574348376634026325545419372828690031272967190450,34015257232206464669429239463649558063703443448953087212260341296460117939,1677069032714096548783299598226756409571253,766339122671359714860671957093962026400850600548644791,32025709556336937318328,267202861029015902468356025,297423793991231611942418362,312681624308748162426879814534822623306450937418217616847647193021,2476109802223597368404826994623,2535603468217977922333815289793,20983789502269649726849830195970509599216932330417882352335038215856502723,35274444431052833535942,3981454772835825607,302259497017237831866267594,10884048717306301521517017722195604377315325902,255111390304446878120163281,19797810801536521937337894925252563,229723062180555324095412186,309517774661832786191267806,35421658194631855847392,6056991145716334248222544292767493065509794455586020964321,231612120114247312095378731021273512722484240008561690103476541937689847314423,430414341894799700998666239]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 80389658638968302182250239913527735016711250764019352113446930088428739306177322186772236262065243063319545314328717311589802224267062604221663661764446333599615699489695834238254479104040207668847319173245848637909243567739514211262284949303189356335273964765465798516596818165339440396124107610664903106676943094434965520890410256438757183818105129087573515046089599791852363866838051960764315431495607175152703086543566247138902743916471727135880472319839730309658286359615389619396909446742196308287953745531588103343029350802641348722525144015526622475052534918338669192731293615283915146382264394362833444907651198614857533061945706773008932548989716113451378954568552546718987024075493549694964256899396225649323302175461028485785198426060931064273684359681270600434197641766386803526123486926545726014324465847311611657305737277017404549645175993962353718065014771288337966480582402583927420127667668052731134795249230623818099535206980745696222531540044848536061701080267385800815786383808371355228701083399807322777348939821090017662216160158595241490069125427863330546095151327075852480203010201362208400192144236114449594376600711486066371482346932199905445831941705007430446741287569163091545867356252427566527196501746900956406374987561672296352358709434419537037896889891905643636800606286764017043577294889726723006952449945860173970853227482199333671072055235144077333383620744336374362736633797794268774254135788985755063831128001384563759181501764124688499613881009693542916229819768189947328814249450519262962905098324396242760918453783278236278150665376862069517617387329351981727059973655620168331495492447612227701163593164856461262375523561584979406535651523025649028796954716296927514580777449611101219194524521540517381975033696127357178514408164810149619157640438197956467764856419963520173445653700267353827310248605534386418993277245302810178718184863227709405073196308847744090830803211067345734698044086979679087930677357906289663178825087536954197719523410148557721262326178459108862450444548927426310525976896355712394970185138301117557441650213289788791305571963527499536221987417463631790275189396060582257994441150322270133282135520533433116473363276562716123563749618324103617568712197714248909230970097419592681456122926107509982094731274882552050883191830894774504617035141376113080930268078709692474907835577851254101826768690558866951225656911910054065842977909828817907122219795649278308248639883952843136229625763250540024224491719840671824446181374889499009680236896099778581922759402789573991083890374160477906721109871537000387538622246127535740102005562044776137329432456477813271531812932184652907327830494502054863735467977094130296459530895787627307149523008810965033559985577039081487159750457341353714447392616397411487044658092047727928715622771344014911218351801774646469289412363957700245702463308033904521785230963422503814396334040581547210697067863323863227902875982707911423267619026567802086602796317324695792900277159736875677215473717051004308806620201025985318564487938277117315712529806281227701848840891740392329492033118338888171723216600928826036943122598444980936910458839053175409340836825924247340444682131291282804280182377343261987147558843343024595123267083415248541919724822562621495416423308101042431433396533389441961791429877450840790596806830629672190185706605278228483727265233580901981350354311184641211125181901689596392542639127271690344755313550067348903382439655621435629883211094494939603454838566413867008963945942748949411391199920822553478170961362279552113361050650434017256846138315672113198619040372714135110039058457419758190104336908632542088511143141792827765843739251578994637483541501)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3370348800547600098603712590870259239084465303658835379083205676021871,20771604154251719831275347082098801,231611788601166023457930154918351406798159024680224952874009311135485181999271,2416744287382799546939723790507,4521897732362549424,2436495720376169354037059401909,1263277034962425999964769902309172545763520,2436546495260070698146782132420,30587745525025931247797446598342855,93912498073448497949126132216492382136359585462477,3060342537476908872177372412110,3733705746928078047307618728143,30830530399284500837703066202323152,268414002007379775994018001,2476109800747425380368759011538,22876683146655525812592,19960307738673581325814809746880912,51628402224521143253230105868232878385707818273760229444205040,27168563096515446042595720321307599427195416646365067751178091454866405885,5665069926253102254890993607133608656898111999]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 48911932221952904704247741971933441573329183109124207875102120761098790493798047782323100241759073451217332098194528088044697575051451368795986771099796960275780300455236091443824507791191585856065117797889493136201756182600178444029799167164010064637603246374338423479559094488510687993951627736967124922747630096264656520017336828101093411475889301958792552173009598573448242121943663142974118694937388442284625165861933805486685666930611224292230254237723388131384816518746452137949918435601961831133915303210772272197191415658311653519946677619825605124480786613308091878010619416375940273380104305355468011632259830600657027764724307385967982438285892697350930545311602127118836588929741345560894492293413785678795268771133420566867132471012147747268489128593377413914593836878286759009738778512732935320301570162464268824587126972933172540251033546682774700667451415703983506862497185967872096877277978797242340029207573866474572962968665581494935559781502413232085006307324734529659036907834526883498734849527567061845122403763066353093444795262612625398844679316599582638359730241655011062090835845519448590497300870260459621894339856901729064879405480762645337893933274141038639048364527950820407923720726388885649295470802085400872372446857348083312209766899274544650633675994289696571894247801727289210349104705388220473398883908102313057915963864981861087910612337248559127461112775261992508110900611059888309727549543729010410035274565481199875681264625741515826267615667935823720842873886035407948145145036451100074423912611228585392089344819142616033963153558069380179551676032295509608413446561834231212052743447262183107206985424165861521144116826897024613939881063105442849502987665822044111858590211937493900508355586246923885703648626269026316727586647052485829970986302150558167186297909973464567255757419583401802738658556863080558210377464921845575260565017622124074718822141716544517514349511350454319823561828095453347628225449920742300369834320209740907302009393858850020984432146720677240176677243642636834191615474003688213001776198717473898101605078671999981297283519376835586079315592538889685423548730992570885843185967666536390913370572840759848676924625032790133204088429568069614143332023737553111107280203773200903643833558034280619502262578897772901572508424977781355566174553453830788092491878543253202801063065359867828180237617107133310901218963138839994087218433366196482895391570116541443218494314835952959964553684840809665518452504102694747423929417174821195146146671199444666169775078052788261753928168976134960469244155532434585557387365352851020474461979662712576987805543270629837457365190730816519521687674515745349378718992090999965318820728942406228950275508660941519920967692251188345062984986644951362257160458764770273120455765586470805991762009015897)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [84416119996945186345697449471693044225,3763492480381408773878010755587,2416681425305836516741895043594,6302295193422991043547174917543242622791911115529938451047,30830530399284500837751455720815208,696982703574227489305465317472948042218091,17710874126709763062386,102286080627,696981374102803172645335557707953472092791,3773381488715303467134850054776,3763492480381408725489834441339,170824945994332724951062966655589431995,295012140674153098612193980,295009779274642124650592963,6302295193422991114334547787008224439537325204350163663639,3367337155829680722554127006489,85080734143377154059456550792464055068,10385851606818608204597589185870623,19959772912304406451080841213393700,163510459875870748584442810905591069477,6302295193422991043547174917285748676473764883913218374584,658847813743574397842858034550433634728890,85080409565402373894641550811883781053,229722176664830570510564286,126291102358994293170886898873598393324,6302295193422991141557137140683301516607293798891620580335,2416686261895963906239368543225,116243086330,208900652479556303908813621222105450690302821291829630287677352439784200271200993644526591]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 6140548459745898948048012880117201273033957866869620934637503455190179839939315360708393306911368294890859914675534489019998429163976857334794506392307655390932131119498455255433686894139628137715763505977451224888307494679787621560120742402213025961973352309182027271948642221769840185958275160008975784410665245975749252464589937300524618714161150367460886867311064715709385060087067270566279663898219662207136151203738223378029366895784330230846101579429317258561190595626646078637709204949806963843605151194459202157485306452583394466431364179744990321450245613632350348953870935441931599684669405342295093516109018526105007526076320306123371789253004863473801241455547018933010763881031012784628101104948481947845542453484360886692073093754765730116290083982788793026590971195583363403056179558868074129422372334868755595447003975677360439497637635212534013304226136157306573558027588150085096157357023418978040179713629103038687877524707683602548262260410429232763388573215770979437286026655543690524373331244044313414911021163607677181760169155907926312322697339514091011960379419077400690533970969146466455934192291745804145843036453883135156077115353680578726404827328630062689832376896160088803563124290276038096007029285093093702242534290447478913362003569388747052056828488601479333721113958240134101387490656900066408170392676198488850169253123815081354040839077950083597483452565290598416009339516604585165310100047339870815829973738607949528481841919355984781072831624469946604504106055005227467424707877410194327657759988681002066521692548153030941511140364178632104118106065405689112455484386099119380350202229033030306311070126051964327344068771384825466562309995123464759049480597821611699105094949115609349328384170853134267466779904592640698161628798100810144959414943867462746940516326823513649299800387493377570463743605620149431809288329688237023231643637565785354401486660103101394679475374981998635300123080971221144817669763863587903969162034721367793867580123984585760273282100157150588896513940238017588820714373995860808234948654221822749568852717934195170503639899077597965196505317076903663781010738291597774640901445373480870159007809623165207393399108890368052917921595485440325954645279246380383517851584851313150648294480673860849724986319500350240147179321245145139796969067107881509811543300366390861096637522345655620199755250063123140004762301451270274351249500899990270648869932699914493633639195749800857112683217067879634988028103079496228973864885228165081816261391202866279431727511154891969617216501567909916482817095321931303278555700258930307589097740685590309343923352970318111233168984998607667295848388139663396774663918227705522383431353683217782768145355401151921559753826899526174565883726401485256402293423364673880519711558949694100132005086542694277549600071382745973374186500116966463312552195042738979448)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [769323143728392461370504750645232992697541099678252059,2476177507087226326479492037660,4129922732009881355036944907294,696981374102832845722641212280020828732447,297430878405620639407946784,3763492480381300652298286808098,696981374021406104120147189494048882342956,2198847496917679060544667860030,3763492480381300652289695857727,137392082308816233767595726495869074719706107821127,4100204916478988746560422624407,3367348040441701879324831825049,6302295193422991147010960662143470434362446294892749438158,295012141214655422101896399,78433863403456934176259075675624455378,115168034003,31141526850896518724820,5709682305686148231328435686944703323380006109,302263924560206647998692575,30830530399284500837703066202324208,31141527145600532692232,46773717448180928096181831048704107696166569590030,6302295193422991119779065657743272496243668481019562867985,696982703249649485507243746690790423477522,238180377613236547605019923,38167917482195119571180814267984270719261037266531474557680929,51628402224521143431712299347218063515225723502464680258747706,3675383750540508475,17120235596810344966567393003060543,166168915966497547089565319849223994689,51628402224521143431712299347218063515225723898783647027608993,268414001088504703246744996,811318243473660703065553964796643552181672,696982703574168039165670383395357900750251,36159041533649530731951,85080409585220290722954982036606336436,252563705030938630862823896467777961397,232513653020087508725081829556607418407504272217268155933513292662539341807103]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 750547932693775956680945875353258859238734581212369694674795355769355568876393118478111534702123069382375483936883684945423515311778760142845673834437117818851316976035902097053843308401113586088220992160664355345713677282381498974769168106633170617588754287920669829946103850047541163244325185601400683788800576896167429630475180203948622101845690680560367459820765171308528424752211875405314522016889257069390870747932244775380960100439425632712251312736860022174803885679855720457069066397691403542721458253716956493838420073919717406215461166471329310781013445310034436119489459064181787977433026720980204583747489590860136245772787168858944458733238002363954342840019599328321173265181729389312314568420807379845853754887241625206611137517170728509310182948139407887612622229283035991314693571436131885481124467984588342906422044533212966402817413365833099664322152891192541217350252462451341522129656339974301614917594211054605861919650215076720046490144105958910922971070813215410131576944591806312937686525766142048804925428444539031342011173333651131461631249977358435597256521292765532944164448932534550953262272310182977645213995525261477856832934868393701744699705932160144993874678019688922291119110317428732104328021550785905572660225945116275654087255605814601419948250062107186758948785691589555730573662678798984970527878248525846494400285427824904917943883643780669781073561934596265240484475821577855937464408925113345102661795288512659208765105990598142790869857956101385410668424153844692131334920346143868422194241844501030337471988446017908854620682824597563052230282336007884480496435107034552497903462438469139667804957515278010647354242140550980557784823750740063790311213067775513178055574589321004670026828027052031470762741685450100909140972009837746478369996764760958931445107368835133846784419511069202783493824830709202911912825147843545263191674891178880125221048434335579400331472898014109618971910279006513893288783650350113319823548729737014803920428243468265696776386222590930130781402163018256166586787595162857509225815103900928045302606684939994770361153682968227110727989187476752738917487409723256238126286499959242294020530439956256161306821581267634064285320698695922265646176297592898723676239894038588585782807500174102680216287390275263871274978296674509675599305822513529750263551844818552261867540182581039291943156780356453583376704983525841248094623148227987765056102136082097761881141140190621992112213144807927809316568700437560575749306540260616844858226899810939068367001519772489514908266837772868988123552278713042049698405002825583490070254554581073369087624553287118087801254837282141952561987458895428054316817783917565019250468105934749058203567348464884012872176528350153763052758831483469713273032800664834629817932313286911685926206951771311498368970844900820584204000119404343726268741630412771224580719158742710460362609899495428073933183614226107537059989884941537803505724)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6646319051865456524819163629611593427288243718,523473735339212687660432923,455773889440793453876887068,11151701209187929106446626628516005522747211394,4110115691676463180220791209701,2436561007091750057628170206969,93911516568407282882141693193998168009918326423508,3050483746679072898637832470485,13738587661523051016015466404740540512679313366,2014630467737182861723515551408671772196825,37782823236945384194010,27610018693838107798695614380583869217119570820566606631284705383813136368,73116221669571376234639780162105458677,5442024358654124405543910168389030275242573815,3060328028448395935792596402168,3675370541366034425,2476148492572659843178085302268,30830500685095894923922649418448893,30992779768966032001308203750998014,2535590161769712692616560132095]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 19973086706077647583116469685294441460473370061923341961715438031814308011681141114638906438305523283521884291540515476935335476025098341488973716681166054881677521167667855481162416317605087101377413154669616569602671020710918546526512293277814562028349362588171302217824306075798812606811384204499735703955449822807163759106923968908683039837376422247173073917227577898812476457189379168187514535603440876359320196096742801332269154837437456379308468663841500674084895976712759779617424747259987378442054297622806255217094123163252426446960833382366069678436364489103361388909512893467400187009852024864161438631968903518866694119507650934905067569613630523384262762410545100527737694874744257770113626706518796180416392063988817166941868654201084838871551068853482803307370743330035803690920917381515283045315311400256069684305864244602094882769222546841150645227498405280791563350766548946924836624119184272225219371426717780632193969081921998443750527024115546864881249573931781324480864881824560639550717347910788348185192561040976620782263894018555907708088419332865270586533575157844964516852010226760344902224897424344709836779445119116082401134092960400669802955585535277319361144572445000073055017535520121038691531932626590201478208514677208775182571289911116600467893878674725341040937940260835390761614535113312377981940560441826409875722359130180326411114398757693157851973119291885545373608680272942073122374050885312717311541949760094642464788859866141248508674529670273853407223306818015191323242720943940840109983741443753616589469745942658631575269542408049304958285664508568849981590702057453256802791901428471025398207205894983855707470328139394244053283637874221579078456738332362478552629426149954360309021726073079443319551753600952629779640406391246845611262600488739259160494647427424108943610782463544396977115393117362220476426653234327427923023823718132578788078440192464907984023013363889397238540748591056010671231455739238544809703650962330105916495235811894067371603001803593799638957166036719462898221883800031064349704078601172234880688257945934269087430284066901871371489595681324491726352682326305483970168230656088145138293886159628656674172845617363791113696193581293145070009065221861939031512071398878889244274862533222456395409099310799360126808062926450833039887491073367564633396277121878179630676755609335468177245144490065054209967880684517122870216540278660852421823322190931698731060393317063580352571282439420908905895564159000916322324152989807277285377010296551802651166109106181439079609597253283873096533040377026738120374037350566936472079420717115226426017745398267018839159236836196439353442581864817618979915666378264186937171382792018460930731211962276977415387380989088022794882560212329724474941413254930145432302450141683624072482915401502337714990580535022996708478254257380640486201)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [37782823377703542734852,20771663543941534219578954991091721,37783453952021460959273,15433150248773234081083427085327572213164851373,111412494510,1361255758136917273622387697453859959783672,16949595447847491206862208153594855487972491514,36159041533645235765500,19797969284462345914264404980547837,2198847501493588624271323513102,10142066510860137600106537113403668,111411970325,10299043564001229284164347224218568911889672303109152358739,35420937537307482046804,3535696996449567440354935980374,25962128096456232308585561372672409,631625224633337783837866845523132459663772,84369764876311224881067866829051927806115180183407797279310318,26946979242195561053323797338144189411096484771774997997633731042451833327,949370674236022994468535217000479302533550458609292764157430933268616396830483670283062264319]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1759599841523349988467279405799484928408383083058407238525113351488081407381645364905157846819332399601211592565074281012202345648765436232137510338273023907101967941953864542326095600925828536068766098459544634447176453303342926368690351648655548229146472448229916064405336598587796956883132947769700118530143670732539100701228668949576369144326984423380258964906930597604370562520791735494917651833963594473744461792666741189374672151373778896818404891969441995124639928876124259164271266418998912982773510188122732301308489697685823488485307705342965653571999051717858635005929466750052019313656775230715219202311751605424503362470056525364202764896489101779464921531314305141706969227884970856661328400152051365871886156844090046324580591646881974497474043227296041481199853608635533100732223801886085943472768502899389537537731820241868031142312715900942650095934305979842220203511214619235994011299613176350040589611759941505114595817613860413418382183982328031151456051577627881040150158673726535652312512334123438720685477939648607170401360862475061463109815945341756000132283313721977155481801195254454377733046636892237517026544458048611440877652407480086201112416081330340772215613121021651171842022052109882289980847621881622803745665764154142869874462607635538399737853912945520273347922474931593900308273062851582481980786383329436886323196817019518371497615842738287703478149306870841616151973692940372954433561631581556318884258111003516038848031161896827185669331686955389326825555772662585913753832400388397226326696783738026187785088578762013201330413294557209126280406118617534280513094453985737031714079115807169643859370092547257087739740667683231379165549409772586414684464934924234840247500687204699409593737502586266371024111453111285682762917215540902215253480170541946401069175577504114781201753850336605048464793697598135348654433074568725443298746424844945177555993093768886604555021557323336833027272789460755069057234738810929397338244325076632806753540444477532834034756174334658368778589799515181132903972895791641196219500932862631345011009290914812059315441256692055990812487656161109772391035345508588059849146540713091482513154476526673436310818344181818872522257512270647971655647487831149538056571668602474246657398504964785133896051012465962211184433810041447794194024795394352026691879219597429735878301277920276633651065673420063290334503478507277261898593202227271618007960471363770739966068586578382808480359890620679746635651769363350745524879262304770157772475384987011571502969347597070430987504069418975040291879438011658855252605537100522688801201464495340941157258210958138141720579297462915581110881527714794361478391833807638742644963454354057871742951192441852795722910713383406421569250408309488938501937965893545183288589332751090773456899622063431638837262231204216244435955344303531734774774667850806088566118409763884489905078466536864266)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [297423793990967699085967960,673529382456150551737331033475782557751683127054353157,1693703887820462085848111170327,5517645503878243025876439667461178187390026642424442307360,4090308651047897095818109207350,49217995158132657973721633920904615837192357662763205811684197,1107561027960061335764775688185915369264844852772291433,1682461041373449305699782070892430962115494,45200601007627874576423261222946840520992974378654313848161243,45199791727253792760175353499739217509506893345290470441272288,166173297333448132859109512674015855589,249905167870111467549599664888541365223,25535869352266291422206641988851166896391957662330659193739817879383658384121829275330491638811808456016075322806484297237503]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 31213846859572728169512283758042875980711001398447110274601733896700645779577512354048351107490829757416128044902321971284730743673136946216512227377168137385956305101929200517313621237395480741153276894166335713830978215289147724342587949585072568870390537351567140817825707768763700742226804974372655013510562183297249132367801035026950664348790651108771689600055319269759927590822012507111477458070717841745941647428436150530558131175114767191564845339371603762258756807960450189368004887486714542548145727739796734683766377012188669955473123222484600293606449676242167176165423669727200653652867217529387812585990399234305163350587028487674287922610355164717052309246004346225384359228380680342505756250284114607386070361493108939778487721753272007433366843315180237045482864077899661397968801264946821414771562576843764106425230335403856182838419813087591778608408363766293328225420953047862060737858710276837788473015423390590719677406581866530204214719902048839958826578984467484988040192873632390697420894082962999862297138330772568795621937989650361363801270592865188632705512718042174889704105370155864792506278427949609115897426669604344807018251532532666189821896204439449073959671403079994636844363825064194044451687742562493082958664671515017117331816822333273994061857560899043701605076020939683645414506308133687377085074052319745433849860292170353469735224228007871787815994981807848415318507873458221934643410861499340335481765308220527924509527627965323469584370874192709196980509782785909143012063977474598158347853232309144709777747741008148791376523995824326743504467663516345925173697650224930209152416357742485285268311316243190039636837550552145322044648620368170088326676284641760994933350623665039946625458729542321473222611204034374722295276495718605719633316695021769595609829576490603924833721728584432947685095833813971560443537844984473364075086542298513054037782148479004425644491424446433865677011935439896892278162313041403726641262033600560204457823578435684949714214544225130759972015880833194765717032643317826356919710544622986386821055912504700226412458449762567231915914914220652755910923848918739975825802528542143620887604355477217399509302089148768746268495264076119385521741417347704217474104356227860460725678733519520737449460409367342282729791662405400288004129120573372313327284648250445482026508415721392607392780574551659128592749409026031462755535567340792536565515057887750691682805668124868668381224374768277469497990896543719310913496725684760141229292124029072778369123230263396869783727156167153019025440961759694132857348956788234887855807834174639950863187989635172367798939960557745466032568457230949375135579455377628055422029152379048424448141651199502029182306201539953948458349922044056940811700657833429060245241530483779763913253415796630613804738604870348101078)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [25151356629110853625134670737818678,3603317360408904776,2535573241531253212169670247559,696978715322273215515362268381656463918217,25962752096817538851017276966028454,229722176736945350964364456,9817587571283557922953987577660649,82217942194354314342809363551603778403871996429546,24989077562165678022353925388420331,93546007354588080982933212703584788934342948996341,80427705803212490794168719457880065271,10201218300473376920909326763647431034658673347777375388922,6130655692846011594865520793483949321653412384841197864191,30019174585553181979357648145433857,10142403232972954561449865727886597,38169388743764864900852429029894577102550976231005220699555112,3060342538067312797524101580073,673529382456057977651941911074780065992930505687745905,673529382456128765024811366153076497123977126719964585,696982703574187872803109865008753275749813,3525804365470518820070296274370,5517552713870039612950170021950454022367270939216311141840,8251934587222270538551401505409689902660961761,5517552701080874452025637079003701093059252692597626291695,5517552701080026952924706512931830008480813076983516677616,297429992853818712708564465,17039108837282380971061574783131665621480359411,5122702550391921560690962422062626980454812610082119762612325844829684,626982436131106754757677205909673579760809402946655934820710794751]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1662113509709247133830909460170502114891182053379673802479667236087896874269294896774243009786457718941486429240700906511689870394820669320924331112484848408455918578342066984304044756972510212255285204033435025806570061899144260825610693748854302071756570148574552924400642318037789603974916188270826503958564702180538684551550205919843200784914536104629174523566797831433726269430746372473452090220506073276808412844411377543843994303741491428667576504022983587718308902842380290680273288288063736014130184828419579858697229151178812608050620600149730693604574629187723270262052045080313425071340548380839537764677329554948190005382237447292011531595004390093193661709357426376776323888121690133027041994064128112124074836669357537783669476361646479094544128707968403530509178029796242284182654782693864960505054898923347955414987586790086436050823098440308250480271648039256286039380418045294131287375105054399922383587160355078861217446888665213630647660255921501091148483036635026452512493397151136698518049409878614985991098494037213818234518656897703838759581861557651544515963962950243337355200408200983395195335508790014152665865572832037902132295836914014783766781752577655717812087990751881966393813165536785779095444921665960757069840808018461968532482364068855802301326633812760648810164610937063885255751811844512225580892173553390740321953121254201884884499280408788080452494106908073461247445459379943794515371737513534803848705885717768346487911914699040032099761055687932838270221508530268290136786428511362910255046559207792190620194406497471604067840350961699319625138628819812187277319051303480720522203911017743614330202228270277425875827878209052665214433886005415864095034429147250103961336013341588840953795503996503436659941139597432950411431933842684849575504494465693475065893222449303255416133228310618632268928134568397445198665103660049165065517542378008920028445357943277609829779413510757552270333080647602879337923810222871959517670245289231870404367994256976049178212133998771487454017127185937134159056410082956493797246474281294602797334766983058393051936162006600189422671669369390164150026283540856958847666016786328536923272870892368608089796826915173794295207028314741016193707084684401114834798473188250242077819392697605996727155431051171952591039896462392203255513416153387318211074833209571433353343397395655952129699318882048722118988303437824262643266183930185464641534910134524633521041204849863005724269410693951904627214236665003876038676192828024630052409316294934483353788411755435607665590349980310448694261013925034200950006806012888177325590296301185879528143871289051544671213784730297023315391807597191068296470586575306077805308066967305343889860596263206876077431262095971566254825512746952133771667804241540249044796145802774861039269179587292564838232313831657728096032867403048920559372590082300024)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28072063234584859884795291159741985,82217942194343014850090532675453317959384266884747,23319477073014783133324,748371056255616649763857439499204382746048394280486553,2377073388531291331207519061658,5517552701080874452025637322679820843992755214386283333281,3585227905355520340315737507504,309521316905196859664516788,748358267090504727222439714501073431575507910824511162,459410555597603895490004668,27167835075916472508938681845812195829426224172768585891306908697607587578,20771663543940943815431514966607611,84416120135583594250692664682722674430,20771069330304235193670305037633279,309513050025386169696143106,673529382456057977651941901171259751295554941216409411,30506398122813768730704140727699269,673529382456057977652266449466911487761697996498978770,19960188939952910881536812889393107,76740511675305196190107127728630299625175203642746628014360543,309516889110017669915690976,75732472888405997698569976014872959648057903215651206867109866,15543018739310984298010230798213206329272268265753539818256459935864884475631586002943]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1484236196514045474018041930031330325193830448727799860570443493313223742821167068116932369130766667630200134178184779189616223961762004724333792952684539007070551875392356288974308993829877843337197880970264700858974715247176237151202708759580293706347852831127117269144780868936852564825178875946991706189781073879900525664223722306533642542616021636991464250750718081674391377089812391011742254439409128081027204936452264728452376621080579082133878505010179446328806117155460673526818544732731085923579386659234379231471516229822002572976522780290600207397663786599433746100073888652836337455232363374856236694221184540907061322477500540728239517505754230205165572093112819141404189571631270728963172246983808948999605770069112852881149626362743591341584327757182264165390611121816240277399200682094487391106477749176100070680597971725233709522894953050583241325712880792265830200700722554506825174886260428584195089855018772294150153359004603696467685983214094170242023286145611040882884744605449097739621183514772987013089694346927844781025326577422790936326847397024879916718204803792598164022918978503259438021050991366115141178143028435663995879907531183960219084891784704130244751664536286670931583804821449819955717446701899980681915179901489536955791305862993819235318907180976429024450632177919934909383343904245488502921368010096065282534034205557426642799407175404589998389697533110203086737227575084919313645875708275216065681171532630932214982852085695889546294394483178594174460591234426771929880677503790614280124855366415731820933741733246498925274802944718854485106337033668168317746645747029765547636362117257324096342280586086880261678083307016128093816228217749940759157690112981008620062733716925349923941455001080457140871351270853409072030155371028546611895991458120111584943787097995415292616972986151684835287333735518985081171727308425293980078463483656325219838772404085782509294197451263983189123123035333385458857877133631093681314236344550581352315315358024813347276371172801707044369637905264648387581868335574577783729362310106832732763121065576591622673322467873901838316076689928221936283432006130771081179366452051817619179715250685696063756661117504172699571283736137213969037452763480607439070469500830624062400630522057068722953674610584037463548735826284007184597283298548737345149524586780626563988479916146788291903855734722564102898584358224976269806163458184416130610245904776804933038880058909374070742781803344784006891331655158998663768978404845750350952791705450692049671539997206811847235436498093540564081279619356409086012148069978812414271761572069789710548841139862884873510536965444471658924639158848857370149519504287111442802919973729651601131001416943253249338766060385270582006991358631881099030914541337101712994131188159793519268341103410255399084355590509782185514005870279726757)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [10385831804615748646023603472484379,10142403232972954723581644893735017,19960258221071419885235932112898154,2377073388531435446395594918028,10036369896770387554942691976983997024660539559,3060328026086924428792954505386,297423793991205193598486699,44196093150345709499121433168188525853360416764888432225372335,1339505602713875144689261292103374764591282,309521316905056104458373299,24990355139255811107475573187594423,37782246776193080772806,3070244840600149985260215158983,696981374102832854189106518362146355333334,10250096494508445854449330358128078687323424618133685225723,2561440137865913506295422419375879861718910836386396813546440463665412,312675798079335140791654243683297956544139015407081179993873369372,378154524733231619587855130095953205981391838914669506113749186268448636422436,20284618355882403935119550254500149,394968503432029289679409431776575398201432375084837515317992147275,20983317619274206790432743679233832309740741621846455368272366375625738583,378154524733220100453131396786901736647759447732581871951088087691842238204290,343786037037759048183470163806040849255461216389929206544736829330932863256990,14328821015374569623912308145338695518237939284576307185360209962345318631227677133227,44396322812887025349262149895956511746212201384900537508350428,1408166608491104465403993534979238884499615709579582350484787159084653171880937955,309521316436694950237522406,340160245924070866641529230746344582312935484589747328591365098685097734752750,2979386782518372193932345084898388143002168517700306216182326471084541,85080734143412217483360249268320094719]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 17070154864212888890059954719178533841665272862295903402746298087768228308465115660764434819268109602265941629810519934995870112133122191666116947550735795678396193749413445876184837644779776324100221646034107381520638111959199416039453473176086747713051116553837249713665794012836690701421340979868657703437246530707531306416703289214957502911860776800075573114836657047441202196254050263738346033773625852359425667712796867537884754916902568388129186124533694968924292160836729834452472798976375276646229178257152472580493510127104928239376350622730078575090787354622319429978827269990648675499448692552392904270034556881291235191929689101931495886869261403257214800968548194182058097785078703754290187815887630505679494046365708281279265980052341527816862928830655393304544892289457574648678817814693426463857140610970259810390238081582748587555389180571088889945756298384216983376460491677999962391586561199785778963688678926151731402168596942206107681820987416157791586048742079581394245527415806865859895815469946236297459669176961832199223867227260820685508808493477321476447123287335224099991750893396322556226392424581292076590488686965980312682935378715211377624403873985657550774617586206073899843311830744138132599087475305910684797195951838592521744008231374540603559964199638416223617560616148647893346228790591488508065412266983557706412164640082760082445773608367437374233155526534533459564566985682476023623762317132842243360348592361512715275976482328542151597711789465065137587976138878686024119988912409216860002819132030274655135263581031485783464565484086131405407051827269573864478872797065916500676390239883672186337445251231153416829981058812068443214299850774190422732140856965908193668310090800080059048918965152998875347182269054527760677967120239721623264919710305107327778250646871186795179113697370587191993326156493119323478022243688174396782650931000548547189523980881882118789756300100176437890367611468570718575614378064908197709902724865946960368767674562012290614958503637126047160923163610707097722336879179858999656695538222859717748787167438067987024563686639392313920670346636370990463985429227548245336688838719208055811774284405672719947300681187624323564219350314423514427731942509429699462784759319887136094324313887140991610580089377625851560850100813026602012486875539073527674599317547786698799059508757216181516572085526340315813189816939495139704223495615479960313762632909169039470915109685953597865889286633703059475487520650052803297065925763968193575665114357225364586106137889501603732504755662895760301851999302501367899925394359432697271788438793272116507924397860026172189347187125855048432868865354499062404940539856580477590430772158021543001591141303342795509967091919180394408286880587904769820686416822215901670493109829392375154950368741762966873112757171462024014646264754876947326773064261789848033010801914502794185673979623298882236)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [37782354875778276870666,31141076592100663511564,340160245924070866641529257686569638631897379217601573949007047986852752443919,568758349294739866614188068642126015717255797724203537,2535530923518062814002314627660,69427974065033870165600290913373731287488701319792,85080734143412213646149181190763694706,19959772941321579456357981559212708,1881891328335020603547405011622,1881891320659878027793502325415,20771663611648906497642487428893476,11463263677204340705106874959490401371073170254,33264320470570636332972636346764141,2535530923518062800807100435335,3525804365470518820072444054438,568753962916336598837740135199357495307142699072539559,1881891328040485209912439622593,5419472986465234557638717563094091906156697532237739903969,93547077964624722723832677872781006816750867860450,2426592200061886076538619448292,28272802022710370045264795761797422086430621846208308328927535917775473638,51428049887497078815295593785530879664324388895681541382786024,220753629802810777335023583362482492590849360249384438841645343494506856500206,45677368190949369993752153367073519962155180805105,166168915926854448217300275784241007604,68299526113475681844863063725377813348840779229127104393038839,30911660032862813945169569738181626,2367171069615529478855508904955,38167917476207712738565230425379120783189788563904654675463167]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 72822965352444440376492572359005288280727193811099780564361425433856991393658958794113004854302569329616145036832146344510269249082869872556123280499472137853074843575039925434850986780824301868938907955491816559055688064603936462254881572254817376259757256489102430305677309069228480852123875422946553481433508226030987067140826548847013132667798242211285461712701852766688999007606294845356251469052378798597922051175225220304719189957608831129256160445001204293635437594394943959578526438149978800126924732621180299501287577206584694094675520971884579703196558447177633555194753047667409199175802772294847108529281072268514256317627901664019093565110061091909935623463139674560793959490646513538257416232839376505880273681912832957914911335058036696986421735715885310552817392311581134739948717728027313477317199521706904441372544094002756332697979915870412854451026297336191498329349716612143176302367557418247051900616807205977489754945576897373136798094749679010761846750976243512396420750527649154345295742188302260988319449702998333906822198836945425643310109879735136573107959209119988550994511673490606256938303307586776185062218556953733573667520590542464435741682207332085635864704766814831967978260231837257230020257851541920769776804076962662720952679995240580433912839895882617971083964342779321831454666834829105146356367146757001335098683807857874068130653971177513796139125029785053157685299563696628257585438279480783950830211585841218189814517797156931813848116703951996365738679167242050594416601893417739342615459074482553192030848893067171384769610332481691173926971605278011085395559087458623694854015542147920995666897332472133149654270935601803135186697438884166717749220646344779836189466310237093140026014958905278576898892770003175743243801691513394334176552391504386484678065596716248181436433020737576592530549541315083574788303397507233770026249254613642568231284366891850958407906488742288725528302426476880293593802240416115254790790445125771136328756100782034870012180440962045632157243976769841282393068279109879395820495471818501936717456639794759596370868983764591454218728212364284241570939997452479440256323369515825535452219174059217512576539775800309561117997654553019665826627273689564789153228245355458330805189206193536331110646201222649812728426465738715414038947622596447384369184945034475123982487988277323569641133836269300324144437009335857280529382958796431633865955756670995897207077496244011419976163108339717519063837690089688760288258148200680824956709582234082484925676834785418277883858155193836973564992842647652025983791736342161309581479347455239259097507126441982764524601059491110225034482515192174186616083836850089885112190923956601743292041112428030818413727172773469876563085198004514577776704090284968677756932816219421362041889860675448705013017246747143267706476671158035939772969819762905721340520567430587664530225980857039996619708710211866551440197568391774937946)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2535530914958341218236855110729,38168432382731340428668730918371332585954469636170315845258349,2416681425305836529936034581615,2535530924109403459470811221106,309513050025372972871339124,114094820469,3733752895034952956850417585271,381782168697245878993227566930925202927351521402340847228248411267,38168432400695388383779026210809761384772828371034759077219618,38168432382731340428668730918371332585954469275880146095361315,99037871517773590297284867405674106148,312675798251016550293772004465979722194676232737375025685874003335,26946979178008428150192099223883436200684092343099882035481707940905143780,1897358343031356340354275471234773626835628541114519219576271002653565325331418607,69998598802299105450760188965860231385917235675171409852558421948231991895372129839210513261776358908,265987146843692323823242749,309513051142375643166658046,15879524504215595012813359976363305844050382335]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 47202252865738380129353090120473099465396725357362518479245820009029869968857413950674815026493244833396161562390773356274240569232500604604943085089569183605654253646044636736013224658519729277303122205777433132430731519951817340808011785130156921404887008170200229205153579613799375215329905898330258600246484264723828748700976799038232733208651959461163127522892171954763596797583934657918103104032696631026059061610246583339373917295457435624366775179343059090708621990922814710102968649236429138158570093720353051645185777751290162087834751634372077039168139304766191893062849319546286385292219832305353576056685602667764119277409507856228516392046203782747233704804156102257266570521523025642019898844288365809301628664760247796953224717511821593318013440454180051264469086664360951483471487011346269745560592373642503008315581498461124829672647023620608284613887864255473524844591885483871268480305987851636269524499544541151643346943648736383131811956643372388713004053751595855781357765676889359034794532466222448236676149671122929382316782933330317079970256572097279515079823637045312424642264365535919433916580812116490887332044261778209207211960244557519623784357870641144504092551823351377035987122619054608545226665462233700163394057419693248151466332096684042110024254095381737453814511375432845637383482032303978830676415075256765151968438978712036438257659710091735243583516244937187211842487087826744533038804760446629830475691117180640907421723707967942692269854713593200524284996653640893700584707877457793057926835184697485057123563475000270687543807713257978108471212261354678635310776710036053121557763974012181937243239466897813240576652860211217643416551826440347963946472411133382044902105442498660868372933898844707951617207516202603559788376639817415538742865134337903145589442726418104672237182523207065220225826837362985173177628626817351964317084622250096583473009801394516840182190326458218540015276872631673177831294205618014842587033955562808956902545845154532858381505721569494805013293387212588429411723553054740013663209716155600186760233119527124021250406749325312781993149602715875644535945162300679966724655596865675967211438001839918830700291359675934705043643879709882202905407549439099341333469980465239735780557894776193582088407603076246184234117181622277859278221684995043725520397841964467239651776930058981397015466794416603231688093884870480862559885315546140220250834745867407175977178543567018226209656521547710706257944994255801483954272715348830705022897848237190764136138205373347057187423803507642730469313744959723232499991382381909880183116035634321875150935222206528052356507361166581511888493196965607314019781891563667801705719524655853908564118100494645520217920556303265591433527040653218205708688550114348645955528243868430933556179887122945355206179764881574925300408952716404487780)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [35568889702121206861427,4659232468595134329671475942184000559808895175278338166390,696978715322273223973710376501420252352156,2535530924109403459474570301085,811318243149102535327345917434779437158066,372373503224470152516619976,285340733216375397418684114,285340734387447644272873187,19148892462711585267278837415956198,138851130853265659298470146950052008820733115289331,38168432400695388383779026212432393769564365942268172163796747,296214868171344270060179212,303468423089032045108416271,246650828317073000866434832,309513052187263525489168225,3451185849193483828501438856490863362553995777421026678333030355750826,85080734143406171230948717427214667698,38168432382731340428668744210975828798230252820000151331196922,89893234657427635564420280271162437339499054518271]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1195279066980655614319772107063890776629375427075544342911916134981160626130657875722626945359946860091593898562248655942812855219550032128262926143355695628820992296859840231759943617498686103268271795055834749734859233688134220678083926441720168817832555566682303394493124288552136361154699774999005880846528622718801109154724744347417537455046692179316009424428869098016928398309858774040744734200788644683060349628292260885088251092770291134750590349963041746066152467398141299498541539455150246293853144052007310821978009733591034488978175210727826122116454440837338781727557620063526716117918328579471973854660912891033014245873327227948265714156477656415420939449257254294355476759049247526820129897117085045081071494215277233675801021056829169409363727350043012628668905780748828780245416735357646453121841263960595005894365111064900713901112156574117750794308404279197447345387711684905474922244771163570888976192686187762961446756041603753384811176772805972626302733710858314546800483079503548494307638282670709372982881953591811591952878181240133542886089059093735544908851913333950696284364092738252505270407332802988406630693052366737039372331048114721544023151322365473254142657356236012143098944886187911632251936010496199470894113106086639529815168375055685701873785798508251564873373924758975735099971666947801965492881137195973649227940600528632845927832154619562396313815364806898447576443701730393263623196503474146612282788155221291547508495142292986649704497177060457778864828058706451451900877068942227293343793366310419958158685839788788118978544181522992557647963273347600735993948144628762543092912098172711373237786519324808688526375813461791836255956007557166718127722060402391012662664368244870973600304778427476250400567934731712637278447505623246994137852968009426371534295158235987696057858020835045148557822237589802324913784505367465306790198838685491663824261780932595811730732272327204347099118617092792111010097315977639892053316641482176345006860087404771050518178368040526689427372067523095934759869276889816800215993170340265668214707962435912729817573742964695414052187001191652854572547418870376708676661535581922452694562619977730983994481006985314066215418443294715689822447900048417416413454353777418885494408558111644479275751722101853654183132097319887538408740348251415947132669760409714872111512213815777170515700508131365548773678102019341554267775312691623477998962558041949910587581479047296642779461817525168778188717823468314872196475427217016528914091490945970467114168159947337414010969350223755164878533351761273596392386409460630858822698785060754006176179804622895464419818838760075959622651305263636755352287311721526149030180518411577622007739120710209718163725833161519666438471773689922137233869457226936893420808476667065070622558475121546018138680783109054209035301971253905872152707477)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [14571647234301809166520329200640615610554898068949107408371825267332052049512385761286,421287335964979606219328549006818487322039717009233307834663063630,2337511298315580491887725400220,5885372599786284107225062333687983508225607745006268764320,69427974054144834424130260082545743849672118554865,3773388746107648353987053834482,51628770023450951334263064216110012225697097382878430876324087,5811821791462075359208536679443942277728757434286215188730,5321423218384990908200311531703606903744359211144999391483,5885372597957578170780751305979876885488997285933643387132,718431830285721915248159954769082023606865365444776189,5321423218384990831968420791513513191899234445615675789566,667543072151192704556986317581210496417140352731762943,5713754049468071394468851806964772645190322175783969149184,390028172938808826793658415344857050775912343056064546200926048516,3289442632472642561633517553858754942818003987319393900548773630628102,5419514905621820831670023149007087105343911657983286628615,5419514905621820733660061250375675931789333486320082669835,3235506283691523957492090865083089760654312758068750173587706521506063,667543072151192691263651644722100937667897895282462993,371923404595954286945476705778791936288877587306662803720373195029,568758349606950299393616792623626071534332858807931158,411420335276308336890037595706513859612938520636193450036789432599,3289508453860776506120910728638170197632228366147884209035209081803032,2561497741976275601422098412545047046173878270763761204797415518818587,411414308620992506859333660127944761420818782895432109290471346464,3773383906862090605970598875425,28272869422573623448365162349860572311622472758010385256001710314016919848,568753963808464426046839124143588668541482387257610547,568753963808475315082580594174419496528920203840377140,769310353760279485779432465449717155146069124515287349,568767118215132192846453819685709403431999142760304950,568767118215132192846453819685709403792289312510234935,568767118215132192846453819685709403576116530396451128,769328989734941784982177565391817707967270271847420217,568767118215132192846453819685709403828318109529198906,446454606188859,6302340090753289946904090008606516063162816406232178282816,6302340090753289957793125750076546893990803844048761049413,28041753415712228659526,229723062540984050027024711,28041753415712228659528,37782318842579989975372,37783183533708445110605,38169315183976344907342602500795806337529551793577204736905550,38169315183976344907342602500795806337531322843140066999456079,38169315183976344907342602500795806335111700154347946387493200,6277670503601022124026813065680115750043396027315513119057,297423793991205193330053458,29961115688649226375507,37782823236932497723732,36159041238945516769621,37044484954483575247190,430393384069454642135093591,454574999821000794426855768,394965289850239793634439154901743805626570365632904976569801298266,394960468398451171535646274335924558201610994282713158797486903647,3387157494937482537260538351968,3723878398533656423386828165473,432814187241785500032520546,411053227052551430178754915,411052636774753270959329636,430395450176852902573920613,461828554846783757162074470,297429992097044644074672492,2416681417483714467943953650031,394968504118587291987327640321114866364770889346032642056245924209,295012730969827117337170294,295013469380017607924797815,229722176160273475784429944,437649890538265012311773561,229714501017697721881743738,430396040454651061793345915,61871773936440816868923210207778779510672683154275708963541372,2297882708473485950775833809277,28073043722995248373801636856680831,3050435385071423718998961738112,10385792165138046732327299279278465,404832290489847260412348245015248544808322646919375501617812754818,1267804149599607110458292785539,3545613821884706816270802407812,3050406367162404153156858859909,3050580461334937879327292576134,19148892549756606345514295965274503,84416120105892372283584253660419346824,166173459711564787401826440767565615497,20983317620918907805198977412837178281330974451974711650699151075168932234,84414659633743162039783881108589171083,85080409585209414523171599816181043596,85080409565404791746280773473163497869,664309613363294855772438741512761229234575,226182598275284542172966667392245767069192870871118606220398108354219095282064,1137468463950213633782085540946809713043301378988888465,5575850609245694561698136528190170769770598802,13738544102721141316718670392890527277299356051,69427973977912943683702474629307706435212233593237,69427973977912943683702474629307562320024157737367,568753962827062834656890672163288731351447997609071001,17039108837282381347396556389648739557519085978,38168432397697117551787226888321853085691228931350150802854334,394968503088627558925455481261314869966416371154584981921449562561,85080409585228760140478706287570637250,4139818997736120915357194604995,4199240119621819168552352567748,4238854200878951337349124542917,4278468282136083506145896518086,4209150892753042071183292912072,111410467273,4149729768505872310988493050315,116242305484,568753963674561935587781322011571916703287779842249166,31878135707108065432016,28041825482103433351633,27155408843908717105618,3426771576194632727052889706963,280504144097781209816551895,75530747312642600210990768001364242672130986718263792980906457,459410703171490503998755290,3783299521304618325109353959899,413466503827186209398772189,312675798177456764332209361044846093527797675501506450570324398559,285340734099217268121162209,312675798226496624928876324218218791012471275470586683600201798114,4659232470057260458651324201605367542384234744336872002019,20284291494977348464907833239556580,10385831767129455318485248510677478,57828314449995049487958794723474067943,85080409565415668241176032075117285864,85080896432366962657640121990038508010,8430373221235706532855530884670704581012509163,41965907214662849325557907694736345605245646340661552560552597945804837357,4152253080103328206717436457965033943323154439680858172614753794314734,811318243473601251719489758502988584604143,41965907214655818456677811756568730787638364933145126777284163929398759921,2476177510334213595613159969272,430396040382586855653429754,3451278005685526454874400145759727967151534527098729744939532336026111]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 3655955139392141276908243868411169000130812219913084900381108376965778393312068575938076545840181200162521353933114166659147879804197561391751842605314692832106858629901784760744451684990750258669374493291602874009709747277614284431961169719282029372426801834142284186863891455408506921098687728002969189492070453903552348448651428791170632385001413995855172514109000246837978916871583097589699371450406036821074828876396900884759224346696320041227204965377651078030033963889301194361018384842637897190161692339905122714640283334703537572665013257248244307815925900439008664750325378782478253908670034293722701470755132573306439699265655658102864530392863777359305569973221442021436399310581685874887607561892540345701156553111644130828764819731502646470068530277638350723515870483495444963364364514218263692258944054671976236654223863614648154196728369286691266545918702246116536333049327687761302173110079179905251798161040497457774995369419371896455769712619244868770166003930231874064543381168096528035027598614904494077956059965493351317023199383437857268837916516231535663500212785770330780449721366723722271809922889263618586785040138805345284760081015354932134161765863312121526602477818116771759319547676373392448711526072095467561514768632461748847584307218178739634694607992192774330697440970858090473379192321374474866200960458353813779792351372895825672448931037140839521983676959283464147677925234629448402192557347597297061372955720246513366807156705361528231248723073381965546997907134586079696613307632222484474922673502560184809172586544720217719195883598007296946417326461960159957359142583069746101543476644029690660223969510227876127191860634211999698934802825760855741758904144072307457252210962409054930580881184738272953904619821231675113388324066385294416242943053244217648315091820041256706705701319111442707035392333567298329611546745754999214937554999723072023718514243141846049558363566581353272392592620617873697744213518611480614464216466072934049574348165173593897514955485041591356003104552567296241601947101343300136450123870423069862107633452876761964992175759031709480740004601989526197620076426143113191082955021112548642195892643802686826685118361196265096640321553982698200589849669546449119125297804905570428669886113247650274085985589319090976888027362396442879857268515792061699514295714869748945106931033062033747782203216625978018065990525762742305455642168240112360760587982741644801417404996128860995297591373736346758923786527527089867767664131150760753253426223210943038142554068351419459514068645834166474803639505091013092641387245922168310997055721715726948550197960547413683178371538357799596844551869437853713359649858377254732515483319313426048879517610104982324888825145336976933773441197358106775216868765480721322319612698677358364268828106246041142882712495152321622704752354213187109921274510836029232043183214150928017342904828074627476308340044423992340788261919820884261989011321936031393894044620424480032774433836217078554054473737194280865214767692255625824467283571366673174266852902488755368459300835373828387570274076393154804749625198494348015671457703681674467654825861052902378328804279331878798779093483044307455557115864816886362895796455778890669746409970372139907082458577423925230786140723047488128660039359732721821918336599310772689096644360435262037941751515500286055159922778948645982999326506407869)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [27748485555251137242219993560306215,8211194337380035726714892718354719411826555084409586261619293612709844481845269535193158000464520,4659232470787386785667830319469718349812548364769153700495,295006827435302360934666922,568753962827062834657134061078532403588393394764567235,124239058483287623425694902891930217694114993558263,38168432400690272548190865977095932725291321236985384142689172,3525804364732721114722126156693,19960268175372817058301346541949848,27168509196370175445043843789796022580296136504599214801917279999192126362,3235506278869851561361355867488923047785845328650000367744060759135137,10973273476174827403229743978531705311156556707,3585227905798224174874593940389,38168432400690272548190865977095932725291763958843153171927995,36454189438824588596157,2561504318168422592796189467694254494621351244398274165285939768513513,2816273507268269388784343900537103301610192527731747586094806782049352175387071472,209868746213713045693895698133971665532268765035177191746897405189456779187340584911514290766582379651639307974173323443628037119]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 838664254267284611511170698961577172681284569445659167533471792381505392766518049754408282672700706882538409146350696722717861539490162201357519501646341364624102720971095354353252502236197629961899970243251151122505550530947915336723311232949816896122697925653644508320352307340853121417905099356232142799673183586325661245934854251725884506811180304460769526319685932090075318504109257578908770084280864257295757363978801376296700779748008139769203032602513064739069287623384019516973060398912571448085616128832100104503816237652964057112273605959186811712468037636137543525635560206220740514881375502357241881543059393401076523738805390745538687227862319195436832433201564121757977601606922170959482915819152086201185525869253913233964824049824398786100201870200113924055197012187426880366200358391083166043337920170141003504372205201093321546190242540627283022554242619908157326889320735982553024907029079153022134800870821168012128195863986140816655316186177838534395395045730810783774109239913883954314179261200209337778514294261833556931057290458005819634042804222142810059442795393633313404643993270718839553678505158099479937536066403327253633334374122511722243902586466307240779280550468991242195222916144534186792857889973672135705368422332308776321136049167741025462137842998914704327228742000160725346383167803034728506378163057639949734327719211276036062511760342607374347649305197801205268254160601739383666804446272180218716471368915887753950590879396165264645419183066539726829524343227106080400309879193952445043800146665825028768986755262612858220592712198804437451407830270481838299348846556499137746057862553360209564611250795752117382791672269541067340443439371356636194603452389448770500657847058657565114375077016529997146371388740895553652168661171573925399328989466668840244380351927198914812755915682168618939807037486384914863008179325749948682695949993971632635747022087347372243658218011613109183767213450003752950446227672232297673248149723580767558936533775965485404314533688485570069868423604170587972097064502907710705018220480132092527221679550254915717744863866272421254088141111833183944353586999811277738105618571619347839325940652180250945342337606429325836274063891787849410771293260547844733951479443599359226282927129481622091244900060244976195625671800133383661119736541414470957315193186804278112301076181109496027259525280151585762193547124396153115321476556052873379293371838969745788592713551583965088218603701101443481807270168943533749475697156342475750494507677052325405946435358110391723305568794190672570900210789734366790289271438382206121657144239701830504297343148053117748175106215386347597543641656590446786540108656844221345278519324738800496144844804385316007350267160384079232575884639667759317242019773304445003994667306524153099898415980944366)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [61871773936437893865648548401942372143427610984659679947052079,506853572087299226547392908508711912579148323698948704089733518385,10385831767129455318485248510841960,61871773936434604907107047809516839183956083901677779385210141,69427973977912943683732185190250177257241553196353,48213953149561170341525509850326994318487241309999583424599362,297423793991198609413723460,1140481351538145740030682645361366135895017697120507210,139213472980127156596399954022987095874661098607955,766317198406922342122857245760344842346916972394894686,295009779274642124652565856,766317198406922342122857245760344842202801784319038854,27585315141253940271372237661689223,103025555524946259320291341131930588567,90256201412013137430486587053071723889963471656346,38168432400690272815837935271167304696899637531921076685034978,375994821654145085757937123,126291102358994293169769933594484987366,568753962827062834657134061078532699096588743867291121,696982703574168054883624878086969122575862,551043924064806942852465613905555492773852899425079396159518124966374429329163447829294808939341519017471]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 62427775858420596603205458781904306321708034556380247682696382371017482687042648866530418836080017878840061984724039775125680639059111914037876597488425595359988981999328413906487433766638805677680883054010246225785526600850823149962960002482348365686039886808624934705505546122163564248645884392273829497033535080205064091163639627183395068438582061815567518018885006443842113378388763290866914587413802611963888548832290621486720095266000514421065458792221922354269370065638838332436268161714594637395455127502077917290233350193857117947328573513798290621157197667778158673728235981293773027866896226259644972966444820157592697680867029732081336575739160713389865673768852954212463613861563409438456862869236143040856784754114656485609021212729542331859807416447454381642451990710692464357387961672628307206309109313848549445153952712325008921832148865943145895390881874071078951708815032601559534987294338612391478937291634528970895145707681508785529830251549778868247273232099244009582584926586402231484886881089842982655344585951268322728954527979852339565668422980642700144342218650299202479009639968631089812628230910725131545233545574720812058829409454229732811644142194087499581846297260098462206366323410346605672158404227552041823070549677019551692776299836264506185665324431743353188219357010668321271337030589343175103784999423286050386710638412446088702124489340423028615931347157521611467451093102367167305038211909485772373079706414360627183055200617347067776936145985590083858061039601078271952735416829424723098031702562862388688123585104029144849861196720817907001086736477231676422188519026177268456361733237261135306878911782595327706338976362181166725920767885253540439980793608176163180552212604763300031648317395631340774671090066976427772658498605535921798031070771192756323057192570356207846936722281713670427836624175860146182102307962340852296820594852490842113976167314655281415977217966290026886296210856323403382676185057915268949614150115033567833136397633671064316063356056064588844572175291900386395394877979233066842787352205106886810433513751241352267395762523680547729658531365422168700105861358639105285655859362941413503209183998345693185798307294809419911066094369178015662335518830309654510641389638471203063697750542788736976109835120202408097574584776155642337491510405072778892124231307544899648526439652123974219143462704136979943386331377682998295534726740278326536570879305914819005047055531544078509956812307602951405612131965725353119478883896800910433155035498614843897928756968118320964261982450679958444840955881617518069925857031057068282325566983743889709017134775440156382238794669262875130205838855724428702651739518339311794038305966176736972026412618814017794054968483997807884766334061471020897619927910537172598501229144531985694074487985944945383814965066756121535235403248526634896614473390032)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [89893234744567835771048044759817388200389831349787,10385851593519833838892952197584503,10385831804613682916967308915267192,696981374102783328121069743014836098225787,2925466889183801153218893520076644558284002281708075407222727116772996,411420335276293371113271327260631453880251505898072173287549359908,27610274862710042615408066109587298853888039516832229818009532999039637285,27610274856126819059990404428989656983421619452924660013730746676330551078,730414678998536768080819000676699746796266520883156800,28042438037623453112159,51426676648751168116084298197145558618162462969306543274514311,3451185849193017934893796800210466301060761617126499069855132197771168,2436495720376169118737812445142,69427974086811941648540352575029706163121866856414,5321393271849193179054838012326952018075748839578638669800,568753962827095506418522497525306724350588887556347889,568753962827062834657134061078532846652526935034222583,309521316328595360207099896,69427973977912943683930262850386336041943601960958,33507749037381269130138197520111615]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 9615004105845930384234694324176031018038166360193835308291257004859800300714658303393996079029205539439373800957910221092883105714115672921023897275863657364883615798548713647284374820105663803344323871743088084390130428774136070663627332493245117082019386321314232022432892131490030665641614286954293074416668810952495833848654329279927168947326391198249606378804307555855853127343145145646791164914162551583733559403781251203135577191673898128181695383466435284105025868983980123675674899333769014100145691721974986089052072639028955839406007226116044897489300851527203844989835375082280143241826514059189062515173117530064011396500336283785176014472380973179060038548630547683700739125707397057197387449631594987769844612886493437558583412694802918557819221692384279679928486366240108800200842931278931286735006980897963260652696172131108071603986748452044553778271743352151711686805936367735937215576874394770968334796076822742265376138255376279529786377669661233212513679739693478258093948272917138148918759122540741103410269538402606203081461204848474135983769070316066010296164565188118913454266111512779321229477871315629708791829038199816924019485381342645134086738057376265405792282843551747856746471869006839817400652980120344356890027387642245977474487855628019216766116159578604674734738000835042794033174652405177005321524099395829248176607567529678397902467433670663949735241617620346341417682520141608759639670283689938007986094303785848106729571512802624849378376646927817962935206959097965958608757821556044589141875174146332119396637524015085670898120410298054308738972616658511721897478328374262550660461007323933069704490293299541515924308072292697462660056070942799763324662743722358284260909168374506543434897941323181306366756550988637118670365365907159947593793272653924336145940126999061807252731647097851569745012572234647682746320243415491264926703094611212142015495645285464437747999699395660950032050878037264338413410099067236243509479767252671110317610437976535546786666768844297683707768802123658802668250527398564195265468361021152765295730236386644942061782822724960730702622646785357003595946767440426055528690447048541040461995698319719792492620023199979337636071300348141800333658560583211925409065139535163470071470889803840038972841689142678015329319600501823323736014801539615652109354298646234241977391987109705268482543509251289232604645977820764640960873287095856642209864804071433597524261257872717922587948832914938260684555047117191008164558934744377574912670111669267101237223205957266655901176961896088495946201088300966436099118893635075756224568808966545605178436586953182553947583821464772971768523276813924569271590637821874878279637456916044006638057583947594313772533792314581889870288393016319402553430487330486521435338274350063536697827008058184000144611170201)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [8475094479725701133268089012481711090971891862,38168432400696849885416357113241147621408984114818093345986736,4248750463800889492696113764547,38168432400696849885416357113241147621408246407186931109517549,28272465023377231529582760462853863268212058388758937510469002568013895935,33501575310587557206281,309521022117447692461955367,312683029987152176413337768894859563227151398913251628619366586770,506853572087326164945572191711300242917795617633591930524275759519,312683029987152182990407379988463999042376619002936287688026675659,2911986923082256250005566535140777673833650289420668481227222001048046,23854996873889843200003694323032186653212989432090426026867955694973147639,189992655010140747766318755280401770221397645240418826553552207543106037822617768298469887]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 946215817078280405152425097049522286881348912964260049178123264874133308659369438186695926339257086669491539217247854949451489541751548167967580950587732103527545068226023503113710028417424049304237842457032180058772026686066142965303326502249094218135959427949094259214561002749235611632536295978359651225457939815432546126912456286236464705880979232590060608724323210105738161530223025099048157973169451970792474697015208837634409401811122078058922470830379940273699260852230241338940629565791799361274827981253820464261567310916276755076973473725551289026376828394046533270623626022396480239830526718614470388144441635753525154343518542558291872210340200337321944209411462091316530493047270198764536184993507887089366392668842984541097974194185237725120373869362994227324470015234591704834534429744347638489965032534386862790779554965619021307811333202305528287252506379691318101633674709482286059517717709701241749428985607036490047682031273665921902602325653058713401765544669285365549243856272007247262635404529112452466243973590755524246181307278548413629914543130601021194065677039452073134107550281366761933740875694385747685796243507585422734859058847718007893824924290737848133289863336462922442949904301385637658944277959900947705505882911656669910149411312989973036818898502906495364869550756106977357191435085129040935456122228837903230405761113594888574289509078451949235533044307756175832249408325274498280697544064697965121741679713535590890512610652048445039869539880681818205868748485247066146822418654709567088955086828623059780628978992089671142934545289605823395343078100717501154221543237901061561138647070091570515769080222579127196884548463244743183908573235358823099743522243253917642525526485430949587777031420176289139654561393761725919682564992593243826539392769157765078053136768634793961902516708136014499020923618495059416722152681702154506957777639139957679996986987067133656139316294845995898855986638663781721505710423225459983549151517878010694273711195781801484094553934779755252632404525640114127227776473182007518218797515436106030955974657014501011476549126680053488874873174284253544229792966710842758548956942764648596573033041409152853978729863870104212991294972820036095363582184603243343706224315359492942035015473532265863127122803793451861951374500250284268216155669666664962027766086880139599412454091452899602597016076020005669202751710019568353985806142693286190638562319914103893676258721146324324681820275793117797095436283364653968759503324704971891019650521939306285343608151286832655441174777142279964296264861559985919368658468597737347315228368755479673017300037008620971766981605044546072846121030140635236476315692909377919222060532281987201669214723238758187326090006776624784203798433809596891302164840023978268459999067983627472429063587291394284740585669149260)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [312682829119887669323686129512044365202833053546667709645961747207,31879288672606024260360,4659232470787386818339591707846741584248092878244540242820,312675798226496625659627142883670250381715997706661154474431536008,312678811774786001314057046567366949387997945131670011627529231245,27168468756448366570361664794532191875427273311329816525541467489230052247,117382005299927600251365004612826698447759549930995579438797779634192559851296209983429534,312675798226508594627286064310458232699444199096685325410362121128,4659232470788189683278363905424944778003864251616795220908,5811821791462075359208536192596752088744553061950300281774,2792563845909896113,1881851425813349385793595956146,236611995357473429665434152799663446963,312675798251034509226248376637833549365502307357565475161352625146,411414308719132069598702902264529534635358196169889397961892223999]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 44387822079256263558597289853748448286443952852825719355294674154436772638578272336754460125815771149778841125460644160789834797795823803375255911161853628461276894851822390424061402146318686550215666336549806261636071693092236314305933520789018334122115991983578248958939921464150104315205738835408843314463767690956405819160572553979695420840989864816580339227486853098651525051361727132952432105576174911049458719837010211266577558784123198461548980607702719653822092138100998362233176408830292535140056997697329013263359734023098875623027100333116145406726579289571317328411829948200805778120466812575820077682147429009094716133208129227071226387483255276043653915204222594563478660125114634626088082061230892034092173397488874428834036202415907142601960303276871471205542460905731809911943568796522638242040114519579083456966927050804549474873510361800252932647992955708409269443345862862230219775999557436116868992842229807012863023970811195391086620599967366675161637137013685075778068401431207342502865769662422772563086641115498352401100321407687402572838218608614985856947075321689850345878715975191316700633985838058575446812804732999311102442055225175385543908197519862472222998688523374764231739246937255622694870769770701332404819801569154874136860131676342761394139401992509193166521251101704513071845066459476771347870837050979398735659876127474944272616052023822541311546427773308672911017198123962313428887219288249911753033252476087120438885460283857797782919775632499401908609433945157748179548893106604311682797032694032122186291203880930286778478111726637299486295575448262201864830976212146950811023080766706366728622469966966716880977245165898938384015388298437415795921193891415087312214509203709609525777450237946041212993143165622467272841412034736773261256729117823360801317965428966629314251894160486190274121715389064342729048066352251754501108394075022252981773816079229098954012499732661967762098728482941442517954523987718963811541487614062073643484791771547239464620725526292481824447585192555098333026336610285837684551430437219196591158072667761014646049396852376084301927959035867092406047939073189385588417049152079445692113976360572441593550559132626906397722285667833997441944995468640051465446738786893626568043178869504903954189943620900151028958439956414644191754857987456165378293242662967924325499795486603843252120407578039433497578166027730951014638561833152114247603567981059592997758101770204048691955048441008479147413678373091567297018593869923308887324508016389103254603973453562210781121076646142413836053795718120308252816552161605291938742171627369732480834504585298203650697561467925646828433106334738222480845387382619436832531757850569556775978522101589900478046011013453573133057856923320214325884189598424487285243244828398272476428170274874682069897141645282550239451886109980309340548)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [33588878675793662202545141379062819,295012731132145826366577701,231611347037748649334863482442965963457605384194609224517035508900376314043502,568753963719163425984842508871103468138991076066122920,696981374102832885623539588053488385711273,4659232463479298741507254382098802354820828416613010037935,85080734133486928239318026227102833840,2436553755899456908317124451508,35422054438827807989054,2436561009454086264556117318975,4110115682525761090597178858850,4659232470056635967002378373570237196259948995578105355652,20771663611641675337846611345300870,312675798152894926753216876214732690017153743252666682789101231615]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 72284534072293606021706649900920082550055086454355086537023145265077795519272982337878485984243365371039708835779027621888443538427358975092715462638276545314201380645412319584633369968081505798762639496479928079424514978560941181947743585028248105164912013775472291283914763827186212237480613796085430739959118216463080108981151758210965703679552665884036025227586423885245496976684601951542135351357980738722675709903546794518518004804833879470859327554142824839799626377175143263641032106982997502610904699915944042623700054923069355385652513187048470422505290904320716145013683686415233408286379915445803344602447884306051917507292627896382454111422611968419508439647221243954962505018749327815878421723112235330297086318803895476593520311981084315531032423607581586658402489299398454955874306436682440448534811852470091022006131200826192088958074463124756417518319971004035043048037210527999144864251547152342612422143882299048104394237545378824983719537116340946149543365560910979692322229554308829630544714093223740935727634123325690805875208655878063066789978291742188110510778003573481586401449660732391959662191372606307776935387695115215835738030378716741142272382389632044817926505289376132863693353062576515542607374629980173528699465992866282142716199898855545549257395247951697375713470698220083125048668204281341467108375368560622242687988700255739471966218158065686956057150657541897155807303035702721061839370305309022199545153143868551232577843261700158736991154623679343307783498782617497126672501313703268949848935495679428442738272112719962221851027532802383726497280618528783335315236666922700396758930626654165440649323931552888526777960129940005724475966832268723107224541381058797531900446501037505122178480324713229044374147702995146002723479507782280482039968120367210843488877827050722906551439660108606366087902432086807793378271465009180444163766780408372422822790922016682159765225089968938731192665771453573354335511312585806875484306200373927361347480454951831311076730591218067210987067230603943685991774512468214378993671116661736485590591296873862991634719978359039286193636563203291417655883276766808987310712409571904301635020844407998541755483389160158103240650768089970520567197625452424654715053163732322972691784576566477719260118280380481909417301347506504437618054491095659475747635942268083580585946273143317234688243288391385908244258905548986893021477634619298493640863971537550905165505897748891536097844163405925492033164057291114678871655924215113261422669033132737658850868283391132068385666239188833540771854341725079967696935673400837048764118943857381419334140627036611155152005483130061371568342580856765463214630539765016833224758197994902341218796519585506930448988957341888137280238781942332168023560615428678124711851180218388767660824393157998280564421677753154476818188848390119209425319101478914311772)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [568753962827062834656647263439795209274651419318607363,712541641752449981816764056328380725701990306903146187008309649006,3451274723113130783970611493256296149396562146550823435941441304452726,295009779743183609250078374,568753963629960445190720016304960595048397630042201868,4152195484430813131520354044395013527609568748839247657464597396250383,3451274723113400625915769839857431047095586030718224877699868843237257,231611126020087769274223581710085590729407792909387478404941449714505303908254,568753962827095506418522438101766839277024257787224046,38168432382731706383957348443085607367593351491424443928862717,2314090251661721303368883085185590892847103]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 490876052267891672169018472651878445916978776832134734341998174658625738997073044013528641665170052429155615514531782258280150549910577337130339509142197939728362209548315311586959549708630295943126263069833606667262370551340345238661047409410786019387906423430882271631135049138391828291177292440479274302662390234189862733957422872299756340922749787423032446670975775860043104716888140558553068061634342020055936029872155684468489943074030301306425839199609313934617839842432472175300549195582737121712670551558980717358845427055036825342122193266450483272961191829034007777082962249455245842621271111923425438168891156981278578252057073859251347925464615163919454509175482364727591145188843892499164646128285892380051076579079629089837971382761875048607123964446584823089079711794466279081760080813566336228009510409073397247546699170397018459779028103415189558499617718490248235206064786857512138380202482825346558122381286966935588038442198478240993032444222528889764844902973243985339190722485073526390147934791558099699265845771797892398657899118278191160769183681031026827220532618904414961401197352943443612094588101652091128147081068170409746425623523898451955185995086055698944643752649795799289683160436071561101144238979131693283325307338392797349926849036769058924768457703647652956420379727888779732449730749394819962287813076546557376863765259568528106531803927448495378977558719932840468189196446989357495522028013643139736560342606961992362606153127320539933613135877114015410922350326254255982983441507443255802929159234449395218700785202131367805927457085744785027549313316667724115825710631591735113712573537913505014053532611543746563236874712607308567267460398528686031429488929274656432480395504250154442170325743426959886961695114195873491265684862377595993168023083066952338948310351406786088117810260024767659090127051554629522668308464215908167237212097159672155652161779500674785999688430516709023736920808852896595913920378045239293087582849342245960238192074285969346959864910210115118792003610279966616052392104338444554819155845442190861296623030336221735898807363286142516875437444457068319331061435871631972335218600743780548575885406160840363773193287163480231593522668747960710816828244385402035975048372848624989385663890954061649953100402716305567023749365399292559987437606370520710859889727183348707287196325574878632084118343868261525220396452113265846687125352731231407579721227208151935990557070875717216594533386330422223655894793725302952884519061719061875439480735461987024707507434851897428212871991678314112104398695347416926211069882017207495806245875474484357079668442614707898248257877657780347597859555296029298399125298533893222361390385804406496827275743374541016562712636880380932877028567744542538588121598414419358106101669005247390767797897586290133191052624533128)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3545749223199817133236352671808,69427973977912943683672761650365427953984515006572,75530747312642600210990768001364232733551528086144404580786285,2535598624249405080715551989911,5419493953534347957835825882349914111155963698871146569980,422942281430343594015874389221015629468923418704448487834824663319,76334216334773191653384819777226981899892085223238998596444473,46605862515979313125079243915224256687478617766191983835931019,76334216334773191653417486884451392025025861661210999018938792,381795225730920498630462758363352638253377166724912640002897142224,1852883321942119380010043215660874601905825914152416402571833739425863573424759295]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 977065295148588390103381755038926213681598127077628567923267040642148104692506268608995818696101127409078939247452623963045354677850360448532561921675484574876918279024241083717729846067626371975766254814425896684682523718160375166445055706199312428837347336963557528953205689934149861766005995069173990268445512790102164944268435350668172721901616795760492431013221538392922256494961467633066210502388660644167708494110408170755580113152713078669596746804820101597616630068728124541719055979590438506006328527314420145303032996956762395727626427837100994198097012134030985175047005042077574772043429014293785960480734084181001413936347085230099086007456579506059837148732620312161611545016452576299650205092338260473610312589737799787258317695515029670681479443204669152948143070066990477594479657885081820149531332023143725887390197895691652500316438360571971940000005838299677980041201531610314668460581169902952805302801508272853016066980735578733937486082922607505210919146493654412426174011220726418717810352706139925489269463066821457664453724767927542801919009381521200480674931371814422978550146848155132910583536923897042033399920687091560233669962236408864523813647244297573649214732806016599279895477484807037704008082236957301879011933522937061954557750560522447822993172908843732684805625671001484937142209874077341426742999070779459687309601395051746789924939087845819943186275863772817541438978801347698216158322688175133071364390284320303638907025485618007786773326684109050994383157372205011894092623675448568217456832962935640790043270611981076057368681145395832659307874963273031670630565846834052530848374579888629020601679986811379366941120927972244049871909866700851474456166521118347777459091654712898189480382409473271811219659594902301160732035798688863950729971563652502708116012693228186110995905975908670221830343717348320686122902409758177046794296195572697520850140158860838270750008044795078722281647324276366179924894329029544309111319955668132325450537343766222249486838076746866668270170841541588206887478875346008313357365797662439732747606966516023686353984609842892595364056357989111485294198068066506058498984280564831837542753253011501481077712741727629463449973003990400637212597027604893733857777574011669665474948985142830034654724950120262756390007239212257049097290053793279031951486443826011694883006406346581383927225336077083651520936377212504946027455222665997091955297396733456040025893074048217810443615625945868441264924453472612996637254549907977401565721145850477359220781824606524559068485586304762062845379686399410324706498714450226654730838578648278142395125921337426298683074524719117761970234363996100233210704132061838248384610489354577338995738628799856270789769042550724772893078472450117502260457574264993010913191968030113421724141999803033357957315950166668)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [46605862515980775251175555990347235471376765265953217504535053,190000304076203234441225664839542646913792104675811280403284644987231311794145592018395669,324202566224669301111285005831541477069090362917270090281777029664,46605862515981506001994221441806337313793123407463045470806619,187005072709526633428140420768448474463068743470713579025898713433571224582630704495387231,312675798251016550294173455993171723732558542223708342399192195688,411425557334394944180975817648645248394735728480002078457862218365,2561440139272327606949729033868140724842510720746062948712212826350209,421299388147374250617808624036541313039483190090221275158183600777,5689192201657630996713774891995148521420531529612025324253,422934246740122300892131973192992347719450314450432924977999045342,1851290281426547458974125163243141908423394,20983317619273604066075487504638680779046401607999832896443669438425653996,226183592746909665202312011213982601185417224735184638356539536962700484469520,5709682305685905060341420011986984233476907811,1871972089624493958834545320793,47409331538109904968935713913727019568358251128778578417607563,38168432391715556948641297717025128065130728460815110314582973,49017495842238723199269577690899770547388548481879076316144581,14814606847526096098140102891426781895058419720158035554284334862672126865366705955839]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 334467128461705026309271348772533493543865981923844712542064018528855525183607473713443086248422440503985401579561688917728538771548145486488435901169426418566400111570526782902358475797339683077537714656415193346698618730583002697888507382278051866921645590812290434276263801934638662360555207466061846326103791618018072442225862637840043732715494457994925867755102792122140105253185881051470232627176539655843363625338121306594311747332707914237416170047803053218742871392364592282323676888698577638909198435084474326919885101812664384887785860285932415011675905127579572048995279406881546281565712960372218469283763566208334562594607337375403002209866019230458494891218563038259667107838393569149128879377958046203201026266544538979443379310658371438751723770552260148459044902558248970827917862255900521611732298434634621661666789609490491242129066601433273549839644532944569191036489764660687709878078790185508036003444391009383142757611786976432214765235040233066935466452252277066322184019488140834980845728931441092622897250099058047306603532092445928599251516862891222294483485294496499624803143986726577354555223746009639754555255651582430780365513253511516030710274840281626210175978961796948523823802585599992489381513065462440033101196426000443162646904415754506392085906309038942695039529187852273726064391377878520790810112160044537899596744860277115227565267215425436789831387423037133946769819079096509574611141656065342230975704142802578140010718358824322104572381572110560982333179430816100148992686927461841568236845847855650602660550438868071174650019191131763265809833026211969953885794759916914277902304513652138293480535555506571956792663784142890256605123309766840301216418110355396827996938790615910120424813247165233242533504521485779380918237791469348666400592041758696276796572610297776723030315493550769527074234814278147150980406443222967242014909030513667771552760954465077465250229104550465762217373691179551873336088423597668803140984700356827801452815973620486727759902790692597074350112149455155723528562468809516993661609316971209077968215044882536340477527900816786514182701474757387694264133747919028272141528999775662581188797886047275622814035096161950568582308732230617275089825713140063880555171324840082328702345025149774069363157870800935814501233351594626367509930426319875164082779364999988096875660159450225189594529447790005171181820189221304199516229847398625109888669165156004152460134454953889975069193018022886969909804988336172963470461139715780062485164429638559270077638402213323532803382271059291034421577181804821899917773798865209049003810144102029889390819756831407083891622908385836136514399912559806299451786116053447637121522058872902591854491216294425852088992488702925352288774191437380215785681155778499370554451955836863046043249185598255787017076177180640340967856)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [82962835767341526629231061309481180293931529805643899909104736,3289426177025678117508040669740920916415138587950314500277393330988281,679631550606061786146660914145606957220332024256248091451140793767,568753963585429742166528492497652074471454355789637037,696982703330779128757996500828638848574895,28272734691956098779740048056568423548921889162495087568124807697367229885,3451261559076672214323736335030325140249254048156138619127272743822785,1719462791744590797279892924782376643277496495133968117283285059485512339481880020,526599627756049627008300529405004285501463346837189876274869233112,312675798226505605856437771619305831531981899444494204225404724709,14936075531768108726369355625713812674423980704517171804409573312248173275273396938227,4587543795322633548420492388754528300642955924221185869191660632584268330048409408807443165278239003507615231]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1450610938294459232765510623656301000282573704426655720558065563504402023099255489495703729516453401359145102161799273472397122817507555098159964924979423486969784579586737822688095638511586358895139110262805309730107059803784438613417347177670509187955724509227141996262441237907610930990173431479164458491442576340542203577132444169905603494956446540277124283919725846475756246566274427387354318721365728778619729139087415805511196408418325156436332693912946487816814818895939386142449431726985643108410514617626568690682374173946513948659468546460315042326102270274191938474766398486554114444717497931019306506764141233360822330855864506045816882474604287533977266144655382500253203157773889055864643120002429344530761002183401007549030337200507705364824987879041964137342497100577993337950423051616900872263295638512035921490181070460892541674695111434907833392001091008470307781011080132963519383565745309729800272007904613210854737035937226780366385444734591795164305423293841964327629341155479978366429702166006026642450096449155950894731995148837229360205194860250589636926871182053823628193215926750293618561364004324814821845170153550627484013446944552654051960994697323083208300717662884096518194479375797333054197682336360340805237805227414098493651797914816704640042404335880631888062792567046632496380135756961352601491651695308863760544492252872006086747830513078124696315014405195299096488171426718407195321423452458561868235621223319989323989866055473765479451013704518548353989291834035394588186755726332897113908888772339952845466404338664672719049191866527661933217411033146745088010071729166873775517563505772589834355304733147998035666317804884552531695209833026798452390704627164915760528151108613134567380965396866410179790802763298856428433807407512129543234634531368705670925907440020231869051403678868879335480195335519519834220829551575433125610925643455947192374838175616455314562863752101596606044050553019759576236095012014303938287669196149076540525655544102043785477186488200506750903582365527807268894762246886327804507109558909223994514267520006269297691354762682923898955858247789153184667233336273194622844061841001770495855595630681077903768776621063805422468099159286870352517830279667242351062966770533862869752277486773140303674363598795498463564488865583319932604877010884169619771828975694760887636441652936435324758279522137844942660980352336277951717270035664993144243369013568205063683363043282137093451371627026412116485158451216222045098381691974330177873923699790532971890587920001554797063766329269204873155947667835524599053197726419752265661440699906456602426310548775736632729601672176708391349912589431652666553239729243141417568489429582459054816935251249533009406044373262716963265990955287854660253994024717851498309002321253611776228356399835661557020567670468696708)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [4044304675870356545268343812392309961947164460238294429708196852459160,421296777927502049690204135063751581926563031763583892654469867189,19797969284457918065105802921928482,2436561009452933263878620211101,568753963719256000070231898669572445005266502802139122,29961115688653789784051,231611126073956643730145596747422048804289464137837443517714631285090563188733,1017766367184044712176323415714309756780644682489817087]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 910304546582777202235069020194233082338059007530983986883119918502891521843444362182144641716440431712825316963685410474937178554754060256950226456438529288251292099821337350862505664697590337987175710096990395401191287033087656036314789556786075008095839254481127247756150229957344942025612224458372932654550440905379890142233896796039208045229080670196438732709331973224938261716672222381263589133387522998859732601623212671517065300572568160115149665650047565247154673134341150273596364609191920672492181053199445274781858390432028630873751293723160293153833978418404827536582554718719678021827942544073130584588530807485265412414157994509953185617101581375138742627948180866829672807962227992300305003136117131810489376535305243337445467400000369677802487634946273691476846182708524159894210920734222132022756740173527893522110440505217004923234882791394446878719931358487708610939349014002120587494395364799995061488998337165511817722604281539520966622645440446377277582611009010517054634816547675284533419054759152240487958197175456475660112249629037980612307376552964582019639871595620244641849070074650376452314524287871633289503223019532228446075490328300568779340952425080608915944226364368494749086674343953760760549194026450067626188725596542697245826160878922684939465634242234082125781869641516637694779507795433058015889591021202378071633557141496862217233765339774878929645218505434724314610848277701474259232595917329618147708542626300642939221879115198050161822345129505977018195735726230720961400157885626893704394738792799321514527348776736828391275633302963738776503289376718510200273284085709952532025166659680770819674349620142122893977005810146648601068603070199684104644573897902558260810915813727637314486906020533535216428038276892622740437493277307584553554446336689263837880947288386006494289238971871346961555386863465048608395122297716359499598031814849388429438570256940283833452805028765248637770932133859733427448358336775853939561494792549312914753215972981059762528853041279538622504845925157177042274829712370640820488550367135664030095535344491056739613296152411494501816595989504524671841710706736571381156923938281812552724631224874848730994749697953349277131184442166795247197742136703574035652373478776179683094315913829464377594841055567265454876231890288449314141271021051944308956121603868856058101135448169347036439519344695225920925183940028000698700977764442497231036379811733592078902801687029946000034872052608017566004460365097099562845532713480569497205918220682279772606065931130779382797737024148964320684247113288296626903627825339689643392211752917756971207180534536252143367944469244770538700537954649288414440080777481909106220771491782823777261880177963163239053559101463448287986063277340309125907537883321529917389960323505252606715021492088649127876236)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [1393962748367409985219038062998486669649950,69427974070487029073062560119342294229411251021926,61871773936437893865648548401942372143427610984659679946893416,10127299288005512810245314867640589951737005679891710929035,3451278016532652492771181216507604402771575292634924965199947079018641,6277670489350399998049147135439013282486696976169483299216,766317197381186081592085964705012201421485640669653469,231611125453810400078736664317440982697433148364224947069401957545448737532415]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 37756181711453288002351744655775231356914091539058733828075981179560474745373393024336167386835150873314429519024945740086739010124655659539276838447885093485650392767935447101278971472289595059055164772776923450530906481321289359863062799397212361719294478469356480259871624174339006124977524461291442316720999008357926677777790768612847086544801940597371936964657029210056936308681695176216298631822558168155991781614279370945581994813715261072039021089454417620684872959656586362439287512851503626363794101608588053928339492923004745218145738612614866636375742058773555097776451833848478033432008285648228176303113081848121570618011658971172040371758964884062938688698919687997354154910822265933247096441253671218496731703670401935835126733942440481720814590200788467003713042158709024305006883070346972984434971810316566606583497048895985868380759550437736392456097159020536209281865840679011859665658518401572719296898771394657661052403101071501070808602211922945170356067849400562480730395117821428346373538233276872665171967872679521837540169460772778880932813937995274707473933409102897397894099559894007088634652426194295732411408209970938964951485656621958086701830453582700578973752764581496053263104659889176077814619114474698586286512440118539217458938338248382765759996286153932173278041731649506725910921722691521968015102278860565881905615081314576154393091850914324762791176504066084979400667190669212214334841167957877023402354182148193496603977389410381763474813931438218719683743026962410707687223136111705963639515324893413768707923105518378698343993268032988928896944570946982626337664697949923362951855299367750049946614103997040975881268640584618282206766860328836179015873613074748697799268790918729119021049213994893519719778883883343548758219476493332654191812585936136624033006997224640523348865383706539573829204063396815822877368776385250926950625376274387044208932717380954542889995180029911538265850123483604139686800225253890025863677015048914821719000718794805378035075800651628549332922559642416502508869886676191817694300800365212295728113852425158775605801331693992963947659535067647353386885788721275789760533626537963340022047589608775841823747884163265569836714100317892632828632321193719996726257614274199503313921799433591651940487413314851665941071454122623084752037400205247032989531592605391932183074558802349948736255696192811649748161362151688125766902419717958155875697631649064956110227866712421780966803702456430815118250088866472206134801014871738745919004015817758425347072148816020609987635060997924268008788207439672733292655091794045727170641313540379704149754393915692489145099521285777798571418038895954036805813707913645546181797099328850300760565245970760949152810888525198696109804643424812204559496774176)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [170161143233379113564547003594820086355,3235549071229486372148375688204546121754047160197393574590980945799795,3289495295850335602443787022156174561114153698677584047225657386527350,766317198406993129495726908812567873439864174989470368,189004443835549623127906077479333860259385715007057006286028204500196323142826032005835478,568753963406952993205413784889603412538086797096184543,33508788911849972164056425696947010,6302340090753289957795784206068116725736611458169321745281,568753963808475317741036585744251242336534324401073026,568753963629960445190720046017939537326878857760795523,69427974075922905907070318117424259881417759976324,568753962827062834656647263432540621339295516535483269,568753963094742560425985060908102471133179009878125446,568753963719163425984842558391123039019585499189668743,69427973977912943683722281669936308548407638551432,7846945923197114719711118682804356112436031294439263497097,7846945923197114719711118682784546653660533960415099415434,69427974086811941648540351366103886548492692155275,64282181002830763783873484249533285273075968652279022055517068,69427973977912943683702474629307706435212233599885,69427974075922905907070318117424259881417759976334,3235575395284666004117074920194236622788071091832873417059960322190223,2561440139272254020220618697800322631787043489693403222657157936409488,4659352205040578836165389201406707475553315226133029907345,76334216334773191653417486884451392025025861661210999018941330,7846945923197114828610116647632323283993628343999774256019,568753963406952993205414052287069897393408023332842426,34239318913358515432380,7577226708004673749937025414462475470195387751781177945050,312675798226493632504273921863594835371546158421445242457259174911]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 138291009980834114956952650840687573291292851021520943997496910159711363949118849806145949301982812624660204071246515910351528504959981593362130266536900785197038089977031704054423511609206337677946114191226661132106672453341150865566716121045918965414044186703434381927591413465197192645251261846736548779527978469487081217609300028662020015012642124739934032788939745063766788970962863207814362466229482561228463084736083296999890376695838426468505487246245705913305798298795979589007013417797016276398717592293556220005378192419451488171747905082687574684215744353046414743768739818238490219986634139242602927618086452041909043934149428465544589296657043518444830238231059704484859881854346514910605411593697482958092968183362640522226822219745291390773104082059130508252759153224033885629080622555310780014575118640877710009080533929552283869383155552847876885005448820325299769774906829332376310047090868958184194008806449820826256959407114026694479411291559035142600605077476464887999190197570416805242166793724904789107903502892954567291334917824393930244752761389537835913437362539201136018958599498399439850088765142013428116862441191166852963072814783936983930283125742052588016656258173787052733496653813916956956399098943371622048103354710328467438568653685847038049061826032646889631064121064286751299640146112307043064998028684220172528141443519586414553974221572317001232388948705711397735399540345323592055339064435423091776306915815918290842829086807925131178615919033630993001314447720275848536192028503377428754520831367638939332823305287437171681789450498299277857811136688725571576167376966555892215592639118495429244588049789805136854687483850585834878786479754859335135783352897462299465602542238627229175967663275300780257628577733831630655230362091617936539280453775242707884243189923173892830134194927496376514157622570380532846061156422895477525640293863467732687982802767968143393448944557313481263389624898637532750636042610772005316964145441379109664883268353003980667119251530941831562206101942034210380093087987179389357375580049215819319593961185954229230571094686759185173749965574216170304672894997545657632119308455341384267281975804992914127801678703946423588472499763099391738173881708843512929735841789840705621896979716328995105768698974864377473644802976002260805735365341935140296204960414184724063714520246059360906260039199073387119360161980229737447996234366412962661340422528568403588375573050532796513595321766391199851716394650496483553700762887819561041134764424109360827249453425488212658107894683095143768002174864907348122349467518731513460736622174453118385362902184615983180286106419738244903727213318396192635760385870579323838242752366956959292439781357628158778855618783540022751982665520142121982912754451478962617572761923359635867988093034336638265816589925286585645804118593941801909727809460154944398927544232100912706046007352093447700138399010889920035303017653824)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [31141076592100663127138,38168432403690005238670048950531065050917268423422241493806368,411425557334448833401971689195724863219898119041102953813512219937,69427974048700316553395237413281630494613897669942,2436495720374007390916674612535,69427974048700316553395237413281666523410916634090,312675798054815212137800136299061197498690655920710330481170476535,694481469928904589260179391914897130079431210377702910,85080734143395290455796194636104789503]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 65337800745875901506298867951805786931169908430556099293822203145190470369058630665741140320055966688770434529758481460611056249506627118122146661761002485019345743024697902934432888316596834242994348147091997558192996172199901261720404931155309596595739947987913308820741912298102842232049600029785648163442072273197873988891707546110979645290654881943396131676044676694995917398271902817554095618757885497413808288177679022541076274007305689725602050708974032258801909984238470530765037848112650262033239873443461545371944078244254944053941511396694314724196472623190645976952150648816210090932730841061719760181444304073689096392390526254798602596063641744941253705350017588927432126101482143464342598431281415025437284294116432444477676843394436135159582161285749606849585589980827828832738032575595914899119698263027329878150800472899884091894088066028702376954701424359933772701224654103271078239559614071003189614445209110275530938009012432571766462962158508661882574826522375696721036629431494729939549802590587111554998253609215057624850896717343627273775395084874329421093001669129819286057034741919972306012776005759381549824803948307749807857450904485030074325750013448419382534514130965404558614916571143812084165431165855106534853658573840110243209352476913038542250945143443577334041704868312939051844276151428395128916107457110331263355956867048652490596993409148070585085544648006241447539182451902895407732427204317641460763498501132191757029627497679822717760318902614070311785923149435178981550899376163366065723115251943519204607333111482436506669994909980946671812410961008245419093985202478233446971460555449736747578914458491509666116799370538356601163912407850543627200230419188202317273204782129416861237517796368737548925401012898728741509120479018931594690489460497340420122569250652150661087478384492989879744469721856207923753180498074305843984117709355152669479702143936701892306538295428279751647652854545512536529188343124594655378388312327696746675674149921601312610582281365643765269554954619989381981623352859434393294780649375425681491417192460784595353946223379202131167190386801770353974102724051069227828891537592648740392454085053296558974813715447956697066068873401279982400154792739666657531801949829863916594501924376995965399156738290578287236170452671238091915766147089803226941174726290767887575118257400617722080483812398555937573489268577278451414985790738707387214790016510667611752610898969690349845587771049513129145714321554168137736436031867517275512949295339560690747450338020240860335073884385323192263084120988414885783378440668201545108199658433020675078080276128676716432194972856818543198859008043990923335664752399359756593593580774596527150512622936788668093130730681725078190465073245131248852629321140263885575057300423643344566100541588028)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [8475094488366737860521879567050934105230208596,927947587482621557652839099356564129109242023984950871,1018640344254869210203891945061720027926726274068856372644938155256324032692547389961179655787,22717170371062338806881139238268524,568753963808469861259059134005501741376424202711527143,10127299288005512821134350609110620782564993117708293697295,19959772900210131208920861714837302,8475094479725701133293476454693618303640727353,9244581856465868656452205915034104787845849834053503184700,295005645690614989957918526,1408201891212294215967656395755796178256983730170300050115081283714934212282740560,2248732775722984795545793968407536010424148,51426676648758111587015242196031831021208736313164974707732414,421287335106626450120828864069892759725741970976518495986613284821,4659232471518985195999656778435607690370728474430321651672,51426676648758111587015242196031831021208884265422132643557347,1778765531530982564272099584773439996413112401802429594939679420819412761180925945,4659232471152762195000555562223000820944573081123585585150,9244581856465868656452205915034104790944920857234337755135]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 11524745591935573901964224974970332237124101604463111468403915015760546144354892814364440145844335343504447283784649193653759808321400875804707011514057450287563492832726395249730736501159984063511540751569186421415186538546232352760884653274861138198322241490023861360408097543308712601017658246763367715636359180904473696003706958841390524725793449729747403010275557263458512631325548948843770729207753118150005938983207418162182550623947973680490090042152135189028801618500093593413334511630866331705916180247144345957075451362698411281782024881234972125055434925739898774789084295100360082696976544321291609545070175382441767354378229181026041529986739887323229317649110228945565869926810297218031151574001490689915145985648796607308221087741170725333182765185543278616179391219557971924082377835127953208962723001789504640914774822350361645817687120717604601371937046717443755684100661659738700910214355990103447062970385000027891854026825206989850072884078850270941944785914560544305549844332019743382585293284264960990606596912559359480622534056599471325089515468319806152434513750221838477428985234590109351386733846520834956835395808898310961091341951876614251600160208541467799855706360984531748668292308382092330606638082610562788149925702767754315052805539325990635880731802646500268058254919915474300977350326493039121264516175427755022527704400420586163927237142855179072995742454839453832118875912337655069311434055307371185155253616110640837520798020594296293541019028545957654500257763329834341286827097800595947288980566594947260333723290737482544950282729777721013609100810966419134108142704095591938879488137264733346748186127989746780176188494708286829730796970731369857688260779968791114157688891246151410281206542764816081912876945173861976915044868341004115751638070248644794748193110203737407165360589329905908662442204980688087380550895107093750308504618959366757806604400909052101109364751425179501206315390235123697751091656873361907434819858311270693850723742190604604759899526367873011984097552922132257664946514943291667079752217593363772134292207073288424016852210851094847527422069906678013453999888612977432630634817201339798409008063825085321135410223343433965607351761773574826814012689919547233850754131780474730711032312617712415340168897884725150278055268847883604525419582902763742914341236870967708036934438537669757272775920500317529834344598877042593056518420160346441147462756839907224094224296664304439511213175248702375984069672718235888812857594713258293734383649126082239868704056831170706989331687151377103344273752285399826143226909040464461197445450643537081286685585372211202732713569955113585756600827188189569709989489476421961704178602757277962991045226252693636932537018004786102443217767441199053497745041027107587927159218167276437216316637932851186685005)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [47410361497841870135025614326751516823859206581817560668074298,4659232463479789434148800865070766693059844821051322954055,69427974070478388036335299074937605370247063204349,312675798201985672452390969122044987954921091093894238899094352383]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 784350260134240360883344346105208136379536166285165260491572145869186503180890576790178221185846974176645443600138495904206811822436602308149900840628579434755588831584729890107725580324426358496991900995682850845073694278668017829042963995719505549117849398461605032442144442270678078227119828642281304981734017480311415840908004510154624787115204354119826734566551770496187910615321964455310595432784855197256260819091475078379124475799920591026689721744475107234192937729409960936955954850427362744297296186500555724028869334997596816496047026266805509230061882490292587490047506258873382719463353702655864061323526395298481290712238718684849067869085337247601636275087517877165757138948021319219255137271346548074955886845105333219882626455259686374362167726006840732116450484333700145658755113942237727418636894434472509468733642029477421463441888345395039090188675174236980391429277536918750150348562454322586783173700454029445670557174061620607255305790968804580323131307911097512815672183413962729138645365985736022568108648011137557289774532509343322335195416104772628751879464815175343823751341598084646190461173336778941176387318668460756331195413317532498945643746830960405020729488759831233120395502760068552604918807910104313222595502516928761062227962322331217220884857841344944018683227251058986438553512189196537514251292510044738028967338801647399016835670777867512548065292333471707098396577089147150375541958445600622494504132706315764690990110351672328217170459747853114477969906685652531244077878476311763682959644102378688323573976644711047581682399776247592235478802642642135083312644090092310779561874765838219074894911607289004411934668741326035074474490361735382959737321609758380161640726049856217773267903651418959094069748447799567952443890044794138668411837013033271052042527978865452519684277346839230906669793353714395840275176727868633230282801607088346129728111176274314946258208823933201115813142568958547153788746708723026424778222945407429225437032587109828092277610082867209618548971650661453359937369358181458584171316288438490079816661268086191008515301687885895009801597505961680333955121132136115317019856741379067554301241708819533526226525755846405889957261880953392750585842780222537518367641204207957088715672533689133709899551241002080657047198710400928188437210075615927502978406833703430779868729284805809056349932300887910914445001331260383975910780949813886894547877536443280642576890699017150167501180183819743016919607174732849085371086588483746103389315291169004162293745085920200133314849502811162648365010006494404019134676073757734822774823965327209888494631234261772302243118911163213852059005348716308702523219870378433589157174405196746567347121699679531655349444879562230871490030344278229827685934148917592739419728135574674748364465)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [3289508461896349522674922547356123807604772744957759408761584776835683,8475094491025193852091711312858548225790898874,8475094486372895866844505757695223514809692860,8475094494348263841554000995118065876491760318,1137468462210379804659385536897803525058938200744981240,404832289533414383487629604647595679605556500540182402993283330845,137389629003584600012279635110492587618030442050347,340166209518261006616111017294177622283564799191889649412351612186713115095906,5983431345504104664966574575257395084583985307779974755316,22828175275506895651823840667391327688650448380168851170177045311099873455303075591167]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 51223971583571584670806378273216940919554085731759340561657517440970868457425883377073471588189511579443025280680223750498936289333575830779820070326854814890869225224476944516950041737852870739346311096648177538086845796906156463588413316533732034554565935503133059355987233963968321458523943706793719712784831690360839064597940786702821987396389208641220496854991784520885474735003125656621027065903415156533130083186268974776211055449402855220061971596692624564287050340287077008875682367185577579522129001937213009393279234984384315492086598514201778830589168049522237493097177391185571720961073066109519116403949240344600921412420715520819803118004185228959438912952188362395984580049784712745533285830145314770843415069919103305331596646745058316057401211586131509674904221453874660807713342157329062480188202064651601250780835603739324228135731825588625197124825097319012142894990420865092623196951861450769180554280971639731880642995203346922397761992120332563066562322374055891647989641773299891353861075343331734122211463522780512185314535977149939525488017400916746730342839117530914617406638180303654072501375868142236933246591233998699605235372783958397953039975294272949350357412326572853701072862489370373913745150786541078341972937602122019977609847329446431618381832235209456931201415357029433530601800312661001550011302839744509512064307623678493438430727651603295923700807333957144665934824728021577276747057767058893387413153339060470963324094915570359024529871844519573170242741890354069224156116253868659368771592352138538081901113584132630026498570979499761898637143808193232194036648526495495483085168477489929017291730683677606970406839948394203650367046936021699500380800308821027037905865469675212917190919372348719605818861017770029169973353883556789794533621931844505465834378457007433101028700239311603762783302400321882495911862263258292168271444337207616869028518432667107779236072644591049223084053100378235886182198112681518981013356482766105462214214841099947300485432093058810733089765170522233491242972900268079780957614746633074967367881045505476083823189443182771889580990363954498536481763822362140260340253832251447887201495857433010431070513068182571494458720995524298874489421850806623044054079531168644044312318884698877150321160226507842578186902077698791741790059516819826391691367982457763960897686219988565511986644435667954279126906022483429134687506384706772993561098391950660425888932818742770217438844881677408521411395860272929291783067112744506762625935179548962453371344272814191017430463147091165820761592626506912615548146997122111790298245722704938245591557061657124961352234980917330813417528793533711664452609661466885638045531099029152604647927866056196862250842357310714062754606260146525451748317995340508432753623985090493624152403280668439410123945015562608098070314247087716039069876562683168131401078642640601922501639522292)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1034557431607141251618754292234346969363816]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 361 s50 29696 (Replay.Compact.unpack 361 29696 30429064431489656919605856222220522744776413389348023921173670766049638801684215889351315145396708753268432880890938777076677274591637244197495770809732870633041856970911074009087456517023900167393475913072104517688830546637577624665011456342360474077371235060902635941274715093438674894046920012278726905589642910027165355758182641820107502448970970654679290728503305080064676160157562503264114838665671289311151206212029392083143848153326841122399388545078276719170686440978969522971235805894268920912389635540621127737851623397268154949875963206541552772943203392341937473137217496344142174862320495889880871811482019707362528373007706058136188665910494630103691359706209355237646352677289550345542109559397446515277381384026424430720440013380738563898531578745268566304374749167979610247213679716864995393168037148879215113178690471550349840009858111290642285537802566618867996001748837137244598952026145813176636430012405063031843331144882857202104647966129888284112115587166078571604420363422348218994737925291797460913879607845161579027866046579646790878722353654577000668222326467866423638149774325323908209816496291576688873058958599939075241006258110506746271149541866244004684797500196089159641185084528262505465609900726321329255937386884653306557922634012138897886798168220925352611943105136390986356875269372665944966402067348452419319511185768208652726915979282554258770984514123536805307546290689556781781350243533944595028228992238762744382633192714968627202544462314328396932223971143618446382678182450379846053275349446377428249107674886239342743326119686125631076084430025944971575685410115435135248238573868052401375725073523186905865929788454602325275923698386761131054526448467335856846602945518873411542030177909645838325920222709724835544183625292770539988127264036260969218265507455342096838654003724294606070802873856991422618828669449795962262402297693011037756752805732805224485006380976817725582710214869143470264595611464945035487481467569915782234757508898642715743214767911794810851874295761)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1569275433847383814805300498021684359357514045172127629312 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 30056
  rw [show get s51 30056 = 1569275433847383814805300498021684359357514045172127629312 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have choices : ∀ i : Nat, (1569275433847383814805300498021684359357514045172127629312 : Nat).testBit i → i=29 ∨ i=31 ∨ i=32 ∨ i=56 ∨ i=58 ∨ i=87 ∨ i=94 ∨ i=107 ∨ i=149 ∨ i=190 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1569275433847383814805300498021684359357514045172127629312 : Nat) < 2^k := lt_of_lt_of_le (show (1569275433847383814805300498021684359357514045172127629312 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1569275433847383814805300498021684359357514045172127629312 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=56 ∨ i.val=58 ∨ i.val=87 ∨ i.val=94 ∨ i.val=107 ∨ i.val=149 ∨ i.val=190 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
