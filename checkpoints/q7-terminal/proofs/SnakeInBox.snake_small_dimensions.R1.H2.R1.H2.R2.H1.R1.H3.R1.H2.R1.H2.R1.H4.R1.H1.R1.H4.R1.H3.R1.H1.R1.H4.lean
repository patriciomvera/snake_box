import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,52350259204,28589718409222,46181904453639,81366276542472,151735020720137,81369497767946,327691245096972,362876690927629,362878838411278,433247582588943,433251877556240,46981419026,249064399554955874580762643,59379802542100,332092513292309,340888606314518,464033908625432,340889143185433,354085430464538,354085430333467,420056665133084,490425409310749,349686310080542,420056128131103,490424872308768,420056128000033,490424872177698,490433462374435,85771840229412,94567933251621,94568470122534,217713772433447,217714846175272,367281180872745,376077273894954,393669459939371,376077810765868,499223113076781,107764757401646,107764757270575,244104736247856,103365637017649,244104199245874,244104199114803,389274098044980,389274097913909,420060960624694,525614076891191,384874977660984,420060423622713,525613539889210,420060423491643,525613539758140,525617834987581,217721826545726,164945805283391,217723437158464,437658516033601,446455145926722,464048405712963,499232777801796,30335602757,3327718239459403756234183544902,55035859015,60404699208,64699666505,64699535434,64700321867,213330760208460,213330760077389,283700041322574,213330758242383,283700041257040,213330221371473,213329147629650,283700039290963,494840100851796,494840098885718,494839563849815,565209381900376,494839562014809,565209381769306,565209379934299,248519427657820,283704336814173,248519425822814,283704336748639,248518888951904,283704336617569,248517815210082,283704334782563,530028768432228,530028768301157,565213677457510,530028766466151,565213677391976,530028229595241,565213677260906,530027155853419,565213675425900,31947657325,33021399150,31410196591,31409672304,31408623729,33021464690,31947067507,31946543220,31945494645,33020809334,33020285047,33019236472,26577834105,26576785530,22281818235,3664450022650534889795930886268,66311590013,67385331838,65774129279,65773604992,65772556417,67385397378,66311000195,66310475908,66309427333,67384742022,67384217735,67383169160,60941766793,60940718218,56645750923,302267762492004626020765836,274910391472269,266113224183950,266113223659663,266113222611088,274909317206161,274909316681874,274909315633299,257312835670164,257312834621589,257308539654294,556419732115607,547622564827288,547622564303001,547622563254426,556418657849499,556418657325212,556418656276637,538822176313502,538822175264927,538817880297632,279308438048929,266113761120418,266113760596131,266113759547556,279307900653733,279307900129446,279307899080871,261711419117736,261711418069161,261707123101866,560817778692267,547623101763756,547623101239469,547623100190894,560817241297071,560817240772784,560817239724209,543220759761074,543220758712499,543216463745204,279309511921845,274910927491254,274910926442679,279308974002360,279308972953785,270504289996986,560818852565179,556420268658876,556420268134589,556420267086014,560818315169983,560818313597120,552017925607617,3723878398533908730531425292482,3723878398533908728332402036931,249915716030513923210810171232966414534,295012731618624758158037193,2416744297419810179582448275660,24989077518643758166367118157287629,2416735833167915194939288752334,33798524809561835737303,2525695103050705262469591109855,2436495720376259463441191571680,37635789718500081963251,33797930334414243959031,212695059805520153130821520931770077437,2505885651507304442240764612864,20528215258356764188438848204869892,560802207338762,14274164812679692336732960171491500507899859212,3723878398533872701722058199310,20528274672221552708065636419703067,115170185500,110876004637,3535704258564855341206421967135,558584927457568,1339507599233503450331789311464524487627052,19797553283410212199752756032049458,162181556497696458340464649410822934838,184031211515941249045115142358150318445583830431628046573103067743083059964052160292557166,191337842970991,1399340130082420120259509074456121919312261,3525793483219698919154666082695,3367464101453068113964715118986,3819169040028045707,305890850151293329282339212,560802207469970,37339525026180752970140,309521760167618547120083359,309522350535486500937535906,20771713134087657903742970188534181,302259497341767517918794151,309522645683402679970107816,309521760167585557207355818,99599684011,3060335283479269315645158265260,38075268793209763008942,3495149591802810800,38960820573146229903794,38960820608330601992628,38960820608334628688310,3603213990211228088,593748628017596,46712951232,336089347386791491111817665,26861305980577678692802,31583672463447323906499,27451601799733551108548,32173968282603196322245,32174472685761461817798,348184804301455891679154631,33059466045735098388936,33060024498686499099081,33060024498685962097098,355432160788891122726408651,355439244338615427194229196,26861594246142497984973,33945143970446965805518,33945288098829181194703,360275537912893099765469648,360275538129070279925764561,27451890065298370400722,34535439789602838221267,367529978328344006715773396,367529978598566581964640725,35420937552734740287958,35421207775309989286359,35421207775309989155288,120960507810265,129756600832474,116561923903963,129757137703388,120959970415069,120959969890782,129756063437279,129756062912992,402469848453601,411265941475810,398071264023011,411266478346724,402469311058405,402469310534118,411265404080615,411265403556328,48110946171231213261290,3855521139105272300,4143751515256984046,4143782301851161072,160547758838257,160547756872178,195732667798003,230917039886836,160547220001269,195732665831926,230917037920759,477242008506872,512426380595705,477242008441338,512426380530171,512430675628540,477242006475261,48701314047981123604991]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 606440580860987597488625372478308369339839257998617951931424952852237249302023587509822891284654322382582269724506739247428492670315311958287645244527543661207186093602409577689206199875913402075772384271629833132602898669508317608905743146139959840966824397310486324987912361766638828920047270410822144964946151753107207742900094431124885591939408872208665633830397355232652538029943487732917771258210608376723259386519333837796398140981466707052858945215226721746198186381797212480475121655650954331850896329791236042774064062233423641971535169332641482222190033633752994734491469974635972432159729809695076640592143973876418029754060959692978517613436954251507850218068607865558055795533035218322534788286889063745317966828631911102001724074119142279969759546207607565257278280497421423882198090123167933122467298616782517927810359085607582916922637907339773437036245312041721204192317964120229242025397061521691542138607134228074760708789053383748113600369906782438236247673190914962643392414511495871355833668678888730987457050435856047525896649148160552805471242121036792748292835998265978035565571981931210994189104376962771160854790454775553735031333778378316556611160059074644527378947442430857529506829824288312271968457533441612240351525761173027512008066665755202558114861985752120810003598364898678729972505037647496270673740556261670093311816617961623456079966343112181277778101630712897256382362245650106463039567514028010714386928395274353101051366901641422491718491643400861505560422985379138951894716257458202017364508778717853471651645186185526272759177062869651614784380811025170188767310847159115466545046666601417046342411732211938907554298914137327191298532275910362549004983915783467084862913811763282152430247040607137664406033042924274297990390405591403366624822936379170346085034036147040327591478650279386448916846191124262195467793798041764214874737796031961701395209730019858724265569315843638621712778485624213686644990335053296459018537642483406630249830039228639951554940052827975025750075766123946130510835056594492423435646470068991809913119269543723147236239259093624368631060439147301077613865433918685394540594135584420192914889980163863209687148144255839033828100470288216944022598117679483199175836979833205757647271947812066549343366355384512635589278491079764876288845995443444600756459581898228873580364137808283721470517535094806044071275484434023272367966052200947904034805268084261328453039376935518343686596664292431191555375379677693675435741824523660555687179017513314188235682551018988293238183132077524091660526014407937596534278559699539617991635891611329716055715608906494332030533443325534791008372510587047829185142933272430326366906775620019094459509636481543127445898610832480451627265229386426600747775940557202905838421526081321021522730387806936826471167854571741409442933878946971375598238601171647374753578709259449428252911736844025246754394744166010307462165949480176326940468699943886627309377285514993034055128071324585364526125620525351999071573760429816959506992372842765374919162497677150693329722244609202443573374350190639907007121481327078306338829612895931218444326005220119347117706723470129385451197249016331344463349021261068396798680773579441081489162452521247503655453176930387307945846430991184987979571595288119612540575835061674341505937518511149486899618382321182601945410322253240152925987664437613488346246207246797918859808728151379628323492151810598291742680846624914835369542314145599845829073728377559009428909922673010331156022171638541936363385369726009568885973283720935285268505976866640062629432419503133440481094305254198812257453498579783029812764836650990683189946207040917151193059671437022487963467192476084137853232455273505053152953962442031836165643839349312652279043783439378072079211510486688720994730521650825753389816340882806549128888202459345617655830968842675701017767994391930358348440598962291928654826075143422815318216409568210069861938534326616752111962765963030211122429954)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [169344925602304,239714206847489,169344923767298,204529834562051,239714206650884,239718501880325,239714204815878,450854266245639,486039175401992,521223547490825,450854264410634,486039175205387,521223547294220,521227842523661,486039173370382,49586865893890972717584,191337842971153,200133935993362,200134472864275,468448599708180,468448598135317,472846646219286,472846644646423,481642739241496,481642737668633,37487819673484644782618,33060583070399651058203,37487819673483569205788,226526510551581,222127926120990,222127925072415,226525972632096,226525971583521,508035851194914,516831944217123,503637266764324,503637265715749,516832481088038,508035313275431,508035312226856,516831406297641,442483380261475680100225578,442485446314837330269508139,35422054577399292957228,37488107939048388497965,110337102382,551988661916208,4630248007552471602,102284038708,3773381483992306403339210986037,10385831804612796554405292660101690,37783417923231691838012,424462765625918,37783417958417406104128,20852733812014747527075602329408069,252568005337581484426898824344882745931,424462765494861,305895130336684680746504783,766340221563206798700276598905369363137731407322452568,114634297945,19959802656719111316161719268184681,92451130050033323738424820629463754762953937556137,60064616527757998035627,39994558975562005877420,110875611822,3733769827966429944173468783280,3426771580326703399563829252795,3464769509604656838095736443764160742910926466523804895631388196115252,3367337155829698741366789116725,227304030166014491901694811,4558164018255500125,6130550931679190519998742130196315040893330976712008962911,111948764000,101211345761,696978715322273213097510593123601095463779,4268572015819476077876124324714,3060342537476944929574579082091,2416744297419341525914911118244,16771489008521024292488186196114821926798267306,24989741192331213057467363187364795,1377627865365445133047878256378329244537794,33059466041336783442883,232516745811405612728607138613477825633035531124854012509943755989672958792683,28072112786036354249226904232858604,6057083931704471423734684440703013516214919643584179016694,376077810602999,226180831428219770820364314359106835570391002167682505961256369329506306266111]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1529653320175468277149646861339007406626108345211264281488794007543365444171227761149199847650656838509672161022392056601625719040737668478054718522339269760392162620023383356975887209938250136649040619915169368012375046202101625124133013006253882827668527712069757998727484255539218183841488031617637327234442253899621384881617134684172783557120519109734040926025044487330304934095644115831979982963547512181614330467681360906951857495406466085787326192652185997552654732105740077102378752488426103491413026415669792544439607258223581347706239494580017794943206647073523981915912915851527700638268461987667824233183427586842024677412073918533974859295940029239507587277177445729596514330557543214384121027216483411025659794627248377353196331487580998763192277377734583798344285716554481994934378131005270046765716016274995510670234366708519586276609262992819901601786052275691957334036634581627682798261564531882321907597986034551037801812030008591289005407963016705402929845546679280394611299989157321063601555562035485863942111362829643518400158739975330798983733967617022409009967866403584339611372739292240799036386178296677554472116202785584458523137813234835714900600758510915699720289993999000316203629474533587945821557317451505552856868623493321714829543263654792591905841733728300831467727061069997600288538790386662286938860483251310224287411135545266480612084695529177016665620113883456566689603696370651033830466281418816593443624821429659262731154413104843626089832652696512107044833641144847007222775068314189011643758667192881884037431197057848952988140775632089404971366603540723991420208531123913709743558483056021068829010913156392750252217080754912302035126396896113780010616054733642774386921795723346504280474214650742151523588060108197094282387694599444078045654096823639583504931523170846514055335720302541379224781010429949873592904780187795720258033862505416025360730030058465272965769539975573539706930320344685498340349186695955146540355058694542956302720353050528985809208957900081762520945568870359885424079053160957075857939411166516027301136847951855441232252213377074388346176332717426683065628414900564037897942508970227219578264616534051762714489348894669163444373256126357619025809863703807914143243034633549771231804986803442976021436345748023897949913952897258525575338243998780198816290390529267190139850130069668908984844816690340959371248550467390832971390238350096107802574552802123834974664062996483534025434280079083178495886927895350094224510053938507141482794737709194680800886561796647223418033037566526296134444138999545665458172883512807194124675814646853415633245938451114119374401736995692675223795544455562132307481027060950017834309017900924743977654577424653228203966382171485754862188162069401507756153894393843881560404045963594073163122807228868327138822707411294204617234737314349372658790756134911953615371749068107152443502361964589548906594819579101013327375331534119130876611215319733486411649630903020114780768476179940921837628109401980178247444578208320250)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4233794912984699918,34805872774448708829977391659815951,302266581756268718383764496,149815069484073245070287408399830814094862395872280,111413073094,101211870407,696978715322273232442242402471338898134219,302259497341747723753034956,95841588430,389271950136531,382673269658842,297430878387738208871060700,91546621150,164844231745512195350458477219698382052,1851304241322616780525494457830490120000745,3367343204000643734258934486250,3410844678550916103334994594920759247718313296567049176732266843247851,33060546916242468639980,112483800325,82955900166,77102688583550947931347103852014474507,37044485240394988852509,3367337155682124784374502790437,4110107227867452187326191244631,757356368991188996859438995343587769119821404115473785,275159607235239617199951386381386388861,309521168916921917546141073,3367337155829698736959615800722,275159607076763946997125635692680582549,93547390300291383119874474114279372045215341647294,2535604669322342036312996517334,37340479534194119316952,2773248033166826051060082415065,295012141214655439283819994,6277859078601621971743845034101718212400747937151430071800,8609051438628769344437665468021714290211722751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 688750892981192646152779541263981715928004371300413796243682714926948927936085363328334898092145116023775866395560541247670460770685328930352181055218663366251565438241157030954683834978478657062176481684381734349792447698176379851168145906207030866766714795173008517304511230816992520842155639777523476185571359758548847217848206717224733151472595693842861604219982127965611720240699929252363765843306892543178806004050312572303482737615889745527487403006733234076113761027618025957060153716493321536781269988276941862365193666335439599991913305475145854683261232787524880593731741964852346507281320632108244364906396187445037107923630918048931178624940103230962460846686038180884590699408463869647367605461525803148811023197055184561859110392858895690848292084796553103967268589181731586116980935206665680057103083954969244236040086929608102793495022495156764042825968354457522326951546292989801687782233058771549286630032146572321725560651776486077393663025297450794227288663151050936634638044626433966960710196910804853721480787244722731550719578880913166308900173995362763235073450973612464631239572425309947267755320955500089484724212714481859236857399769792515664588153873785519128863223617703381434990241618806262886935434542830098875463299549640229974605829177180576972200760438756620471677875975958329957253697737253158003936607242498145117676341305411803660430393441480884224184028328368610735132367271588958239804775628685921594832746841742552623987884562748324452826574155023785729099517540260699498852027724720307734938318370867106144268956364193018401918140497398918318995009248434936222114716096141725419635945043955910367209627883072446799793135143475934233514533910031449693318715215199555918493091359683853379440858313842350992490113067921282941612234498250517072497522599606026645393923722995838656368803362495830231907801483641149569900331615109655296275381057368684188528073803355112543105038830691180519580323910850695139536486020168566845454887681613294503615649879153972886617321271146871980368292005152359388846561179736381921350241786845300493062157143130594229050474827219102432468105631879964678175611032906348361901533592040067748182703328656516845909043577327348889265889036132505993242793702597269323209172881809599153813143742460451278350530869570900332647572638794459980423748815260110487576810549711974539933152985979670908293073619665654146387885575635733943238706202192728792069394607118765398772688490107514161849630348034926402670463197064125669098923741816201808727721567521631695149491942281816059621735302335030240056041255327660768893676515671310643351360096722563617882711782851347382688619667470151800041143567122513258521670872059924009095343579696916219230239884990767441181906012178952100016662725797003080596228499709014142952709000381511743106609950222317412228203707380961569160668532585116645321797009538040300)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [766340219555862057097637046010294760841646421457147409,3297006606999295507,28042366043830084113941,116242683414,3377240671420984715371491235352,30019174585553181907322048366581273,113023030945,249905248999749882156587609855086532274,4558164019866113730,3723878398533908693135144032029,37044485240394989377311,295010370147111172987033376,295010370147111142921770785,3733767409819642805337719969594,4060590835221856577763650639677,757343214941207908054880727306064838257230586349262760,556418653624233,20528254882109575451477268050909100,110339332013,101211412398,3387157498479257399412772247472,3050464403865887000379123701681,127827432806460449239752771422943087808691126217288233708158006765425439110455959661484031]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7883779198970665724598738911061909888669345584100056341873769634885062457234036764485615257328559385811249065465195937762626696673593675482904173003243578462010647669203952934640429459761964856778637189980640964530589856976826189288041136179551764383754278041373490485337701915254234923285019335460901219585761403368406308782154336575366602781994311268488905440215076183922903448060063496524144285409839933487263605967714312860613350248058133594536373097404798528884883630032091186471479579002724486719694323738807177468115302448266874023007731241951606594998312554696923551199832899997765395058584076880013395655224887584768919552993071045586472402591353388757898597106613942980621943964676085636159006345029165380127317525617344728653338666166448924617574156754364476017863610687343240374040749126858241214047258172538759195472461799443036953691352517056231298666687103166593764896272545207277917426026651600253388606336440381294961781296349445534406242279021652365480745703093709447519086539723191595195066295058027317227151045587012500950445119619489086473771432751279580844167897164804406216546491279703320855437178090158074890170453999305039944572032551733118967467448717776391082480155968822698401074596979745580274128430230168279651195352281528533800697562037874149195965422661588159985101810659520913689814542032180495889316385632870096038750948805045140067130580185124092019058266973993092935292290786667923906388638634409258769105945969200436230980792453840336904569156027131602523549297154078752045817185900850048167119888073859020029950077487422251790678096545923853081818277712446388568838633720475652801233707126534050211106278112612729985815778014293392090043991267446040584857107266335766380455297319188094647925642728057974184173330229300577258196510749626094635990244357967417928258169043046985493545237443722195618071300589628015012181736093387839865276198764648351178398439565676002678443279392217945977884279062965034234668123209379625024254801389594839224603890401138713156841776386376576825112964172659123131214238157300559088433263115252617138659263248274410093590763641288567751447072401205921157855214432921716279061034123999647628664809345393032181452643294987101418397388929438021135400942116013674723716743190073723853771173377182144973813363953553649527810707751522035171562541954158073984791704644327766958213671013840798000242812201538304260664933810084127894292861810819064035806121870717295086588186790754804951255033080800384162455873853268053163749947599323952526280473805937065183688319795609626412305912667377053154461532879033381422332159340022315968552150419404115578488642054764377433245509535224053840233447947311212191113991264004678258386145878220098938931164798840140137900796471603342356440868793695659424889045064277492588951527496018618613398378781913)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36159041524856930900011,114096838761,4143687735260190882,285334240503047360043423933,92449122917627918463532435140169032276860365347042,372367600248352166950607077,3525793483219680904740856797415,284125610047548079492995305,105504938218,128152926073697919178840301,3723878398533872699523302988015,2436545287220325404174139562224,34093060229596624230643,3723878398533872666546276145396,30506893365324092436534244784478455,33798524879930579917051,556420264433916,101210298622,11285424011281255857457385212852779652479686942,309521759861241826231228703,664309614093431890942956027648264696371488,4090301396164705704361229621537,110874171682,84567300387,37783526084392492177701,25151356629110853625134670737611046,1029092311432568960873129787233581675452717,111410911534,6204155614970650522658897541044927179593764841571060848948,19797929666749884663212764908788024,420059349457209,560817235499322,3837530919917459772,32912918909462147307837,4125668937894861118,1377629854744080485780309690983778647415112,2436545287220307378778097260873,22717170371062339221214503979587914,22717497187232710561607077348383051,19797929666753426852461062468540749,305892030869349132628269391,110876399952,3179184782133857213496648735058,33798524879938096109910,111411239255,309522350157115962514807132,111413270877,102822943070,162184964378319173215183153337048144227,278086737036176476679149924,103894128997,406215605348744638285912423,37634726994360536996201,2436544083017430778146326255980,106040891757,79197346158,28485069856414278293873,309522350535468912777795954,302259497341767517918271859,27599103485792448584060,305894539031988820267145602,2416692307115412004495775013252,2486010904538577139145221511564,86177913237,38733852598609323891978119942707386943023349930422,111947913655,664309609712055054976368295504261634267576,10304078169458791172989369095231931,111950076348,102284433853,1005817131491544807280234250993822514974704120550005185,150549655241355396872505897299288089788254687467971,2080007879580807646696615268203131519113670,302259940045597693493189064,302259054493789160862652873,115708238282,3333061792832952779,234558618083362594858605004,37634654943363300268496,49587172167257499638228,1005811286198826235658091190386978431651306111859300822,92449122917624595231283696021273409367631654197719,3763491271455589190032745699801,27009294301716199447002,27009078087144321030627,4467854538446903780,13785160391491705609945346202058715508555510551244896619919646802169189005664666643463834108828159]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 11716348484136085486366029294442796060657685547306464866342581112210083641498751813806122104960130177579666267180862986670082080044307621356885480707130071788143753690639201211934073813260305905067593459111017986732604980851813162462353582778040989479310950336605525388454814702247473141559957666606098663454056131607362701232312887822337763618843920468428576116798614523443467328925338232231021673868769326292727562598866326830130894621109151720800863206683130953683264653765595317239296529899226629768588701465986082015004738425990564391029444069566186664786145283948900677448346073612256666989737540189361105148356901414158674299749157361375501544881924889724024046618419974283709075071273053629417218048639897669060298079653434495185292524177706586876178116663189299736876312742688149982293318461266682151363402794351669797516128704452362075291878863181239292396846694588834552761323124801883208725186708075670798755820943789066614952913302647462793347982719841227653037184460567236317739380721264537231354191337201692832777510880639477262394950158224909132433532026154213946972753962268955854695492745369648154263551792299021627841357289824884244352896489976049165374677994830312962558694313855417297154159009231151367842981433037986816225149369033740471457024342382811824305628543940248848891889736592029618979662401757292217967551713180638055180567884528720431127850882855582036409837457019342115409980429283799069691893215492939816117897218536821586773022928509508172643437231577650835351733851616902838946160710768325798305771873410981873453123153151966123233046872635086744515558467229934856397655473889402230945525977485998514237280119495011893888375374966021701074014680144014062831490817279516296113609011027537429138326955870199199075861521836407684295676073212406493722456092069941248817279033348668242808293516499149231936407168272876970992226452827496038183945729810673967032453387894478938878225960816440244927820989370358824166055247618630215942707364498121575684892007170871173617817422027427264265892472881416121995833484601667446502742138120130514268364688793421127013310479605214725686344424046778211513324344647932587212250641980736823346380852174572533471559870864626059329421108912218607425322694848570142561042019484443064809518737714107594805973552475366442672632659202685671799048715510155368093315169030470499383008539541702514584184404719234966217279008624746045245871954030826821065820993263526067062562423041128829682185776096228974217637751074546565062816260159869613558008502629841136079128660427969720299720304750797291970593016802744649300963417061109291637964493449660742348313830751712105192582142425045414945309676352752412347853318742464174749890729748361789607976836968611217450989611042206276178240724647688371810091241743205071835846459526930727538749861760981723107987880128937295767430034907639578118786943244265465212704800621566763262573042829649434459241830704569397122389436245251654760245152868285979438778886460084616689086714102447927139616162016660566320656957437)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [41182520281174276447830625059549410062827987844737550141790729,32322497081878637582858,3793203040733890052310565657100,3060342538362460707106332809749,113023687194,101210692123,3179184781248341435960600042012,81881700908,3441161381789243949,4728253491041177143774593295017840020105108253,115168156446,3367303305168825683815955045152,36896965337597373913889,309522350535433726526888738,199404727038247693809104943841179736868,30507289554499599320766981722610471,3050435380791761079496077876009,3873559716936424235,3367453216250228667708292602668,560802744474414,4486097646648433455,4486097646648498992,99600735025,2505892906980521346705449622323,3525793483219680904748104555324,3525939764424445895595655306045,116242422590,3525928884092087371734522665791,3525934945249684307706268228416,30507289556917450959996240072022850,206052245517773829699561231520780720964,2535609513438380739713577196360,2535609513438380739717872163657,102286269258,302266581756288516842920780,302266581756145547311455054,5263329801725761039705336225051919478990445400,302259202175839138057362266,4269924863460907867,4630256836665088864,37339470982993548122986,4558164054496123755,25962742190879372964783418978081644,30505982130228837687531035611110253,81092481654303595578169957947029298032,103895571313,538817878301554,116241898355,1911605514727631531222955367301,115169991558,3369075193469049735,309521907741522755330186132,3110008828216264576697094708118,2535534551182082530048075471789,3260977809441561518,301050571450086498612485051,613651293081250348353677847392904730920930683148999661,4558164037853322222,525612465724399,14929646220678252659882457786391540,4120175154270810457555168402422,525617834433527,769333371028366787382769221492895964626385926311713790,305885979562603443992009727]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 66316718700093242956115149731425149619527207894949865976625370164134222968550357022410357647807427072123953383618906313897574890474935881702168162550644084845727371579413166840006228585306125446069307231046344966715791347474123089461619531984023957534921260182367082354072459579176021802717295155711188035826817033764397255070292558602169762007791170168229837705134003114989802886253141918528676316675750600993681754499098351459629418867037281657585035570436715053051089289439081174296074293181936390484203445923338425327942546484536700329200306963087434478456855529445257766937656573545492721330104092155950940090577098838280774140145866348206026119279752444657319718464727987736090692888724028710136337669553075414867948570390833975107592426418174199301951023027170603743081261777439916368690578160930274935687395274921847699998478218900343852084547687368103928090958761393952292407219412961949215137016232856655073897561963140787268826145143997825136190472699461143377195519702191033367025704707777421982508826529134576282048662810286046963111408546691449032024056508694245950172719465990777577624835522035401633141905126434610512173064258683392429415046930758160373609958301632598816097522697743916322524340194070390602676967640741144298915450808150427686818996695249968286852857385643043892672632539119574942199326491176121324344600597457983677022270084013968216889037979211733363015182177444288665301528456481367694051420688144544643779068450543717172183360389364138401509139437192352967949968441702983131006555105774113555875261584556908504993060893700600063687619783814738129479291497967476174633401906620986802602989405731059165519863408056484079679528361161299689710549695703127293447196381153906670195876176391768171633501270229672504198178271603324190618361212745050930271103904509277325299204768869938035373131873038829839171905192723227128997308975730382565794712608263158015620098544039486988429542412060555886968972243362026378112288891848578318109853581715015089591410039426406242324386830541736545168551995434651659060179285919324829437221702769864967956379937402285828219133643982262115902030886589545799181535093864771053441789321864574100394313714582560278088873982314757683618664883945058544397231475195177635148825582801013158734334365297997087350050882633979594618071461642591281383786440419752197805602357869098857722488207310639543073059459738561710132159398298002102067432377865564765135953129822962012082717192139797916645297530215146762711616772745264760107925484659013875389845602502942124287652599008959037103118602524889056645989619399312387652826146864944121436605936433711184525547380050043174008220969983447253452155219934195912527554475720982142344431117614552762116850765631535061135108669998097778723203558732074361368606491422908975170173836206435070064285886690981982834541367575266741967033406347890401504184680884897612925315300989823367348048009602941965822343422029285734745798395177340594902797656088995614072701582903408339825478341784724048008271529294947706637)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [305885241440401392973814798,372358007887384040822152208,36306561434251078343700,114096774165,3110008828216264576695752530994,116242881602,613539837320260,16326094706473077416227924252836501009896512639,91547016320,36749283292020107582593,36749283289817326230658,74908605112457317914247469629176751019128925625537,309513495017344054816709830,3477168186423909609,170156843362579415745483772752447839470,3098610698277526767,24341397401552581287024190825045256,2535534551182082530048612277515,228892941713092859034724535824391731961990177832014534610387920157445099756898,225988962712649822295285877308207537508,3525793482629385094389398904165,1005811286198826235658091190386980350112689777652669800,348189674241891351000784233,37549328860267394590399367218078567819934581828231386174799687253257231730,4583658306730346740050327504596317080533552057248587037835828973149558,170161711725259697176892476219452071289,4060585991253355815747913457018,112485834107,3377247929994119442909709016445,51428221709610096962806803413622020836034482919625184766467465,15361071377363339289832339728596868101638603483428799490069132065183080449689633824144,112484326801,91546819986,3377247925271176428910426267027,231612119507556352177605219635646572816823177571786292199472041361507556662698,249904681062567996982391918669844487595,15209767090494107580343505154443565971357867442,2545510607488138138802122825142,3260942620773981623,20528264743312025001333626494426585,2535607095586705468461384867290,848835325664731,13827725273538252973739347969856125010406841822,49588541268142095343071,422945495944117900005498841259570634547603242881669636382350286307,10201218292075630311329216682796610494242743374520554659327]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10186459280808558233828633270407461707784442945710748058429521180041167228601922281672463500576634860915067351701690291279707390730620963916999565436524914649069891303854178806990286627791152298621599984191386620111663538206306544922867519374312935151341214467357453754453127903231608747870997571673618261413315804142659903394071863689746314773667453591682972629166749952105391735646093096583205536139140665266368780704163574550301208181941909054104857294298107032341656471037935361852602288318574593250600354602670920555476849898084314948176398137726307142106807832338149331157891297709662535189618150767917606642377428313055893885080983388035000691266244050864958363673153002021174753644828009384731130668628531076729809221821577557899036561074384899790056293056463461820003975468632516184008216357363973405670612934862433389526930803570907681539424277225776620242286273995620331876648247493176567059906552446934124189521869338400516485991745163829506999735413484472888000121821661524055578945518131865570868936805507593254200138042210291713367103946000747048847687115292476308454993525254022190933689668956663384342708733465803571515761276859011976333400893243399346906432336757359107261006551345597965893854383174107761234960780561247439429012797459450839882191639517845055536935255525022313880827749145182488134313833128267867241122917791468534339992876453782197424570733498289074510149436866693755251138534519291002406988494481287867628220095487152872496281687692236625195892440577689586693171275123697423528151354444304772916761208137712142129828477408494109739029604665215526848495233610373353149499310320484862761191372171208833755898854118476873726578102202940578598004030472053482301066851058626645685154961917059705077441895871588364147720901837796544507523385706663332016329792063159788986299707470766222367093296414811784565693072090001417059697733064940322706745428158597264759868236223952679650335510474204188690905293353737825778796176011027531471242965585789195590564939885171690245538827957182317832354997088308422484454386297245061114720138884034026457623567611479045202102672716492250909031030807334275108970555820745113726402661301996563927344078719127807814416502754238582028097009819683277881155386228793032499674395509017000889994086652810276005208842817098193936202190420143122035098063870007337662839584723221112769995606625812673385238053490351884196233441427189849703588544777667162078693946687169893034752005035134724812293761999899894674507602947012038197301003229101562740124232283513556334071165132018490646584241224052840420079412684386849796789679654645038512350327871114666791479132153736547246099911424932550942611004339700690847310856156750117437688490947407486803705088767664303580455406056093993958389707750657719801131482974735816924109348353268509765482925590138724099004207036205918687566178598373422751936276523564734060032628363773)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1904777176717089812649725699371506893928331322322693002244011321711064002049908238,103778035609664949464435867131539497991435289239059,25475914801686240834611530360069659,1043088255108684488230950557158578483511284916582914754240335747783825051338415637034202078873,1065672929666580662841837122657422136603677396715216562,1241427178514370065958946716100742913597110,6277859094677916953152386086543173542620649591947741765316,3477185772706832072,309522350427314343409983177,309522349868867967601745610,309522349724535074612453067,8519146871992133297895605837012688,263211482651220277404162781120223911635,20771693285937057207671445419368153,416353834443471865780833543685209149288424910220449093696610279333,3410788723561457502904517269467317367538511827788622374198183372955587,1419778162332382847682835943008812833614173536614334936684112155256811497544188167823230396300728255708351546952967431807821844619263]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2402649807049541899606462770960374281647049963260739823961210443048349531815302584184758401995446421279394277387692039110504220740250771653941222765555128078197119543046628033211221291805518383799512636615463320751526024643931347831251377846754260625806269295781986230413837933577268570075100200055318070484893997458768465172420788625056713465735010311892437757664060604134812636073316910059177139851055725825292136513136236615220994868118945663823156062306362176322560534063131558108596270598605708406670643606679218387242967646800903475997028818366372782730845985523700792793755704092393309252144233467257046428092839037849883541623102385178296510556928989566889146385685620126144600386484837422784977277965333410865863663471942670238242956539230035854040116398009887729832356505075844666731041036265881469082330572725467804407041350302253417627418864300283621492542178826986530082363735555829539978336624194390942375308563150213002205799816695408469585650126829927924909046320492235692114685528353519235159110523971813233465381274841727678473621543351281288492637292976935814903646533176600588228059639458654508369268888423458169705779432254098469498622743591795440061948850785567516525153779666676879137428125750051608972490572967778047234999639414602341544377425581628332145035111851891597337525369968559772392882333688470691187476559693066843080647459235879812238084082013173448748753671966235596146363807306902083804831899293437518712439549146674915817161578883461256808116911227679170937265454366547568511505912483317733907074127011815911411848509192401565137255296771302933175468846051973458542728296687279323718568965305951711095728304618757846414547147245729972852354568477380735903924317334724040715053603617887188320080466559997960262240237834489000243399096723303258910813519847048099396941494248977582434527600863502636082526360578868767117162494255659848699181718354484281126818983226466455396319834571577049298581618868613180677416259562910667914860248416425021832221557285069234755568319763890614501277422239427008243362448489070686110830859654990821656866790020948296374103979014520422263340135140076008971350441959460519885671527584154380020936309503796822023893980497695090857466364692492097205267529239126864933256702554997258846000596095159147739228545839178552872887573528929946597591775208149481023618549887599547893124783777364837763014163904476022143626450695847523692803107531211349401687111806657174623862626812168303056182443625294063077763590286417775780711270881531147317130277913300344121789061303588314481493655208073690687932244054222115363388763332575445940617628793962725699566131483105162648009755952141839292052295948884816914663322639650259061593328095034573174568181265086154912709612460193591758188077391012616498064959411651611228)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [613651293884158845929163298818515900568435305104974187,556420262863212,3050362845242548135563302150509,36749229174024230871407,422931634558566016649167647976020626908891565896394606291649700257,4165733060066969751728664980137103985429827347719225163386933609898413,27586266001314621794068435498049967,309522350535433719812596144,20771713134087214172995318522618293,20771693325837365143833854978302391,4558164046443258296,36306507316255201632698,3783299521305050670673581515196,769333371028366789378477226566784522149455519779037630,297423793991242611088368063,3367453216250210653309783122368,769333376916248148356404542087253129647276354470322640,398071260979666,27666117933271635452909249477616086,170818859973950223438202266547733012957,769333376871172919099932834256643205613259185871102438,3819318589717717479,50825227534335003757559318398532890177820407404234149223342576,694463189570460064075702315760297807459259100549224866380926722559]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4216226601202317258376853628877587573200255152568863706531850569298824858137467370731974782982602713342057474657699801102112457718864865570069764010476536529663605049810641462220401455130930517201838012841938983196718358353034568469657712116836714640315447974223764941893586639679452363046146811898879425350862698166751109078845883260034639127862692065541023384374874551858936934349708330955053300982100382986675528893862378832283443319275193507225156369343706999528261613280647915550220886489502207780763447149074315315412199377462768962632183405643193700733427412861118230142876086945048976566004089216385535551527263459676481862159508103500099707496012338263744017956923306403087614002802151267611069522052750524401270298879418957415665690579025157996462381679558721212576355064705428150076611985221738258003620569890744411605312246244040900382344774084826860941349424249404932910304639878563316243388975913391152724541169180543101562369990673304682497115505585077508982330412464978565427350514762885933347911013325610903886926638779573332538162895684360667564662204851279044303443098454647381946647337662933029559834786586688818196509921275277781443673731431451137197339866071527673966150270990159986804147008967565626216136055261029495507851597546632367210403877225736479871890485756022870086968327936258891709679592905700190978320143855974685766872588655581272678301412189846404895204948036103207729219397064667063812537406598522710435840728140493904394905896502419126051335686532296684219675509342674657711838385633910971270044522727442837531913331766763215427739257132579610683118189278496366437902231798160328204931813195404185959016845919937556338290243616878293569012605212432266414122842432390978067490799984301737067190501393017250046802958664585589244033412186703497887670769760808973989071790871456052418203633455578067008281204501637590955803235062610328182216547835470699752753020668263266197822027383694350957365633929011778896022929081138387350667688576533155125950835334880698915224377083298314745676602085365300270795585974613845180234501753720456765796809569265252786764647467861806657413187964162889605639235711528408694133555383140875093819793502809890066526640991615194153625484058730139273462179357233789681229147827102611155682959031849313304224727507085007790427863074521854638191931292322078529586389261788363181118770695790060041804139551759782982428188800756873365017981784709431392312082653915460267516724644755288715349627831815404786322653609536855602706046605678145615047428251931857426151145676231104348455981504665090376003272588495918884360741716606762817538180408950401296314231503952749492406054745035276718355678041733136425660500671139193122407535176387843918981216643834606559389397995712668317407030094598946413260135524362259628384029047851496473701246016906543180514507367398769176)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [337366201807000222681869827531921131595311384352891453679150998274,6302175453688588153463626147220745592279777260555139851029,383167002414207952024024022901933364040995227887248158,114094941042,33264419554140552963847993113387896,170824946321165830320366159333484274599,422935853629126701843680638629283792562563796798798698827804222384,3367343199720872966578720351153,33994388154503175721937485483615156,3109815400085126236027799643061,199404727513518746641388117970764833720,3370330699595538894841443338818050821126500744414172852287810681611262,556420264436735]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7933849086944695379417904955124713411247449038917162680703833679099325721799421842876505037874594218656888093547542593711585609525403502681751617178189981864821311203948758273042538355497397003155750879444683641051412370482726835397588455474312938456656888262544533920354344986198372301960026628807954612122518548280497846530834116169506941493671186778753857032414681316910002546320025174512926034166872199543467895283654111667454800693724001773193527984288967622242001487568066685195470980818893661994583953080738830027497350212599737316711878954133403177294612993683737260471887044382716285978538660308694227554683237828626450215252717182310782250720141169036333930463633036410698461878485481940509452780011411255790294469191132259747990460751361175266407051693412292535788887293148774534711464506238923332610732988261152277604747875035368848012635278398441038530062461255718839509287865231724715395853060893437171982991398149670229674891321178842187525116967304721207456610485551453024379046068453631552040107117750339206967534336628567965332234472229908175088602023523434114106171875077023426921902711715317843667727903693056848130318807891873799558200386105326400499936762817681851752835385482596391253313593315230883692303276910433400822940575001598072427053259222232073549064445209956370979318800997485296649247984058585058268482260623709246725440513152248314513401526717143052710214686131533489799401269727377410026645692613812614900817030762495888907550432240049108074913757445990516360373389945873266328228440560573894186602771274918702836276464895273339546624478336385507947085633076915684041103782332254689488307574066596360381927508635438572292377844374687748604780691015839865220338258315172394558233692188397889913768440861465887265293247323540723291788577728142069071635769852889200524010737129769096849929965343098970294476564417597910008103085451798741465794625252559681549192723453455974669321152745893353585911131024146947872083630920755594517714350386001276155145714495844814233691636563320891956498532782292051468920875742349529893372413751529325958647712874375810449088173795212684154796358423332387916910693084067518094705349358053081616786886727244443835324505614338615850737734534653648738229195502984843794804466557739464851308686132088918770648394567024126689160108385268268859782079281244436421509180835335125157055384656626030166134927518043341997310798250732465269851332926067844347135692172136896590624632539001617474209515337080100582687861452534280726994162441735266214353755265768801835663679004339056405822711778676090805451713780731161011686109830233276390761481981975062142146365382670220542700680174156713163586058503634307195932630994148336944221713727502883126455304654659244061721154190476155087295611352705565232242367496145966943128149293118493974553168796)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [41182397576749009853558712044712782000679330968673947211703349,422944690930175614367016303321669458822382370948273857345144267846,27586543299884011492598830340908103,27610342237880681917139409626020253615061093853877234027856794176454829224,69180148640712933739673709961511660028192940646389645613962239206115190554754196440825524663875839263,4558058453864949025,1030864546309611664159746762337592473781724100328762508092783083008142913342362708342533825902,25151356648453666738968737533437297,13827855985172577886860988621878311574446876025,309521760131561170316043643,25535839091526133157537314160963714925038726981406921376591082977640280796454233170735790536035061333384270778358866198701567]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 242978987298094824781513772392146988545940527623938397342407026011458884951231227983020182221085385401507540223671736405027127352733807853275885410779933823895135854480246505691065649666683613165665051849528686954261533823320611751840006612685307727586753731624931106162710435557296901459241485297285295660106204949672407334344948088671632520697636397250157503373935309212323359181973265073118815913924706261166151045925254685723208071452954400785924153878444280312697576330734914236169191680156915351310090505705444797014654361260227548458233645917252007320784426128828501243127814923846863106432356849308090804373846253561398200828889022874188105630685675215759075744600691613260251442579085164911841539865851421772580976837895802317557720689376613584598056198796466541757678160307213283043749883818252187204622621770562737785207487001883060544092775690467290574645770132282232939629465785407771377419552017884659908382621955381898650406756021393149776470040651766296865983085441188996127414664381944432249687955339903079739494210326974229238650742497206187396799390695432666190345012976044529438002334885613631762771683253046574445129883007847095792585094695799309864986017128620773264647940861061560257240036449538904823024136586849088847409696065692728033510458163337921884949276016950792773595117258909885896023911390638057014993426357147508421817817301849854659801355918983662935212247641838952441031053448052155882231816493671128103570293029601843250379248016756649954038779399057549507336898113635067255486584907101237913105704061304976424159794178765657720535739402908049444934581051606521843581730624074916014975538292948137091658019183456145259435273461514440170499108682090718433982026430477522682597610926241976377553524233313149501152190217064551196502033069716060854703441011923311112758165351928990528313227037816052825946287889328912248148954382069160209409762044620458091038599051412889462915959914596636765610027935622501837661627799559784605986839116422175522538521364280790311205891210494596923020803385952941324847888142674553584148970127141175257642131912948787690288922450325348750172845486469261413561451635032820940547000768407567389025997383983082261699335760759220948634873551028694522272754736301606664393830375361042095149929275675450774091887761908571397285466142879678501738832381795713416996485517511796114397463633025798970738727248868063803450641920804119124858345304900479477394673354458225598699671319701462658373305563095315805015562954205317836694347709420859787963895403950762017454889529492105188181241329809406398215085932452395861305794859791803136286630235791889296037878002309516498580095783975323407636944534184596096574456428934003272850267588265736215630481996751119546426791022845281111336603202215095935826509554273320052704579577)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [19473411068359431344913098601670213,110874043974,86177982023,112484984559,3733781910583041524623105074928,696978715322273208258412699375977610356465,295012731618629172310714098,1377628525760196681910315420196137948849919,556420264437511,276875449492844469414930184,4060590826956706340654743365385,279289906678977981116524469,4486097662754629558,308312833230977064569087927,308312833230972658197931960,2525698729828128015974826485689,613651293884158845929163279004221717084663131670751200,422945496753015112929123158560877593099597845210232986426631858166,93912587151181454940719960799794587869708116699135]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 84169803303891812122860031292252038419769311017175913454571067637492136634981648234389996485293635954185474014691013412876303507731617346792287221846067122498704098161360491386544360285833136052247570505702207793281831142590821447799128965200296237403321889599791885716829889860153639996498425907369325221682460559715443320175670372611219154249970984301497395659549481110100026987963582881290563363735184814914565756374958759336847182685319114331418168695888676211496469896619549111552555566222785301064089270534853334246517753346943325755213061984949231978367959935441852059478486049214369042583866680311521317225982931286875042300107625477081519382055556772552830545744714280059471485568111722435266363183501505367295556777446626330729604274967853406400979691087441450841861172117579070759785762319370589786139374409414130834028437724332471583302022280807911843268073371499916140214370545386426378449994539015836768573648485490685566557512648509459045590130252541443943280948260428374998770999114832840042510574971134403538815669364528567817502330161441232798180890517608676818268510709861480749710582909134333325892077693335008593023415567242361241533344416233252786920710540318677748257731862247423984882054635169156089754509731615855256907229151536746532783821229589503618314689878451414789823662941224020549711779607110423449841207396514064448605164069973445685779988257796780379286513872742983557804016002638210254925496679007541604885281135625431856510764459748227477266289961840903342463169984566894116881004916631443615274549865109665791626587389284068512459367422648021614158421555632656142036331196416518987615805991152871621203550673504916756684207085198945841114030235497911679875327975067338444219714920231363607125322622932237144615095269147561489810693780121269652897776443866166832126199130457389777329377222075331560430844923557044985514952144542810209378095872463505251614794710703459700956562662134947626378080610010502783141193084646504010171589472168158017889292185244086588004121641128188584584588758922653581163225347894454982623777194013552257436833955374404564585790273418184154201592122715494473636951173035632685232130142669843582181368042277836913407543683217466319788712371900062913492283498396345651038069744222321079428637588637217409314467572110418476161887527593181085971642105090419979170647487036813600414423529206362422900248719682471501283140210709131284579457812433509047197573217366122945316524945636826529705797141071087793294907528942960412921505216870145640676640565234317928055133822179625966594844229556627239775296440932129884265688369533947422895667211744090323826322490929322620914342194275287448424890929125921493841312657819142876948917030402690992145418250962511506442644241720665754756582316918543784549674248989208235457578076457924610595965908316225)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [302266581756268709793835022,302266286428096384206186511,2505885651654878441012345317404,93547211899800231961187169478857418157346771314734,36305462417371856415151,74908605210468609122212314327733093028883423472094,3525954288801622707424866740704,7577403320247435168863898415178418960167710939478013389294,50020679380906070218915843802991319865187506155326061708454388,2416681425749801515345052084731,233350430457800862821919231]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 56436897552133927767056374114115780052754121484953076163208523670060984669009462186704614522633100731131719033746918150971973403729340101043578176479338887503546293607941923462105351078147463609985287985521997694412969443674116109460333899899027492596377060343397504626003277079644606365313432698135827028535951341225934442064035341850256574423571853729027632370303931808173679616705409046442819094425926339442650695919320678536597864445525384175790970006279593739472485399689434870240662691439631900161212209230357357686439170890320526976927184694085580374757062392615220765108465815821770397346879741375673037335166445393145911593178293514999999202258340727753930234801239564090949078169074458730854944186026470511441023581819826704089547700559732050994194127306241549446695112857116993375830691519873794933849582744732698260975957722225396366547840934600828711609880881683807292141224169664059063412814829820915960003288559812169164504415152894852524516891940443983262037175183305584276693087867018357076021882807817659160609610887588838486498935108283940788129586048301363486500655461616201176495176681049622462094403595742404659036606118610720740821588958651904173855095119971282997333916115287506906776701499813975103609991140381595283895393976410209519572343212367502128326326079725074482674478239029881983044988603190661276968835763301149954976203916858920514491892779177449298088469304451809265544308502206046337062788604636220381312318735875563619123846861617056561227570797185234915907854337766790231410811864894188094053037145801423058092828269160101147658221132710388317355965194765857502780015758551147892858583664003056520067487956747129479183986616089985162727696934801591264021285528335323961600706009357588224918125177662106046854668544661377409023923034008378388273968377340788652889682078024356035809881882181674182675466944991983527027274866536742578405861911621803047686154433044624967957528263441624221680736105292219696240699416560441313781667231540351956040818729800051408322577434226943416969340904112718512212095363341642606582148524568586586133124011223442131448866965264917382605476858513239204231204427603970179191265132534229484033991071591877022698459989794029441629146743500012765277321655394828719720274764491556609103974620666814303910340557306953602726823616693711679665504908275934080340912103784952953353316587332604799120146258355298791929783649586620338215157426014039144349987295209315705331126102094516816394004099151885783219944410788750045538953983155840279249554301100172771903632818953240039404988329432349695369170339563269195902014716498308193992767982995892395343865088380603304781890872167332958316509614914237955311386590434396773213341366278986652514303305564344418532444762351855624253795831263328495002979604864857244450813)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2069045076066631457016824010853710035855876,135413860265539705246788115,398071261112857,25151356648453666738968737533635185,547623098329775,3367459260879236662264548960958,57260711428554146196171,420058275719905,90985301768647535284892867667563469383886619421435,4159633292952622342466640423676,5296855385726639165301026818826212303163580585333011917577,1845448199251273826272993956319528212273865366203732644226723894501599049295244224,4569108443497934222517472301100315644057944768458120673262526558041784981642118191635893552748526801986431992,50020679524581547821068048457316243097585533179367664524864511]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7160151132253013781928569365303342353615865823908267888027421136775382970983952195066810124914804777214389110603058502363006988301950937212115040172726825958820439483079552523613105094785303383540490046739742909958470735300617525290412622447491664808111706730041639913124314056318910666228072235943577182111035572209546755539628138173902711697893995267125775068759371341180536718510027854418224996432572316528670499767604421526661045258691776164023294489934040583782505977420276604953973619707497174954540635473155485420675848523927136363629474768157240398320765721734570941171063027731544492982599220827481308881459867852602130461252177031430623389275963288302854036714050335958930640072465398911648971816890449823549899072780578092374970942912906338312342623600282146061363877405914294002881386302316070515875496212309280461201896237131340496864615418070690460674306847001751994840959300507845219573825018628530357485906917621549508898219990753866263554826960923169969949026785102421275675376438953710036497887273412574582491090276501114748762200066185159276542545969908242471834693948545898333649189013719275974567564543419822988090458362976645905189517126911191115408540823476061006925862622125216455800252796370639882495829202658772794334284237017969744521697138272203654486049005934934998279920137069780789201968606258839631648193148596960277765008195707001233172093014909084493127956279658885417331342723461001763373469242872978529240226031386666318139899928135968327141032448597826247720015929253477686541592460924965199410833065408581474285098169745522761127687875526186224457989708476607950139643735066446676142667017693499849373495284245146799938437061415516672993454746433110397013251244506232022524124202704285316817142963138883417823013219258446553996847182735804422391894219351716146310445841069705521755532241992844020846978708165098968742542443541298320732281840353804277899900216826004566302931919763307971057879575146735528393150785557560915606280009140042470407459588503904462855074188596721948945368090511113372502441183164526054801157397850448329428320058092421392829489709119780539284168427033617376217112819475937532771438743218920929130438117446349223049848836423767667768420767291571693902258065566831921317672140509772403191257893133143244959131046852697048402370025423910162413685606648660093311571804548493618674546199490312355331166150464933021116577808884683668552478589207867860531781998095403443558039082507053372456824583020167780237511741915064013350230002558159446889650354107716660555198869877547375594844559578396437284082566536600530784349563016626457858245983952780992910609791413885001239619294660351556777638965781823536443306397429664136015039975586153856372053630322576957987227179816877836146898092364601402453727962500745958262463647450621)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [74908605188690537639272252666077118153250257939520,10385792149421420763507960182352965,3098698659208014928,37340479868448875392083,19797969284462789789208636771970155,424462761405548,4558164052885711981,162184964378319173952458463128876821616,2505867513782348818949153795193,19797969280833650768601013330160764,23041728543638316726492927288290429,2535609513881102505116381752453,309522350427380325113801863,4110103592824771026743878429886,3060334074553449714211733908671,80427868042682279378929997840485330115,57997752392816078761158,3693384928871460040,559497062475306666801768594696487548192706981134310475413623811285,25477212286176588612781986572217561,116242754778,309522350427345136446745820,29045579300823467150449069700459741,49820106412416798818969559816487626028474075695284031263649164,2416738252347521801727792786830,27586345214977109772761385851825552,83086161675905019919774934559399488913,538822172093842,8113419456593764877274853830438293,28042438110221288942999,3367348039703904180576147090841,2069045076066631457016824010853709767421338,295012731618618168333970844,58588048203174784413086,138851130853304876067664985190708998646822844935588,2535609512847130060672430943657,2812750898414128418766790995371,37783526051405264530861,862029465202094,550807455389490901999745014548993350845514352188599751,30830530399284500837716260341853640,30830530399284500837716258462805449,763324044793562399015396237284578291565265694562594259,15165791795427345636572951584690982925353233878,30992789678532008598223669998595544,24989840239634091834669517110914524,85080896432399603654787806151915089378,2535609505025602478228135161330,3723869935315031414004725886452,560818310950389,2931641501136716885981953994230,1519366824536931135283550527130979454875980409846712482492252642230257752453590527]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 284100248212076767238958835595360921404826631277520573496957661951243552899141499126426306955703795915737177427219709333684883029454336365069862390484064178018208533669690743454712967688745547200653660167058688066377487739884476802945508293842369032088823383172913687375947707751807408013980270221481700613340730971888700494336809084432059639239084679444611466162137025785663228454749848023663309817073645889993880859857426992556897660728605042303988747060764352188664512205865094039973998471818019936181879392955387995898486172426238535957283002266183520265921599222275346211568949971291165101173597379677014962386873835820707439513471171189774846976237410837439883514089347752895454493706269911482415011062046741752227537314386951965058574684347151707365084998660063261919572420476892153832893835003639894282550391764350053471206728798726798084225107826070982548477627261277932729119389421684506467431166148196957594997496054542907991114381220258958607183589578159875297644307346549556852771179335876393410050950204545475734599513010696708159964447940345936131197929758016001138739727470433216689264502039555986174696022975645731560988821213393372419282196215463002404250033769398070948043630579738342149006932234156008100717309851045624331737022513699144466961565700192879800808900978209726685997151583695221673318976598698642052791937801196907165243944947751226335824077490760530496313991423924791970412799319014187647478528380397578863043946314343720633334270247314184780008271549815701472171394365816366050283746995638736105883233358455966820002720828897496025683608147136911016155258216754415418547678402197354952021512680852995993528785180832014279375983001941048584336033473495229616548206499201751896067335607122748565777978839156500099699781703026915242536349177012740061149172015677233367770759137718981369390924007866848005531339275114617881003356847885337845549518577990174815873663329210671090473215420456008210751078496664704728592714811356087800825826910991997531304707648941851241466022171143921031251745480345126995415618292440480950750022779244885004207969974620581023699279035204118428981447245244997656934456636136660177558022695887582501006060104414571674552680760755885818567204098571011914932848936775452855414878125882059666229724586326343740813277402451509695957631750052463767795467035130007619245642537915806655498331764257521738938713788194584426686632549338477458227057813829679797832279468485928079602542637545130125083606616960041846655527950180038272210315338608866754842475886637145945686214021359540888759470870793418010001271307427189367399664489280219212741173533748680938084261131500786671728384269137606494999865417235871661798603758764432218071593900392646390271823203074692983273211025241738531627581433307171650426261902628445538044346393754345936826511113985129804705442854535601448267856348006773490698960250892524232793764058869022237055177913464529033483797559825861967049263026758827846540584)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3733767402735228284338795327053,420060960075342,4558164052885712463,3369068582705442385,2505892902848324621792047935068,24989077511390203248679343109058141,25475914801686240834611530360073822,170161711170597271531782439770377956960,101210369634,696978715322273226391857163640258417700453,20771406056040140319321290149998184,3723878398533908723922275446377,170161711735139033661652505464700415598,83493170800,20771406056040140319319091126742644,670714441969269,658865096222746400382963514737704817700471,110875225720,81092319711976897402439021695725088380,2416732202847744537838707060350,4090355797825615492788354887304,691530872190513668201787695560615925526154,295012731618618159744036499,309517922289964942516792980,111409933973,389273023884950,9087470332275108326302838331420313,9087519874057114649233279112326812,25477212286176588612781986572381857,3819318589715689122,309522350535418326652202663,112486952698,30830530399284500837716256315322107,4197788104585785084,696981374102783335374034364892250561457931,1393961414839543386097941599314933655023374,2416744297419774144177620954895,3733781919438559667069225152273,696981374102832885620882680437318565539605,37634835091749662830360,115708178201,3369068596664086299,3763488852275532119908618776350,4288364540335078647493603503910,297430878405752606573145895,4341991255739346728,658865096222726593342039800743729032376107,6081555971700621188643509310733485255784990358051689836402,31436801094388406169459,28485069869609223139188,3477185776999673717,3733767402735228284338795851638,742377436346065968514398667827280977879334808334348192,525611391987617,84415795319915859634588284894250315689,696982703249669319144240344297030652997548,85080896392779477768539481639159115694,309522645737445870935093168,295005647204097173703241649,1109316390876112628080234278834,309513052259448690256654260,305894981970061156074991543,280497946928769688545800120,309522350427276938000347066,691534861903029220467111759399973951254459,28042438072833595486140,35126762484450406379454,113023496127,99600936896,3436669055422024919214492037057,302266581576071948140883906,309522645683396065987637188,37339903370347002507207,305890849899091750149599178,115170062283,80425920792703791749186790071731007440,28072063234584859884795290085928913,15433509642125725363961691489786819804125900757,2756530658900357080,18821502261734308926222526698262611501122284775095531233330419833158835154350174187514,9220600734511281527247953734322800957901226582982650310655]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3996194284038485249453637198389189092574462366318124698791453875736914528111704988866882266837545779335634971525899863750274376997509099113026706059596555603926248911731661791128380027464285409987716684803389610002126800121327131033895196994141911404982874523984215274098062284223936989921402317648926874047458095733858011803629670547913743491119814547336788314621240787576141617573952574616554104389877336700605026957693009335025724673142107960192707241898995355769009998356016544728502333799836957025508665467119405499341389159250785058068335564328010467389063646088169872093945251636528393688701214012003257317808365458457025191835325389284990007103345949699753110759546758684389540464549998928281947064731358673507729788600850072192525560478257260557078647017982697534414748954008434840254050692781320060261863120198961818867706606970190506705102190595518932108168448609325738278650808490511432505309764710782178123611670359420549699274083411535982312601921912700017558496741040467061573692225451895399664363990591973008025972148301022999416935280435128571140454434859544157091420837865450722436365503356471153867459614695739201053130883537566146367278370959796726105766914054917871328618890539623244026537557881712826545751991412439426045256428749608773995758043489379461883565677739334125781265289893582951769616569689243792309072655177851886873866495882523349349883016539273260364423389384606108748719415524990357282961665802411061484925620513956721934382557346196041437567155099015887744875103735659536733107455705909507337973164373384827548345584700264404101246949288952984265064345468219052350033008126759664551476196233861113914360077666515622380039223980909335000858207859391692630890647930821469341064674179054890398162056218480475341696435351033770664324676550927178308557230915113777853515446725347362301601367787991832078272309903618631162603237187630353495833067777905102739559217438731812758449423082500139485267817196492350700496604485516665515012338115582964688589923820267155970983561479946763244956520735869354640878744351396060379829674762721292287947375274301059353599510407472144312983462577998191738794801199565624816912402621388672495190276951474979102812946834501866953238394998424755432230299141922368328484018452713535473669869328331322378270988160268309558309567336258951928703229303959901502392072722985658257486393825872566541337234323525861650185939436123978110790639904404158749040349115229871850450722060236542082203634921276585208355027160223069651729733448110815619200445500286957654613596534003011250194271148277816144603938338762604380001109830594818876903165752078164458369592113055974324513939012876149461978461778257609675863403347603232686164855367880484954518837550628734415861222166047765074061311892689048168842615825082927200922153356997931277455691857548688875713845423680526635797874802965943383611045409581629019399798311822335571367177260137697268611444345292952058847037838197990943482327616796425804806626193163261649789069205224543856846443938641246785526145035682673589631607087169794920071589678786301480462731140)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1393966071762383539171636448346971627827315,20771663547568311732479262788137100,32765309057829366870158,112484790415,309513494981306463583973522,10304662514638166459300327476474003,8073681079446701841197549762205393910833787035,83492647068,642511599809138600658772494793726065520798,327633950487478956175995039,123317222723173012349071520,4090360634119189770460926128290,3367459260879326734260854468920,20771693258129254581605860367642952,3724005335744968292979558854992,757343214941207908717871934359824355414374352526684544,309522645683396070820262274,297430878405752597983211911,2436553755013400604274502840713,92449122890402667895260011728440417567388312973822,99599888895]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 918244978428298589652711740779198816501556408910986325069888601613245853747132795440750589730187068266537808813775231543719826787452568263710722428395269316654754409549083298303235829042149769371569291017975500546256967912609665988326572110166345810143570179809002023428488403773288373577468410445976256656005736120250680840020938406640748774459294864211465164715428039567101944084854651695297207148358035103216645480296262227889284613933482968015783288555682696557626880954450311669099573801396766376176910400989709664985715253335472510682360942183133898163916598043407107592525835614219039683617458712977482525125944545697753438029519073652917014133449900257636257770432749986356004180623042625350792575397400226713161191193043908005922963843129889113745120999112108133420533801176969722292323429547826176442003433070117398793164486604697543966514752006897289650342415643935311173230941003828359985494096604595369085183010773368532844075656689703393344071357710768731918465563727376362693419931410558506197169010354831003146576959025900105553356910461331219770049472364483691470332708819672248713337361867674532898320832004557572747864492482087031641201619257608986231622342584917355916176865271187466087700097238013406260636210982480397798561332082603473959581616044150281510167242892896129155898448500207636603262850333804355017071838041102710922388760863935297637694473624107135287385722397944513037810086468839445910550770980020086669374532674148517754295636832483102257041541834546644207833755844371393696332475217557124156298584134251804670951974575598428504749405373529409443970744229245329398021845890354325919727085206288298031574703208717589105989101383312265153409562429935797894518921154633498967833745714620355930441043466999963596281703973081460811359178051602861172476167159316820075705382823316755173109499894124800937499755657097043297460680064569395409390727516904690717899583376653694662318691990658483474756462820872421705544873526084494428304589922528388888042412415380166833291494731916811549954173215361645689694887778335543084751561416587047431741616060616694898367574322677111752877313131614617269511140329199830730815668721071472680414872269201415936263227074074579500810307079472101929577562133635886141511919058053188413858065884583376086588585918910499206898818866571675261698394818287486523399695151832976625494985283327545988837061762149428384896089070681574684747430428438103635771578130521518955917082052284699662609687352701731746144716657479967331763319762112568421077912661210189367503642960587027228623719308169223926011714062540896299269266202901219694165534635778566204391032403844591398010817795288043610855319852349213505792273937926492262030162610838838513303019329668029011831305019690647889181102535286579835030100747298638310718898530382860447862623720948652691456210534791524505010004)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [642530211922093228260602117121942337008131,25475914801686683592498096408277509,309513495017344050518045190,29045609021056702000208238735569415,44215688104092760496678749343361496799707040723466,5397422868256738511929983410149545717218882060,170161711735139033661652514264283623949,93547479530516037246098150981759872784423457763860,3426885220092157369609918165526,642510937061211531882984864650832961647132,83493564957,3080135061992547499192058262046,642530209001119204771914347996292895093279,4485992062123258401,24339961183164980600140794237694498,27747594231172838625596443376529956,170159115022168004117679893565305270824,3525793483219680904741930709545,305895130300655882383438379,4485992089235239468,27747505066844438047993996780548654,112487019055,3783298311641361334880150958641,92451130050033320979591245024844275823213783462450,92451130050033320979739815964036651924550358839859,696978715322273208257969869420820796486197,3793195786736214438385439814199,45499075557782471576889854986423299589578071622204048849943037818197258852,3763492480381408776064148615782,2476106173970254769057214935658,36896965337597374444140,25962752021863695313050303571735150,30019174585550968207919423057212016,696976717179873870962226688604103273820786,30019174585551263409874401182167667,309521907741557939702280820,279289906697023172663095925,19960188889175517412317796097077880,1267804147238135603462945845890,20528264794089861336606986535088776,92083696265,110339469985,102285161122,102285619881,2436545286334863663240039084814,93181881091957907836548401858182792016517165888300,556420264440639,50021635864671754811766824714422398165250440367333218970416106,8311326899220426062446610067791726221667935516467148073041798635132211335580859603531569755501567]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 22883270699234145027095511940565949014485955751763043967421654639430184115107319506717130912490649139546619045416834915228119726328530046251094909247708300314768375317292925678423182321905876613272071545583315470691676890572128217765642347270915807160056027028894300193532647049250262977344049132281946972188745458730904470236595103202046338225952167694114416191038463485150680342545726555910085024005719144841700983133576979034481247460596714241214012749007025673359556363617738319131619187624110340800666659599943151943622045358041192282405134822694728876546382728671260273366884583407883755619935828713383184230392423775296394268165282378898492760372585870935276863650319104996586327126111934185276824556375512061792180514581109481511257345971292997764907140821238110131533949584846707226370809961013605892372348318322535550336564165946851124533200252633770887492311218807516466157041511654078413579882537149309600110880515293722786479357915825752099767475183083038899385655224153084517355095341256969593931411753026766566724854221411035975315570476780384588445332275215092546541788506285515999379535622613200415790886385893302515427125399300111353323731098856645520829744850926818772255887066329993529212306449415832250841654715503413836580942354893761817761112654080101151817240395767487725225407477339578635020065042243150768920827818594642809000428483233048864836499103959035318868348865603793437110437355797333404327532619351125010091792262383294610412540976513699903891919240376163957788031209459003597502819719209313520917996124579683889145639721962722690459165106700265961223543519714191829457504602467469007481820420050261287608715851886141613438331193272847401115122582697780836733467086331718745576335515912695929965395867655527001489467707552758529441247492538506876001047582624497294641704356955704125475163125363912681432053146657865191901029916064275983627551762848810742837875287305618457436299744823314148091858008425980809163901403323551440171097590405955085325719764316704892631444177906278722457207215354035095908322326112502350000917339464907331963944637965879942040889848729620566338174991178847106426339771749097632888113670497516835120111962001781922612581237083717130669653847422998218924554101479319912062649708101288163727722352947270659547545879224080904842478689725035032052778281268827256832379142711798784095725539715395068740163020046144539992442071090856095885400510866967059886450077836433977823135180836728258067999278909365718755281949431954081454251211261004579513561964342097989317427359287333249941153037388641369518153448102967973872891328403275143971257012841074606874414964648799187203812458517132111348410199235346868874635771505538919652308010096109877457022083423955070083398051210645854656127326793922066630831270511730482970583379871510239049644081813358987582612791477245194952272828814603662864742706345797603418990771509006619849521608867160370177276408882801921441945591806231200241)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6106075897798007292728060695097045844816482885025911452703,27585552836625947547624596363457570,308312390509119294735070260,30830500685095894941917244101145653,30992789678531565876365900969358429,499230627411147,27451854034301254448332,3945617310974358733,6106075897798007292728060695186189619116907764146649347408,85080896363038693089868163343648109959,302259202175828147773617545,477228047840676,3783299521305050670673581520293,25962752021863695313052498299499942,4660955911471492776497391326831898732393742415355608012997041263694415424113867151555277634584281723672901119]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2868768761696269851617149761736857674502745863634031070395833685570369629161254809469562505390770748434245526754783037001256189313074034342753840282221380069256726263545173562574657649418389694094456104425732056692482360975645352716429062033637222810121302651426733576819756687002537759015197978892391094194470286573214496237061285407886774373997120230077589876779059929399554712828648754068473464261391857501815284939551369990310539509450276129572965314677496654115756125449633197918001521454668101731313253693746522760359573574867982712183279119513061398520718947021604492293568619031908053381965081362917684790496620274318942026845112030152753399817985131415096028777967238608489783972469988273050698866131495096690623111829095039266867208565206165044850494252399738190334243833737236109124039315655384937696071225127993053476675575748751297846455093420302018245483192332554966154634104300135559742170084742701743327766561368002110631392738289581203158182360618739982760485295153467407552199799702059376553424074129762117711482532163678476792043710307630611036423014166198930840280208461968551693383202449247367566839302987497714565652919966908050348888604220943859890538467857771016779187808059150180990330005338823142511217024412855989310937593335872406325363237078419633166131698025781198769296495940329913382062953176454107865230254243666861430317429095752028388001044576979680275166583453579626341973281580484357836651522389825991291400246569418772047471585101157578474026243747130189016300237553035506816043645227954127625772336223123383695047530396461949128004323915586020765380881968987319316092807250717123398175051612750456608786364234843288631575408437499851605614661387927244215700761807491306188162146177816378636940599811330060331593957372239888372930800018929163265078652104658773432764402082338254721453086393313841542300707643411085758756274017213124751425825356750603171762920824145287311417678565394753932687519840054123754995162990008937219301920281018594749319244210068352535716797501290109258078644993640836818564738831561882012495810856129479990479078871082807682576259191247514647718594697801439180160437880187524405194649350677587778866461071869066938551836920902874887747131540354787223209397613696817487530089123308076321318937910526753601189286674296912387212136527173760544315761410211104359176787372074615611071529796714201440192740549998155758423648829066855935465838838410289315558236346529495934406179240476746761810053401245169303597313850797971644263251249397631513604397535601737790268225288267125933092395396512341813287020841561901008210483396610420993064700614246003894437742290845274408315090751818611266255514571061515612656130790438385624521561335410619449008358861913690761864546118737099668673225871865130208845991684271403468885963309872342256)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [50022003663601562625092830717708914239454508864674155933382159,20609404308220521720150790431389226,696982703330798928544627355298904002082350,631625224633317973171051116414002421970481,5174273840196140836223299506832253498824472114,37635916100802210313779,499230627411508,6106075897798007292728060695097045844816482836638809896631,613664084566004583489207894862582358549327157302048492,30830530401702795198825279295764268,4314007820579502268896639371088723343242412120089218356954025570383661,3783433712218764044866278078316,41524316792911628108237536741317328114922906388401524744742097971653293940,3525799529029460675010841687967,3289467318054501707083537446881718075192310726638170467495775738705915,28964548715748547158750492592355327]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 46075748150850552719560676364299900479709866422225892896624733501840183500058556956487156251125278025725878432940820914299379564967306967891350260865757765127348937609793848970562282047562589692807756265805039334013326123503876300996409643703425587674534354897404752642590407875774476034035751208749613690642717476382975432245733035416581604502932508655247804713484626921137747901182382053501044938993542209313419486263454911453898309125089178801298898452102188108043888052079553931193215060805566303644944479444611043259213805515600683573494018809083652940445736653405091240798220461925944328583940738382585037352067570624352805662883861372136851311085518423078699113533145400647006369975352975222941352692068992144105217258430668916856004052746401856463998728312547667344353373150837706776632098190914353249112197532897612620952578481302505054198095841913310173070258641029065057896281590643096689607319266592978946013340604757152980946887248725006041994380512480445325076835870205127077043474700178427569758908814678074572028180716030251659642657530832271327868415910713604279379239817507463587536031812577384930938595229514881316468216762737741668690611534383800596747726128229775007198765481208335276823990948785072155930726392032706124323670422880480784205766309345252794224686057716349366433669608842118521781215495691111322448496433314498944424573781146848595655581335154053147170400619656521137636802283213837746641603802559107509866644515985549345456363215770385513540509969574713746268491477023903447103026516294220057295628127860358596282358316392616916289603768047374902853013404461358556503909008462853876128969095490945492584268875605911021738364815868022113141807040100953209823266938332910065287492474805223524994802938998759349369025490085112867805210208563000269780849151899341368941483567781708885042468678070313302932852741558408064306819178569481941047127476380231937680503026724830564124794578737116356785648050118615565644529917525783171112117249001579217685750579512434763709627272020743890938594290937106771741212272679278854622393097720700654685531885064973594585530448786989616342013982650579564384838248495191345512989513821102800329425561854285344335742623814017744414559226667031218539932213275620354453910438257383397091996341290648363083533148591003047936129006479590335146701418864927675268318681095905425982429209981115860104819518462200197331009348178942238037545480002243310561118211763542941509244827712314103717655873591118427438706854415659473426187812289410375694039357388955263576233481207360442529441708196759778289035134592391620124079257351450156665132391387545844271326586665754751360028757061454175975629114429505978604457423029427107320016444248640297353673402138511710296886417662957395551945673953394610191321303082695446728200413625338614515709)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [98524706829,27585315147302701476153288563505166,3801394362704345103,337365398264505125174403672495309594318040349327835325864600320061,1808407401197939140131243875528474187746232897167910013990578573913126615670241376,25962752021863695295038099790018657,26713641949390331099235,10053553918373387975802897573442929263933988501089994881151,29932335467473264964304448417671871348238095123733377104918664,102821116041,3653849544369295039587945363485335857939220587358471501962,63276839345237459669318071868127170037624916304664261915752751,3723878398533872666537954621744,2337497997032980166935141759281,37783490022612003600690,309522645683371896060459315,20771693282310278271638081339832672,169497097707513045190319433169553504672,3426731681347419504913536694689,508512135566569039139337824132558643752921505351923989026071034300,37635916026032195713471,618778416432030621020978299893707949698795148117048366633888496078,33264350189599225584214020752882130,70000534797267178847889181877269190183104881654242896062779664346944315463980247152185632592594123245,3050464403865959064571037170158,493702594550705130466344587246143862904502924431428989946799503871]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 486815210845737790244223357744645875191665579307876992531686525965469031869973706359350391918928331960493053797255519301090502895201954665339904981258720774560202690723513973298768870716382293387163969429770171129127296287456314005844936976415443988660033555835882750246676599817459494068874494662519536846867246450412151874463679238614425318451894692771848766349660412613496209815754387416739977222028906556611160387764676565494157563393428911496723943077975644145053899849179773639625722087880711229523807025235353939655516728232266276254468393207754587156048327733848286956754666802790783948033023864878882552335360740496894702595606361350401916408489129808588414893695177991851155728356407922931602746667891997748797564945376727166986640733008826904156513645868802385912393076700121187061092364290962501403897588000524970224417272034120455870991536430478532289739051893753995461722400467491732984673193807586956301173978789607596635357658403747462577861996075218892253228971762513122006107292441661583223242597920138509136917557663871581054569114683275873804651362028366070778937623908559502892770128127084143084053273017400221287180472275174210793248681911782275205991383806950841968093738431600738970098710832705412749884229927553939603484758689762664931559170940360339222974819373460428604312550952956160993705432341607441562098992925240811011580229268390517335263583165067921464884167297465285291693565758600757939109212204730863142338778917360539754892754957895305260472445677099271447304006334597425695985587049823822922806143023757389242111894748953202827951599843512678109016718011390875691330395603705139629905611082152480293889876406507945121278156606215203556384427597396538666464423009946554922980882525793096620053301432756192589173136261740542547909154196316739380047735142656065650538609731343527986220559481276769919126191666076573601551519663970787369641217969280312714469984423824320358660896302689822359946589400427918583721552745235484715048456244725648715018990309411757547732193272164006895101951702628037558136689888944818827866097539199606772223897515018225978054102119499347492090973154507844779092109086668660170687079508184689121492864350171811533196077290385570989283286228006445870876342457864271682755534169089472944245828662727449452508219568538716998109032969623389363204091924502391886662958310825558325419897139439624822892652099616717453008077978734873021414271935233947902022825198334789757204417245322439962571000836230001477370371880253364445189711219721644300981525168767620416695240159333625480811726086219920377651940754056899764533796080856746803739013023242394408639052087046621267839274863131198483894246844039788724228105444186694697167120891498222125211161791455267388564627165294963260049559586245594905257114072684393315493947113549512477362543128289934511606727174053501)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [170160656782407118145964350968360614538,11374757650533442825003898517518572173147421528,5709682305685905060330537908524863111183285081,3119749143249679667988830239578,309522350517386335955008349,4486062439456848770,301054553586581523403553667,28272963881133704133358979086255838350971874317820963239905732412855729151]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 5964536682645208763057504300038770362661788101593471801229509908472787083136907618830140783371557628799836310296175423924807137620680504613566308301396630068060258835647265123403404403599227550162724943988192910791499295359896387954572538876465961703102683161653776672594907248171293128030248139808649903738800974133708159131899526792361345861652270297146830933183561295232350735767946032052698193374614892766253372512615467315230090638109291232181355949685107749338588931899663623559926554210507268782741062224470135962672803149747938640030359570990717503916117969904775961814918846478495019598345760774904345916807719303382900519133056286317014325004225380694986926699855679294282272984533750154404774902187903495513590214667007818441492125801451702137802441946131082384166856514707934966212444180935682413959523984940365186952768439786665852567380572442746075800967765876128919472764807907011706009386001455205496290790970657630323517008447376815696090482730481080362224208479764564778683231828246465275615418179241502647602690211819286398288688712464661721628014088870143039306271907746553536733771753818999066670287019146450981047150023642469504751925328317700954430817093587170838881637785965415036139072075349755548967997429528475068146344959160973886029269596966306439459301795076998500827229353754978517119946118063610367815334799732579892205768827954722118081729501699933191911932922038975528925936123529838494287571900812487961637201498881509968653785118389425433720652053940018389671725520314932632702360788598268987694776686063858464334233406886498843816612916583660791782865511946896954094134049516841909480524136510532354504487824018885917661538908189406456337787373315410089369538409370021739437051285856644849998057694215692636145429960146433431750950651722336813911549716089216905442601752321236787695484082577660897362085887937109835991219704976760975038988696335536467395266338243377076956398397948584296999496494853917927138297557142514977951120399495809335085448684416342916745777798524107914339747304733951844601331025196465000242337058607211371462697060016679559283344162235184822710054720706048185297198755678963498954465778148499249397181197334147029794210250764805986200083333087898135228540767913679548393807852181723299172723373206540498036383155179920503481824466311380548002931543914859591826687059428479528417558096606516455872544079116490486043841229284255503897037800687745085272509353545721150776512811559619983730150120200205077018946640259973260211547489126796508741485069696803352491980128142532190042368397762790368006419542965626952574390006467881836279901955315351524826133811712237360322095707497307161205315384147071432769297771691418706191498600260670562504416852050150867571372275899709492889378111095119604201284967422)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [36749823435862002285573,28072112749768432014766843987147782,165508925644793752740051962456276352016,309521760131561170315000892,25151445780136495340391726604139583,92451130050033320979591245024844275821014760209472,547623095974977,10385851574174806863568461122813018,93547390322069454602428205387830566361073640717408,408126311730518417387035570902762668810616560317887569560838519910,10385792154261699374935314304482411,538830815649816650001628061183011755472075297056046202,112547045433620449363995146248159200341515010227355,279289906678977982727240860,33264409607090053692618271624182949,170159277281444832740711441588470660266,2416744297272200191594118561178,1227285049213577089408396912880703525914395683557555616,51428221706615112993097346389652491091524880022948150214835685,4305958076245032422,61873392563066171398525830758551465823457580505110154826399228,33507749037381269130146994149998079]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 86168384662981425265582802859518411332306731111352195311544623807038635875373492826141572236262316420636901174403864984702533993966831042492148381703235824524143078756646749358800304628047121310720211759066566836385437710386070208119184566805477433603817280922972452625589459232596049281796632193132658070959021573544464235385591950551867119837324891541053312430776083794011493820365443248756858686538697760973189286768136295767377340983674922404154021217851163460505211883798920645112497757927226869234136089976221571429626854550866022435248879212937122407842706591526788736987092707938382625913521459509676411181195886425220698811626803372326896327787864205525393281818293192573456066078231050753938971383506462157945896376151014662932718533973875608760683460958182451080567345280378733394299201685064431465597161700183758738277530192036382271778660944677692846743166754278315523686978828977168689876380052992509789560732445558124609814471029797686793367039459282007176940272501072212831945445712344902157361338018232210301769758458693828351739352722857775349552971203082259492121304540906462219180297199149706903824035255259271309615565664673540903470698880821878965200485739454509105182603718787275019685520770106047778519560220508070384722120019045028921639052318135393706084242115362590105153487802491640281223581614479491002058029948557575885822157345647544294505282555877074111643551634290939569667702253761503498051944324606382827399409566063478683405694394685268680699237279017312924187290036365100193649030252461176705810977548596090798598992929895917672905880775846596018753818934875589239382041500273207679371043746747853800538374445451622304496708255022636580962663808954470498485381646251317479579655565124324064495997336675266328222504690394937352962002125135622871868556534909227575340537999200537568602776170279906374242948445465313603868441080433081684744460307958329965883029670093425778343562884614420032305381149135660080638749110538231014427062325274921264927068510883658285501897490519228978990413600987256755850771413106036269835531349258096771699649522709120803179115029595721167660409744562940122438084680535832669159273315193228150550182668127809406521722488057593681736395372072776969656978175986737365577541101732052444215948535532658213036768224095910467026565608460878278630640895650941417232618172799451522431798314663487080177332235392859172586691542018853096988047395823179908465928278174234080121716573426655003415795040105638898314083243515492610123677396323044621688904044271762866276985097903796722169124579464646264194957116049487908856286911886834043823460240427092390782901616979452428879103519214668788655426350827173739770238195811622069401577190780120715772741653572821816683856310884475154499875131177581313534138222645124247527572663357509780574972698074779682198629350025404234073597)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6204155616798062787207956754845956398871302559193331842631,3477185772704251466,37783490024808610938537,2476109802223759500195539107536,110875098877,3723869935610143290387059752735,11419359140930504071286969954063868896159383347,3733769820882015423174544146229,50824442812812288114624380666428526072364384489515552965836611,757343214941207906724029712883348839508296824534253387,92449122917604654214881580365708980646105108627278,92449122917601993162632624408909803177928286977875,510156232876094044556817928565897005405911146120911740374457696089,4179208096283780993724604530053565644419949931944919048980046203862940,139584691658426131275557404553760698251814575718307,5068980130662636172631984359373613121043736758607054496448574923915184,757351984486277004147925550713485000881894688711163854,24989077562165530448401335712137168,6204155616798375013992233156723986688781661540462032240607,30992789678530975094157979703689187,50824442812813020471156612040932509724821299882946134440591346,345601693252720042559202464749302276600109205417392185503516171892954378256383]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 41713266811632437349296769064040080463978728915554795135433269621103032685172354632919233290810473744328151058605250875846263288575291136733298716208040899062129254458201654027829826987481579889110876438092110911237114222712796921324508564146884827920333110912695159610677939371490506391746609467944075658569125776170039194700404236221227614006873186488835814521508212086509821550891783803459045189843742998671355483886518960879154143624008843910962460418336809096415650409960948493833195529101266507106703116278609937389834514124171685604738612350688894769610035380584804426219158450998176698560469552188078319174719271533745278315949397673145459028730546655820411117034692979631499072111351652348446915328122266107732855632056117652717417664292653656975248778498335808123709326181954610377100133724166010896130709090384197928682466000821648168727035857194742092935746632768848885108837673804656018424591601842570440246203844119121237586806861965058304735211305873020614218041348372851979334047421561956698792495837226536516088393789891679793445214843698315994119784086882970221268426405222351533209817812304298324247612475221263118748221936159540486098677712127100086966810456819637112252003383439910748290222541754876188793889668488560639923785218612397393190082506979112807474890113708366396169719043978826808421899430425456887960192253488613421073409348999143825580124886120129493034616090235713507592633062232101589092328113604921128077223228284951104814334837303008182375711547491069630940558543851594081061151293018928613092418988925972079997687435708440288191971945995211533812457835730775715835494702110005243195710950767479975102260081101445709990760187343742798317821608234732598151887413350501760496651924993288091569064481592885997573229410821207875016119398943417564260157271857870674030171351115447172885005263864776242945904374774905312676688675216766176122208238743302273123200260081321811158240041266888872934262471205153243387632227689977582565629864901438222554264485325595366145588182600930458521924616768536740167799414169542809106834502510157509135496008646834197012403373687291474925969038454642891547091165532404554453727064523282458020558556957071664104407381546773173024271400625780998054042001625816483290377737221404661811885199244546091522212753100230977062259490516401693212933573864475736244974286771722140071480061341467621127078595333411677352405346596022798427460285091803143103091207263134605331177224227380712787435979343827450735092621542070107526156095815161959813817463617634071018480665867239984497863689708688138820232698183538597502066571191509843222622124999008126013542338687052676284790629480631481169910174570140785258410876742411130429395443869117639098989207926155508400885781348743131603443137753414099843018977963141005860695087899148692774142150752838104444592879655412505379933)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6204155616798464412982984868277894253518225083361274020110,3603317359603597583,5709682305020155098939007692800062241996718366,416353835522558270446875730171079696128472585222602663025525571993,674707693533021496956875055420178663410811927860909116079660089756,3410810115120702792337221381996917557239547904109740597777440451772851,8207545457616699517648825474011902729291710903,28383391748623399091283216911441660896683663428516932016489197199265022463]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 20126067452863981612820395428086004799774943974210246771430069477345533569153051126094114291059165217154835641328402948572467360316374386585135530213153790212658758170389374166412201016277074797903947559828086258771146774846106023813063248335553957694621395129437604378438362487190709043759914083180118261340103142206829649644411505513545705524722468703463641205119404272862501047959144629986580157009879957673472459180164474404865867950617756764947707724903042216421842899564029933610917620850277288002673636883985097497222589000115741503571036091494732144805449208279613189189131875474201812856911891443696141916322504161988717895405670748353354443791244888897077814335823755218785346361417009729900302947867369036051200528636419200192902565761930053896671196340521151398362859106408608931989853846087380002668269763515170221829697351409224657521640501552081132250082682767404998076094718902491391976414021129829590476429499504776773319498573585929847003501176082754573014807997251642337861474291128236603377868090402121925162363143938166494744732404962920673176452962844842807264583645705271918745698506959422214673541414255669344270357919103017104163853644560626053783105414045422692863305741762458015492629816631226061350209435056584900711371393542919199312316917501434519007902873037353636132262510076349178378421897989108871018803462192601076040370013502942876987804147536682398718227956815496024640203740447910293748976950381542881496046745475755074246718285435914466120073775695074619225047902417685151568122349088893681648118927082248345421560410101956062011481899727047989589639779550096013098461565662724296402560956309153566233672700211717436445072452498973035920566993713819914474918548346874152564966312009483279209711902634055846648866460353785238163541545257582153240788179223119018538335476279857543627701950535619384672471098853503810037685210246514017056044885142659565185433165475738088054266743028288091913409208244060635529430694928169388228073585022168297041149189742973526912225369880774204516332341366895391227960680746364271144187880150945440914503780589449203298574935700376587099994570190931292204451453176875490074773768582570300065026983182427076537507649553313590669320949004012195426272292337395137668162603849442380629196313397690242092563863089453353865785572506869905738955219031644045202160871402256721008575058250741634762879355920476759694910014710380674264891533010506286380266032008517229868797381273948265682062412096268554673996527236510176095814991305786198865064141777348896502252840352298559531500195697405587417947946305457623643850243729767225116606067285197967136615977238561463833060397009147400122813005694903978595616898649297539690148160558816310516652367894742081556332056465311738370368607273)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [84415389671724999216816616271646441987,6204155616798375188230100788935255428352380606600602108426,92449122917627915704698859535549643409112758666144,33264409607090053692618270818878370,757343215030438091498313939537746561914185968090268636,255111390304730586752533472,92449122917601992270058044207228034255826124194793,7577415297255895680052977629408320503177903975504100115455]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 29190045235865689153648028739169165221067568321148065848076823798733004385828433436935268879826183487041849126588430550921459693113063443558465368114295252433514503185950868751335772861704533514308576513114640568913501539844951271320133032711623822467914608684419326449448686961835831860091067242377172209765829700682514726565099236824587920147064819729473612899450915659437064125894481261816083023728885594663785053789206740952703223675664256220735267445437598226843522981682736845316638304835205781753699788527517687235506046690149198926116598954126069280250039058281134862374976668983535045469771989144807791784283849864445062544744159207893554821625622383118457840234702836413446254941944425006425601023700026510122818493329164987493149852026973786726272980247011524226650314006860700450905851112542916781981296420822531633032343932672106761298405216423111855903903708155336542931548980762277538049493311505221435875576472775507871803809160965276176199957602383409022202929200539977574975978673170772459068100956125937549604004331458362911874489245157164319553218805361685575269406782256473986884968521000438137704156683950668557948215013391194425720104560905222035331424873913024676995243484610154594324917212427785599482056702094011621251697502156444923683332335691380690021771824016432332806643137800553287391551448512784512530164144861593122113018678764965488991029071755306718467057351157737051857704422626503486070920331957914263603713565139563405988126711046526807718999949118208743851863273769093359269252776952954753545000434981137858148796589288779914752319274250955841762466468719174420710626530252897698542277715754520543040492312921425602028286714748268501212639861557414548522147667921536306658114894437557178593864719556752938593130517371717871698101132760560546455414893259800405876322099321214786164888476385705258283504429362010819260248226186256057162764220510518789685118260426480084363863380014220121047401813381611041673321651285190881531272787383979958717142993985885888637044726987548679640542510581453753677386223040080840440136347542520928691700858069173750093284841100599112253068261181496783848174898367758577397077334421259749882591378807835281599662464355174207226734184812888475451745755524883380697116346081342135493015375683148884258640173339210691490216874737804742042786815499950389515104291989581094459576035552265019675190451686612787722588948296844054318687785921582798491582975172104979941824680769947411974031493842176376981225424490542217963596987252052511842013174490930181958316460234736287794082723008898472357986765393415718990694052296697867897463218019390584390387181172205499617309167698771456966655419131616372125286458875607677645864053801899625804623361109115635399493690919767431809193830588920726844471017738237)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [19797810805165366242174784928138254,3367464096582533135183515370870,1377599282825022820682198467907805097412013,24989077512599129068293972283934126,3070215826380587320551079724464,4485992062660527538,37340660012470212019635,20771653705707346338470061759677877,24989166711986083212767897655887287,18287275372408392755012758042987357603516859838,24177870319380635522144524471190975,102285100480,696981374102832883203326639481998398866883,139213740610850934896288347365232899535729847387598,85080734143412212908225375046047024592,270831999689199201240925652,3981615318176515541,4414013658962216406,4269898481625089495,4630221644776752600,3981632903651673562,3981659298641626587,3981646104502093276,538793986901470,180151495297674999057139169,223669134248026608568681958,223669134248022210522170859,228505427822291087000520176,223669134248026611790431733,228496573277049315358852602,551988126631419,3404994012746761726,393640733722111]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 32841840039942633520868844597769260174855491920851378489758650987089561253597455294381081568757495239099985903812586561951106678599889609800875792282028861309821303959527313452988782213643567994139939360272045818180982783082292662446948543222986610797354397365104310759569093309251096798398598432025587983017509458044253360536083202543723658275145381416094380547354197933753450768781142744919120890740519656677492086656916268247260985790435791782012758555250827496001215814563686019737850998721495768800435186535370917469793409608935166486252558798029919769234813642058791432327407414116746273023786271581039993979383748083043206991398330265163796917598105356832514103499199408821095713779352553792679974079265569585927087434216922874950969471249400344655761109708500598629514230626327303383721687781981286530203300716456487056200391085393065163285050718888407365836528372731050526896136520146795338171773036215991444453240753472197285133350087339036302197015201793581073504806091027152266531796915734084770905252309149443506062064828767248370027078667342669210788417681120995563028852205303151598076992936184904505382878384455240907158122436986755276444335125084385862321282812405192931870373744621816767428747788959613362802243522278776466456459950409821981045395844789149047870867689981673465174171244028733664169140020481894509384771746212849364576680702588970764807529589389929952330798089890060368566767950411401352625029406571825146641940076368974243174251745986273249729269468932700592753544191415187082768706210155600719105526639837876373068874485571119919698364170943262693523778743032655187528383396005087580036205183335929835554696702061123698264438305217322452336409266260376677664075780753025488053640878146880855747355011980976348360272669424635500874150007183777269836957972896759809932641022379349580392473949390686674082296804857745305055338484089533049981941231477315319516383172869988846734771731214645748317631820717920401675524889247936375145668625494504217342504872608657346387161060236335187120535314535809052809553948531466475032472484307300517266258835561884480356053857759194500330535637610657399327772247578606241086400596256699919129310984204931362728030945190465003399745066336634284369711581462451899237302083033857666352759684524437294045157731000608797088751190378778173339366035159454314067301102871183070911768078412990988578827291778340117830367091665716388050177526702533814822792753873685686121520841617945252339999029205736312130967844002754326324882446541676162882706365386672808707264029334012016574005841340761721364894017625563334528376576762457376369645276439935383642453111648231537436350089720336308936168728891368442380391866350450169222749703015903489689304279749552917177528174576758654978764687334878249138897543847953606723237094864365092479788513042202776243958164375786709973122253227874547577062346091059613976)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3404862071351428610,551988125058563,302259497341730101502035461,420030623598086,3404994012746499591,302259202013680962824390152,393664624674313,4630186451814729226,4630221636186818059,4630252422512395788,228505427714204695943628305,199496669594750504970536468,309521907705524744099874325,309521907705456574378952214,309521907705489559727785495,309521168826841096689239577,309521317409670403855238682,37782823437078512813595,309521317409705596817262108,309521317409637418506405405,37783111678449780803102,309521317409705588227327519,309521316328595364502586914,309521907309106805178385956,24647768764693959984679,223660869926533203548227116,230928150518874904297457200,261155133526670053709989425,393664624477746,2684468656881681972,2684468648290829878,2684468656880764472,2684468648290829882,464033369703995,538793986377277,538787543926334,309515264715644490876601921,309521907705524752689808962,37783183744840985626179,302267467199971058545215044,33501971603150743553607,499230627219016,499206736463434,499205662721612,499222037284429,499222037349966,499230627284559,499206736528977,33501971603159333488212,4197854075283457621,18418309811444052360123961214027357,2416724952245134748905235957343,297431763849446150641567328,23319477062019666855522,32911783980348633695844,2900667821904905830,2864621454981023335,2864621430015542889,35420937519715296003692,24647768764706844886639,230928298092827493973870196,35420937519720664712823,35422054412444897625722,25238064575053739509373,4305962458183714430,3080695257157224063,3080809606366512768,3080809619251414659,3080809619251873413,3080829409655309959,3080820614368151177,3080820614367692427,3080820628328367757,270831410744534701980829328,3603317335175972498,2436495720376169349639012370068,302259497341747719458080405,302259497161586142177216150,309521907597407567254341271,4629977527157016217,4629977526081439386,543192570939035,4630230415368406685,4630230415368275615,4630230415366440609,551988664092323,551988663502501,37783435950801519593127,309521907741557948292220584,420047266596522,543192570349228,543192568776365,420047266465455,420047266793137,309521317301597208548689586,302267762383909433500452531,199496669594856060234286774,199496669594856058086803129,19797553283410211893474991456011962,3549265342749099708,3693384928871466686,3693384937730361023,3909557724138587840,3981646117386995393,295012731618479604097107651,4630230413755827909,4630230414831404743,4341991236141729480,4341982445419251402,4341991242586015436,4341991242586212046,295012731510465797989484239,295012731618552189046376144,3008628865952401107,3008752011254712022,3008763006370989784,3008752024140072667,3008763034288735965,3008763019256350431,3008763019255891681,4197722133886158562,4197744124655584995,3188915817355167460,270831410744534701982795495,285334240503047353600984808,229723652944902799149254377,309512757039468324679861994,309513052187373504032687851,309513052259448694551627500,280497946928765282983102189,30506893262559936794384230951700207,290176585041610207894226674,4305788717898090228,4341995635800753910,4341995641169594104,4305718349153912571,4305788723266930430,4305788723266799361,212689866983696452170703740038838634243,297423793991231611942422276,297422908439403290253018885,162181556497696453617683797966828357383,37044485240390422316808,2436488465935591700976024438539,297423793991231607647454988,28042366006442390669069,222468326815498380091082510,9813471372368100988370542135344955519205656338,4630116079847360275,3332804472480745237,2535604668584400202544489121559,3332804476238841626,19959753134280950566036403993200413,19797929626854150348697509834278689,3188895999033886500,3404862071351166759,538792911587113,538793985328939,3332927621542070060,538783247910702,2684330109825730353,538787542878003,3332804475701970742,3332927621004281657,3332782485469415228,2972595670350055230,3332927621004805951,3332804475702495042,3404994011135887173,3404862069740554056,3404848875601020747,3405084197127866188,28632319499235529213774,2684437870556104528,4269685154086537041,4269863279802074963,4269685152475924310,2972595670350186329,229723652836662449083402076,2972734208815286110,4269801718156773215,3188924613448320864,3188895999034017634,2972668251002521444,4269645570057324391,4269863273359624041,2972734221700188011,3188911412866336620,4341859285082720110,2972595668202571632,3405110589701638001,2972490115086305140,3188689285479155575,285332469507516692287604600,551988126631802,4269685154088372093,4269863274972071807,4269863279804106625,551983293220739,4269863274970236805,302266286428166768788064134,287759176592791218691590023,4630177654647834504,4630243633935435657,3332927621541676940,543190958163853,3332927624226490256,3332782482248189843,393639659980692,3332804476239759255,3332782485469939610,26270001170362353862558,393664624543647,2720497445846665121,393640733788067,543186126325669,3332804476239366055,420030623467433,297423793883118828311496618,3441097576556480429,2900650252535875502,2720501866173319087,3909456569066866608,23319405004424555055026,3909478559836293043,180151495297745367801317302,270831410744459934653269945,538793987557307,538792913160125,4630239227298990014,36159041524852363839423,538792912635840,34977260665727725258689,3909588510464165826,2684437861965252548,3224940212033046469,3405114983453444038,393668919510983,393668919642056,3405114987748411337,24989701502078774816392750805174218,464046254606283,4630243638230403020,4630243625345501133,543190959736783,2972734221700450257,2972734208815155155,2972734221700057045,33060582938425235851223,33059466045701002938329,42414360538,310729357425085795874424797,2684437870555187167,2972668251002390497,2972668238117488611,2972668251002783717,3693398148513089510,3693384954373359591,3693384954372835304,4197796888597252074,4197618762344843245,4197796883228542959,290176585041570624938756082,4197744116602521587,4197618762881714165,4630212847609858038,4197832090420266999,4197796888599218169,4197796888599283707,297429992853889096216692732,287752387290181798286280701,297430878297604634275170302,297430878405691025332062207]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 303212482193298620224382483919931616925590443935927551263464007172476046623061315144185550077199437098231191515536914136052703133669816926084606345210721050244520109320339356152157556399646738141073821531180316954539340919363074925617015913846472184566747847449920004957638553273984815174650723443303377119924991276330139850378485828673972919800258348936387500863135630781867483288276488049315448973913718548320099387189191798566671298135141927755120981779042142599543617820913535236181327276613078457662931279673813235268626637551769936677271458334889415993739204476120106100078265110009269654386811870954937938156982944310808429575248057563363675038127694496707549577128485359866120197693189641952583156011185971370896029984952114741643836571446672790819071769305877602110796575293519314565739082339024306380817359112044717168605196212885182518541243485738485695224119502946739682888579658998386949530111153741512308250257281330823791125785896822250054394522917676305461001322221699254063221964053713227265116525072569144119758617314111194096132140018251188346648124879073686153645761302436420293746665788843238420887342504395486005404926750714217211121120926346379748295714085644555854636511843031036759616398223246271056615951480546369401021825054084714132034394592397701150564704836875645055822672033550545844753166595546757355442049604074509381300105564685113313569212843465464085816326013048778806101634527095743237399849747053827356775163077366457623122106491239937485841122356671870819187608247683036765844755047083192937613807043341686169397410067588327754303686111266855110389060061118816373515162009921698736130208782146214193508209455930082712288958868856598078619882376081933323727372152795238837389492711748490749411030754304854745303209531525621276468228824580518748912763367074860149774266863768805219217728503940276039358407217643262293599365186189837878872303729074441017880229634878009715341012781545446545370162371235474936879309999843967143732031991277189585464432400613223262376287906702650844873197182410226767386764047325748354959898789084303891747662787145895374817964984237379845514455516865790059716226628463819856511032516128130438140576366631687097843590675702325541447387126754633158706720859424902198146654429778761603891527880009928140365538981942179786243353938869676388538345470065953445823150117430516591014035144114652375019683713632607654535087356554209297131654423553593572823849687266044866135116450391873418931477276349959211016082679189137242951543159843164209780416140371958145927299418370498339265722617458509925869141789871264856091698647092049252263999555608813403398134021392464483840421823017846027690691707891380477655683278880518354954457635425470278235508279049645185507591327014093778374935947959345001824548615646546476625115553038471551396756461356746813781779157937987582347931602834530084622344582761017154246581528766923777253236602027083406988015005362376287980212427315310726710589621102697566656410997084518472053099829872768394150377584295268106718589620600117786520716725506935507180390149841597768117239090578056864268741226658782460522308516965449018390777925648918207683787855090575454273800410336203028429399173108647628180823877552239261711370746042614714412271519764507736099083154334171036347911944333088927093728417841832769814138964120118061445936756914187012964329404071903509466752607530191153557454893876551083403441126765141922644642252943715441542591502358845504197972239715228409640358321125047208579389594635851048437656372866771081216796280092213256813791482772272089377716121733742455179191415681850180854943823725273663218696335942180031218958819756992940663085798243042323942571989242991048971684714971209781404802848851146127440549897858164377089198341883317787782903115062480644755361440974321967970287039901932708189653097492583327065435172586720936833071629560714750)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [287758586296972062819043328,3909478556078196737,3188911411792463874,3188915809838974979,3909388381897639940,3909478559299422213,3909566502781339655,3909531335857555464,3332927617783056394,3909566512445016076,4197618762883680270,3332927621541152785,3332927624225507348,3332927624226424855,4630212839019923480,19797929655872503819723293088958490,3332925425202251804,1238017419540891642218832250912,24499978430414692042787,162184964378309493100609975650167310374,309513052259184775252428840,229723062036479717364353067,302259497341694917129947181,30507289400954952147174474691397679,302257725841576379597604913,14929616436357486114359244732942387,33501971603159334406198,22138362821424872441913,22138254743830445443133,309521907561374354469701695,302259201671372181002209345,36896262505542622791748,26271226347392419579974,2069001871613449264028400753681441632471112,2535482557924872072731292911693,24989800474418070210788005243406415,2416686261008466443715965372502,2416744297419719823870529914969,2535530919975171037148501788767,613651293750354374737979559969305427873340064600410209,19473411058685072660197194968877156,20771406049994920781076272794880103,138851130853265659298470146949904452882541411485801,27586226269958409709451942761744491,29074987313809031055468,5027148141692860497074116049121847577587725319879399295086,22138362843415642261618,2476141237542020718676136314996,229718043657255400617298040,37782318842584285464699,2416706815405532588843254302846,222464489172058329090508929,162184964378315537728825239904514787461,2069001871613449264028400771695840141953159,23319386809697280739467,2535598623363961233236098173071,4269685154088372369,34978719988140865669266,20771406049994920456817099624204438,164169394184930181818572790192342714519,170159277251727013371112424793306876059,170159114992455022814199949761973110942,4313928832945051107010257101466990639658025527419352704615501257296032,1116225201047489182982032250617550563362978,30256047264913667410085,74910344995293748240120397938286910661261779716262,229723062540843293210855593,170160656782403490482611189653387397293,309521907741384206396115118,229719371822828707705014450,2436488465935465547409900456117,309521906732505310017308856,309521021180690185688598715,35126222004113118546108,287749434874240527056586947,1227285049213528019626406442711705702065825750274885828,25238154653643356686534,32025709556336937322695,267202861029015902468360392,297422908439403283810568394,5027118215986583427476947707335221293451017587813109385421,309521907741423790693763279,337365398190906420884045535369470570404730525533187831714909440209,2337497997032980166934332328146,36896550735918774503637,163514516952075234504828303810550352089,255111390304446878120167644,19797810801536521937337894925256926,5082287313159711596690640815889795375399299754588723808783357954541808,27156453775780901243128,37782931336518767954172,208709160709772623125350478540314593536,36454459654795522099457,302261710950928804413720837,20771604154251719831275347082103047,2416744287382799546939723794699,2436495720376169354037059406096,154208622293269348842152407516241119515,490433462782236,490433462651165,525617834215710,525617834346783,3070233959825105641224507443488,2436561002960453925088301566246,30830530399284500567500282699630888,2416681425305836516741895047466,696982703573920440273200889880047455750447,5709682307680071592390371585572525759986026802,17710874126709763066169,102286084410,3773381488715303467134850058555,696981374102783336587683127520878750484796,19797969277204364354459691942299965,3763492480381408725489834445120,2476167837747353129880640702785,170824945994332724951062966655589435717,295009779274642124650596678,420029012855113,3367337155829680722554127010123,3773381488715285452721039755596,85080734143377154059456550792464058702,297422908439403292668938576,2436459448762604279900755609942,3525939765605271714498201569625,9144116835016924739625178553151768964564437338,5027031400961467697829112927055222451876105598834515265890,658847813743574403891619203296090447825252,85080409565402373894641550811883784551,229722176664830570510567784,14442759427285245025228146965662057,302259201653357782492662124,2416686261895963906239368546669,116243089774,14274186590751499795348280106619195706655295857,3109852876785534289533557623154,2476177507087226326479492041075,4129922732009881355036944910709,696981374102832845722641212280020828735862,2270080311458843000,3763492480381300652298286811514,3763492480381300652289695861115,255107700018984580598352252,3733781919438559667073520126334,2476148488144612541583435975040,4100204916478988746560422627713,3367348040441701879324831828355,3050435390384140055416129866116,295012141214655422101899653,3653852539717569853314480409010805212884256707424377522580,78433863403456934176259075675624458647,115168037272,31141526850896518728089,302263924560206647998695835,85080896392779477768539481631105960348,5027031400961467697829112927055197064138583656855908436384,3773394791769313711102494689701,85080896432393559025671657032464124327,19959772941321579456597678852164008,2436495720376169358435105393065,811318243473660703065553964796643552184747,696982703574168035538302628741111670983086,36159041533649530735024,10385792185695836269889766020139446,252563705030938630862823896467777964471,297429992853889079034759608,455773889440793453876890042,3060342538067312797528396548543,730412486746091662756187329002801251899131245331401178,2436561007091750057628170209755,255111390070404836789864927,302266581756268692611910112,302266286427966640489875937,921981742036880834194885165482206610022229408094964197,37782823236945384196582,59861433933177877938503104520613256460077342090579264932891116,5442024358653637598002861585449728943632730605,1393960088856733132930042154643655560022511,35422054482813641804272,37783021606457233394162,664309614093431903036346816948395831871988,37782823377703542737398,2535603459658580587915314547196,37783453952021460961790,28072092978996020831036675856353791]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 10845159590821420238838502846920464140097680752847259806828657625680933131031583876517981803403245365498016238827905597616644171025268818689788286834382592051413045437366754701384281480373412535577633696242543044219812562225472339883812769893302263535900748087336953832668530185213502930619999642038218839910596245396617948962630990613169802865677096526721564851870506118580497707623684252518458524668701448960374684626909716441466881120543187160860740961661308647095519035769833922130275565621747513088698764245328067453787206659395814434823810443388658635963724309788033020799301726063067212305987848289907448621481915364563719730388517075634225518245612569220823812516602900664710711311851679078608808216921899033936811650829862162295880971861208009914546952019285264478763236544364884517798942223074238419910182539654681206701425549797916904772173835742455128114351300988789373123233103352804709492781701529657625024457975305694570841588761114308473714802353664382991762708663968294429294995068891221954419839695161816288558138013782251402245588308433915673439016129015032820501592856971110907677847638508227618331897954988959352036565532380615208299959056326112558131714338560670030108748149343395057087833616772214859563123913194263423008560051832519504690456354871665920112180652092893387881604440748577968991347578162465500705746576310824317142943054095728725024408231841206155918601185585100858298850026903495970226783265016478970656755149361887297033941911329881948689409873409886300214280727860456528472943248054219434129785323062479752652573530942693346983533134399521592424462395274157769209564256418847730133803194924840310708545086266864758957698433168031266239833157243854162127727812459623437289076870487857514039932840811292501499119292123506796088651091893005039099614859334869531926338766882663349385029387393824813108394787325091720521989064074975827760459936288183909318004074317287180204715855396710955904592177608827147975014392167975093262341046414801442980926311206581443061665748072894103775692925281233027845281938663877781538057582900800073836395928913431970045522923675748394639453471604670305566366196212865892968249340118193647770265952267416372282643689085743571267067210607902005848810594224982952598941202358108124977326887265266402431277577722382755925034074651173205818974457138020687385772965372989843422965421775847549523561606003147495548574475288563952810849534577242259206830243710788777480716901346762199252194476791917907468431576248670046256334311991288633636757172452856519936334133476323431635474880695689404775550695114319943458434075346845674006810565993563316819273898701321321253395888244016000258040086765378599029194634157518830911297060006225397476035183237769237304897372267439322864420136049770153877473287786062620102656116558626758908133487983230372824812162114826595489047667622811978322477832354966354361858935357035590762752711831029694861041299646083954342514056572789428654162961967778918853078304231212015278757178863049582324644210223456521536467829628820790181865559639281534076440497022408248512799776228280371741487732853411733401623159903389827977136159108933072823685095395450512798190266796627121240103306841025043504685154859479322566832491238351182240091753789287748291878907648785437607505198354036179240272749092422375538933766382345645117333284793730474886478101928423413123031565784923093058811987185301723256260232331464907222528887062973422257528305553154057206243121219373054)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1883916177877529545514623675055744482200067,111412496900,126431043286754875682499599056212092365425077996042,19797969284462345914264404980550155,10142066510860137600106537113405969,111411972626,35420937537307482049043,3535696996449567440354935982612,25962128096456232308585561372674582,631625224633337783837866845523132459665945,7700008954214103300623447732547711982835160045668656925213,154925819843454485548718666899851522926246138300963,401544294384055803464684744786580452499014502186695063283503647268,642530211029607760399231307950915949742630,28188912916191250205223,3070196483567473495281719101994,24015403058947364315243420790770220,2436553755899925141927996181037,446026555709142460887200361753581037292002485478246958,3603317360408906287,696978715322273215515362268381656463919665,696982703006022882148513063877607265585715,2416739460830457217862635637300,9817587571284296297120094225222199,29932335470471901617862058516409711569555017192859556228450874,4139796020323155878063923055163,10385792183275918631361845849279041,7601791533988559091832139234225502856029605723675877493316,4288371794185216311237523884613,28153192869368261330572568872012359,24989077562165678022353925388421704,3327718240492745707725420481098,19797929541008758921864254892296782,37782931477288739359312,80427705803212490794168719457880066643,151636192295949433284882741298903378505458158029401,1238086332150018865164924668510,3060342538067312797524101581407,84416120086063570990265105936888646243,696982703574187872802667071093390208584293,3525804365470518820070296275559,28272316735435807629282379445135819847346051638749909510513248565761854076,297429992853818712708565629,23319477073014783134334,13793682705884182329864727951231619,3050435390384140055417203772040,309521316905196859664517769,91351301642396645926135422827269756965287271123600,459410555597603895490005649,2535603459068176440475290061458,131780146290430573385042583,2535528505667360333466458344088,30506398122813768730704140727700122,76740511675305196190107127728630299621548426183902740490242727,309516889110017669915691688,739384280858877149688263094675671877066279275868375727,163505185884777625321891858855469140664,19960258221071419885235932112898745,2377073388531435446395594918586,25962742190879372964781219954838203,5397422868256738620907394854782036657358719678,3050435385071477768792365124287,2476169040031660489190756141761,3060328026086924428792954505922,297422908222984191496276677,309521316905056104458373830,24990355139255811107475573187594954,446026555709142460887200361753581037292037670119066316,3773396000105323967916474649294,37782246776193080773339,3070244840157428127491185920732,363697688609220216311353991726357737610929269065684383105951779557,696981374102832854189106518362146355333867,1203323530166581819019400386885020149402374,37782354875779351005959,5419517896950297016916834642032507218023094878898047863575,2047285615722743701291655475597016661019421,2030367959949299696257654246178,41181441215716581686096105924760001779130953490353945714674489,152732541553180992604643271181354560912524445436735,3060334074257869426083951692610,18644539197215511189876718700101850959715126089,22640222057745653673763525255065861181361251344435349806508136451080342363,4659163627484135618354418036256620144371101229330077633398,5419517896950297016916834642032507218023094830519267675007,9143997068253706168989224262310274882979416971,9143997068253706169021865849753699029179747224,2416706810682049208863679728537,247853996986912260589243290,378156181152343330188415855212978746995424553144731661877785124601505592036276,309503606049121927511755714,162184964269351427125026186014701702086,156866835183129647200048418824631143367,5419517896950297016916834642032507218023094892092187397100,74907668584625424964680361210530468616429274188787,237941385572923511346893051401599699956,15968019649833178101993285696719974554345098230,7552799587630380359543757005587987390664408978938970164222,25151356648453666738968737533447167]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 26884443622804531731040783138864231572482752026580922426321568187917889225811345950601574700527880819340275956667165256813852545871841617574308578459880246015788855034010884906428418309702142070168571474862219059634784710569807285128320732047088368474931040919378483966394974687091009013370590700704447760027529246699672262405128564073379746826625916433312338657381784439700284614726793673874234959638154819708954899900190406551448262433274351071757265395118970009416199576998796724314553637301007014984402895949334138058326051539960534281075355461736172479871615517927628683558185516802503546528866442601815651086560524355192854477102102541570093879158992978491396874006658709008523900575589727920690959284699292970707781786376646936356197539200720702099201317383615787618873735970334896667849036913952450318607681104116656235865337985718041537004960639550159149199109295685737233979030665774849261558756679692752442372301521150614108862243934026681255510363395813721415059801547892632226676708530481407342673236739665560276733433971024842425145399556676118969799654187367859252030544303816509128782959018750963769840386464790894894352534191108410043144356071139363350862747682984597340464784517986582708064286271530560302155733431236014508893892283843529320013053717509555272566516478466882963329489886464892802894199515348674061263709184032649053240590811751149045581709632827088403353187464292272572638606241938663646199248296737200307096701573672144394470552916830666474988783230701562555621150343813760835602248662934942484527256582001870291498371480115656381420677391187826704460215333614099142105376275287810179117184036149079131306659070871191890101959496503775755297721146129265561945163080784843279363612884454132089174500731123915576507656055126862224501318172338758825740146251337688091159099987349797997902220338668911320252683671828487034859589581427973702960151768800437491237450816616871405647394220883890877055063743633135597434657987064884662148991563338372049000050436654703942985489920695062143223339867398468683834000256830318414342016707628279098857141053410643124071045674985894092270233822373667518582968566362641995639997388162644755740785643138155982727369043371010796394004952313168014315340405943623658043833054806543161563313225893352374966117624871419950834459757900895592422038522602729720580731589686519756216516786621612620536199395361369995149843552975830410446774588129964964756127235107896230384040748580191206308012913936984582789584696885237584162812295330856145413363951146180955386063691130364165180401826683076799636845546187980236877830487426867470246516327798513493708930935452483470372902814752604507480096474115384779489549298584087044354889442068493823354704245817326253133535181351537531152303997484384275430755299492748260402216306990911114456642294157330245950676106845838708185751979040014492530401658741345356663900382890458512016018914898402009038512411355506480518136127966706921077637688005362998496371392880564855019953972134377510703274379042857277303947345363274868507181668512538458595629098641172167824087919741588434416915857352405245136097910368)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [661562243280065553822855791263733791262584818178640920,83086567334034467470168429595183434778,85080734143412217483360249268320095284,20771623922597571179288045741722704,41523669719628185592875761966261117664087164415891562265346473037883427923,30255560931103988304981,170161143708827887200239732258593557590,9858045602950122435692665875818672450167557263,1904733750486770883555099546798166435304387439368327693798220871394745102633847969,309512165698576534438825124,15543159532540393349774093857166702911064468879008320756682675793047358669492899859654,1116225200966359544567425568921761558219978,85080734143412213646149181190763695308,295012730969963458391592141,19959772941321579456357981559213349,1881891328335020603547405012263,1881891320659878027793502326056,16632813946822213818204567008202027,30505942512520507732438192972647724,295012731510395413407616301,5419517883795533357529853067563462579294499111404647140657,280501045765469331062934872,5419517883795801048149973030781116151972551182884484861332,2535603468218860605868668308898,5709671415985549354707040990286425612628938177,11463263677204340705106874959490401371073170883,44396690504053009264884556329479885449580536522468485610917318,4060585991253355815747913469393,37781201910293204061671,363697688609202251897934285464391663839901621680367514417875570168,37781201910293204061689,2535530923518062800807100435966,2416744296533897946716294499839]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 46439274487689563763635465530909133527015876523288590023422797004255284466063200660696767691374714170101739400099004685630297431915725321355901728193786196047258168745419629021164958976755978560382226730011347732448393576781222784264320548750899179061362600317780355343797844201721781682969848666918702072281266606297999543201025494029066738770953842953292210516784703420375291967427119933720909415818527519241841198471004100811708353326534345809077196950743981018606640760456686189052651252225684111202964487501444070105765850985614556623893916102888357761975203792129295761355248199240772587471992142206389759076380991455288446532332016025407299789879930742920852729829616856498807086040375722439806417896429224322543738081773852016947295706108818812611941632629164141342955423651886411613821504053829929992310946343556666329921426576776411013754517752160211620445070239804825451418422100319451214617473425025447369623181926486366794790029926591412381837238561350218088117234055517471681294728679057567168631139820133452699910585603631824592418411176473616960983892318020980333239409602216394864283146667868477905842171118661363675838224346189053500730352586162447294176447800811344794281283689670317140894086733010969144377234156696238219378145844702185042132189521898769094271181156446266788287299840103439509123308116654541753334215852140695006876307248114630734875848116198737514769931464410416219024075982139053518290735904960014417723159518991090069009811861105826681379160997424504263816647171636502796600286647951964717626088105351655528440093370964400728619848979367827874730712789550222052717177091059667946942651822343164965433583161447773152658441232226048712594484643099943466570327012893334352258420155459711532283712915808786306080782474899770438933876187193851122124172521543272968770063186383134754964321778784258698450243950078234573767614493440373195837964438598444192162402032063462675788950994429937634685255761617690211867345973072230134543085012788204718375864083128529957645272754553710899559787559629923313673807819428181268494118682070398027866298361675548638608426300809091411571478326063593843489465107338121728143446378513731246256498211910762524500372297075425098776312686118014404345491539796504476957207257908477487546196585444961619250066506100851484146199006780988112885568739218464191366484226087961232289927500652151662445805544413730726724429478745975034066994369584037788244585557935371233850973139705992590799595350820683960373561347295022854817287439578312556663235922692019766602581666427369807537192372999399649539635629418250077837623196011402161912098618226379396076023878915570183376102306330671555668947522065933062254986193594638049724138960549829488793981897807913230708913738505704686906676219129230655961082809057936623853171022947776631310090907747224550715453528201087810281209563045846160992403809654517695678212880316100951495033582504476486685)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2030419943907081082101715848706,295006827435278172752596593,280501044774677413041426034,1881891328040485209912439623375,1393932835706833289449406369104089433558768,20770663211000237664692967649857268,4089589554484498248,309521317013296446472277833,229723062540966451398528890,2426592200061886076538619449213,194659046629931421514092415,170161143381970609956831532730727255984,45677368190949369993752153367073519962155180806114,1017747728711448455059180999267810809860903569598631909,1393922861709602211814303167871899021365222,30911660032862813945169569738182633,80757109579377373420146898441962340165585736749034,2367171069615529478855508905963,170156112561909234543367636710230609906,5027031398402903097745885455346787301002990069686993735679]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 4652072815632045579837935240990203074127066576705643368448849628267956764965904599922550492609241385758193717629083895249001103673419997123519608930618606437878173645187342753526018249513794040307802247036598013467308295114314853223597271873381442613236044257015405836148539864380961666351459038386109851809297444924699591673505421184842232900960195941109723814291689618330590275699997786987873534749021509602297095948043587887130645271747914065311308374881352000545978947969572091204596026454349007120961372131837958925770323503333908692147388972347641667333542116881224468085719869596403030949748493752073047534039496918905681221867613395902537187298007711534460503768182495525214169921738920496342782128565487233228165055532521588126028098838722752109197956143095283212901679853184536176713476676487229503597411771014773577027126668249524267238326508144271150921942799744378555035972526190129165954399970361759098876030216209475343466135235738596526159975782619725169132491493785562166176032773919222523952074475674919857100056221031817672602023766563165011090188477117456373034701698792090783443594737132222160606522417444995214650220096212404563632875374973537427523776921754378592637308785869748264038210233125384732840290221492382283036123449466496661361675126431585681557253243582748854124933533995010197193144066284769006619918170968074936472289567146875406210469222223933089472298452779193644829532958653221615546717218112122974479127145554516939402140413555654783128987040403479100670251636874301673392526905102692293655497872773804662310287820665610256471733184542042283502263950601924850830039239859663475389431076271362375665334211704576516246730355258780327535576386752492517305693194320532033043443713837693158963034522778251908596099776386442592192952395916885226318094006174636765978570113053517824548999819263262536116841850889490805456798205044127910337032255164062514639132759163391415091192594611585660042667076896493781637073495982637286265752625722587115917866729961523482536466798321273488087251298863335169594867158726718235195753744931098442232051320552313078884075332086268054466174085610774641147476488270144148377038529237606021396783037721682661888944433406755828244892067912300092818291035191248111606436011053057920745266156704712385673820015987485804255534576463781607670011441303250341420362328718717235915117122309247065129496562576747447295122981839105283279047361035513135947648241714213131330629388298600426338050393237773286665289994529466968657529260069257416443265996590487679884855889211005302954527948869803031170919860427124202915385533192278772443057290698131734704373075618613797341999979264375055193816595286750194647070045434105744950839634344312902010183662421991943533811041393031762976882107114402062040561635659299043182490172039539298883663452017273518242158972042884805024404386623892361669521925015317300085454429910132344587639397788)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [154205701358856307108271455250190454833,2416739460830619488199595675698,1071595659029982371934445538765764140977623374393987150,309503605976980768979308643,84416120135575130884025257987127824574,3773388737842498116879488209087,2416681425305836529936034582784,2535530924109403459470811222285,309513050025372972871340303,114094821648,3733752895034952956850417586450,381782168697245878993182965440528141681068449965795550505236451623,613651293750354374737979559969306018619560964920365427,613651294018044994857942777622878696689644644244312442,613651293750354374737979559969306018619512586140176764,99037871517773590297284867405674107261,613651294062646485255004023905950133234941367256273284,31141022656657273672085,2535603459952683499661376475542,15879459189946867707707193136065737963343073688,3289450851758841770018013302614392963935624646175330969056090937807313,44581063546090599202928606432420206341173349372375,51428147967196712234593779524022543658861702914978525973107168,3289459090530856726933446723727670607818861326099683905739348029395445,231611788776494541273467033245419206675359086876782058334130851368195209318911]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 18661982713822446496791320741549105433558099525203790733316490554356654929329238181969957571833248920492746489365795661690606826148478124181734129546903344331002253914187605138320476947644342805411266510630659505050647395571647171274592787969014754989570454261865448031300838533638453074422124001634257345291598621284522520969894802831514740647229572755621762982161077850276075816708163157177624488578571037363658636313239216424825257503978270520107955219142247447062786584688770118882099474001197246239639949850303794005704441730720999023329767728391924399678364555332926226507378527356271667791892999031452810609634249453567419321361212230389456629690979454744766089953102543216232015669531065028559979536124598370054418130113573105012212341052367384758306868398212103833177203338691586310806937524808648476073841702714295563980085160068348924216665299830994591077785580817086351757561770955946081668126592527396665573456068200659987864372446494858154857699417654646736459583883569219273823663664546756303992063537385185636768320218824525558692191070149802946452488555069707443769743142361916254655558896138486716452817036070300612347246962029958754993263320239709360680824811012847665645206985176752066352878850939144334751219948333273671548452281476536859338201517945819304146114088570580922232782245437713806958537801438908704462256366245050755771573029734174052061111562963350862893687269376578691960806899583683285890370722133909376517219906340134334946138429892937789092372869273456195110445783030232292497627017455851698958017729430222665507850165312971425321104696894929755230914582267111636400011750641554016315472303822822442619485421823721506003329171876461553403912555920336642333760478517875908926125940551683721157443333294059497263804272428242190758414153012293620851882663752388097874399048197230821020937609552663002082981179530509972480534490510721062147708386285367230941367909698547089008930057656426628761341303782850494394453816050514726422497260585302730507389602766121997166119080270137938428830291461234981930546192483986098703199690897093902162483561014952032286552823727866202555638516239323813955808307044813576782565234942500739401070442520327349417873586385511570189778876158731511443606236318100148521894630400788682687178113039991132312437325000233038618823938035545389603459689074029113182395767402815704094893385993560354332564840298046671869134498592934749170311934640174463437767376522364205674554890820448236343352956082568688281555121508093002469737158828272867449687799904780102451614021176715581799569635478433067146113245900523929377344633877163947599318828083283415314396727796006884070382703023328206563254170823207504792174053216496694656496441986057097259154360406382906762284958128253209513899960571830573241179502960125649980416146939594061972602883248377565956645593506904719585028825496482087466)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [309513051142384443018302102,811318243473650769317371824905845346325154,6646319050536147369676808988569894228966822676,49017005099412220117898102602114214356354035881981236835832598,163513380423963068159845985589371523863,696981373615856914605422396938591485219610,74908605194135055510007270504065676101014720008989,3426771580769407234130739909409,696978715322273223973710376501420252353366,309512757039222006694499159,811318243149102535327345917434779437159287,372373503224470152516621231,285340733216375397418685369,19148892462711585267278837415957436,613651294018044994857942777647057508265882199226504128,296214868171344270060180417,303468423089032045108417476,618750894994010146000727468711923547029783477041047817561947558856,2476177510334213595597859083209,41181441215716582087531312857701001581424973665593759017784314,74907668584624757916714059137069280866188239983615]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 528837713535491054539670166334602538261793023300160828990943499123618606149663245042176433567966663955552319375313175090829333705182664428245873049149395078419451099780042222570463692324737588685661122726592459216814556935249403185467142143099249944707814664190694737599119918250286264000443808836068549685042680921878668209011926658344674729332981010829658160402148243578179051475451227483915591600249709688428198893398423870680492835767183121442516568315336502159536686376903597823372038835782744005529909032927332012810242313241188407671000317717874125249683428451053863979489920991865926977691018152224476783279853491865635772901197303843552815251938301050355797855896352618338439808511368480140028025929382700605119742763941293133272429099997657999781093316339031782769723835347308538251048753618045577565096055656744927482603878853938679142716753914607550482962111787885063625621640652733740854806012839223745739823226778835853173840450352442696609510684999089391284214028910823886429558930399541696753558375898914749513549937281875690161885671120564452398006947221784674741591773956678549714778485594365745880796509582963755905892315285749944706876850309595811353488678323674865086459065321322899506040875820439042386023993183487756771697905151924244656676818986902773340321610875660155168082020006515639541926593828645751027803927329638663149088157774867854624332770145963487032070124625128591059521441590570153972905327441658107200533116602173445409691857260888906269361412521382398158283897450847416445723941130504789530564373903400819828217091743452138587984353133090629624602030810775139392283544750503392663052365872805169966462973921287717110790681620626061228546329483266826996536960469959936701648450548510910208676309742014276051222539715451031203786869483484750461712379683235211671688544363218522618298728285201038633258234687330167621592222856692896553860323092630922882214186402964967034940570579036894204998919886457639451233474042674819400828686830726821731105478059673775241334678193514665991854959628701393381925914272451046915549805255166464421130898167427836526163257322805890790710760281539935107713876829910995287725454856321675845994018271267818842101683701304822084624357195197948346362403060824603715189285243173673381913726294667178436306196368467166414031357707971025590295827798807178226278907003585127528490604111179665739486792960319036846930913045688459866587729696158865273166311551681244812946861254067857033586569599786769379095486385783286633163428050570711033597286669849890739692800028682669833629886567547625352870120345057917742052808020352131708083214454041404306197250186179469767929656786984691096415697179036383291003417186752654759224375401808238115841131580586123339900957488085223386707602671212301459097852823628110298801444914211441027687277717240702084357496141026555321188785603420493119691295422605027103842862679084268193317897739321872)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [309513052187263525489169418,11419097751559927119855523390292785217655329871,5395012941380717288401770051640015846348514089746995893425,1393932836194185661943444483160650025817507,9144116844987189393311434387703329595463751141,9144116848976090473800044918401221873598649849,231611788223723473283703339345088747420175474714261133565080562249365011224063]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 288684532056803152824586922864005480612884353043779540730958632907942200266334844412638459725092353823934488068526700147557669232295878840961975209392692021338222270749172070646474123600505796276153617112204864800011763246604382006539834059643311313645608144239654863358360388579356403379235907450058295689136060466583782764597252396551040705351087645833364859802453911829116378013381639805957380719074557770446690291450945101455135817064164510651825738798305094412045617750377256723227070760548837683599296297170888185972620449741186023563589722735370946980057452905876176529171527223261362772667121037433239103568286869098000049345023071309577632213354277746742116299429328788537262639424248639777715394192483504572692118098274200922215808091320160643945512151499246629910024639539973117629846042090351735619052565022498651571368019995953448315798951723584865598104082658809989210426950971753640664984457680986098554530038379427491442482230023542772759870120499959006361628069529605400427442820698406864732589737787031379304833150222686590344500659047022200329263678614505996608571616917752125564804681142733136536749652045299154823510913724246773131699869620875011855232240748025871440104325557062075552630354860434464057501497708654329524175742800976132182592355039203514616930707956298529913744310924214597409756856693299578565801663696365635402812446102080159922035773010161159433768500592699397009975908881266145725078124532039407819876329224139849874509490427871540204064966920400439391207392904617101923106746135861192819807053608330514380070047696780984515168763678631186864053702739061762510728256470940851049097471354934338857907520959619807477606931403434064594979349537631853889994503087600902716507928117829212139462046181117052270844410924167910087857849984678569572600178819054903292117881249622626989952503884627047052786705991962400002007462290964407255357788002197215797642598105167108177061898406307882912869796954001839348027585650595289111688891821500683436162322262775863593769993364935362478405612579714820066911955700687084375706031996426752957580392991617367579035097104564320705719448198100012213256679211586315126842350030822222137971707137147993636820237687990473754717478881670854594992787418377690628139905405540974606950135538634508382081618008456803894672273575197676768908203475190505651660024668685812907954000155489196082544556338053929229175067733358951264052870395668081467012480471942128718343328374284444168168590442242576359618111374514168753569738305305525369055915372047687032747469046323768535455810138097281292362299373185279097954146322078016625373478842376455321598134715046032677263264517809945252198556906827388376881654446951763846012088613960823510938589342661568795789605650640393992716543578720084336262025484115445800235215872046382443498351014933971809387585340918866)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1116225200804100267738212205530183547934270,25151445760793682226557656587097665,930946223467009791203550840447676570447243493361243720,20284747107692889311801239791916636,310729357082812224192435808,4269863279803913826,262367159119801221640935011,262367159119726454313375332,20771217883108949403274488128001637,32912684726662388766311,273247491424369858109920873,30255560946497151096426,41182299583850881455571964765969630547068532860090955124889196,613651293973361826723285791384662020574255688218236528,3773383906862090605970598876785,3451278008698829580900016871508186958090556475940812993524227508196984,9144116844987189393311434092465310642121660064,9144116844987189393311434092465341428447237793,9144116844987189393311434092465337030400726690,9144116844987189393311434092465286452597282467,9144116850305643136709558410281806039838807716,9144116850305805395986387623645197617849095845,9144116850305318538927737469290685290274281126,9144116850305318469592214936932858233350968999,11463699257245950043209170437755266942647588520,9144116848311476475907586981913278551323236009,9144312866239727794855211512130443166912108202,9144312866239727794855211512130491545692329643,11463895297109546367425305736514748476105348780,9144312866239727794855211512130495943738840749,93912185672431008322462079982623237533706044233394,93912185672431008484721356811836600925284054521527,3080829397844285112,2684411491134494395,28041753415712228660924,27156814204506832852669,22138362966560944576190,613664448514013761719554029011525862234123520285923007,613664448514013761719554029011525862450320491924084416,613664448514013761719554029011525567086218340933097153,766322680777749136220452706317076274540141209394796226,37782246789375407642307,36306507351438231459524,37782823236932497725125,36159041238945516771014,37044484954483575248583,454574999821000794426857160,265995560072452302145476297,247858720470340619214149325,9220106825143250018375718076442155766963357055487694526158,413471373839685868417930959,454574999821002981101983440,7650831391295598431273222037381768993747267364550139991761,411053227052551430178756306,9220106825142937780713702910556411496104151910938896684755,9220106825143250018375718076323309896414501735996180059860,411052636774753270959331029,9220106825142937791602738489767165497718775957177469163222,430395450176852902573922007,939942499293713781814385709539515622904682614977648344,297429992097044644074673886,6057036034642998589901521900536738944428665172366386452194,459410703171490512589706979,295012730393408147817813732,295005055845179983930513127,222468621837166408423986920,285340734279229311820650217,309508622806799680625989354,295004169302566346658436843,170157816858807171321363636999657641709,3070244840157482172887079802607,20771623947991064860136509427930865,2416695930350087028163940374258,3050500671640475441447750489843,7552751676680984452835863313075727881984558083003118147316,2297882708473485950775833810677,3763492480381300652287548380918,25151445780136495286348530270590711,3367377055251668440787756963576,418320949718212758110820089,3050435385071423718998961739514,1267796895158452968055236777723,6032516114394072383926365798268035219259332392143106627324,2248328834404449144540293814013,3050406367162404153156858861310,6032516112931277178150037077016786760361218127232064476927,3050580461334937879327292577536,613651293750354374737979767943232618113036606627436289,19148892549756606345514295965275906,9411969097029155306791018624079619,10385851615278727452317024485562116,337358366610834644946207381103552141577040066056292696337050162949,85080409585209414523171599816181044998,620396400532191357017900490220922287036047333323548584147208165127,85080409565404791746280773473163499272,526602640740362683961213025081419755817626442192090644172566746889,16949600934236530676075526579168256189679982346,5575850609245694561698136528190170769770600203,130810016938762299940862360377928271721956987852556,85080896432363334994287215801495639821,112546599326177628046681643148717228979767884732174,7307303946921127678039929751021711137560342171572425938704,1116225199587007133875005053124115228972818,1116225199587007133875005053106523042928404,9144116835016762440704041395192784941180966678,17039108837282381347396556389648739557519087383,16632823841877833808703109064316701,285336748269306508534404896,41181441236674150994366524558962650753737221278711733585631020,870825558234925,60212190480347674466094,4199240119621819168552352569135,4238854200878951337349124544304,4278468282136083506145896519473,4209150892753042071183292913459,111410468660,4149729768505872310988493051702,116242306871,855432395446072,890616767534906,899412860557116,60358935634250901378878,74908605221357644863682347581135608660162088195904,31878135707108065433410,28041825482103433353027,27155408843908717107012,26270433493932590257989,613661890886066760883702159979508664976720873474938695,18595290918178687571784,418307077136165380696135497,280504144097781209816553293,9220106825143116213905856120580245597977769655086447777615,459410703171490503998756688,372364058473490014717531986,461828554846748568495019859,459410555597559907776649045,413466503827186209398773591,54446601038713679307519575409225003126750360262488,90256870222030900844462419689463040398658924107609,7724391177258097891120926959615178745988329673812410816347,613651294018045001505299740765563711876932917281904477,736391125505623460511781948138268929441971149193500511,3653849544369295039602567114847693426358351102797539006304,10385831767129455318485248510678882,7059120419886824217007519836198756,41181441236674150905152652734445358450938208333766141104019302,10385851615278727452303823903479656,10385851575384175405040860400637802,10385831779219156290539107523155820,15334650573902816555840999462164334,1137473942841634144379293232030754869050302023871682416,811318243473601251719489758502988584605553,76334584133702999332906353924553541604735981068345560582248306,10883994202337850332229760647891538359445280628,139582550481950869879701424514899971677279327541110,2476177510334213595613159970726,430396040382586855653431210,28272869447259606281742238360843402682560704569410282908936703854766905300,51427044534497828412911911688522337452687079377962467349813237,51427044447688283972836636837849777356819029650914183584995327]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 577142499820620452921123693656992669134432129213088515272503250650049527557834721090935015602080148897172149303692282639147439058774015999138403767974234315043219184817107733445091315140565851159325450539059844265268361820377222841786110776235473066533440085165911544608751590799377277471877568520951698302109164204334401922110638473751603930499090053239730808364876639554277421978004284409097125892299844773244736038495894628305731785190492152442545728854036483062448159609026311585680400997100652536879212446629302523686423242842520789797449142145373517923980133222668109601667557651510530475075305367245009606900305587492200786133961243305759371251096136298940562812498590979331559018311618420501041188322063739568519909736582428645826033502794599774600939593684549045052947968428382211459237802804939318147931358874227979571177708666245266030508716634493056188648746841291324618686330309606466879286423836970319178317860989938760757738170187597475237675694566645821506540690830376830998589553337830802531053082304120869168118792693539132769693840223199010316841847834731286311945827892342987786168794043065951701365424680009993963934902537723260943629566919257477999900657080350774776235335741333857513604780920932714241101710677181943394463688827942590064701381005607071333127838250812597127912129279952886507450968420158619088768223624919298129634789520475574815416799071031468104566353337780405602278159768905195543910232063776683822973050327888666767870529813582875971639458791418417714228257807286965959983688051235530307478932303973879702506736872275662600281216319386219868693364749509309866280084127037088831828429320603195597226290275811174329916261495682292185474608784862225009260168447137540035734904146162382388622432582332917658109399958004329895698965760834894811272878259345737673707467357928265347614165283683622825220418684512168018303915575561568100327617965355117883716903252980596851677794599214756701765605642437711819255193108049993272320346706133126980514960488936256189784327842592730930726536775767668267083387255091585243853166147751329507014051145477847904585751050647035172396828262473107356550756623920142583328240013555620690551075140900848593758055448053958938517587966557958082336469193599065534314945094457054924046405656193004992667194548694140433285225445324850366028153201931274077990749346008024132442634697613681731230638002809288484607564544414135155203059395767941919765725126513338131010454311020729811757914008243220695682665102984246314827629336050923688646378307410117833482757654948980700440105903075359033762058070830932870749824611229088961088905720844133538121184935517595484371307984916562000448567864252601702080751125497699008234717849616718031189674491080131235364281425841046148650375439096619042553630606872067618452643208978823434294108688746191763263219000314209823554188137137779690380933588648704004871742957696233959810511651414070369543668641153053766175227680832044616672207287279364712551873241282708299067135216564602002864437031888324775814386490754483423448869479978246775247995099626581326941767336904557718526099281697422559816302004504473639426536613298126942713627715766126616626141240066248880392349408059971947914850196631239448895276891483068643143401299117490861306992426224155399351266349993194537348150849148260236369955898237069473903996284457475935135636657064243772018527409510512144184082533525791354749172635354052543835108263075706815951549203386483808769)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3387266303131188287137970444310,613651294017963317120347037667734342689366539831793771,5027136174918702987729613215340585740462786284041498712180,2416732204176486666456368568570,9144116835016762440706459394387919405079910756,411066804468685826800900457,2416744297419720054783005579626,921966757407303178822349465711115979195101074951035245,61872141735367701634356730454879955439554133555500855891777903,9144116835016762440706459394441962600608356730,921966757407248723674107400835467579748290289390639509,613651293081250348353677847426758343561266002664544682,51428000892537101494860431466187600065378261032617386601011645,7552751676681118257307054497032464215943539708662094027236,345594184880687348372206654638399946420041322494796936298458702913255548836334,9318186539758399214683884965880132213561752608622496242165,41965381475951964386028804754110160006701368940507295337259646093997431295]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 72242234032713468433005943500628844923894341763182843239602870180092574238613125274343370849665142859246576729146707225211167041911655945385081948986619491543041791419867376301019807955170411124754475392092859801424873815123813632301179912048767490517433238288929071392879289493713636087853167569947168306324566382729812587502742153669622732182358488332657317551176787040805958625486997672180039800072650870564728519026129297414330265893663407368931610485279396968452994244006821196458628493950108416766180597590797187065836577743499622151304420744487584433895334664610419970757835237358977820665036912835244361618832530735093473923585269211240999398573692940678471599381459414166999117622206589264019644853943137703893270360659493656951660893856398416702208280953663353172897519940401079156910830017750464179071986799883638519466242055289551520385955711233651877758582668117995655393674895796019025883775315892757107590245587360910722187473054254613143100653807793132923387619153952342510501805751949496276523596417440500993479754062796397012399180533543450532147444063187832393420380734268965538862930392900333429253189731475492864782721401236313405515622196973294714596604161571964592277059511712790759981030392192802784648480170743150791996040980195655511050927053189586138224351672862396882212059353506751411661745918534913944503150580222374883617909566868651381028215400030864579296918082223887074876179541996693956422821919556983356844308179397118019658893597709398770171850850313806451104384677573170912502992347001158246099416410364020380835350975545640001608314264315974720119302562941112067491630374675052279632826575607082925563263630674680354984286405540135883542381586572267863469122813021588561442348536606244341557355787960021530998844414322983711337497385347773032383836674453672268962381530687104402904691637673295900258215600669813850756763374254755086381560301460849115222507901733878196328422377381752734585136346140415974774172538291553555608006481157637108059171731688862587731473198809391351596100226255120237509903953922100605475895807032514744357846010549449424531706363813974499901930077888201842146478277011491227545805438351311718064471796264133645850035692070706691645968350378500928947251601051211635846133134228738760189682852662471597328686975720180283607942798850368938348009516539938590560870582262851915954693127591367390253373806745556370498913375801759191203963052655118072790625716066830888107013113827924732176653072568445136105330148363093645325234069028714152378757719684187384902658849114939108479515549168070798181551351394935684799559132777940379988985404495388808024005201484431511709448339622619682026663650506205544442940386220466704458732539447013035303243390601620940082539928599154748275714462728203785854154998297427459327612360331558842649499743101567285607994175013527900145393078520198793614646017530545324697806511582)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [7552751676680181544338287665325446418160328303711296838178,2416732204176486666454756121159,1140481351538145740030682645361366135895017697120508552,1116225199587007133875300218993115287837433,290176584987527429410315002,9144116835016762440730638206108309531801869051,93545248906012803527476535753236609312154599742225,166173297293813483037523524167744805655,1285056436890524342526178921640330695990047,84416119838469518061333089045850282785,295009779274642124652567405,46606500201751243583910738800056002572424312031892750377868162,613651294017963323102197765036899867982361249415355272,93545248906012803527476535753236609294562413697932,27585315141253940271372237661690765,5027031400595155542853204091182283718954279280364481338328,43392354226393332595175829697302572551817992191399618400934890,421295772904543658104818370488563714173337244000375410221315447800,1823240551073527330021453834295401060822268423766688664428169631247228926478670847]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1484780741295801129233525538368062236036328450352932636011931210366455101593606425555694896019537460403468193676781740495038082645378214618825137439424132892641425995009023617875388650763453755558731133866817390604293895971272654805133364318612567928425378381608388368683296389868476525934710798123115554051764385312152391659095530884637267139783612316602058471061017020669901725358309443858749327177972936702596623316525238643637368546150554007796118470186319645942205663375918859426593074028258700748817020615839741293600297328009232669342939571823374654423814894310357532741654816150977205180315995876214507430689774281183188575288989791617052493828929575069901321661853133792989057508418417835557084869255389276215008576183166693372508894385482690119945143990975516368546682923301992519973087182560637220681333596349411379782916086774134857681409561973712365450055103516432761394361798153732527715289373689608828627690688168317135880308360908030379853700333858850719404468198073738279665306764648420619504487154306979811268867312542540304562588752771619530513357674262324091920641168531464058309457008504901149020227416923019149856803721315619470691734913765863438522108767217723317768800716607078489581561254416509695980647320962512618451477916221287757029782846589164167830209242443997889094185372622481465918103598898994782460328514092843792438789154096220899135337372510953337047992778398349564293721374380086352643208129522472956930135423407054577789902689758240511428740552696633900183085236594017702773336066617802021026193905807550485387774358410893210163915162157270313906525460451005220960532653515067190768516898871093715252209565827506984270524941956767892524458287608849328104329010793285852317011093270928544143549833567038293738249591612067098862292905935928561806060388652192694905068240053630370259979674927563266532644980055313987046682630108381727494983506989400606115850086857037715850963663893210348871299516388760566631609527283278788632856218775212785451835324056518758738267378871851614217631322620515647299789302757673022530008298090218852480314448127965351849574545055377079958199351367961560702127055734274904072812235548286785427856826726247867062468006441904698565987015365577149236361714601807656752220990468644913943910289586489983525390422257872713674051760850598401966699349918911986944056472622498354629590142154150302079606447029077602748901626685240047240629931256648603715806231961718696166966026527057228134671093492574677935259277705539383157786200927772484502566855624247639096398655406226393728285767761951780319621965282692284910466052107505391511061617303870544298085855329091783214664245259144098481491917842087655930188704124861267587807252337184971956494924808245928122725190947229623194617144091995790693088401767944792021726404497290959598954682872236251976399909678704629309546127326799249)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [730414682432982186447418009553076159229503979966618689,287754600791243497167215688,694486950559968352243390991362009085778044386121014363,9144116862267153338515340735452808184968698999,5542117532546684447926506338622600602123382846690635472014,9144193086846571624516072404268679961328409757,811314255221706436533286180672138687110317,696981374102783328121069743014836098227381,43593221481921687250066911654661549542278097112087531241790654,33507749037381269220240975587794111,9144116848974873380666182006414708994862931352,3109912123005168592740819754411,5983539119558870549248171298106944644247409874918441934254,613651294062679152362228433998442617107158635201355186,730414678998536768080819000676699746796266520883158473,5027031400961467616157357182042611085310002524828449299945,74908605226802162734417362996549548333675827879404,25075394148667387186698955336702861561548579342908395608807801992234538209851305025023]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 2663178180976580820605709652091666097686666636191127603845965612563829972044752291234919540200448933096120460685146059472600339402855197803212305828989930474822081219967630643004129830942055934409302243282692511490612236523340362717683889177700667583691420425559273456931080405964084735991061939316989643849823679770278724776718880541962233201287705062571115336675668268048116496099811295326438576816724741625540879100267496661106579015636771155775983155709622253728903574976045652107499452955087387517305816444732272071142620566214529637818806635144564048919009746899186987189773005448400262076528742772514500233140690804365238766240734997372430221260741656042452280856010702040052834056362303683297228540564908679295586399411109493678282808859885183318046951765135221037180769696054802336834212416703554297122528218639027928354402841258125181287715175067569768252776370393305867130290650348964163807367708189771968496394286528918402375629538394586056181082090733102685049475509792381403157889175936110560886486779349539660488285888756066488949977339145469997903009159578534761666570817506517764471044551991602644208277415245297703201544584005325856775433952737178386823430095851967582486978760551545317986484036555410768244975145792807760366232494892062263069136089192581834483456637194343490821931026827664604666063231756576127465890785204864893098821672803443623628234510120318939853622223571769679150836823900021614696786660124696399527501004724886630786010362838871576472023014126786576694651988724261803203827514318642868633363458354090580836491637490908374583916838735251289820585453974515625126757864741579976227117038798139304715939908991982357020762159840398796263890584425751598101528945476343388097246112438061413353771401930648253601328104607555149784039276992984351783585928599439053344060457988020175552854056197911389411632837526670074073089137711329390370452762656766306254689776081218723538797316064783536036630367889461260814482915549601124513025841072098132571051395940318544703565281595506132429321671894791107002111195870111789663587504600180087729744311475719441023204952367148542794707571729645102746816480066242901409803998642079686515032151911221431196607097347791564630286936166270387144932239345278859341046683220613583018261588038147464800006271657274129271477150437773566438915471331800143816144575331141770662307493343965172808394523879381916020498290757417012387060692720990284959853861892385250920729879264203468240616936405421350780487729408032425444254175898080472938509923360658728809769802950797680279974236808782081699929359597058374539389365296962740898704016878227304449975215985624547217589377334646980043891657819443157117099791976790428768404685456075406790752374374970955082778140375084390017817778953208715781434782955440978593421715284395557263331310424161122295799219024)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [642530211922093231887379575965829861137978,295012731618618142563163774,2436495720376169118737812446889,309521316328595360207101703,33507749037381269130138197520113422,136257958933960831771887233763808042951,41182324016964144729413619538268615297986895430557071464914904,28272842538327799503209299480984851860857852626570033028090415568800112607,5027031400596003003837855479251940274106306505426921644005,357115671262718675292357644562727583183965690909300182612901289970,309519249212351205114011640,4248750463800889492696113766393,34677824920999709435785007556020325781124178602879768466329420493034020863]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1170202780041970515555301631699863079436785741322865907396358776713841912632650737936833219104686646565387390190180419119348668551966193039042098269778720215240388599317348706064111810893483799279944499657348739473947506636363156523883692307251526019171763663109632688906175397407941233781015731921651874474821494217916560475330206104558757477289291576507834318868277191485701967126084347169383625040974027726417532945466241506210324156353694091392106217962646202720842657690741614381748100963607070990398595191078784574752988722840827191873180266901544304382580666248053918153781560082593064110092956786198343480638322660417582097443832418762677315832973220276769229274179566706182204313775054874286794320042122083261134988020483639072882954276998553563798587202239658919884395369091729551608096558407923027827815075129080270767171260917395482860372150631478445979860530647610441447754308696102734904583980146558378499289164449925141665133814836002101884618010414150177147305367146380994461861614662779279339019343987043997733862379341682364728368819555418340531503752441918000891920946276557532179788918324938113734043399300422272510935620702350309300031377301404902255948601289618230248459034113205772316839286768829119335835345627723944033788880715211421704567013357515808886512761676833005205632564579614204025883895112103090118141862477999992683278538588768965157562174211399203713901057161853126672195996459391253150249960569227024298233028464853862461674869390778788104126485497341972721952020281079164375192813299997221691533530810937717565817620076134606428179289045688827108836896043537515856740456601480635651826528317570540062885898135948635273241773484654594552247022413367980714277526476650097207394225039259896403177046643221166572982317551268377030209639241927770939759741211936785775311150640866326752235121075005793778124235783287515229758584317514360590255778090576454380683052291515625982965924079158356287700021280051870062289216302167536118550879823054746250362956752916457798246716634328348286673399720107856028059355317082491959510180007489057672632500131038217804314023205809882726818071962426892333307949706853752712966897072752824002758676810747837103374842520882085930810854266692495029663113678659384894870775206582152636447510513543709307889576583067175325055326035405426241912829135660514283538758964640247370661187849069939600624563583414272680408010341872322204227042862083581037442133187022096756054766966590984764093759206302943238293709712972004292044476178693399212185758647225497067102123941962846248897535277369710820916516412172111368378290447098000619917431411845304300499038126679610256228593478559480646970501657484565753020073976013179655824480348590650461694396888967240749112880483055351832912950751317674484529034228931354273303258029778056)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3451228643561104507904940011970660521287432572568557785263670052184139,2535454752336935986158445944913,7552751676681029054326260374322009744495445918873065283837,613664448514046428827508645494055242224127493612167586,204710522983212065327464264934603612579,5027031400596003085515593805218097331097576928851281240508,41182299497035490830590395408385141000005416796934542524867014,253892933046530587659153431943856251335,62073008990904095217406162083911672335244154092704809888965076,41181441233680995105851384504434598130703966609389440608428514,22640208577772119304792783955292511330223616202848879394508913795075596799]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1715495474497963933657559300362627810693383634597268762563167324442767310806043017853271231309369172176718455612152317936479678871967329891294847819637555185565066771726884648318843271210826255158685472167488133499415265676939330523487279402713652305136650395893570571318106208910283747714048588127343533680350959575754071575313268160015130924184629721646872599154622475122614394176899101417817189567588237488184387128004291064540020983028715638811768157680280689621715014317807459962110510272019684184729110374839269162445512859734872365407132285933672636360180871446090587393900923773492158996103458467267145208810504438687510622003297533727284951633502328765889205951561485073009524124229155010666340781950791383031441831636187883326333334427366279602678847877107179482359258205385858873226741856633241175786644495458343346984585213918746957175409982823204663691672696933146408084153444961273520007191053830875485783876077480128730354510248731796423550390852344214628939546435464109692545647254815274961607662787584570503359560540804111321500518888216924289009706099562561626837684681163584339222800954627848678053606988132000971576731574266698281571994891859242337864235531886127120906783507869818365827801175988008189451549403713729141728793782861244529954217112224399836252756617332290456040661887891714801755732853549320339813530696123791289220047179264180876351779491304397137784067529408431913171772419688219313148961978824049201277418240846789508509949877780186355347471333887984759720943767398038778747093320499376161928594720055144598844503669248233603499702751398409194742620564856978695359745029214777155584657263978521980641235890897587172365683446835587391150535020611883147065238122214730105480458939091852250911884227009019649195844611456786276229973271869810744604567129213942383567783799520088123819160855174480898516088927685264497033192360513694942191176941535074925206280095186050657609459018820181532370313989620486323975521702594102591386258079826015682748880629055515346936495729253817650697053033190786639986960127848119439536140956235882826861604278066327005288391491370661338277573549358859738209452811940693267516983261210161113000223146581999270494161686169754163511075111560812268747706098850122928460182149839312257424352938355107046070461721201288173192392850313185124387124363987996729807189267624186964633245934690215212448663359444496857853115872559728170707522594318512326616365298767110711203647627986534113352725425932510743315713695477629017294568005733241389441163556881698099618323550734836878390855984551464295159426773685538252115320402034765476789048296225276313591103992867787613194897727433645590942394450053560290057132303771521313040437032932004174584424465745971137182542999651782252166608073040704153574668365492162566417105567934970675877708899293068860186142678294643260)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [74908605226802163464623750614560666879054431839075,613651294018045002834527736550482979558169667393479527,10618087030104005717689111415827050538953965968881645577066,287759176592580082392261483,287759174430843465161401196,337358366586326685259566044117225041439451432043379655018606945151,158196144160014687307482380196549190545,628659276348089943111073917519411120024294121621035831185353139116,613651294018066772929425717682121467863476916924113892,182566099571367946927137771,19148783591694616465530216902976493,1862077026182183209119203615726,41181441236676342711571959071034520229814036862342544510346231,960894220632816824947589490987667478516974774995837951]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 3870397025710823935356888748576047259245580878558726097278021474734909886235352654165222277967710378645614154443711166496893177290227957942143346097797794037553806570584543379540330455266280187110196638892849583662943890559260181972147785161468579094941975037942300813920242720795123000267115134730190998460382252706437721546291816022113000548612326484973932395619650334262128667446166742887700850137220976219074362186161018570864013435935475361768350560416096248339920361627668032266980084965674631759639902301758170483862670224765323902636375392723842739438214207502737997836827131113141903045867361902612835559933945998557152419659648956661989204165073091887567500289111760723743368835211887545801085407658225291644696619590341755632369129056024063749805100794455124650391129800107548174868262339413955480963264088903230208463200888443000635676825598313799602918617566263411054956380713210048281764054677338120645641498521698665686477027339069388717945668963406768788974652996600268447803682221878760127146782397421169487706414196419296524732138636806697469298116303024172834412500470749888414010305118570477835167730348741387656331961681232037438992770252041163982191243334040970434941554311141164729079209077856643194561550833038026602135888334505460331188446019674750508378296001094983498410063444122456883952470672540528952154571015568647981103971443503846382665482975117765426458128656626430708816653422230298107745174879033184793225251546370011182867692682717211548654697692781720633128256619889354677078928081397638514843725741158736371902429974335809279984615562034645720008124537722595635991375870808808065150428213994867259944868696499327442691536330157462066806713638990408365757354786739305754931447343952787700634323885653873949786667714354364827738050760261536777554243046580521545651215824382289195039029185954871407149485056795570559291506198735740601307015583137140026057925788715209248009502413527652540526450243066062599171117904640358034334314327467862826544562795920608781971492658202191793411940001753505838831850754858603148448038841463624282602838202889641046802617638754513733084573148222965558403001568596657918393422143250037544769954945004935595342849068565592454664631543954435641539367999942197792485379483865596692514562069547381270204742263641677602258894485556626760880424866911436944348695875819151381327695362733806901339219911867613743690674889864619393472668592829264187054443852273537746160545801846812325725185235968043063393626631142663338935579179177391722563326941174423811177322775194543080589828905582328386565464275815587612748592928514280785872832851026764992597056736282505723626664177754876728697029656513787101154148436955587032199454315955837599655420197803591906199669717359596465311923999148404895144164591811252622177943086942227299387636423265721720904310717515657)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [33588878675793662202545141379064850,2535603467922793871795249636490,37781165881482762675341,9144116848974873380666181711140703025943733604,2763639739276055503088394662233304968606702071321332032680961493624180,41181441236675612629797435622669793551128107343269412096370063,163514516238900872653389720038103377353,613651294062564807517408264135301784343447933123749365,4305931671859750390,309521315283623898626024958,33502890555191453279743]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1092295888409059434569746555556887687610595149818433620740587895095829618945805115021968848909572589208470313190123024875044716372669627812598605683750370189900807462185895058116390949094141919214348395144853386411468543599255878590725581969378371233213724421728793666878556736990880442504892039441626300596227845701062743916890403416691158298850461263428027280721157516147205795963461776250515637753021649947260627867505124178629029557509522076495874270721588234880279557806823266948925088428572624059988423662597151442086444637770126394122273727914274402642258774926547609080182557174900981825407149753518603075657105328207229284335561594606541517243606580716915238044581082326046550980093465543847948446500639430185020848758105741234626204667895823440547744175422455037947941096668596302300947512997423711315357816893673869735401440345163384175555751614649341181283182108962106805849427600158727964517223745409097378331466854733875846492146321702405484085100039766918769899182741267155225684463449676175165636570873842766966777909074976294949934348392734641113968541532743138186548364200271855342582624405732079834736561197500131870558651262985428367279634716494319072675546305704872859108952447915561822217173613924552014255608524976867315090412800505032824855427066566564953257683743992526487424507986469869972473612906048136367501735693829196745477257797252219546387457168926563230486190433220061908072282202122800856024004342893491930808070085418768878218023112386986030722110866374889894190163943265067384233420541694866357757272157165688819198533355121769288181255138477252008494532212990629394718940551406494447257576333183748937516179475074048937385818950116280958930004037585447035387319274638811792126844535782478956211301109921128991090270443112266221283720238643597844297658432129709378301137990922340695784462538091844985913301688032192323464275188107096580428586927019283799968814458297605196043080329680701855363795266147649420727744509634386804044273955610572098832963788131734369108584081370347698513525812577456907189074366962932055977467318312573718571160824349568391429683105114838879428384355091188369254298751423245751251723028500611617802320399850324394791790709170131613003517800868392654639564779422269706033895665907981840076516225313195352114720614521779462461856190036549701005962781895739580491243587206235950995270948648353221000578588617159540698002662194653380481644720262348055153461589844799138870682711288500520617810866160429380029244917914044527534183772638510940668134660457707500676430197292933181920651147779551501516312939003860141810605575029694375133697327318158195862709092081244206862127286148216930074500366116301015825303953659453198256846374437088966668763975181066104812216471565888366855861771786621179898240378871448690487353841481237685964911618893913)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2436553755899456908317124453889,6277850114116489151290537564024692189205364623703249184263,20771663611648464424212892707153419,114737022647321530882380463260257170305751194723875,74908605112457317914247499855716784607580587484710,2476167837894927300203686225612,2436561009454086264556117321433,2436561009452933263878083339994,124238523200061996398178363592808294515416804976372,74908605215913126992947329746836849933287399810902,2535603468217941781359764334425,74908605112457317914247503482937109424425216698296,736391125505520000714127042883231467824668911634147318,25804176531721323567215246732807830518688952374375671333645329970796323701123135531007]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 604854637321564915703728456961115894480356312269151664996647547169835738644042186511387219581125840632679965172404235840468203940028970875036794443147599209118339575422578426246918225821247135235112871849832619085554854709120765437981903605016407681096811849710623140821019494378985989844773284371428585932452972113244562166460120428308255960837486633755308678765810265265026494400875406738302178482926233101012776283429109947617938943795085364370136418009677175465206554700005702211133831795948121487916967436675361579514230754672609315012729121509148465146413222371666850616715694163754401328860064284206969873778057270690706314841209533905995266788125121756720400129258452096050145962112870226603324371217411740431590364962055536754646781373706002380569994169674231021701746159303844437120330167607875611925000539375844288313322037028081203060043673538219980213389498103615671939442818649008967771951961310418850842375967581025628559027861931456684960292585197735355842377223656135771074455595985220375514416221371551395352086881941154448279711454532035279961553313867177137883663871863825215210981213344975963056631629984321232187654576208582969005196926145651769472135967225328757461989424582515215514451235764329829205522382201767051715157342459175097585022459737394809797464874503253127670870578237426437624671264363152877744857035540286485298179024548591455402690895956786030209446596838470521453736011351410870150674286637509194374556220264662054284853710106396513310498211891765783188662190424648056979551528357672676845417307612807231776828056169281100061832757511790815559948376093539495274487028637896483846638265663782500529575353628155150579554613346482966048296212695062731947642524459558745869247445407436664605776402823628935497695815795673261039619522760345951418101578504163959825552800527278742378525524919838764702498857449747203302412203038628769898092017794271767402823018826860889556372174641577585735581112564487489331929801494025659315940355039026447626344735934213939105984928773200214299747157623419787492176660496647176160477517975356056424722950116573547687226161783689032355540990934569020555479540479952604958359186228953090642820686681907748200964557581758306221778521286506490085949705879951126281268842766852901444111234913012545061444722890819794546286252233209738456350140539542358702202470889357464017655126266273458617311139104270281585252059746681342980243597062461167110934781257272714399647320051292843277226588756579436373082619102712471806735495575296850876640803773113516219825558960045324372286657680195615093494652946157235963021850892214110522509245098828951525332238372904412541881104422677926012908391454114707273012732747069072020825192962724284903630845734735571595609878606782629057596702393733165939607235441284631778642811603801760156601368113258493)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [170161142599512709235038012847466801178,921966757407352179483186080849854852712567819983579266,14006229272341383121496802403646021176999373073,61872534221854921275581996747628127384546670998276918037375280,14005984209876818340018306080240259746895948139,1116225199587007133875004945011335893019091,3545749223199817133236352674260,9220106825143116213905856120580244385362493082149432650197,309521315283769035771767255,20771217808141822606273187987352025,3426887637205386403963260463578,22827878825142805693193654085231600765091123305477252702020079091900943532129191389674,411425557702316602493416019905313004870527243131123236712217504242,41181441236674150905152652734445358450938946167500292467124727,20771663506455682767034725893990911]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1403647929088230997221845829424409315042002178963313547814593316693970081104082669384267694318348791171099326183821634432248337366152450630718771798973695296988960533355991436845378437180350777852688184252264982950660132863171906333521681456539947762589870541134061595847638315448141233559394948965737860115771627833752971574214580433011383693541297342038714175213906559002722272668281662363037505358710827455367685871848378075730482687635573868688574306360558754050571663947376724243797225349348196915449720988099064027490659690233731884030873409900839143714943866526952220366276539362504742550768047456041342565556570123631437304307779024464004185720749976482112276607898101221625043628926592597141095103738393422856455415192293522109060293426599737906817310825212924369705984508627638632389408868934221459382032226123879929790755076169845123696115806169661485690338249768733790113566223561298415362000698561794562769486524789732169618656748393055322590918217093338653192141186312472204261346939042636242735839076044958255657172279377787931894274957149054365551935596187631681020560746478230977626959824585877286319086165350014576521746977231266313812936095804174918842998894418781769727706259477994411883749001564642045472314941167683317440423011454681283339059461418241840562065521926693086891507501043939357718702784869228416519203201937142178413449472417874233029965571937488049210246599782017554981380138298913638145143378377250958235973063077754938849981189247543493771973545162636873814069991077223938834278786819539705287465950485076111422098024897779782231380877472889246541052457095095761848956084402965478166352116861489939413566642153691677232211839284984383342621471163447623997083007312209838999455286269355181954068945554575235701256279355609003267072468821636394897918250419556606535117824031438350381797038860453793934161620887616656566024068857301326465713064346119539038815583400837607457782549891532640662522232255036389841781451033414990729297795345454309613142897087998332123860750348506982532437309358467104791613895778417966334602466755652133177994486510827841341620934396072784882457196649518437583524067884278454051559723892855592290846192574291745676224849623384084775509016559704557195681846950848732707447415312665563970093541184048005278863665451500543772589589620658191758521422845026993265694888651947366075056710885944233456970914043548321028560970357753781354429391051934415149518836205140727030689737662558213782396657416237010946280737974782687826684573405675221005466523960877112970160059330494909050269662820786017255436924981197378320940056501235424596142959282759949716291248784189222982541200374214594079041304628049830290233953789133598815825304354445580187267061553188300464452390593922473585951530910551897140176081961085734472849693075343396037642654193789455881326163262036978261694045)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [51428148012106101126174553783938779959915963247449489441483264,74908605210477914935256165789290403298127440177746,11463846304426917838814874869052628059326540372,1236219934611221810150358181034235354762361511324445451,10385851574174659253587075501320981,6302235315334552948886643322659928429681735752706020928397,2436561009452933263874862115765,49016637498051493400315537963408421947956446490330374846999478,694486950560066366858561163706750917929785451267156963,2979411465086732021006463580036111190010860868467479383361302398168039,388380256969038308040429259998882424284879112609177712157803867132,309519841237596615543712766,5027031400961467670606523573380117568774290054661895285759]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 129079611062924066020533975190505337725046660761378178201272585607241450083917678335858742086195163050686835216219405843051187970594863959760385574133589656761898702743471510669123133278642406107322274731813968637468671181355897068191933589651704092532827106530591208308766311839954107639528252549643800621340016981651801865800938522667687964859434050753533832830387960782285492065171836976288481306650142871890885045625974244155451346311677055266800763315675190681409863916743822413361565348334048130026737235129916527360398523213613739249640670623482316358951461399041934008333051918411267138701484752090932308862256901803401929502136669959607360960527898275063422520489727226511934363799333460072704909295944792070852046253182377372239567108807566152696460078233459603441086211805296112608863702482245676500555605595078563430983352900051055603944616331312799835888857477045755721898649396868253031660174513077867172426525559267011336207943199962197869596809472707366704324100591435990203196140044859971741175349904587526753598429355122286745709596611774480199948846556373253774296445783930179951515882149840741373039503832809213508934323641452064870909736973404811571495093252430114265207900931872017563661379417924746683209901385191084287567461669163456330806130585588997278976362980822840764139934499958483424611423441528028278546537350810938997369126080590189832043309835580350662631737677567271199786629279929639578556400133237939617006284317910905724351139867918179858084554336923138053235144021685012651144905826411451421035555051097894898885288884467341853350979345732910936563936128201351582928149451255899320594096424139855369980739572772311371670042098798952786195125072666602375265951049614408464199016415181655767364583274371433429077480582459685536797649941545223425633704877328818156811990432665065772945012336338708776341563569560759383635487698573917234826979530058048554060245953914017615292859325605795919991868193770090653395566330229533056894482235059802773030553190494954208203391105791083317153189415355975991141979073810998220199966509452724495814072515270266324872870995405867320366204654799850906263394604958667916228321218378945777460429613511876901026588524534466235686459816880866261759377869018984297657089709461237611329329067592811799755841503242461645008383379087189349299856040925930377520865243576715702992121199396867314492722373657430115005561217461139228349250004101086350099677721028790622362937439655392908104347860236591561365331092914028824111819356267477852106242942496635635073315824777922459878620140322300312290137994731427572274060852148517630699975570135631743899801406482448233896329239771443418988582915252207798241335972398281420614614679662840985302551294171343051954375514506958381604259750307393898548377488474147912400840280196716221928854058881802791113125302968750181559326894695229260)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [74908605232260638716092338134280312824214944935021,85080896402682999115912317731725733041,9144116846982167350484256502327738318642408773,337366401815995395907802882568608954706402103129103546011515252102,5787316813603480564240267262823351113759594834949802225140,3080829423617568245,6130595814757439668512536996904992565005937338709869260287]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1425959520427010176885623520114017507664889116026126538914382641514951612856689409028486596688680224333683085161570045895989228153334267113005737323898833655781404124759406516474343710663530300188327407496993844556947819048969749255674959633928529272701351967924538529530533759761135305430295305362842010202679913113306997664935845306051348795200364314079527606683946291262892677788953359232432688982189894216051124381525499694911301656006648517265098429333535872425847887777975842694373524743958649678651685897288383578958590118532294210234502666303304285805078262353742439233075226000887470421249731096427802520749170404230892489335620517631432418755669159327745818954729984381582287978628959244943644196066179547551617154490028609333982321788997687335729707960524753382662882732242440420898572937050139831059614991355886135488474293424022748958409079571745863801908502509231903796347837083233657282476758088840618438561812726664494829949875821574880569142563744808639214964308318500174447153035944599165646600872797449375625499621460510555984742663932900141157432344319377594464540293882682225887502844212050202435448181148085444158736844398012160479996293069938089342999957341424788439207559099214680618255815939173490759915193791657502556437392682444546677456336738303945345031881013325251148925479006370104235255563890224762298472053170855420697949191072315250155271691079746061063013206802149294188413732099764391238842451413268419321782189133063584557783213638391106816149925186953231567029481851151151412992765698778588702426486394777382976244068132542076387149691585317820134610683457635473268982567185305602104293245379977053809744950026216078798411976292840903319786492194981045373299612947241092457237489513677307617758466181973973635954796649279121026860757324874603783333150397454932675983067099754372446359807297252416711789987247013213916611356579185710776243135184790722276459731906666910703017930225958338383934958366568895888880638917145432809532529212034967968063445957782920666991567419457776418587128232064535169930453619412664037864116091873977078130973425913450168650873153294709221358625883282966552955937264459508408413044510905077625264345118049910226304745545152977216870230900367738137819397708695820392637007540818110382245862670832132557390676346111351412963812995266026899342518182173242585375743293301848526641178745620441293238674063189479983404239374016009589119895152730159452572669062509278997686945076301614355864382974805715448838264285441304141431389964372154462899589603326783271128824976522094284982079812522798294928290687054048685047363397829164807492390480338783898832315805432790218440179988634069139381260876481893052512045014674948747909290149816068875921379987567635250784555927628196427766701841468213025410864913970472434386595036140972)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2436561009452933263878620212916,309512165590534122772393728,1328619227213506240893059409239075442028384,9144116848976334001382707616413260991360331678,170161468306544416701031583049782849488,9144116846982167350484256502327766905944731646,170161468306627841143441699862885396479]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 45564795587793910890507964788002706423393100971101610188417435686384931022643750086310773672468456522458002007974590800531309924872226570773358186522832710535473543138305328545986612453688702674939958093480194585327382728942495745501851510843586719767869490783526134988425071064447618784124857998525935771815743582946182865952747570032520920630990204115723958688657360858254678966153551660115240498293086259911370388163608449896199788394405587074651554717971051834692486751947344993688721038474577803654671123952302091932090553954085163708771434564410317078098305759626857324801551519795667116548971171432583497915665644306429338597594811498411502966919502684094044337423156276638313423696279533104693200545143694590977798315130985844829676765382123759138387882927509853294032391805570179555379178086816503272995237003071044852993645223120067195112419671179656222828774346099915795494335076260019534153196823480061695234109139702671748101425746509183553391113133687148390205241529265795795907677756399372445579589582499183414322707488220747447998046593733063671758393773236722488969719507499172128517509200209990042502446344725527119151695818024483355631783731437182978488696156573207130167235715429971497571500887942596897945539012267455545700619306521600569845531944984628527967822919503032964712526247678139941713022592552778140604802507637379013391481843337197926410645307663948969707107300580973236162983290360707751173029957279082021761414661452773956736564219101876228681136040439654973321954827172480452701082832136236914806439511058308053057541055059363721251080842171971332786230610753178470309119193563922023843503889241164381033626906562712925987586400459043501011127869768667138192745637366823718156331301895020687871396744453463375684250442951282717250325063532349511397741623173744889064425166216088453619551856835555048849619410842762649165165256520698207056462411527234880840647234144489360396324310065296724568286069426955122607249542350845481722745417614577852448925014121099700388722439824364156498785003747466523913538900273634212197408284424758172295037243408301267097101463185617245209995644101457594601377844007136402026556030163667822353829768806472695592295637648563934534021402363985539579168677641433808839109704458013536954803613207961998231234903453338344590246561121092760550043248102279396951712855936067852806381062561771576548231867649539937209322305702930069590973027280107354603905302994630678857540813005611185256719181347911289536512083111823015343567948456161993069199851068015446161664489087245161367416820828405387065164975895589100498128665859253756323902826898233078080577291011238023424516146371169504454195311579418242418982891418442609526476647818716827648583202439534839699504236654268683113182588105418273548341687832971225779648385303606882914096934145191334534002412545570878741)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [1116225201047627850400910217569301309616139,921966757407303178822349465711115979195101074950877198,679634563614891776040268019454984665055259910558354776933039796270,1393960089749307630910746736714522859696181,6277715386680386516720130341719423056527350682721287336059,49217504636832172968468974948121125229577389549909862310146203,76535451389235007875689782503227120889020949008323386184495336,135406923749274460909170922,6007996171488302364315060418471817044773720135676210377012,93545248906026762774379990924153796735476047999357,421298183311610044032603769099302664174995294182147883191879266810,3060338906271708993452040155645,295012730393405947991192063]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1259095808926339195377447489956641998211733126438200629220548522443139106975969745810440444136725480506983011697256884456079108763644293895597100118617250838107882652123993651757642391760670153988678829653366323143498353451586418349629633104515991482738807182395531983443809160015636230268543665815916681079293935303297914817104623765203110979531629313666991251834689818781924404812958582372715093255021352945309250574006239110691203505749039233429312530877832460167445249931838419833448387749004718530945666572548473100662955050875308095839990079515295046165475302458649124084274400401969973543042640656239764007068276221059410954858115722850213710056888458918009827855386214635927696903551679854141582414010046940378587709812846568363515581202426145391911433801501558926157267352111734153876918644464992301185299088517143074678936206998577967380023971607152094134173042653877518161317721441830225781095383552290813109977767754107358884965882996824281547734431521019335689657462912065256039959619949593266511088117142858655947363170997834224180064936597239084810460585840738206911808775868229284642457472302258224255620767975014409826521429797855464299636384971820806345514428579929252239351572876363154327961913258526678600465725191821997380890963201573397091332065288137035033052890179833322693630649494807388144760657078805388510638862888110957514760956915219570113390227338102436946180366346560585375350657344323586977930996574827803858452167993693797534905966821038068696743995647874256075372061717907937712829061075455308428231224111950979635164919809079657620278121105091808133581398066118422022978552915878872980866476524949647623440753559651448523210950087195640642030350767549902392857581332646428268088497758268055675452779247068771234140305449710011285725814940456187910327098866007377820736821615473911388781627939250562460339271781068921012447169372354436062278612785424914518971945297028930350669823182480329469729876359013456171684781392977365568147924104277572320703652584993096338239878410739100558393724576590275861942930734475445387534621853725900585535091123091378166862042466673565273779116429865091528456771422786727170786838176290061994519635162841177604664159679902114527902937716023025551306452375460274808842634538650592954527421595025547168397443860344889551487817697812071171067897550492541936698640773063257956656273256651371753378210636691903522776370054065688433333115431574629426666638144178388650587753633551986461969343554122482852999743059791180599783391346334232605664146226662924664436730904688777284910959220409525820983036448490346704493210807390885319411891134995186980863681540805821312300237190362967670867291255749443218513914589201187104954079724708439234390391510444842632746637448388875898975043057011540551945900984662492605581550127610727798943832749863336959737024846322425)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [20771623891165499599078517833134808,2416739460830619488199595684587,2416732204175910064960669381356,11419097766848402019095611361083746897376506698,74908605188690537639272252669914509360919426823050,9144116848976009344161630311683477496365249422,49016637381297972306979572039781472504650813301221673191535564,33507749034961499083568468100477901,112910145600656573006630072306883167683476154414036,93912185672431008484760970893093733094080826504149,9144116835016762440704040804933020971680330710,9144116835016762440704040804932970393876886487,9144116835016762440704040804680768814744138712,9144116835016762440704040804896965786382300121,9144116835016762440704040804896941596857922522,9144116850305805435600468880777366414621078491,9144116847645645384881265838345008744999351260,1116225201128618821396638896282343526298589,9144116835016762440704039624161229880895140830,1116225199587007133875004548670379160040415,7552751676680627640912686823105463310492447910798155215840,9144116839670277410171770600705976009017455585,9144116835016762440704041395300888924423910370,9144116847645645384881265838345021939138884579,1116225199587007133875005053137309368513508,9144116835017249258178833585119125835220841445,1116225199587066559836283396620987040461798,957884621646412783154572044344937056534602714849407975,7846990820527413519602254187273724367131753674820574704616,957884621646412783154572044344937056534637899221496809,1116225199587007133875005053124115228980202,1116225201128618821396638896282343526298603,48213830564881486253480340344160333785639135234879191927157740,41181441233680995105802381183113730659563992878149087959905261,1137473942841628701854453144790965626144058639570105326,337358366610825661094527567318271790528229197441181587897779450863,957884621646412783154572044344936908960645726857917424,74910389406210067223383199799563088972154145797110,74910389406210067223383199799562980885763088905207,64282548849658731069551145511908706936445494430003825264751608,1137473942841634146373622003538616318874489717022192633,613651294018044994857942777620460402202401851449177082,113275521009979992923226278576612014898908001793019,41181441233682457053536287150128438781331413999421163876316156,5027031400595824597876267234266812824653753665790447383549,85080734143371109134760197112411780095]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 3319899454950070238251938367171039670865691930105088245357153570971620734966847057210563546783232857090196130393165458035531514506687879370511045113155851821496291875780368029874604977795747651650693678766746084723268882780266417713594219537249424459230886535215480004551996585614840664785764006977826627522606734753351592670480107388745495350067502040764916630725643561238815752370204028503907899575008592275265697674665609631576602026189517444812888601355447869269436900917352418604698206392835680562391398190866189467156211453149083309495119518718207985814138928799298775667197315936957137869666599376020937595494442612706485108234589794184751750866476762477358497709414099019927664511555556608892676040540205102331040956128319523206372167454175047590908935630526460708821807080141882714182840561662425637533975520039365422984127425234768323161838067133112893633879922844858360402644569915909228295685688450101077284853505968304716056732174760965489953681763558379321865090741134627115964323710114160976885461546605644502229020822618652256962628055353712627198203888486201618619626726871908127268355856117029152406845263275000543334211603135004490711421918552330915796102364176373820261362475213796164247689818899108842253342391024515726422738704097396265218405715847211431838580129921664181587942173701401970064089345119614920346352487694099975201433467419904818735727229840262909855271875637872081916422175098089771318878345624201684384563272116593886973270859408566730518958734149871583624630226443857004363015669647857701292774673311445722904361734580937767446917636526514642614909233144956909373193855742080479854613048723249718196493239300833406968926253264943455989257119324496357647051166291399028351366275100128553837763771387971484879301904740152181531558390553547789316172700938520822151885552660937005061290988796064808134933928567349875702438698881528927611932219238953912066941240523444839265164187028008890040697402990891392852431353845409697641431704919180219088766807933385885014011671419675110969755632528632027046900482746046868871382096835758871674286858579062427358167183989281730654633756913653910391754134321685756919756872196499986680771225607372648578962882791962794991711124854501466610687143869983946006492061218363295780649450518795753399238245593935602423721094074770709938279157072298261726600326193577338998698687304684790956647024830468561033765854895418349735450772013790779581537047435834075566915767089205777856568281352151957868340405158353241217865877812150493889555364551879573392583234196327798657227255946257754700420941847532765317857214893149490316897517799748805207821390171949213668155094116282904058957058109446423434420018573411858123682852472412134627851991762002297359836353754613510843135024528654927344932621476817695751683964263567713349430020372812475900581251800887696174552672293069281351525537772786006878388282648896995626202049560862437215061387288326282409862540508059439008827084602709326291380077634999975027772336128)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [31141076592100663129133,613651294062668263326486963965193052000716438597596208,297422906277429148981687373,1116225200722970629323605487785806314534016,3842701296540315992504983024769,1116225200722970629323605487790204361045404,74908605215922432805902044685877423251556441814527]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 63679361210197092012807551488602623214060414649578019766286411065410386513481192757188841071531345914713821683520103797079457493818322920808799438411857419403653969664604231795169365257610518539458929027456896999182001478727273000879398521615449923735455855128595206590665593627484039476567632117144737296980590052720813700705759222195745036044582884302698681049833158520014367637230406936034433095234076176932596642315929371262952866476479221169301494602715900241274622672120187919420787228158943928787775238990566285067675668002448527336469455183027331520972957390109697900799247941981839191634445811973002495952202789337452647677979434258319235522840006241207355765237346693425443834029688441427244500870204127139134875615029093679482762513042991330402078607842476235925592027291321866299009138986762083616017276331358979556806962243256595442312107428223790982850774705102617377530394940285281938123830510425182924811029462302998174694971287070618833402608309627622295605714606867137864280020598585322490591003003844307004593243639012635807482300279578843944935255489666092396813739998217603711345328940118558378161034026966784911984739881508897367430973760888400297443026766523511691605891916979459181381105792843357154587272339152329818032017537071835957726259088589332558786269517701077996830245617356619959707257761475350878857107466081448136660594532032485985428385050823374529650190088802385894491501317892932039040779884678595830839148637612015011242986763549401349811218979436176159818960916887000882994248893464707888411261147336635003705193110962536823552770578582814855409325087618113317398651102987397967268427305165579552147652372739251158304137323543900272956044130521299627126929248375814667020456317114272027952473998120064343676924188444597131745914797081646165857193358941299526029535469166406788351668817406719893100462971095263210531192227229551833799697937365448789526136361004488087126512387026906752445512279904475816389462598863996687421107533155431635339076763317074579972834699291082747415028244981228017351021661145534587690096044894966615459681504997181934752911085286622676758285445063491758202033712616711255497726944802295769879527766180984210867227114799587880892773992884950468635727686156122255030890741071663021914658421653393119139876465351096006321532845022487652262205180618190610564498119962268987990908838667814386435087572184405153125529871218255398060905444942854119368668282989613314713155267226393816315794411734642234373086017964932236151122457406391063653039279918441212946728632589247498542160361349449988547161406507376067400671823974286347072565893487731800556437596118263860227114592453014396369932323960682395616684702859344396682419666319324425144328555874882846355690938707459416950454793501390116479262660652827767288914275655506682552843618531357154928762933104)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [2436561006207351234392226952762,136257959072628250649854185514554291914,1116225199587007133878399272048076295960391,74908605237704491972829461091757836629592633177932,613651293081250349020157827003961306833514129043126107,1116225199587007133878399272052474342471580,76738893404900774483916586686358712277125974909675822828681121,1116225201209748459811245992311497272784849,9144116846981031386988811296112035772995926010,46773449817457150121158632711691179300276463630335]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 66294664544128088395183568057967230373575997279433528829945017318349314916314692565619306305880425625521267311740474806515534299790585829986356380806637332355624904669341818951513295382926230000621176921575127186607069713897277231456407956250020553152325501680013953497890811175795433234817044736091020560274302857096014459246977090687176287488340846789669620189501040591046722369436060773508565576807382826979914841364394313412260251273778343626607844074923734677094238555571531503870576617203846520226381541376123228502877965749057913014537961976874642927649390629430060111214095479165082321629051651241368420762269622641983007312893746490187746249891150491137499215813091475043827332200132686445609368063558134036362488958619631137661577072231992838302636186836041465411603820256369482699656017239063884924773886104457670652225430153343708095906700373776602657777075279112715075017893960029207908138796033657738259494485042151104518114118606206903433910988399173293580114581310216588967810040706060429672677443978495739887623317422949807872886840578417825421372254878067390918735494474611269793618011957902411235548562210547912444341852096936154121750630307833566404410954053462853952058457433611893482148212161651207938538054684380134231466816874032415467119195342914014201164722341897682369078622430020250939396045751691391954536627790634520174584700992968254719063655907150502809539592888993760840098282523108797981512534708188615769847272201027090387981306194845752540607706773480897338587610038619047834666431072870322460057415546681659825383130015120231333462104860402732323541945611859224022024125611117363279064636492515537185189308207401667133698954207021746256844199224286963028027893711192078843181169888280598914980088622131264412988601533968446761774541314509574858690846712542807496037168515912823572295494318334051647545776687675422308149050888239236227983150802932587339844921468865120718739621978974047231444401901561160460098233714619568564951780862794166452194292381901026832006979767284021427176529670471953471428036515028157505138003520470490916757388697857531486198906253406260182746098309221970769226140293751448181381168520460044176887700104049990225542271019512321737404583639502789054487007250612266054166537748577548140119594315596755569232212768164186081864934441600969043646117605449071057875371008889372430622575017755233949017499309386534632359127491535211335916256106695209207216756817635043483345638511010179892659640491092198873369654545173181061160642877953792842814900136503098913265748842113494461641199828020193747317698853979932970529906101136908582374911198431695108774931756939780533009083952094912106043259062674617861248931159054834468745301862536450491416651223355069851094909949081536134562468660071858105161776718324076907064812792755787798396973)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [136257958933960831772265536132507170848,295005645690614989957920818,137757681030514551113789514374402315880849424480310,22640262497665252738807865103500238274172913358836987688400469460431861830,10274463757258981471245863968202596878248158505339542370376,274503512661497167424969625784716785740,10127344185335811626471332968941716225385638620823519426638,337358366610852605339917743550307987775286618425556910570508056657,74908605237704493433311510198785052119834291009806,74908605210468609852418704368318415482162391054626,74908605221369609132628629929642897624810973493619,74908605221369609132628629929642951668006501939661,82583986707727380781349784523943371254275253402091,74908605221369609132717766451864198378651885959675,618750894994010147828139814937391777483346891729746341710030207486,3050464403865959064571037186559]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 3876796558995057084963752265795323105042758958830048203459411719403183153158224320921750848495832016620565322002660601022734190329565818547919816545767507041679360222455735559497079639085102717495098326431817310754137335160563426171603781291711619615015067803111133205013671557414237416171277551335107280279914601812114400606606030267651519716114063280899427025656749768459703185307771766069860715056243022611745449995767739939176378368915434359701504802159449177759997166093279858936937717062290715444511660218717172085029368804294722338564496748988367560762070147404066510004830830175806650985512038933879072569346585619369182195147642427098145810905513574213844538534957389056173054563656878089986140235362971850762459798728319054477676790811420910857515025622661777337355269704355723089499307463063834468969401066950634567465927547911835840856987744859022940155644931158032578185412264136129058421597496429173362420020913067021488432645244040454914871031517492227666951306530553508780467055234119059155420589117733562429160642975947048753970155502373838701013341946841917208767869301187062858355645933911355191050933256139607516795873279198772736026118706740247734464466825014734570576774373509890695992377233491212614019804192223094846764105310827659374232080201699988601008956861328074625877000429645489428081615480803580760595365720779842275568512717319728529247492917498196331425471952580186556680593348506583778452805331668261419595391067162270427303762917270635296915761620760191821721324301781679585123767607808769621139372039929762880713415723814144630585804549210459701631707040109864320121871402897144909735432071218126259661945358046691467109659966516917382712979875040497718307058683517723698922802151534595907850769520511015426166902614042489632487704992169854049312729673265177800001743572455061309149124582641677487397575430949372721919153880649237453690132389415206512341146506705492723073398246905417299746105299889018724071796067287800730327050708800051822742743972902434474666744579883437735580749210572072498139591069862608717044247622366350727256575344238678935044698329808374146360054793005041808577816302767207597736600195460865368714721463080845242979063650055029571708828876962063503328946577481371674697590167460320049352918973941710797338105675715775828667679014269335182029677589155088621946162973565041178784302608709053557131868527623641192702446658963918115539570156327904265562698288401440297173166855890392752508857573009419261179705456689407751320749901062476573348451950276527939958182838135670776680543317779575834086195135120963698394756002767482879806294369682260820222250004495845968285561220172438570902792401755605068934905776329035866692077804628914003466065054154746157285688413639736064478718226503434996493084473779847075073891120326623685855355071941740425804166377101575413463662481972473)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [613651293081326580910654855967023781036212293668207186,5027031400595869199366664295513095895647469011756303448686,1116225201047489182982032214568962335111939,2416744296533897946716294511451,1116225201047489182982032214518384531635103,1116225201209926741311380713129676091882401,74908605226808810091380505681565348122494377982892,9144116848974873390574541418177158855730854849,1116225201047489182982032214540375032789985,80391734170048636835213952027326262384266843192319]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 343399810997804324116345945690710338959908246790270705525423352973755519796213734647321888513691364564719878489884994492059243665797135465573423817447086168945112438083647541643251143397004790373839585308746309564221922072382030969357157105216539840121129459735376670795838445837733174505154232622683663568652201584612061872328891886651319690999552353579332450955929439596866278862289741186381675864132712559997844089582097854468584530037270014569278405267089135503324415170327271369781314175428127213580392661571923471633506430491327800939131683237832188323932225568230967796109008340145164429932143359686510721794054817323040011988042355499715332745063955335671287486678829507420542272120710791565516556150123823494857280250375954144672589395608299464775269119215358770390357050214662949487665682075966891713441194559089083069959111613048689948644919524809719763872217019790668307722962981183572961566312069485502593303714681080680687391908840294576064197459868125226832304782610567982033804582997226172857632293493038352680006121552205613950858586012462434474249113444354329487886670875979243377636874946948587387511442581985901573283019713939739921889061108040979379348483765900102625554090936980295330850564916769308354472372938102292098794569985535478376316515615935457858131228198082235235821482970920890016398774707982277264541060553950068481804308393941119010370603702067726730201321678600618692663386153064077935378603382445353689796978081366903462968401657836262457650252035939913991353030231390882290624649993770628609125973519165567767333184730692607193350636393575787705758748044204855189161738083382151928369585461954999857692056407518954289186866055477583393830649252045991630474405987202117712187083160160768214408901752161319002362872274780661731562676024522931214409856298705192825587870264394198468868620162180978964708464030647062570604649568917479113342559937641611273892244332348731186582134502657196080587348817489505940162359985351881971369642286976543429639108112948008197938713515022129653186745659693767934817240533030602935525330347748361046632452127538726195717959321329297842151705505286536042104547910826517786785081523204179714477490471995959862474482485293460062325286074140046047535075232716065411289269571574750699635963280431051626144922326321476418553231045276578091323375665759258929521043199404246147199205867346424101084905078500878212074248359240533792346941610210011826356539444771180351455964957850063402448236893314761257965048632929742477996649936301720472710249548189427726528743187817273760677948960396305602536981049850662389395509742104204279725617930319626162397485523829890749348099731524279951893673958362051996004861804092396867083827919243747982958895275930776737317137148290562686450973864705706793290608307325498643920944771657624194963844386292785286234889082439011871711379123230808)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [16633051627680765597149796703862237]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 478 s54 31744 (Replay.Compact.unpack 478 31744 3246922796587181198041797660435531155416777658028111301606492579519074282665434467843318646711965645988289426221533441825875312217114754212933665249155402309702848990439497855583595555156709950911529811768103270222838952590064967921510063085011501242981351984502556900363664553803225519058636242944782708835713703362951683543505897096599809809822079997492650182232193077880722542803071001408762909889209410278036622593214939674962701855214331901232656349554552499752529300265131295400305982964877167295564532770608007579426208572153860573547231142193440999712621465402604120013956660861802955104735651510407554747705621788660727854031076428244939371476893425004438719034790950478638275160421137234893979044973823540583133401690290165550141154731644118387990260113838685191024562712037610561046052456017127437012636494795761825241987592376948273099824517479800271635417309929081106482190599956593663604344649592189437926241646417528757543839727302270419378639605683829584451607458081619575142685897680120569733354550040239257604691912194787975955467568475983405167481259591700714688286743246199125994807948586469704137456908474235774607977656959735798716419997612143337408279835072855325225963026444409769862026976111485969846215960142061056371340862962821084801151590690117436415825820686046426832298698172098909353719697220142740385375288506285459542141100909796059014976490274815713246523998902243158033054847590445156280913018551896046930233083527418434584698662470870307489212340526385690087887767624969043797853572993527278762416597351032349870845705747495552078005846236081939101446685640975883063610853980667561464610949671151229029520704446703504226759015942923217899272274709918423964364228820169822760312991035238576649281418453233874219492386951098699206114578321324385506616073424533280584059419238160730954424826407487026743658488588405173125489884066998311637048710494921033218714358606336460967320387109234761539744312844506012101375044640166779712858196796632686414807530257786553274593032312645378207928011425509223957565814113187522469201761735467750234207870018323922083567214048467539088521567233578918040820610111495050981170668460563349592409296555753590605313272958874774701704546303430833646337371798242468355190936500369614413073893472022879007316594496582743184361435081475574804519693271456937906506131638818201023892157509598029536951367870430051706875825802669967233287363983910955646936055720923882704441019454403573607654869929322842646022408150184964955410864516252025183115373650990706606753072605186943481796554988154826837548818919908529050160114522411104540134897079199491563016619939656172379498434497693741168382107545482397208519985684809621394288220040837)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 51422017416287689530966633307978276078890675300611832124801024 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32221
  rw [show get s55 32221 = 51422017416287689530966633307978276078890675300611832124801024 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have bit7 : assign z 45 = true := by
    have eq : assign z 45 = true ↔ Seen z 44 0 := cell (x:=44) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (51422017416287689530966633307978276078890675300611832124801024 : Nat).testBit i → i=29 ∨ i=30 ∨ i=62 ∨ i=87 ∨ i=91 ∨ i=106 ∨ i=149 ∨ i=205 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (51422017416287689530966633307978276078890675300611832124801024 : Nat) < 2^k := lt_of_lt_of_le (show (51422017416287689530966633307978276078890675300611832124801024 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (51422017416287689530966633307978276078890675300611832124801024 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=62 ∨ i.val=87 ∨ i.val=91 ∨ i.val=106 ∨ i.val=149 ∨ i.val=205 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
