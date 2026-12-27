import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,52349276164,52349734917,52350259206,28589718409224,46181904453641,81366276542474,151735020720139,81369497767948,310099059052558,327691245096975,327692318838800,362876690927633,362878838411282,433247582588947,433251877556244,46981419030,249064399554955874580762647,59379802542104,182526178594841,332092513292314,340888606314523,393665164447772,340889143185437,393665701318686,354085430464543,354085430333472,420056665133089,490425409310754,349686310080547,420056128131108,490424872308773,420056128000038,490424872177703,490433462374440,85771840229417,94567933251626,94568470122539,217713772433452,217714846175277,367281180872750,376077273894959,393669459939376,376077810765873,393669996810290,499223113076787,499224186818612,107764757401653,107764757270582,244104736247863,103365637017656,244104199245881,244104199114810,389274098044987,389274097913916,420060960624701,525614076891198,384874977660991,420060423622720,525613539889217,420060423491650,525613539758147,525617834987588,182537454456901,217721826545734,164945805283399,217723437158472,437658516033609,446454609055818,446455145926731,464048405712972,30335602765,60404568143,213330760208464,283700041322577,213330758242386,283700041257043,213330221371476,213329147629653,283700039290966,494840100851799,494840098885720,494839563849817,565209381900378,494839562014811,565209379934300,248519427657821,248519425822814,283704336748639,248518888951904,283704336617569,248517815210082,283704334782563,31947657316,33021399141,31410196582,31409672295,31408623720,33021464681,31947067498,31946543211,31945494636,33020809325,33020285038,33019236463,26577834096,26576785521,22281818226,3664450022650534889795930886259,66311590004,67385331829,65774129270,65772556407,67385397368,66311000185,66310475898,66309427323,67384742012,67384217725,67383169150,60941766783,60940718208,56645750913,302267762492004626020765826,274910391472259,266113224183940,266113223659653,266113222611078,274909317206151,274909316681864,274909315633289,257312835670154,257312834621579,257308539654284,556419732115597,547622564827278,547622564302991,547622563254416,556418657849489,556418657325202,556418656276627,538822176313492,538822175264917,538817880297622,279308438048919,266113761120408,266113760596121,266113759547546,279307900653723,279307900129436,279307899080861,261711419117726,261711418069151,261707123101856,560817778692257,547623101763746,547623101239459,547623100190884,560817241297061,560817240772774,560817239724199,543220759761064,543220758712489,543216463745194,279309511921835,274910927491244,274910926442669,279308974002350,279308972953775,270504289996976,560818852565169,556420268658866,556420268134579,556420267086004,560818315169973,560818313597110,552017925607607,3723878398533908730531425292472,3723878398533908728332402036921,19797899945310675616858589046214845,1125520325589091331218215216968954785251485132386996429,295012731618624758158037200,2416744297419810179582448144595,372375571151522777557373144,24989077518643758166367118157287641,2416735833167915194939288621274,2525695103050705262469591109860,2436495720376259463441191571685,37635789718500081963256,33797930334414243959036,212695059805520153130821520931770077442,295011993694757048844161285,20528215258356764188438848204869897,560802207338767,14274164812679692336732960171491500507899859217,3723878398533872701722058199315,115170185501,110876004638,3535704258564855341206421967136,558584927457569,135204780247999487831008955497707008274907452805411,1339507599233503450331789311464524487627053,19797553283410212199752756032049459,162181556497696458340464649410822934839,184031211515941249045115142358150318445583830431628046573103067743083059964052160292557167,191337842970992,1399340130082420120259509074456121919312262,3525793483219698919154666082696,3367464101453068113964715118987,18824265047709072215417563453329804,305890850151293329282339214,560802207469972,309521760167618547120083351,302259497341767517918794137,309522645683402679970107802,309521760167585557207355804,99599683997,3060335283479269315645158265246,38075268793209763008928,3495149591802810786,38960820573146229903780,38960820608330601992614,38960820608334628688296,3026753237907804586,3675280381415920044,3675315565788008878,593748628017586,46712951222,336089347386791491111817655,26861305980577678692792,31583672463447323906489,31584104822205691007418,27451601799733551108539,32173968282603196322236,32174472685761461817789,32174472690159508328894,348184804301455891679154623,33059466045735098388928,33060024498686499099073,33060024498685962097090,355432160788891122726408643,355439244338615427194229188,26861594246142497984965,33945143970446965805510,33945288098829181194695,360275537912893099765469640,360275538129070279925764553,27451890065298370400714,34535439789602838221259,34535655966782998516172,367529978328344006715773389,367529978598566581964640718,35420937552734740287951,35421207775309989286352,35421207775309989155281,120960507810258,129756600832467,116561923903956,129757137703381,120959970415062,120959969890775,402469848453592,411265941475801,398071264547290,398071264023003,411266478346716,402469311058397,402469310534110,411265404080607,411265403556320,48110946171231213261282,160547758838243,160547756872164,195732667797989,230917039886822,160547220001255,195732665831912,230917037920745,442057099481578,477242008506859,512426380595692,442057097515501,477242008441326,512426380530159,442056560644592,512430675628529,477242006475250,512426378564083,3927587530309964277,4215848693055984119,169344925602296,239714206847481,169344923767290,204529834562043,239714206650876,239718501880317,239714204815870,406215605402759247587185151]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 325307268783010532446035581656807515291122839334008084324331921319525822573015234864225432101762795460204846754126755923591503446099129246065843565383747697554789038465648300492104562879339620907187117812746064347807417681231099685874198209472518673214023210910989579478171638634559079656482967342868992940561587447797704269685927968845388372071084144512490321321809984540159737122937945312460179057887955715992301647351419037870065024717372576170947908582507039515407105232005677112264018879738596483712380830442725245883764218719256988796221520898533905210557974481103624381544999378169026405900233409834524481098827604403206411031687139609689273730795096909661498443241497730308935962472454220157728141257024057658810054968972022623846297163264540541731340134685844576502489999828565357035551586178631526643046994856714834446995745110669320311574292518219134248979738889415615912350182815257467914892025313757159936329187301599130181642733768481670096066220930638969140261547036245634804244245097858509528236605980339187157195671760120997163868086261489194087430906757075881711362707733738331464249287455536306092291120898394701277151603870370071385435546757551790371105766190250285313965314842825518974614263089584414324596931593168574575468859496418783097048017887656866140702716145568026380980062490903083988543212613068721227784566024627808149908189962107648940006554114725680639912212113568932289607599156655961300361048742593458502271780597036828267634855851628560164217167929760035441324248984059759331978716169201686887183673970641256218871132574420622951995325241432097540074864823782134575478186176437165367374388739858778466876469322005543687666430130450946027519015578523256047516131130781136039371853905646191398327172157238249548105596797215677792837685708546624800258098622996801866071897436323337740615608013833100936592181172036362792004425365694935570108380358331027707147449706126739888810016633728485596739443090258127538940118726186511411977084078601380609905815982082897760591667485108580447875965138372642412830566492083239846945454076572223587076149163960822515838374669317770712560626478029620047671754176100893183854497144926858319811276936959293131993850438832062182222042312925281502155286129590776371837155804103224304244141637451177634444814867208086256456685385585434095448821348528166149992561684530925821773925699491829202363437852094891000405521944938156637896866417501661166002177272405697145888715122566089261357511770992221540861396262043598377095574449640385864320916453444581061183927487191426365427744555132120810416575396371626135816554535126945643062749790865532800371842963822569394385486485720283554060489053903828891994857549891663524376160258997905271690177710735189844543877910006847541462076066501751822940360514468672272201678650218646854171598927515216467848560524824262393917780304425613360611704905016829052851343917026561195467245630748541597489260373728361029970028659668148857259077664313076619286105776023221256295814540543544614791293995274639242970494895789892678289198174015281150063137371655804572699484191807281264696829909877407171061168796198213445700741430138523650731201851136478223603006391293766190115500748675384035183658488004545902232882155155097665142685991395473510061569428335852908011224214149988729236279804786370253648595210775175272482772145404527561895131663205328216165427612182789038756806054062467309621183916255687897332760969146231199106507607551666861319160327209275718590506825956425145642506148177678453791083382120491334774759107772563637616314994048734833862613543969911487446147091050512538709230397502517954709836115190932632707299497297191526940490608118155235741486896090020933884084508222252451541440498125372281558330745037344411033959492257876180603677193857014353947049737442307466974387697907771570336241950575601517280425004503393397189133205711402313960839638942282344379965835545868768281004208412887952100481451086378098412568857999372494577261791034069767120098421695281189110012838282264578)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [49586865893890972717568,191337842971137,200133935993346,200134472864259,472847183614468,481643276636677,468448599708166,468448598135303,481643813507592,472846646219273,472846644646410,481642739241483,481642737668620,37487819673484644782605,33060583070399651058190,37487819673484642947599,37487819673483569205776,226526510551569,222127926120978,222127925072403,226525972632084,226525971583509,508035851194902,516831944217111,503637266764312,503637265715737,516832481088026,508035313275419,508035312226844,516831406297629,442483380261475680100225566,37488107939049464074783,35422054577399292957216,37488107939048388497953,110337102370,551988661916196,4630248007552471590,102284038696,3773381483992306403339210986025,10385831804612796554405292660101678,424462765625904,37783417958417406104114,252568005337581484426898824344882745912,424462765494842,2535602258997208576270645039679,305894981898014571919807042,6277859095045790350848329217296435861810161489108626215498,114634297931,19959802656719111316161719268184667,92451130240596766937766655653007833974702382944899,290177174923205966566691463,110875611784,3733769827966429944173468783242,3426771580326703399563829252757,28383391822681349675901722902095253071079082035072809447336566885423420175,3367337155829698741366789116688,227304030166014491901694773,4558164018255500087,204721639496670498505683745761158370108,6130550931679190519998742130196315040893330976712008962878,111948763967,101211345728,696978715322273213097510593123601095463746,11285380413260711209325474011958431042895483719,115708040008,4268572015819476077876124324681,3060342537476944929574579082058,2416744297419269468320873190275,16771489008520699773934527769388038770777691017,24989741192331213057467363187364762,20528215263192024294679633137406879,33059466041336783442848,1904777181687034810740550340887439598227775382851274150417704661969776835273069510,28072112786036354249226904232858567,6057083931704471423734684440703013516214919643584179016657,376077810602962,411420535653123389821056188377203533237962504830467202750621193181,166173459275771203224292044254848259048,305890849557049109738230762,4233794912984699883,34805872774448708829977391659815916,302266581756268718383764461,302266286427966640490910703,149815069484073245070287408399830814094862395872245,2139403411345411222045949891574,222558905292477562863683946946609075769843471077494153282078315619993193976831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 158520490672419236996143702194375605590846157938544471372450213109802118688725382171482880906711245854590450380521523514440330269527340681779706994889624280153946163652649338992950173029597454040047253852308320717759211203512924973843056090791554180332382785944397367438419400124742255721008699626187841298074170804943992291196365293216889996111542572129778569831358131974349845794252343238236017378244060342766999757382431184419803408492029400988922278212680839444074342497692840241403523868500370003080790074953398698417751764742572045379789759507441421342720305100162784762092654980595587689136904301585798179147514289061185734263131349885151392316691805194001373780585077288026719818017699448893540012111283663758260153934498346348169429104631922584288946210883207651460223113924276565404602141052603128084137571520411399438221011707291333921073662683404530341147238221435241323352546035826400811618683679599326464339065518948527554293236284894702847798741151904535092559035852511810158724197168599069071680685946445417028165968692399418896848006014125410207327056494063836108533994428930377607212166508360766934777104955560515480510837851084267929004717422480559427148836831621857471929334936630669161346114597149176746516588785740367303169169496236560492524234836555532233827360122116861296880313853829988946496865087587020476571091815040283452040852585162161265697232690467637913998385676851508696547773569111881065730234159859099028682291579600922649500386783568514947558749629535978119739735496016426342484687046908733614714789547156407341124202740191865933154754860031174638875091302943998725890383778953397035160435764188807155150233490820636210019092074416574466317582537204016293160644963495268119972577990454879711735133053133648182155255653176553315680816207117917122674383882641804961094324915791937364435221676681946123359123115655985727466754232727063815218095162568026542568512148040050762811675730548045532756006694765581741820114244836500745694459635384236772047656000869454055274253760625812081256653771187973579531405306351366589251388109963821133101944242996022602673072681244118396946515591250862451165151425754228312426918825508218301671863204605235967726654823895381077848539512512307723796758383071616374771258776121206817181413618196612998497059946284326420435814304959762048541188003577565536491771153891202224303654927595358712027962759285179684398966744493773857309626473601775182413193226180038013204247322679864909414476246617512453477845176799666184361298763809509788112630081525571383897644685697261787176756001029423492294482425691077083095750456558398650190696407123330585577409944855166183769680893092862178150886755661467991589294524505691618329239171940795590890812248172577223894901298159244218601262103683450581886109372268475197701833621915290276640527099863966149264615932500225782553121677500995716609958354969900547865386768385094127246141325273105288924093405542478938708391728596237684269143042699995978902155679433594704687221970828801803554300)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111413073053,101211870366,696978715322273232442242402471338898134178,170159358411083247937815052924868105379,302259497341747723753034916,95841588390,658863766345693713197981289656494737462442,37340696032472481895595,389271950136492,3188915816285050029,382673269658808,170160413096382637824875289554914743483,297430878387738208871060699,114632070364,91546621149,3367337155829752786761340818654,297430878387738208871060837,1851304241322616780525494457830490120000874,3367343204000643734258934486379,27941639606692921588718196355089088428227598779578369927820516693466060206,33060546916242468640175,112483800496,82955900337,631625222361400860412625312357990850500019,77102688583550947931347103852014474678,37044485240394988852664,3367337155682124784374502790585,4110107227867452187326191244731,275159607235239617199951386381386388927,309521168916921917546141139,3367337155829698736959615800788,275159607076763946997125635692680582615,766340221563212274456060009303425872405741059139606015]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 98722549135264564691503197533194843502607875401588648673464206717909757334417991684201711786716694631504669924789566820045549118724473509454637630186283806873922509929539824065353541243297119929485984750380969283517825846549525485126156236213886093142205769132284000382135667907184696155085220110702755493655559552175406428734386393057798161084085740216155069599955606589820846105396386827324159835616841082691774216538129770097139376355195653371738583026792876571394318963244051642166490986338074095016765275650962749716565905645781708043688587413978002326452181715294900416530967497919524896548777457220530409380043442243459797241497882747985499459823000953601814709747367795539366535779717513763006475929198394249517648525021396182015899596340756579595831368530106791243992397124181342734799250774051462389022017289404885014933029827019954325698015242756760170284846724021908784159533737010572112790602111111088827574241938599976556317107134820752250613223559012242016134029699715311164498110426892761106607434410384438729392014882991818818133609106388337167492420254208550346593171188747964014776876595904997965828300452794336719439438830983750730901033959664225872902928660578488930809674865666945719074947454316646520316746171042919569357155348768082940094143146811226557146695654944654784166155434665973712748860481481822404967018761185533157939012335569822282456608181448774626018691295738553501764144522879499982102782311858135675789680691266711459803062170216279330065085825554776626250269823951914320062263860431467807698073211199762485646742503316061746132651917000334154824897685002494058481724296119198019275449059239716395565532253824384616555104937176061780701454766566644941431029061397434620619984625211969000519873227560790142271730032102222227399561710954638032020863925788556940362383231411845565015649123511004269581659908868106101301145639311673876497427954378302455713193880814425164157734954149296593581135444502828993691909186010585323087486030518555854101374161901071792744199925566281255169916282519860157125983917353077665019090106921953179013788931121846310934914181189017417863257403039755047053277103349301670833112169210633125330498276139508355484682035903718199439579704177996317491934417180742784893153580677905652432420274130943139521242333664377005567266664703828334951228950412522758063971324688538685695603535343293318390598237027971368507418488326560443792693380058582996005720540262945901457372741116843243331834226538840097257640503050861897030845324714971835910999477756824787110744831264420294421300441236449337987045070553160863752633075640093535695625386558680173879245118259608660934089167836260854579039837217918385639330328595950002252155277699553479469433715576010421192856308693343340842526050177428529742743976110606311024109753395690148844185138526125508814781021176724)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2535604669322342036312996517399,37340479534194119317017,2773248033166826051060082415130,295012141214655439283820059,6277859091390118137538334887666956509946223324062119007826,3297006606999295572,28042366043830084114030,116242683503,3377240671420984715371491235441,30019174585553181907322048366581362,27941558720267085012820085967997769018962242883007701590547530313710343992,113023031097,249905248999749882156587609855086532426,19797929666754312025852861617870683,4558164019866113885,11285467506272755901037916843954420189208647526,27941558720263670195892302582173417294710139164941147767596091254003111863,3723878398533908693135144032186,4558164052885706690,37044485240394989377476,416362072158950878331251655133258280976184318941366422980441839578,295010370147111172987033563,295010370147111142921770972,4120019211105230444888230467565,125837593418526262536901922953468603325936982173677477669464634550425719865783549639071743]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 239067693885675646219820917188229191614450808633303418499944798663103320129358386055170184439848774558905013474436083441660830097202334255101141203287294778400058156310836915401459536994369541431738325212592320394670890688605738470345823572746841957092850864104140840481834625019470751572553467016208226360738722393384831210896334648644096557887941855105409251570612275569028477368246409793405070994075408996660910756429380726561389009492853587782721494779389566184709892566028213879593370112826986114848361209653067370648871079910109531780022149655155892570712858519658786601596984065963209943230091117187569756377103668476076348366369628071826704757446689857731861945696571824014493102186785658641894503925960660322355020394730165009481218939631598776405757698109935067387781738544581956542439891899169313092395929262986166770809162015131683313660877077876500284437869216459132618733117231450266485619035970060680425127626861894252379695440227612203762589659166106754030487295611438882707729867895732884933256961297030757618132826842055913504063081352872853706985487405291437373097575215542161277984140456616176593540396165354593383071522495416225190590708560131542425139997160923333510464200517300661419257272865392856504610450525897429602237834830925075432783825642914564851164303390368356205825447962936957217596610192212732661753439437328037926603886159421733010670824734621074000315246743657696902449686169861420793794370133645130970404086243388207960529307754688325004593491369560992436647331752672931687493021884536439152894175952639081424417759705166355810777829101860294512784213834457363941788919456952195466032877308603917118261359735764257036637443074494575167802092530791118505664725547859327616777300046766407503676492140456754563404537771808968409348873135188101212278529428711041410137806836068114181879235434925005191657372277704026697148478934520813775880069520312935832652591002884824256511412586822199564795680416415178040845974801866519607990614441277937842665237657704048327105290056567961501229571145173415789326243764288580865721628643204193295758181007322277225691308532079164762810405139583678592679270792050946508392036642406315906569668154823626960664942698395028009330403758723317772338666062625718758039321733059604436625491977270088757671313601046506879836618743188261607988067995545264801274959534501234936445943040431064746745873457850736588826339793886382965619247768009418587558927062563880182705599382098754587516231548657208595055269094995727006904591390531348830577471933904033969795115256210413606300389920583214154427876219121770995717531958189882653590172082063548102264653586198964820644426846802287301860639030572246115212601793968235848334658319125843111035870682642669948464508492125571579576337961872326846137350186153180372451229313397403978842580)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3733767409819642805337719969884,4060590835221856577763650639967,50825301043244633607370454727259867780517454022308796312754377,556418653624522,305891587696797107715479757,110339332302,101211412687,3387157498479257399412772247761,36159041524856930900297,4558164037853321601,114096839047,4143687735260191173,34535655966782998682080,285334240503047360043424225,27941504741131569033108301774064804195984521989389764473517293622233307647]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7725189575597260777379388276230233708152801032526841256142145780303729418976939917106990677693210395366973369448998645802307912762152374846800228354618461099476005159937838691153744220212976036643118839623068554441054897008318962545802979506367045238402285703437263342336760899800761241017981359878444362450852262849902881066937098587535091483359678206812815558065431943765313891461955458234215859101965519743412255250795122705959072370476788046370525687130378259493941655932555485290622135624094069397411823545048189891308434185980138695894890492084630915981077999887257553534078559459477072397780342289534254029512755210746047664505579913624119760095657054108993004901814803622961332492943274595872977105028370763566837921034107424478329610606289228808086345495007305278869210678742933693088390324526375264495505181861552814371436280341644228508388708867266075291471352420286772113704116539195039765078076448455722253101627535655324542362961260958469025528534593138853482334856105402149423087249500284138523243912877557285814970430993828664484249319218482685482222802942754787434815993977005140679588434032088916968919467459606583040990779986113646464081233165383646925723672238050055201007644774453637789917493861711563788845388481603634985675269825891696371912993767067013183412263077388895317213094958903637541405806393073935733556153931874897502427493463114410329495705430105028727957445005318755497755928381221116411853883521936535751024054280479346007934772828230192293015342055096579122906685423297738975069388535360955845109935325888455608220903879500778076679712633238414144601403780870391975199727819802718999558599292899418911764442645102087102884477588329501301758734340761391567424065863325676849439287780801166639873494049096972541087842682269460095366757196810589424843068042480640896549252872679748866419388052950136713404724864720900242133142130869242499748458564942858438445064134036345509978388331331047128372797746957471798945362352812108740264853627833096609152281594917772218239379940972781495284733703537776222326242417521068235173406012225608172333188478130066748672017454986411323778891099077501697945335781602601385491473113212826251125253725787646580977069280393335501806377632788575134295448476384461213847367017396398512522956383619795700118448625828284021196056123609310384769204468808646196868210210888152226171521755041654171387389379721828477290385210028464962155701905791734209757933740957394767382617400554029687049946369587875251183788400465490943690333023380708097620762603262612887597423096102962610119795038583650588410999560249262765244323560760590307286863177951917315790497307382666558762977202988964348532562089602169249946862247615873166873170673595357003207882012984381223929880691482227861097939290246316207939228302110775068219731681073545150320237349172)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6204260381255448438399713711625591936366861349745889024519,372367600248352166950607370,3724005351684450394136693709328,3525793483219680904740856797714,284125610047548079492995604,105504938517,128152926073697919178840600,3723878398533872699523302988314,2436545287220325404174139562523,34093060229596624230942,3723878398533872666546276145695,30506893365324092436534244784478754,33798524879930579917350,556420264434215,101210298921,2505856634630960262158622693932,309521759861241826231228973,664309614093431890942956027648264696371766,309522350427382521453517368,4090301396164705704361229621817,110874171962,84567300667,37783526084392492177981,25151356629110853625134670737611326,1029092311432568960873129787233581675452997,111410911814,416360866146260036683854104999027459811643007941285537591981808204,19797929666749884663212764908788304,18337378265199348238056383733439057,420059349457490,560817235499603,3837530919917460053,305892030635153148662323804,4125668937894861405,1377629854744080485780309690983778647415402,2436545287220307378778097261163,22717170371062339221214503979588204,22717497187232710561607077348383341,19797929666753426852461062468541039,2505867516881636036898039405169,11151646761348331598317585911633837668342340214,110876400247,3179184782133857213496648735353,170161711527151810058284479078405413525,33798524879938096110233,111411239579,766340220626406725623367814794602299109716661858245278,111413271199,102822943392,103894129313,406215605348744638285912739,37634726994360536996517,297428516916231213524130471,1713513347334207395030744603310,106040892079,79197346480,28485069856414278294195,309522350535468912777796276,302259497341767517918272181,27599103485792448584382,305894539031988820267145924,2416692307115412004495775013574,2486010904538577139145221511886,86177913559,38733852598609323891978119942707386943023349930744,111947913977,664309609712055054976368295504261634267898,10304078169458791172989369095232253,111950076670,102284434175,2080007879580807646696615268203131519113992,302259940045597693493189386,302259054493789160862653195,696982703330798930958641621352487905663758,234558618083362594858605327,37634654943363300268819,49587172167257499638551,1005811286198826235658091190386978431651306111859301145,6204260381255448438396390479376852817471238440517177875226,3763491271455589190032745700124,27009294301716199447325,27009078087144321030950,3235529323366821560437422734215241393718302570388344295870710070287180,32322497081878637583181,3793203040733890052310565657423,3060342538362460707106332810072,1881890119409975819183727549276,113023687517,101210692446,3179184781248341435960600042335,6130559910779473431075445322112508668633862565843417308013,81881701231,3441161381789244272,33253042916542574275265468135299169523177026132918,38169364325621763790362584901084172467555738783550641629961162,27609546893133562458691799744036695002511779063900576465747507019281734618,1852844422706315715192135359671632703097363362500036961492979747862338342909811711]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3113177419962411293682289053191921494023589229172483664839279408209240400731523367969057111493320862988438255049428947654356845981461670615014965854105701316846969967155541064703091714714415649232138554538081825588484749151674129525623556727318140315732105472584876535589351138817917229910142381912454983648425649590328596043184880329582440199984508957808146695790154131040040372959123934970360324660440376033568588651879184813042495984486293783384853828821340743764699606552297589086984190737163142947023830772197024473593695203709724445152150035129120049881709936935521298250985544002463588286533636213085348300302707870676521676242850756113822606634134386773539740794388388497503719090894431074480114715317237838686931777576697381567813810682509064087351538931750956987611987954764460647911551127059798688875699282215694197500701875812813792668149332621869799374193521498531855221322166889026668790495895757788522308093595311092216866905952378703131252527902804373190646680582752392761139814129101654217593160420095826258128398845897176801016577811650556239632528995216490565174455238547045793491811488279175371741756678613404291317669233180177774264911708744589737614813062146226101370703044445561804957674505092097559502610284811184057212886709461968353239770055465607006900077794123317825920487896382954009324897112549679703572407399068820921003131899988501437900322982662086922017902952500193728267581660038766429500991605461374331727557418199331883375981251138392589793278188609105437283834508304666048578009996457150020577390384327082192182646315855656649486871746974115627231036224763463720855567699778461394726653108645075745090115304516620255721932702132530550942586106785191579930959395706059291503924418762189120182708073445660048424224566556144953553104457718724833212322269507998168185421483707120176095473707867949342596280935630254126663354958746619536752476264346614630786487505697229042362728610110936099430647498199155592559130761349371306598370189158889269092962056899166979215735961194408960502773262710655778562202411471113555246480433662036286979572128584667895943438853394340763176265662989662868763358999790841328325814466173223130587870776330596245136792083110629615092117744688837971263054179921696195673841224687526192073028211874535661210723777219496080033245429363164181527111671033688723966173209513798773354647111883506724122011899792693358016238270679018475954910520774571061976893134378108178951579823550138749981433067437481297740561524430102253626169639093017517246010981155818371955102345229052070832691351260348853055274539978583290590676721547989251626902289736125874822747248511128769558901948595844401209361490087914640046186392901937386729283221865160840180880267740314120294459205041736134281805149709490770532056197419713268687666039037752051449794460317504259885968708685909798137749439793415785153088980530966963681477941274744945104592006942293303324813843773189974213698450140297526369228223408152549236786504538109767986359616435279363713369442462296304612102349248876092437052582661907805158823957513134884)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [115168156769,3367303305168825683815955045475,36896965337597373914212,309522350535433726526889061,199404727038247693809104943841179737191,30507289554499599320766981722610794,3873559716936424556,3367453216250228667708292602989,560802744474735,4486097646648433776,4486097646648499313,99600735346,3377247933536326666019334069363,664309614093431898200200762558128249773172,309521317409637418506394741,2505892906980521346705449622647,3525793483219680904748104555646,116242422911,3377231000014337715350429637761,3525928884092087371734522666114,30507289556917450959996240072023172,2535609513438380739713577196680,2535609513438380739717872163977,102286269578,302266581756288516842921100,302266581756145547311455374,5263329801725761039705336225051919478990445720,302259202175839138057362586,4630256836665089183,4558164054496124064,25962742190879372964783418978081953,30505982130228837687531035611110562,81092481654303595578169957947029298341,103895571622,538817878301863,1393964742047372194545307803202066469100716,116241898669,1125518863953649527792207782608148443378821927966350513,115169991876,3369075193469050053,1862074615858022669599455452358,309521907741522755330186451,3110008828216264576697094708437,2535534551182082530048075472108,3260977809441561837,301050571450086498612485370,4558164037853322541,525612465724718,14929646220678252659882457786391859,4120175154270810457555168402741,525617834433846,769333371028366787382769221492895964626385926311714109,305885241440401392973815117,372358007887384040822152527,36306561434251078344019,114096774484,3110008828216264576695752531313,116242881921,613539837320579,91547016638,36749283289817326230976,5885393554064180443814469734194602262871774320027020467711]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1191481935443841024502340515272589897479601146859863863448231425648418541470131123504784925951126422910692491487194161626333234644951192513411171835834785605116572522708389554535174056270724002653780957841131994829228196446618354032711687830284277099806102101751964184207826171580343749732181196265109410236323879691431379043902780253496688386438029632230727445671765586391749178467944100927819979099374364873572169457091576283483179097736036218675628377522950736863743821162150368021574597727808679217942399627049327445958982096699226126072587904109477589852258052350791334704827544310631158016743552284034773964013109145198384655866412606962448054904427695660780288036242785008203353750816754149849382597999268904361314754006217051931223798988861718795376222427510251907613768739929015239752362668095853357092171705248254613860409441921424502866380518757279004117036385028740343524222979140794548726721435697880791559350787782137991088304545424462151903155211233943528080544924814472499835392152827611668386946832329189188191958699611212730355909371071158134362633409231669382512019424773575502701542826229922113912838386094936118167569464083427741993415175132567906398245580754948233847440775345877432160611612251742596211864128277437570660513516154251510088912490086099017552709695658088658356559903846184615263392128891315292633290913448596787831156702417298041340704423241533292785073567800223021932547536508116342232249628127994258487164358734291424934566279246145728732654321561380405838492144890864212505267915547199063029218953116134749256852668333650709952007853053371623202358397369048651140294600043397207029748974349488230003210890962856748500140130094703368250172116018339834018260791801255168252869014433180958067885878784358440431186989974113525979893038357870766503952232977587715545792150425952818439293694295318186488590558279937730254981317145992966465156950981647424460899703619115311363825333465124188066573687549583602870106978997173538877788516081695850419430876666562738584373994583206688416041923272105900354943346639920186777045694923517718174966693686704046772342329385006117672738825871372032387933268862346825982871026939383961286322143185436881515095879850943209491365287290503333274658257770537381447007399639350371435532985610305088051918780606596118298636215563828136198396384682419098937760572001458523571891646324941097573687167248615831884244999272256823478718587316555795047952670756479333627014700767319657365845717542238833200586389649514427958225851770581743840657958540403977343621061398956610716895219071962274447257961996190229323885784648999826880531537547273468502170772397424867730499658486349127404091410147115023751869781718330332053257500390561489901588992381521690450099371835328050861867299843302325992751942837643710647176376182715726613331007029342833242139294421691772447911620821567213996443350053846846689678479315857025692536657831791819375130927763727288961503327848715308865509211837393865389388572560746977354701145941070585006134942694916132)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309513495017344054816710148,1399409255779554689429230941960204286828042,3477168186423909927,170156843362579415745483772752447839788,3098610698277527085,24341397401552581287024190825045574,2535534551182082530048612277834,15361004680216196483885260129209552103284361805501747285185575217282106928440480767655,225988962712649822295285877308207537833,3525793482629385094389398904490,1005811286198826235658091190386980350112689777652670125,348189674241891351000784558,37549328860267394590399367218078567819934581828231386174799687253257232055,4583658306730346740050327504596317080533552057248587037835828973149883,2535602256783815497629397982909,4060585991253355815747913457354,112485834443,3377247929994119442909709016781,69180115473703116683670025881042710807438806671702704804114880219610847183416194461778648076749512442,112484327163,91546820348,3377247925271176428910426267389,573443833812471736010259402189120952226264131579499863264553378632510175771613527051313578660546604310329,249904681062567996982391918669844488006,15209767090494107580343505154443565971357867853,2545510607488138138802122825553,3260942620773982038,170161711735095510561006684581408710491,125837896982744708445661719235509185284305404561810307749071435321556789046141761312137110,848835325665175,127827432761995383230417060497657578870704308942508489493889418025161864867900918625247177,103778035609664949464435867131539497991435289239502,8730112367139599519031816450009139062842155981060442824661,25475914801686240834611530360070102,97344005841136125136554438176298840561837891810604375333632729448570085018112563626254502577052098559]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12868836889554488218432809944433949414938073725958895885764053681861375351629351726591690687582029803424693601463813061376141757363042593855309153025903539432498851360993495905550912941422925440519534563216396885427615235195795056290285349610349390970654740156515526376168780121046943304147670322107109786079875415543345263780488212929441869996885874746415896973244824003562453617195338685083170636667232360316680897961689268091339657021548139087116728930692921514606028148147982249776855441378880700814240503066227610201491355812465258567405853003766972867345572588536684960095664174422093787621852039682835526527745404635713912221024995358805758501576513885033572426811943953587877888827868281936989863365570869064423332243558314040460835497976910852963470576230196914011949304240818837823623808583553392631967330896746396588937023573862097517781525841289164978273206086848749073384485777537998007902822956293886222040677428594450833944429882853857191605192868895226156661786286056823962190730807971437128894817324728139244206266089146426821194367437092304017174830605533150695428434648913581350390595360960624732126530337251462696060102351481775208038566099297698533040456087602364115565393011787547830370304912127838453922011385701072618345722843779011137669049060172424225328845542403811920643647412924914010269821305458909621716258162309889215915423225052927136891689121676987576962188132234110559628905909396720691902235682860507760553029441396128705970334919410761835948175180144660515694258324913653595979954441858855644572603187240394423331166038433016228230385764475225161666271887097771875018468940403280910750035143894029599080275350650796230570654180681022772256275524369866223857401105699807996891439050416957382586959271201989505249783971108438376467362966830403969882997503928856090762991241905890751906437925428247419271991142709652473030181002659437479451963610175578807582346974285155462575399788123815758298009262248483680650815421041122581233374748801412919681466887479380162439426426051718458147475097906514709146407651659871129862166395148243752817810319748925505161640337896573222688881751923390947181870664145689848886703374726454888926625285809091175349224113562824396380641629751382833522114908553576327480258138982333137652515288468248023112308586178917374453614368040642937246169385428434590544586488418787104442812137048686051402218777067642040127315586682181668853512213590737814124815894926549930597013916017472769927688175239029609423905217533508489546440550689205520414408592844363422959647362456993332381253007651352334593547208770011527306947648070745750843824867557207046630746527218599200655816492252989183807566724063993016243074581512624038286738547988281132841260067289451530761718756949848439213506362455873487420551383775494414953776825135820048086567327668515456455306823832403955839844835309856526309494638298)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1065672929666580662841837122657422136603677396715217003,1241427178514370065958946716100742913597552,6277859094677916953152386086543173542620649591947741765758,18580678037877940945609069802299520,279293744178296237845061762,2297839181240643429174569279623,20771693258129254581605861172224138,305889669235668546070126731,305887897771638177573511308,305887896636717873040203917,8519146871992133297895605837013138,263211482651220277404162781120223912085,309516889416123898327113883,69179814953858107553933782661142415122322218284857924834633409242882838579436539339927232611484869119]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12988696749234805339689968139421482406226951698342302085161288797681358383637981083402553489112044194121361857358623730354456650218336492897757980626650001004678844110319881243253007738446019323907237981784903584781232566962910619036572795489347308690908030237715463480844581037459372471721335019839652032684861396787331661916512502522644573217779527033254351467261248475064278173877181220255959963252160023385195830886144576584074593660968285988344432556810218744635210999303623444926512930925136525805283884248901501969204429586035234311038962008560010243295976031169804286130547346955383596569584837978332872278973837964523681298801416718014427598714541574195951312345216165072517617874434023055773997400655400479211543674949657101178765086424641504102521692466032117245349344214790698008282512578466135767284074806938212039947269201229586377747631679013573802819028596622668662418017426048351340441035193698710983128768137460077005530013305786249417611273360501068809425814262352469536059286613702738723137566619824224632259528535462624004456235100036039076815479651050604232522932743455475692103374034629514919569867717769226977456230953553945602490407727968176364937081394291025845194779648715818915420473425843100622428805960698091328182951527350875310365592444263955453218193361397926187571239382429220444416001336646319196950978732986978383334178078066192369621833686975428459513946194852125666645391248267552782403407592691463857605088627241831371916172304074836341584389857199261395696778998910514569130715457208530403917133688827325031515264705325669674679719068201480016830995422086709799495733852635397584622130770810370516595351727547049025795825348310681858346746331437496418008306199608296246272070776767973494720847578052237847805107960767133459005297280318103032545356141347668592278869034397337632537754820093325780089597677996700402844439164823581829697905945896077517598948185391944650064436644497101394186441977435770040779936787238974295337200886262515995976205394883200784245665014255632327346831941967643278631813207805844437152194754340424377920659797923802677082040842309842125467659229024124252292752239686999289350324678318575976816786427319357613413824935408821706263150427173121044059503690955074060288383873826919732800885558228474836279626987668018419604991614740534543113149898960310204980451319700527502610007194918482842391432363204285946303468028826060221132717946389209242534138407755247653856527911223787137453725465826127619927592617630811067742239404423725191408590729483384803009498845841719168912209243802251438342325095520653843070210510835643106365326156603452211182566301856662284297734399313071754286801555038965001235183443271125342604646851107857742429167639857915728115914364067874013076965570232048117868571679719111527312)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [48213143994893766998636633638170209353745531449392498049459010,556420262863683,3050362845242548135563302150980,422931634558566016649167647976020626908891565896394606291649700726,4165733060066969751728664980137103985429827347719225163386933609898882,27586266001314621794068435498050436,309522350535433719812596613,20771713134087214172995318522618762,309521759861312199807738763,36306507316255201633165,769333371028366789378477226566784522149455519779038095,297423793991242611088368528,3367453216250210653309783122833,133602343222582960454150847144895619990,398071260980120,170818859973950223438202266547733013411,769333376871172919099932834256643205613259185871102892,3819318589717717933,127330109236554065963329030529058787545140815454115365176768001938657588400953060315407352,66139773928572350568500583935631179504314261054463]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1680902537427475747777114399861277795486317933304354871418015477658022029955789194289688096849345842268313963916221645751958355541746029919837619608657063923115698217693974953035720381825761823485921106897608458939474594186838083820406343864757750050925839191499697508239789424845788973295473183543187626590637869224000178614511375135090189416677289002530314165939898939515757119070946602881841804122441852902578994133087691402700779436712569158819403661874412129882458746249159741019100373071225546721543517810518301191106034961786731002045359279857592916104145345758059634540984800999137677997132614307249956093137868413752434187098413670257443946271669253248646749503871989347053974624759301359720561352131733205577704963320142895616884961384163008749836083533517692352596361280574269869738269845856199055838442588781900127037335066791735521884314149941473177558285181412614581347910273639262115997008404539649345195389424655046065833351254962946521820664622274372372358338517656298614879328311386799331358252458490183277569325509780924023161561141478599861605886403936561783933559251725309913934466020816095666271440495904527712497885980505167935700828991209076638905425023822213786131608805862132200511031167404811304860378584673343047520618876186141994049859306268242932868896156102270343949382879471534197491047247359206389182248930722987029062733377005160070231153382199510633392661674945965895635844380282633373563942320449509173384971046374311985272040920960266031145482455501455793499587899809486363166388326624675352629123552142389948537157352812536132188511632520159485668849117321238030940385728043327334140788532869547392381961785980340296755862985159194325374554377658461844629933420148644822239344713297921864655270813105064175238604196373965668654239807554496845767984163505043251959539274944738470091297294654792646633619560640168582797508641537211841824555369195587131208403292482272975842005529838053793175463533558784708750871856878293105468384670062707097131398315427457131677930400571178065216786095323740947930378429402612688158619191217597442489023271704666091127499689348141600585514164409331743099307225099984541038192226042778261124013289186458792659446591631969749969825476752557010701253553201967574252835933296524223464317401920261629205465706223087399034784447839667217481367148459406375329058964185285258870731193814528156680391315068881365108779889745254521027992985042989621080158769201007946356676643377447555171599176779960010986325755389497650884143826691029143490729377672343082994031890116330166430379466808476443129261987113359441254069955021828978344127300106724761714865235452927480781060984998486024100064917551507124363864692515336373623529124630138667278231698267470626794404074067322119521368592682819599024998340756252782115748734277111612290126010147971298889537428608)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302175453688588153463626147220745592279777260555139851492,383167002414207952024024022901933364040995227887248621,114094941505,33264419554140552963847993113388358,159526508356994045400683799321101346165,3367343199720872966578720351615,3109815400085126236027799643523,199404727513518746641388117970764834182,15361004680216196416429445502302011265342061815962195836955943674303981697482753222143]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 7600468962573831556839165500729954554499021148245854063563116500543591556070169155734107370526713672599067184191255364930884650470619901319251445120875056477052024804027829052811556094825760639322958464001816650278828207576140368396447843174206552664065133572824612266421582881738770383680108449171863299506464505777952299883888011187638935229599080580689534210780904049881944766822419496157875558160738657512622351487510551858028787157989723225618875312388758152671445554966093996274325591277006316383934444154773879855413781639686478698894199661987661081276668781639007607137962048515419988409585249719344645358188702524827666173914885378339243488004128439650353595731877107379388530622446262553711958466389800181755630868063765343511939172818355631000743540653335143687821364899733337050120256577281230511425597505047626294277067242106938348400928747038911438650715065627563035885127323030861915937597336098819365823331352198441778735884960023602844284381165211673874722156374373244913552252449811644807227085974699945927332816392440546443007986063966412671493611146663737155857289111101969199425492596498962553055538239412674326907553414327279401540962208576402844450632670322965584517104577436494951678116470341651469015841983380525185164722757417413158144762271046572150285615109286302214382153708773743965636441787499445258465327739195731571384014990660717737818263378763391816220635747760895419535633572455658507666122462529220765417856929997066052218797425974217516094165463979434784004559218397906247080564554326559548204470690504208904417894253283873189074956365156691586799630376112739134211312360103671574124792455855693003279861878211634298008789045005442717031390779170114447285956004095638565496536333073346217226552270617979261443823330146962064589164409327108884833578286574546242000498374834057735646121465474479076383573262107454948239313897790612259188575970650206131209021556567790743275185675370498727281989234364494164718460834885691665286414925098836061478335627643383520487078427198865154500195644917074056366763721881020044461109484885879669267723557354522131424376299056997501492941287231342394990688409718318059230394909000032864922183265440434056906279118147557386256536855307162541656131041819322223654790930130282879251142283261775009644076653811621989467355705464981464157779805686359007089838636939042610778298143875320801406442937368635885365970337856928267730856233310832812209535140988907791532443061600831775421881681652250296030766139584527501570501294575472920430821714185724739380567541819358175802069046182619454285847514011942270222919710666571753448881416577189991661938704688797227642885252999415926351451289377762101239377674602760180025520946912922895200719002012662214511426919048623759622531909269687931236943637345069469270914156919047152743936167933)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3235529323366698856012156139943328378881674508239687419807107140199939,27586543299884011492598830340908565,4558058453864949463,25151356648453666738968737533437735,309521760131561170316044081,3235529323366502696582925306169458510462199268664184221199467639121912,19473411068359431344913098601670651,110874044412,86177982461,642496313687226689417155246868662171215871]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 19915166664300922289351300351148522558696440702074053938769497738463498364556682961038249262362600796799349998850900405556661755444145551035794857589183264049100377600486925237075918522921345309458828114453476449146136181098392334080354685610134927238801082729431171511900964153345561585165376315242182573061424384576756230418880474902508866098410924850500762502962190229686884553537729038481363033464895438407817714344596145794568145569114685029641444738890289315905029740788583416110670735403094226636454506061265578269888677937319871201939270071171947485894129671015677375188428176371466826719002812630524702781855915601729996718192336044117613555355095704222629000840668154843519673589707577398422398858495383305924741321650030105392246405026151190244934403537030812864814002962601590041993968021208220669855904402987226861513484056586215064032393970724264998767831384665150805665566625744492022091935476148045206606815000449754954902120941563498382288385335342920559165138439820968680321950447344854020109592009689170873333970019325027840344723096530014832645430153759282700730936171266450828868430583063121037942961899173327654130313345791008253439372193409710289567695236923539636656402936783891893570049431797118467118380277755784839811554719639147021299490209729828598665918445224773210080968753818450721581553293040324047632174608512360093348421380067260603839303574642067444908393716051798879831865770360691858079739678481206631324955392230885298293315677317875176913662680614640754197253112596318246503930353117335850904690246331077737158951650267573426163463913074522870311036061138555748087257249567022801204179455796774639501062658503141096717732531018106274012585303628734800776410675098694455947871746335304054290716220338387990779986107585173296307262141272079234516533781204968286186360554174450114044391851636928865707659778564225826575205417024361423694850909476135962030647968281997933309696072464873247406398619672031922016505108060348660059563800940293711955150668947493537402220571870049878135470143574450240441399665289896872336454750863286196840765679568987012978529772448080744919008541133107147819542641133879063143855283398401647956144907518375747775251172296714859343222285818330649175911646351335412136666321663596909296063037258879570335617561453449601345364673755572622024423710583736626725114923178865453193952658271141958077300151447219748683473252973983114906087356279600451257721536683087210947246592933446875224450219929023861877007062062054318030966570525610637463442712224965790601252329125636124257598526952343875967621300872430530792873428128515575873880610054653328710101970351519755104542085740608704449762211613911103456803249810616532343917559941043915271035087309545442134832799625949207183656561569783742817124325666925489688317)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [112484984941,3733781910583041524623105075310,696978715322273208258412699375977610356847,295012731618629172310714480,11285532914929246585205200677338259655547857016,276875449492844469414930560,4060590826956706340654743365761,279289906678977981116524778,4486097662754629867,308312833230972658197932269,48213143994893766998636633638170189539451347965620324615235861,302266581756268709793835320,2466271558737386050915598510404,28884617533862893219297084610586952,2535607095438356536056253000018,28383337886324934154755891402428119378729542982531460841889820669611518431,92451085426761529690369816678664123176259107990010,1355848461165449499275782735505319377775103]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 611665949638878598931212672014357447187893378083339907217084273569536610428080483770474210478982794880326582870540552634924537567556176801932618051628991312601302822186326583267760143560588707573917929776371180529766205171499927931393704390955429094719085491645069112431773271109958147684252944718844106490176898598786703819593538372918445481729574377907466717009001057680340051538747730593255680777382161707205400716011545952972984033412790742638484757235181664306136994899144139093075028248562535010382361666789821379931877610427708341447889194564273032978721604939815192287461887153665703029263963050814710914396027948661033626017122112653144355639326958031842357823501751352717291714217601315021065706901462082573905699070117811536735649431537358036098655893707148223201191434699204875081581126839068428783499803571833853030360132364315353256764572584440457283043385539694704572280507050186286355912698668976029380489020622079871073877674095691523789576205984849674593376585390395105651762644766526921678024830597568255695485761619438184248871440623111896597121647348362777057091300984402105870277053979483592424111250669217806884932637881268739306738814696698416500859879692340692912737300005345330689094103439212158753106823426841218625393104774578301101926795633697387390790791073777066930567233175250072937616926692287872621299889074946901870958780494746894860246347586144190798390565032148539414789485079922090880067379105145875786427889280716398477375894978492714638304030620234531629645394298231164835636170057576969086128989900021710981188696532702116062725744519988650737931204504229774265163422285981326858172706211735924567629397409005892283320276188090638301398886039622939762769699029121801830708415191798240101630041118197503256356279338278852051324549637195190842640829591330573448479446966952676008264891729736801963119732344021133207737174044032860803990796004312954559578601898016147839568093327374956421057277049234011833820918738744568929056513013521373776376735567490400967714567946524812789568151323591529498392929993079299820369450044234597650352178107227518149654390447523391564644405624495198414104239673093632636937413625451622829603068367016387531838236267957037298029366573853383431863661451261919539671834999361160313976309876322662093186158804901010257129764588883188064081098548809996204115521485768278499997705075828781762865209666847432425555167017780782812097908923090060445871512706439783113957613426590743429486373739612551119580798569795820613044684889553496138384519568103171461475279043403188249398263084671954463270414972301904547058291106025180542397040260200638971938078393142484355720823043752409262448142731349773908932763681672556054176928957681375271683855269027559850464513753152802195025798878913541183552846974787172475330822495356350507591930928)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [36305462417371856415261,5885393554064180541825760942159446961428116329781518314060,3525954288801622707424866740814,2416681425749801515345052084821,2069045076066631457016824010853710035855966,398071261112927,25151356648453666738968737533635168,547623098329697,57260711428554146196066,420058275719779,10385792149421420763507960182352489,3098698659208014452,424462761405069,20771099040865178006999031496321680,4558164052885711509,162184964378319173952458463128876821144,2505867513192053008590448143007,305894539626554149828209314,20852822958206309943997547942292133,19797969280833650696543419292232360,23041728543638316726492927288289961,297428516916231213524134571,2535609513881102505116381751987,309522350427380325113801397,4110103592824771026743878429420,112547045106935424120458296917049198315962108619503,3060334074553449714211733908208,80427868042682279378929997840485329652,3927587530310134519,57997752392816078760696,3621327334833531642,559497062475306666801768594696487548192706981134310475413623810823,25477212286176588612781986572217099,116242754316,309522350427345136446745358,29045579300823467150449069700459279,1393955435828610857809000506719036569824016,28883300214535773545715035251452689,3343428348802285513266563949996081342053695859816990676998902256020416,295011993694757048844168130,27586345210141406494302869153000388,83086161675905019919774934559399488453,538822172093382,8113419456593764877274853830437833,28042438110221288942539,3367348039703904180576147090381,2069045076066631457016824010853709767420878,252568979012039972780265916377097743311,295012731618618168333970384,58588048203174784412626,138851130853304876067664985190708998646822844935128,2327560624582138650465313663964,2535609512847130060672430943201,2812750898414128418766790994915,37783526051405264530405,862029465201638,550807455389490901999745014548993350845514352188599295]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 92854983220367775098855857894272595497437351429529370725351174518524575037795972380451569368057135976700672404758939420609613140299064282923379562965030980547623950597367921551054168034256640235931412159004739080193378546282910022385937649443060451580872877397072880957387070946676801447051296787560729111789422761276816451021216385545686232921586362438582701759443454910857703438777000899915314573276132175754950297388510066295928086408553877122300787110095110205963697488995090070696089649552884646213471841423077660613730562528418435809521525125219725594511615599902579090125576745244235044129390650105362512475326265463153223039140764505062152724512043625319546541703939330016867010598723290382783259178995552534386248351032455762142574443886524477471384980164602317403082367652761735463172475362907166940538510967892335064397406634536314968359367121185083866589743858169868478905238126345586821210605815689756724022588561440096602863250690485931219261313346914239176254295929770976944710171755971202368443691833356586794352373290340170107776333826190234696726653966532263423622065274251857270042179694041086844821464974008471184013318053433819336417421175082701090136006261151715072017676305807140569790839186546270429147193115962922214666689994917094588995092780992712993729659122972127050663602733178578109128350093549259183969976873957273045169195276939852544640860602369945067397351528792610920740877860543166846704954859848762911413282505525977502561121094683514382083941491631169615076646046949554442852255669406392084126178026856769654594987381006388783759812420078435717456119225365909718665740919094154592092566099467893442487630147223720560405284339802831500858844828829204883219321297236775764662585643981671993397028730772863071202409912978869357992370918114375447269981058925177353225963719475539433263855950631351949085742456593125627825166782295246058274504712309203843966065017421083040182598941882858151622526074650048741658933443977160552672134310769794065554072103414760215089679513013858416210653182003065050002129626241255918987603829611012335909446157632079077094245176935914768025989924242096271900937314813863196365193055430829156134392671903695682589323920563132977995532100419139541058016883729415075347411445535967124030139018813631777497578477063441388759950284280448154947007989603757680971404880359647612781570768299212895381386191179934800494723823541091395344251657511291123009540115394603894370322712250582045120358974524036531146129108303140362228873360208706916405922324051807795343787406375279233871787273905561479569402439873465067875312671684112927132914325886843834620195752454262755444060189378873386912806791276483335453912668029909446633882347347609862852507512079629270901388502426048048818011115863046268117234795867646185334100676610961205416883180025263248006298292088751498749982525214732239686751219529146960283388560869447605670563879733369729041821575374908105065608783740670677184470648724972366991101224782088886826140810263512893280)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [30830530399284500837716258462804993,30992789678532008598223669998595088,24989840239634091834669517110914068,2535609505025602478228135160874,3723869935315031414004725885996,408133343359653993318672259165964815254912654496362676353746906243,282916241343917505790717060,3733767402735228284338795326597,420060960074886,4558164052885712007,3369068582705441929,25475914801686240834611530360073360,1393964741722655566853817956724445484690578,101210369172,696978715322273226391857163640258417699991,20771406056040140319321290149997722,3723878398533908723922275445915,1393964742534417457558871813326037928651936,83493170338,20771406056040140319319091126742182,670714441968807,658865096222746400382963514737704817700009,110875225258,81092319711976897402439021695725087918,1393964740424858685848497631381590712790191,2416732202847744537838707059889,3060335275214119078536250469558,4090355797825615492788354886843,691530872190513668201787695560615925525694,3060318349957280364977865239744,3451284597145644881976825841198097236306989464227561648505783528860877,127330170330367304725403931657502300947454738272988541937203333184025669616305964686683397,295012731618618159744036110,309517922289964942516792591,111409933584,389273023884561,2535534551182082501458357333266,127330109584903715453513692426683353426338893689036611076169597524311726433479061429726506,9087470332275108326302838331419949,9087519874057114649233279112326448,25477212286176588612781986572381493,3819318589715688758,309522350535418326652202299,3733774664850516185190281850173,408133343359653993318672357177256023199914045387816244750842572175,112486952336,914759430151673843012253943252513082387857,30830530399284500837716256315321746,418007978524351917470218455604328498579977081825823860812562541982,696981374102783335374034364892250561457569,1393961414839543386097941599314933655023012,2416744297419774144177620954533,33798272643169490906534,3733781919438559667069225151911,696981374102832885620882680437318565539243,37634835091749662829998,115708177839,3369068596664085937,3763488852275532119908618775988,297430878405752606573145532,658865096222726593342039800743729032375743,2535609512847130051867207085506,126832482747161399675939029016949272689521677528638084123124315192917615073814564825214463]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 241551274896179102433024354346162763486979353802822555796048841617345340033677454663112154814121935134698974676812276237378754251905738853352958343759485301327293486766422014956675172862616492662448110904279164370340145652399362015188875298311340824280603311424050194789126767493389122004005035662426694652594568062713174200033888265865906388315642669445816458270743872781821172957775742298617103205599298952453194387535889905292771638193613000129697299482513879560996270207414970934485637344467353261206015171618885033325868118812039367403802098300261518466092814016880716390705940165188964620995169744026310142427090440735959939641708525911252592090821068930897361181825370685683441037883889669052410124694414951029544818543788522339948073756787476032453925293601126880829852434625118490416516348001850432970542855725061273335066156814936083255455280922474774037051017601986445782770697129421514969823762047906655565137387898828037954367513444224675692338711691768665928249756386101055815026547912456383637342134784188109151083604221195447674751981702378899860037825659688016242982784256700057133907198575628812428554780457869560557562618551716085937298174625343000711562880859803513147963266107545909586774982676507110508538290402792830380900082955076375215532637811221168160370480003589206307087758877093646369801408957180381052653689552337598827051488110789793175069512822661677781868777174877320854073899628897313236707961492478751307233816967419509446191885022979923728219896688001625385078169064411671253666395544642563463139635139925432010684596113757732629829210169445403977878020525784452761356233205931600418508527604798116637116503220292086228079037973829549231787741496361944163295639669227790088747231180928687235863928792620003549687709776414744760116647457569433477322037521469904140311057088875006024156237515380318686294348134055416211479720750243886570252847597427910904734108305285465685635269640755008274527513272489972287217579872008382660907370531602806558938842055507641643956011170333115792976236030313827302244744051141769368250450323091527352608733191507593899627635586484341165891796453235355986833534861528184667933164825167274598454780105615048415287960148688389948052579297205412517970744409139236446224895135461649641689300844224526390528337734752267995939130065324981955473254076807951506816413710010888800541685384692636846011004024073510517648330773017135569176624617437344534562933852596157712400220936961651077122793281021525288793266601363135730184840304569387961171439955377064063250859210994636509411429946178430359756205050139175584554369950759788816614023399523070574511467852008548486843471117694846951159895171313298647020228933659724679773014716102610003867694366159875958198316972096226153677022189988826404324931595138993033385576331230898276414123036405287922631929869753045352944210658649676429872960388859844987676714549094378951048173790311293462056660124281271029252603955220550558481577593233915679097158944914507263559351946842062)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [408133343359654006472321033739520239147312139493842284530555923973,31436801094388406169094,28485069869609223138823,3477185776999673352,3733767402735228284338795851273,658863765939916729421681056273052638424587,49820964765582762856283234761470314362171954894575522015850037,525611391987254,92083564088,84415795319915859634588284894250315326,696982703249669319144240344297030652997185,85080896392779477768539481639159115331,309522645737445869861219909,295005647204097173703241286,1109316390876112628080234278471,766340221563234026606542257080997443726493374670089858,309513052259448690256654107,757359291949905724411261166219727191304548942678503204,280497946928769688545799973,309522350427276938000346938,2327600523414226899289187135292,15543226267688442003033174813711837603021890150877227718243405945429309492844280328068,691534861903029220467111759399973951254405,1350367385548844178613751991847155157151663,10304662514638166459300327476473776,32765291012639431536562,28042438072833595486131,125837350584902067794039328858830352140548209134170102003168545596064868815285990481375178,35126762484450406379468,1897366486871027895633306290645304752963391014395703518592300908384537792654258138,15543226260451104912716719981945461762108017985121537201445080997917985418361657274333,2505880816688532882362392195039,8544979007238399989788187984376734063749382247227574124203269857371627382423518979608248843153383,573443833946117610747240016097569416465344921526890047110143871652540451212983121669253395513940263219199]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 9014643453600393054782280821337076124429335972573915305900898956480232827101183414866157440748557248286795787160162104995226693775905566528768357136218830646617961808320002962866586361874832420722626056658401646958518593028964338991030400415440082016976184191651052415960124492198875232387933816181505053310723463441695810148787775533550832244867740311388981680559035573337777787229534446631927299069478453562146350637468491041337107349731472015300396322375091330067942884386267284434564068683735611515719387593446609261246674521100429848523664323476949359847077652376051021273107655296675703887985247450749693243241491132798887192421544189063454565610460021560978682153896011268459036540017836095242877017529116241641405039183262389179721584079300123690530297403303197565593705691081935413556389513603558097900029450693056588104637140089976705933246365057897894464779903543529561815680266541625994459418698020584678623509311064843714409613926997125159919777983785549397224014683487763578533783018183758618477748149464783038821203258176597314059301944872742037489606449663266987317792154616047709244029995722133600453937248829631023526485079641038801831724907926887413723887973702303299301214943607152373521774434859226284178073116735161338115747375872248898495357317261232831042089890636039074274528686085705373525295209222670089447585019957063821907374524025642953618157331138183484581942313438486696877076212946483593014604742419449217468977096921963911581465715071651747284350766555175036497980898616562832394167423393726938080952905847673831022305735930021891395198530476658869001199873018477835816187217341905977231287234879784833592329499677577812878897955140653766840219743465405078283480957950930422943841860569870988907356714995138358055558248004478858429477496571572600453628056981931030998343317693478494534004768497209758943900792969552321365452389329031167296214640807934018247227999457250566528614202851931271408851109061505684084652687261685575774150761971215007676340102364110747729149241721247475944448031255090480918462923682264376616810087186437441072932700674843952802200996841790850497949681503581663631825879767910548050288353501639563919528091744405657890477331922583025485721411878952669794548036986084059824984066380844658996348313949457549684150228341811373609665526509532000225339412837297797667590747333285342199198401825060348915326316527608417303162909295544764559634640590919696393373377334098460444384191176671098392071503051203595038217263217271978924089642082539765600020930985085469717537183569273283248212302820822247068145309335176998651142250101376892876837790870014449206528966818804924131141870992691276564647521460106099137912717936240570178636095200771791703934969461387773998119735213358695377137167038548831283559287932259469754532116750857611960629867859753509945205109260)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [113023496256,99600937025,309522645683396065987637464,50825301043244633384341222010391913894968450218575663563977134,6277865082452399969879190412611464726565595046283461603781,664292329748109851069134687919590429307337,80425920792703791749186790071731007950,28072063234584859884795290085929423,15433509642125725363961691489786819804125901267,2756530658900357590,18821502261734308926222526698262611501122284775095531233330419833158835154350174188024,1532035084808647243983731615889753583235833130448612708265027550902447147540497342120969810431]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 73793270671602961587117251852106157268161470703144035339445727522910090332481151244035298509544930048176351934214299933299846756556892314027256185137581958313408435435777916554779619251836333070546211407034667004766450137826492381158713314892112839939433833053820863687098544305964711520024201366583793258903203549754779743682427185370130846442431213473021970932416236960965006885647570049503322492188260279111825497155553199096746030769733329711577043523491678127877318928436368922721443627285552612231134096231979366463388802954046481883897093769378493480806850693896082709767137989396282444534262721531031669035795867942220946326951361851864559299752425208165040335318408996335318269750979282269617264261915008645694174857626242133107217276196366235385245123751566391593809382845150593466298114635594680037194186956851134950544367227471646793355021905354371125465875086157734618728776245685597795283391355334406248475743811195657087453438899594391130819328805194968458210524221356373577247866643198429005251574724962648494938265563921567890431970358905756174747146833769616857434104142722413454463455327970028255652065319882278267169369842511051699628001885075532814071532228207384875471319025829800936628296648959337163419866561191036482624676888749207752929027754395969355013563103463625682254860042120040128891805679612434663374570333992563447652123573174652810066444209691990075640817991082059593458756891888129370823363734548025062346300586158304330964721612796746929041795826059095861953001719877930017166323331443733485507394688903787425289113614182250496235643871957303223962017558680431469167990824025283328565247358399293561275828453048387890974043215016852051232736288455517825041107291925182262752460932361954996226452601129324811644597393058899430484176098835388326022888202810922428769274150989517449510113721250744558970544624587463583330982964769652781038591891285233256637272484995047694200374029625524128842973711326347715803361656245577185222136932819713203993546510562135460215365127446780625474651247293116003545734483835299477509004417532946310664364434768137749635400950001877747789242389610398671563472738000547536660606951216766645983653668402871954666138602216533403286970701322145352799355120072339525306764955388996954889181788348167353133763320239791027293179082987109849914110436355868855855373137005918339336424281548310161657472701343632400524935225509238191001185522545758680650171680270850020053280320446088584445650928294914952493806625188257269602732153620648193670158649298193174633265056512844341767409928397838367353727177721926868892761295722180263783164462851764679781786999628142804159209617379189472958651809400523536508055145001889387524322380214195031754882727200760081723190456113862943928533362346184832164887592005202794255788)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2535607094700252676099551638131,1065656853148608214963592684147428872439877643762119293,921985396192463806251533267818976231068437240087491207,1393966072005841728276278274443048301474449,11419370059877689411143608228974113613646115488,421299992220602992512157717303072664634399343217544644823290032806,20771663547568311732479262788137657,32765309057829366870724,112484790986,10304662514638166459300327476474644,8073681079446701841197549762205393910833787676,83492647709,642511599809138600658772494793726065521439,327633950487478956175995680,123317222723173012349072161,4090360634119189770460926128931,50825301043244633384341208718111956045809721180505060760531791,3367459260879326734260854469582,416360866146260038511578770559596883854534173488067352529596232684,20771693258129254581605860367643632,1393966072005901155444564480752176604132347,559527798598618214035625727988646834624649006526575268577021670399]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3502204639014654444070923140210896440032592585793294772582150163867492391426773792077304541489744573110924088820786327973535811880481145737148022999959541890192883938506684464007156934649388223347882682450999350501047066157877480467270420978120089227333662982699113080206328796291489192297986450006618200558305109032813041142683480508825013587421015556168512172531591356705766589097327956827868482407570375779945144300506962751739964031653648905795522640664297162626266150327777182380739654488420809366017053199950770645522405852710314575194132825561595512135178107169366000953111579037185715401159842334193150621852622919702208610919720739390772093266126407110581113096172017327090351154404427860180740991626406847815026598046935625726675751192161084805972181678971599826795515388011883979523262175934674930593829973553185053853473687254634685541777182230139440313393230961333020111145135842048439253927895000282191647584255993817496508427848578895199756673593539401874049329303205389569154991278657421067619403404762058919653621122432835985384887381560623465859200401753886419864587491510384543500299841921485538506478385036403353132636578189857824559580101226278316606727411386354769542791849355145457449194327231409653475182868784078378554322509206946301956003059806915945005441495321525364194281407436411513642289531004897969271650452702357634247855934769763737475827990666816163251180956850051969232774658944112698194303166374663930967682539214602419417579642830333325966554055110153717236212168273998403480894379622440355820351068737678926754539331067760090583413142342618719162719412878213931450364621971374395562681764699339276123607272352990080376141992580601994192487305703384714318118558346386677143572920995669104730946107631582396176842450976812664962233960948665117125104657809273376803377468293425613934674708524376315102791680575208179354903785263808593953712644468579049357469322998443038439514478084882777716850859137609568669220301641848404984585875413265444269643262041595397559910193367319484354284393991789104666366727685649769160018125767141469909822382034882939273610712534519235429582798170452348987570213496552614981688545470950744172144668989729643826588174869750336312367809329847063238539243910249095890452357756473132775909604105171804363338018586882326758953808704851704433885821911223328493224928392781836359115355576870074902847960333285838481299967571796055469175876542649300042076056025310873858258877941621306783866836354922613751601982813006065740786488171303258893373151233446814320417598844910917383528589961096862395638541353316497970648651665174812674470479153509832608296561772047831799406397165083201894736365267080783477131014646143114103610468652263597580270431421900253845052222662959092957639550381496977753479072427541198601287237894966097167930230356087732750423427644)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3724005335744968292979558855683,50825301043244633607370455390251074834276971179452562490176563,309522645683396070820262965,6277859095043292024867180384416011140341651400958694831168,297430878405752597983212609,2436553755013400604274502841411,6204260381255448411174463143353168524638246640273836651745,642530211922093228260602117121942337008870,25475914801686683592498096408278266,309513495017344050518045953,29045609021056702000208238735570183,44215688104092760496678749343361496799707040724289,5397422868256738511929983410149545717218882883,1393964742534417457558871813334837511861572,766340952314003715326676479235416849947726372592792907,419654487663278791851988289131500745232400855748067222836048999766,3426885220092157369609918166366,642510937061211531882984864650832961647972,83493565797,642530209001119204771914347996292895094119,4485992062123259241,90986728891104365381163428566806027797803606717826,37340479674949056509316,24339961183164980600140794237695365,27747594231172838625596443376530823,20771376345479197524226893251720586,1043088755346383788033072286877865871102040143435305908360657602701259264697023995311744267775]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9672739443654847736682419988918339317839861994330514059096684170478491458406793316995706619168702482640621362123870347123320846426481835269152192269745546967315346315345688311004193912422872606894308330625654592452228137276283874458350379693543708984336397671274768960089034459468919490313201684988921399772144328138894015054974054892227406264600448161659363496736822376086294904061530522362783688457587088943495637795420309798535837218312699206809524485322031573406440179505021224279804159753298662222340173485715016584110841430309985388261475335461360119112393666846325123734661938183939379806649463741217317124825019910604494329062638156041393278352442614117359492138397876857472298799719608285875769830271506877340482249317850759550709374488594909380610355783596607851692925189822563616175441234152850509777766300340754217481422826296439546540839948697217559157830674848395687852078975355372516089729739225075276157681359085612894269258022633805229183928322235549555595767267843610400622213599059170056398814207266054216761773764971855953435540848709360198184216722713225943703196617482732149601426350162975811714546451538930226466986947757606307447031687418040774733587273778777678854034511746410318918994235075219458918342462890145896390716539082314278157163668449630256547506977061186845462248133909670051326242723370527364741359193867265746439805705209217939065299896056655820271276292082243131494862413324637805387126638234508580299668745869163572958396123551642822826912832950656217111110877876801992925030329452112677032494162364514657383183261045305769828500668183907220966041206629049690677513460689120010206057986728591653485310820981366065441175327426837009003039223147481170175739045895374355656266903112094210896764191336915007628110116379379160594635821379511939715149810322259672962719912088263677048744620186326866967935699761562005722271738248091991498561430077550542618723042499428704725452850764925327724711722579324798819613758422162114163051571267157054573243171574806625761302645850664183515611331410626132210077701287766059799791281999337910478658304521582583909549116046918467069963533927178918839307068264766820206137098534186321423502272167455175764924161766884177991232504886182570847092073339535056745334150875558987551499503365854356884462078566625804562693555035129518325158868011902926491727362739348787430143111438490709190081340346133837649686433517922681859415432721326451802030950747118435210126710819262746187044156354896896914139880968628621898766443969208357868285721123372594953819286385264558400029210658561404005456514177497871912908351848094846350821758575809555588837481484599190226912761353886436234449278055772397854206127717541362061012540791559104239728748447619812213731995309384076652673344367518003483886711425101449451929210233068026412601419668352344216918489047810703420)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4558164037853329063,278652656232033226807000790967601857778811129667523703624906826996412324951725,3525793483219680904741930710702,1677079670756774241360132660506202139965158,50825546371251102471147579376366461803210011504357682153699113,4485992089235240746,27747505066844438047993996780549932,305893209298920931505583917,112487020334,3783298311641361334880150959920,92451130240596766937429865844033836642526628329265,92451130240596766937429902112399261330312929392434,696978715322273208257969869420820796487476,3793195786736214438385439815478,3053422941706883204565279919333372186837432681444292157182148871307863233636611937,3763492480381408776064148617059,2476106173970254769057214936935,36896965337597374445417,25962752021863695313050303571736427,30019174585550968207919423057213293,696976717179873870962226688604103273822063,30019174585551263409874401182168944,309521907741557939702282097,279289906697023172663097202,19960188889175517412317796097079157,114634504054,1267804147238135603462945847164,92083697533,110339471271,102285621164,2436545286334863663240039086057,556420264441834,90987442808988583725229996962283982946816981121008,16949257887739018778840548777090405224749283321,625366061003827043185455108361280531456416271532359973712950114303]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 494183672803275011370742759700354382783913174856828513032603277408242917103855799482251814062528838711425488271037841283867298456093098027530400007157685544895241816393147427105915898585195549654656625809907753973353589794671185062358162477050384301601039053322362297249836256838842501216114089776162684450391157236113320425272531805557582954387763176754260406409516811444977343560890655649113708216290975439813319333017582531803998040303226038659396478856337170533611532496002606001153748758672590493501783568924100389418080397185811601337528736773705258666630375903310763375094460382111553925115977886793047142224142335049103758869263236725059026543950050390411919132454832392854623770914011923792164401307209812017343555601062049941464442209683900607863991263880094571101997373388766482086817329888662053044228511785727751503302448337504670985672611596338582940858825138574706150828563980667405761235306617173425447544849857497963561796019377830613620628974303538575716393348607348311131458868774203584317093281753510305891594155288925458458506183208979560072343268544218046703721702150338796908995163172081982448181636409554346547519449064528260730653186129534393859761837976394096044703301045226421956887581505018395463706082640325174792023118834618836208449591692922310981303236195359482147582829213395377600425799790847569960537398089460808643739185865291742291359482218539322845518443725313446141700668673248032259662072351767662491539876085796969867654234018785554393519675064035073198352822059880156270125888432348051026126133507634208370724472991199958105004860614308785415319070269263601776687469951080045028829825918804184629729787510878840578319401392585824162825712413958484448534593934245645952743969637941897694890155656120108064074635432941362804409849662809841479451788665864163743078438946721423021033990080596376057329118357483725627879658405392676303054549498950496265809316695492132450260162303040130190912704983096462035552086975275999502586985807235418065285262247577035407957578700430989570649529809660152090532186851810889447139924544170456111783509920377761990280417943873926562473379815941271283786146093919507576587249166921507598741688662150835218503391768729210712508878034158266466991313626211189766134712342552582351765060779343393321371792483856972094104691950093494684256982307766802659567807268513301244173721133730032988344640888842810088264759108881283345754225013634349006424384443744027048243308192694797654346858552773783834186918483677248721534888594551849793605414178324959602484439533112566168739827796688646846345651537235981247574266404928433675925702729274861495644255442930297785396849936945272573081750130849119484184409326051862727736907158948543415812879329128458898735836646359050302341924834172043246958971465436129073425831962781536343445022008101513706889660172605131147830396355447428841338743176965315283799113993949485)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [308312390509119294735071237,30830500685095894941917244101146630,30992789678531565876365900969359367,499230627412056,27451854034301254449241,3945617310974359642,19473460629487497931126910947309838,302259202175828147773618448,20284687640629609219349619707820324,3783299521305050670673581521190,25962752021863695313052498299500841,3356919847899056987233917076280851799588395965652023075254698865768833,20609404308220521720150790431390084,102822164870,696982703330798928544627355298904002083208,5174273840196140836223299506832253498824472972,37635916100801136441741,499230627412366,409778847916975209958007885272895421581450517453068517026086959525,252568005337581484279324869556183087527,628633566075210165462821740235907424727980269933561887413787113912,3112712113874772468648906347279062476270104813628100202654431620075485653533374939,48213143994906557680482371198214805397811989430284350246533600,2476175090564203125058901195234,30831758439430987263577782385293810,38032189044064855057100502623863761576083426749126819891764809185157826144116591371226476574678311187228518398463]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2887563552408307550472072449327045304052418463967596292438604097826195340553447720905450011430773073300471458663744600981547197907464958676879411672357824892714967852811735600097469632234439002318669036847257801055024676067595389836823965051511462341068056266770260070908424779872562320711503227231381003913331752425089410853134252550056102802883524492396728769912041121117782554079227225998705392047656152520209643368977319989402968260759903221081429988106911788385066649361245367241680685846937874010692606425769017439222937710264973501290334544178869917566580747993084311942790724783830582673918030326352430399963215072905096735114302452629434850279625609852983036615094177031374141423542813441043527103733417001518112838376464650904471956842893975333912092611705425835319279062585669530678686740265498772393509786213993728658106379603086322794096568137272790886061977721885811689195005027696637479399028166920270127114003544635737887196357710645250944920204908067437694078210117795803180906075354183902392973281753898168632765246433347935651175683404430309113951521317605632015584745098721513305362209453901337194745112787361823136129570185627868614399557154533972793520820292588673771654719588278062526812481689918946395618643457555704568540296490656248975563633305094653388302672825826735738287716565692108120869651917581302439053541888698114062317092423831533414092036932529962130906944966322808176078535684390280248737126376567600697620606383855519459961199678562599915559653986116417216851929095835340723348258157916794418680845709492206980931098257584636091062986679631204683326315994612627659581123300940665084839381856138416254501866293612906950752298819724519721515151638494395677515154056614918769175732242798968390893490978601895582670802999417617682796357561246853699490620309640628736859398640046871462847954517984707537028593855420628487988854143666739099768419669750440581863914165879766439680505985324719139462128161571555715899663783358559841161104446556259977219234901501873089182873834474792785940611200337007074584362253935692755969866203621976949869976164875290611265055669671040016707456599644773808600674523963669705420770826730002969892379222533620608019654942887439727357588813552314046301907094842463322417222046016355035317663058068952256304646328345285460957533028794905128394626252879400186297486448066132821034964014498844552654903185183671757736925483127216079660443218233816142205487543889471076119967186648780142616912552419251916903020593553234363761802442138865634207059239581486882401665490375812091987747275840659915094217391011302505337815579992075683199565699717337997636495563173424679294512638901974537411077394645276985120168865294919873087349192550752727340546911960205412373468553000246807769858526675015008586091620410916161923972494754295566907303952479610518392405859868661696272416765)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [30830530401702795198825279295765027,289508164598031620127837914297848303379218243704821643692497173323021424572964,3783433712218764044866278079074,3525799529029460675010841688725,220755175713135663318343814300229353810977573925766480640296543857983930415857,27585315147302701476153288563505922,3801394362704345859,26505456217019194344228819552466449504821161739974789375518171998840601393,6228810254617955777239687126364391347258586794694396754739,994192927324619753431114774768914258085925463874891544752691048529489368954474341849447185280,25962752021863695295038099790019457,26713641949390331100035,10053553918373387975802897573442929263933988501089994881951,29932335467473264964304448417671871348238095123733377104919464,3653849544369295039587945363485335857939220587358471502761,2738454679148805034,206045106109583676890070266725567052717,1095609960038537416606447197933326699033795018439998392,284977305199128512949823042425127814950081317326138126212075067128456219114491,37340497805895800077311]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 101236898398368079648315766711480412048894196274162681670290515613976292549760594842450572943842633993339900158302995740962383535917500725930380463271264563541025803086407416591076324310580770213041295772026220937438551230976335149718816169555251656846013574944770697034896992017645990715486015296636084341956791913581082642164399438685246294244671425569203026506188020861826137914196088185712597407053785459573810924100986604479394044188836674147971526132654466729812365548727549305550259632549210954571704473444764633134041718966821602442723920157146327151195059762490204425401036158028899655148592888144675157546033095578548353212552843954916368025404943249452667788898633187754648680075118918710365128706821336848557525462632279693860391752993370303794348724760313732538196304441099159112493695461295700995073390362519339999912084725127523584917781559657377411086365370450526360100895617901577790202466344592567972106260660382751315236015402622327877859942628433143461938725418716507629104739838209537434911729033783476835722666456340557328210933817018333160184931022953449248607079365859875037699210308229925480939269183284691623274594726980558357315168878330740251824713216127248108654073893143928999152511291889778044082327659836030249914471726564080668425659197465440158364572150134477111286404364203204909814578838820409736842202956091179060096739986920110627980429658549874889788429417529288236276360782138284571366181449432577867676377308997062301892921848648692336212179543020443426600192474154808682831907193658591059558226328673387638569291076165762955216219156923318903596015349912790675615060700621012380787390871701241970578950605194545442325728758367795636977197549998732069960362591278203612199342076655432569967385155439281354694346358518919885092946149976591961370078953225073727281259443311950213674549741016945871559961957435020884745124353587878865553853972129529217934267732528393813161291445614029982907227990279290721947520237743026140325283119790164276212619289810313905051266857621891892265203689624181217066155145762916916095499683774469315779881855549911835200635571862570918839332791939959911087784505913878451163088503094568083053291996219780630962335424310651895723083277436481674867409801448712202695722414732680679986864164002884720085802016940663673104768120852939867801871111539615894773455592238706968445895643685410301500532484142955259930773421136195025386871996903496896713078412703148522295362693877720994117389455353775570656689429267551273942552510769939535963344074747986727108989796733491140767184176714185746407615354505535214776021158545247284138860504860486268979117062624750920492461399406011332274349822491338608552592171078376227167397582335001256035378347475091133924708681460185026892489428586710834940209216321817079313645145011972019472452)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [63276839345237459669318071868127170037624916304664261915753550,3723878398533872666537954622543,19148615211296058764698471191428178,37783490022612003601491,309522645683371896060460116,498099428380107634907987044,2535534551182082391479542332520,2505848170377461705737317301388,6253339165295631299157504202048195475081707966475608702357,3426731681347419504913536695702,18760786446347856180725180235487572506258509767933356435043687095707183941407046811057,20771564548633681378251501148061110,305892030635153131748736451,33264350189599225584214020752883143,93547479530522018285024025032232871652645535497672,4697656369637070676966671854499913041298570519913225318341527919174114025120518564339562094868762134062218721,3050464403865959064571037171170,463024983212657007163201565977885211751419107112124871519932383763551335579709578812402603623418589359830171617508860,15879524547425566060318642952098449788654206463]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 946301732855853005893172189079069377113366265000916472282930735241368356357213728557053487318329033124433281766094096502022925867633619081887264169878740406782166729407081370312214759154040375311335946664159525170380026343983865203678198987800063656306506917272598340244276714799962955950215750396431762462417392208415151541906982522330723171944186566626394909112440045982069727566673273955052770354674993795730319105200637016100265049195338662602238083491241091637853496364700246316323573906632250096676303258049265735365506888053017884698346592147983355948474239849620454126035735663087742400717596123118295175417589877789637775229008523844359952890031846681478256089193341737350358975738820806730095151086774424701740338466236965160089088938465566854344818301740047005781155089401887817948812496492243014991703596078173582682444260210278418721096485778190836865372732142244865102653733309823210828314223948229317628137491999596942176144943240980710802742151694015265760651291752173238967748174345316270512217017905034419512702163584089223358144387390434382947882935255574953800298178593721182326625152286251029837330020364878390162877255659802385187825593365978759113065407127607817586749019688380121151265768438584340960691538048808033927993258685389062889574491786365224178994114584362295468980950495452522861120680180280262525059627917985707866612435223621815796383982426940946587706535919170183608718069388660346726376240219361238280529699046869403170876478462025566983195663314968832532975052359689322023195564594463885832899356085521058908099413675344663735593943677696948078750312364162953406380627361281977677867243786177300423312742865291446139066454932008996749750861112687080948529492930172467275084395748775318435089448566478940507212427811166947213061429658294087217312981403748080514457997428882168789980375451985581183384458769979690403112165182249302206193673008249759657190159806238754254391212265741992682949424007167599093784242744334434968583457683822881385594624805477083008007662523000074993186606951566526822166638710202702661633959019386910245198753250385738972893884542673703276205165616459374503753569337233434066296884942807349514411936187308356527658697965891191296213433761557199787889381951714009142520015889835173442908617817939514702953344895005541555913322505852876347745130667930124595904149272213313905635739204770439984882233638883144662748679323885377477116057874733611532245072622775992649576078015729553014330242689169839855722046488442559947716857571567527207233759972477709813807520043094313261886719426938786422041905271946786222730108603124919683441590390948619719370484218192392291734565994079605286797338380508927125298548864212298287181145272417390163842346932485041786700096510229907930482804396304174717703499862058717610642117204)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [170160656782407118145964350968360615590,763347065763720430155670873536060886925388150106668880,5709682305685905060330537908524863111183286107,3119749143249679667988830240612,20771663547568311732479262788468583,421299992196059103999167676750628761597281690267747990825052585901,4486062439456849874,301054553586581523403554771,28272963879487597832501607902998698462755162904700160756126248512495992812,309521760131495187533479918,1043088257841014758906998406299171923618127881641365101295957422637443629944618225853908566010,3050464403865959057973161639931,25070266642262174233784937615015935]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 481655633397691599037107060997260150520907117204326534157158822274721227933929633050866400259205843622967715694068257731160184395729573763562859925165444761703291080820157033938837177057619665344209510348709692509768677828800866607010752769589983936663352117141625559350484673407692465528493895133078526522598311458815937811383242804137798821896240206515460861758608964672829653025905881547757003542005847323554920519863280457335399963526646761708990162492724297844613298000814209188343089202483891307269472869984919344137859730106851125620963801579425311310131083858094189232491933398799825540904877229412670691655473039556829256290071434432817003464542667264139390935035333777024919333951483454711282618751763911550760008007185315505828464261270919569556079359307257275926620202928118132929171661167916319999590997192246563944984420863412613665496650388288933823787831228902760751091597978088191836124132805132330936964725259916501960674616023676993805189659150086690337427055050011260088111785959074422028898670907203815776284478558522779748018619173069325660829235845738027504648519773454533344076609694007809176478452986909793607004750152710905874113853942910024861464284718911192786937255717616608942938315102863487465865298726665877250525364864272612758463995381599757906939102873461543626706145448079423768913966806384225161760628802643950728541132541217010653228807334250615302023148110446267476158900518855171187232874680881084142180846386127766252554456092519254764245578683143827360402800616367320778048205313251928032273557565578123113631473957456337910634244978646732357795862205901339805931544485626280108804913919385575414957654933126318963620485087778227221309881251023100224797444717332488598989562455906108809201116542910789041609595269408598592676870450209669795857571598947438918076932608312938058613846769336819320793066963750925901829198743628563404507835828015641587903685940178409854016535123031368285621886805816437370187468484293896323934130586922732334984717001104907622952281467476743181910872477173862302138625728211428556244288973887171856811204568781744049730937612735359516348017209177676470488348470703361085890269444618116944296633411356503439993690716344402871502424560746840405869847171790640068333876651738963628671062403822241318675673402767373548957897729987315120420647288452398741777348524694095813300853634146842261980763389890867936783544849536218547963942378391239457990547437285656982599956334067428924299728839101645815068526354285787822278841753489812100090837782453218767264793208734888049484607176383980909320235981161407275655293491187479620967794053335702401469029222689792344216962565806909121406187629281962989616282679458088620731641483224151387158682318134219173201330628373954197735170796057626162766238198173402452212992239363428653)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [36749823435862002286642,309521760131561170315001954,25151445780136495340391726604140645,92451130240596766937429865844033836640327605076070,547623095976039,10385851574174806863568461122814094,6277859094680236339556689213584442838377749302258512609479,27389365033388322924679693340404835240199912868977719848095792730347585774,10385792154261699374935314304483571,3451289536271081622962860009470811233385492032906574573610905868616013,538830815649816650001628061183011755472075297056047452,1328608593064991703392811674775628544557407,3451289536271081622962860009470808573631426248441121858864161225621883,13738636638913391126564011959955643484265693568,279289906678977982727242113,33264409607090053692618271624184202,170159277281444832740711441588470661519,1377620553474752018812712568677894888800670,28272963881132700655392565488605802375603597006823611718263858862442332671]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3989425997980681237497368563853800818105182041948401833819805172060776614273599007484664579807534129823862925855983198123556466154708650039970164360560104366884414357335442036398213398746987102566781485094508130756902447239260540323329289872353486900306180488655547421589531079159884819841023605625824943843345091158058604734923275357662992041567447969595527388386778618947168491460170185528301223290267501514249619777196953996304302426852673866903955331359463328952969305618871525956621422014696176588329676045587419844188886512028123926056194842064073403838774247949559200281610760362034468009978305091095038384669704900707841180631648955992167134598335583889164218416738698937765994633063159312511311419457419761098670733931577166201092972301824277100643442789486558851829727423602240399682600091991848927348656061573106338024510907366510961237429227628323488538242644367478305403253744648122338677354606081531186892582181586374001695347158702511168568497626028786969602607174575749932722143638898890288240073261381381807791699940941346223408948320203222588426120989965883957806904996478697034419310537236429213969720258230378561766882291186252586312193088833615281541909758376797745688522817477003220662993622674832578131458598524902215412771249095144513704390190230467956290887650520115693613267381324276626353002367404857873366598784825240109809237312314173562819906392343041371917322701199259454090615849469953773559661823918539052759483377907522491883185379737696527294650752993495922545716662921417166384095219793212401926806409333615794574656667556618118200637098330245579827737008068536713764103940199027231075522467445016692087032945480878120707139771947909467768277052174554733338429735611543402255449656013240129157832452153472539096887533103398366610230447244222234148212830911154007050162969407438535137837788613372951973772584373952541851481013814701064934610975923945580810546806183905753960483808358532231128079067372364529305143297865099308708601146304532603591211537307901076072668330571495032922375864089002264849046515138489684080471333953525140960739355554569287718646941625885215276961465450357399238314279513806196029617800999009042888610750467327499792131575116022507546378067318921298849835621130295806322377857185452656698714738022800151256199364391219721422054531370496891959774763536688717709839032987947307020961589621261136627594092470762927469217341961550615513423747482056143517093533772602947968343154636955695367750707925363867932158159200972599488562742389194658778912633213304213922210772635451623501892588396878365459693709355759551918721843570571587151649990987645256793187262077397321450438786726482185311984874155816132193682864956638133644887390429271384132086558075594169998744587788933853911979288034424878346825043418234980313161073639312194290175581629601159060252460244782432956)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2416744297272200191594118562433,1227285049213577089408396912880703525914395683557556871,4305958076245033722,416360866146260038511266369548086673612672227218823255214252802908,6277859091390251985568992188405029751856750178937191973726,3477185772704252767,51428221676668944265781160742435354481710527409412130152039356,37783490024808610939838,421299991975271991425279285164163655012815105387250097583459058655,2476109802223759500195539108836,421299992220429369038728053233709624095153965427048043284494468084,70000468035445114557574843005001280342279896735996391877654349083103308153328100321725388545810121727]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 24247132081168877384623397477312765671685063133531478846053026640764834084267288466722653817825972126192265262028733622538326394888674658562068438574481804688931043409270939573057326224313041525513724808730389899849368968995046105286858417205544926341385575068622376686602845688431142483600959892044066080944497893645055984855549376239157170973286279572813577922442797784603422500886686210193172705336112043114581130041198321222334352445129673722312677757952214209338062326767328212662554768058845527748590347810485626474386063116111627675997669043604721756436108111737545768824943352308613516968161353287435206506922349166471370511363034644328278890735241784567871603683409611179952370499787677174240220627114862277591821972033880051730043917371307036996386654751925126143547732701133336686461818080251661015353585343290960654546606171086418091641646189851602694354834884651538037207422151209670378755984048030511548213399361365664800417949351025538476052488311453933364177839144724323953824495958210472375356310228474386215217523393044385605962173519332495187361646321170804106232727375963195949396971890452509717642715273964547148340491329495895232714870196766866479019937175262617629963641565846865592650605990805393811782028454655006376321299705184922695717848198616077651748863171252162098920142719556534711648529263408382405243638075499342528860766079307825177683716780737572972892570167966117539185828550690180201578055865198160836269351181011913378669547533852370549093561973513481912945878915159039202601493682092854480790957379723034805352425308698048226047471694173737081326955771706514998614287331767241531941475919207681358825543926351890728391618454032303362902109504945498490439052675398750558133796902073694341994596080857354141104053840648483800409103891807602628032651325547452922193138608519899138344513619691121923071185917944747844010259292369321955157591454201645908889164229285948809542219620616455025874888137340308089039505885840411381786306637575492943218837486316782866012779989010556519461851008441142992968205502506584633831145305461735614885105172609492794081244536930729448346349795677571959595250699141302381119107048414385879626886380489964882774145132708647872626616001202160628949427126880582538402094413812768393957589158050235853698620065717599934611676644551991269310409533154486763236830068393586061151117782718535567259603298989872985099497186042505748775603691984857125754333859374423099819728375914976191863292359590007821902333893480694612260761638978819712657457071967788871572296320953936351802080889164353601086504812241550271014633168368270295296382089914207970742113775164443766383697777977713590776356085314164163388361100901296598838794485391538644046939155870539159557302048729856611197215863975084961759075720564963476973)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [110875100292,3723869935610143290387059754188,766340221116974119332152020073463834549643499954685152,3733769820882015423174544147682,3410828215470162235486851861154724960965462138187274031318937461769456,50825301043244633607370453396408853357801455273375034497746168,6204260381255448438376449462974737161906809718990632305915,6204260381255448438373788410725781205107632250813810656512,34236005308429998671297410330802554738801415433059488003089817757425779974,34236072708301688302883918306237664626545034230400547552251500415798756715,9367370101775883924019416955335313506312626757265943086450,41525085230386306853642901902017452024366104124700873707697620181110932866,50825301118074613921779831403767800145353800586316559181333918,24989077562165530448401335712138656,416360866146260038511578596332363075490702517129182236482953201071,30992789678530975094157979703690675,3410828215470162235487584217686956335469445790644189424749518936524226,38772039634039336000657770226901527420170654221786348600116705,15057462665805926316555746139362606028903893590759610184005497987304901158225501406699,220755175713135663318441902995407358122169859801753085566013110738735447590380,5068886334290466541435910102751034668161284887870114985319211817944566,450704941506356594977866865768095839054906416694479461674370770950935358478904865510170378920792850725203661592184318,15879731350035505624051370049508146998037005823]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 789384017433735322240044394946402691519368092126613295815208874240325890230182915243713138953307369974852189651041848753980900901949018403986183263146089287402271877129951776985580898981246448330536005316789916040527214866785164511242451687549056354355147104515957806154337573917924254278052217212699171560236131765663669094242007176264060029316672400786013214020293448580381599759841162896309241041115911914967384523199500466168708683866042080781550204601290874388118214505258987501646730064761218499607104188177770483558965683048553472628535273105783859452378320779124759082548674278578894582099953297600650747911031979406046416402029831946299615787570369995741023176790984750699764031900711805549047461523657836545155808761576454104788181692275891861379790436704985370792299901570436073760421683231953861583558361060284094389617307368485561107390947500288900389076622590497027875903939052927738242102380180121502695194146480775240893227315388307961726835455925748849585212535857509883454818244881052322124997971126366027697962030383933608661286213750607412063311097287834034008855304849883186357239077708915569523618508926084822440976205911882459548687301183430451942038980496547750774621368457900621954079130296357197438794078774766123156307592494571431110868511872026016169644042834989398621478241746756666470883259506383898436308859013291738572978794914118587999339217324348975264355432606894367819494291565850956256340326869066130336687492603302132145015262004470567420266338413878385074440546876858492052045086900444177092078659707370661843066190712558672054088767272959657123618745792832414906012192844732783828806900688146352743694150270459888072141167277790980031745976404729895529463641222255356886845085083721479561841557833818458664319367516031903988997829961156649429405349780552605502216935799265642628560824406207106226361137752015995820697613952100365368584341233165412937962439673099639156525650804832309658870878675743824746798875215329778989038694826332763523389971803537431416543482569309952458947176073812250618184145706659615987100882827554086806721620493494724675407150673876138712491791669366097702848690509857870866981955625829727783858309977891909893120119047586433685000159705130750341827339827568069515960907647591660467308310828392863519428932392089622549223032412036921211049853286437062388001516350927826356534832820401949636453429731072317213209364489052580877040887477684639612937303822169742598315708198259355972238920689358999762693296700349924965168345144556175146182705024080458269688506179622192661577439718305584377366770513128478977339940842866013941644263402022831202367851439059473539569934445704691902959156510404902268878084645900394979473312243115771996877957512859386572130320516619649673394016494580001538408432942225152746017353264799016)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [45278866863166590362779527685880905350466808585873166040511539173877630787,8207545457616699517648825474011902729291712346,84415389671724999216816616271646443391,416360866146260038511578770570230707701971256699901302621523068806,416360866146260038511578688896481120586751046126774526678634776471,416360866146260038511578639888506852716727588079364156635300677626,340167203639357455625772760011638273277162738744872078554943299236406787753979,1399409259918265690466185287187264953436159]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 23878298301157912987208786670679114740220388887279765400672198414475956670438176539119785503002818195821285292593883373024471040924113179737986493194300276281893778247238371930982609219078029684489706295882490613358530029723974149792327112880091143161190592295171692431252737209410216597283252525950160040932669808343659517476267150243699842120463443087776412054796688629212425193947177637544424678530740534008304498091891647274501117807082370690153389949242826218389641983648060180650152404137296370861011994083031286278740626046071597150947022405763834325942078262088311143705567070942821788733825764078512346373827729659707201672796809920943850249608286703687748318527286338989130239702917236779937925751010547664109690811673835029077468898365106387916004851208906767007478857391609984188936532662517499823349543717491125405170661447746398831799188090253080597438799735822108841716639150094695529974766434038704961606572310481667994047828290266572777536792600114620374907564677183328013998181232181849693646212670339606114094253722857154433876203139717464413055292949452936968361487492484377924379080429655060093529923347360903185455528005854705344731536669376360615351544659842935849720109832648557222465116555790169127797901152450840216054242943467071559858540203350557344104815627274604468337826545672624646026036327942421446642142882327084684027784568496243870350057157694830288707038227411909146439517922927307126645124517435456562080212987730184510946194328698611720251900230471611712454862954891063774983061004018855099588214933472589391249444365863868207605453741967960723374845036140778655943837846495057126929889294264098542871189344059905613008063138388043600953619189976667516080545442789663995757532215030624301745571792454453353061467489460822462213066205818953506313323462006561541958570415128389622853848806907785099572876732923403619406152519223563354008383184495802720848141044290647833844553560975037557420424807129338245694343167119721414535939562205914442588914216389729340201505879474898160400592054131213714522979893108635609219612289204990927430722636189033018605735321171934109239623109506827391724680888625085835094347617027566930093840186202113970515873198226964769655374856848515731821500884776425894155888730515503442349207211402609886640279525912370293919908060099659272746335733895830826721831786866316609606236853237134257186894708864374651303879230024780822003645528633563085021860072717515782579185428661731220697569476300762448621002166229533900276447614280529145432976536183273022337650077287495447953786586715443663541772326468546086367390527707592631878247211817279070389367422123239918913117809414312033633156128493604722232222529825157124426950227299934022939964006725886987770071397488651621536655946552048)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [33264409607090053692618270818879775,255111390304730586752534879,19797810805165366242174784928139661,422945496728860381387468424173530828898008498326860212894023207423]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 40520607142750328152255276576726518564940096190214441093653098385535845073186691491749343945567821005470474820404424259714090152235153579259334685305158348854500039085086620082437559134611607202339699485003469655607023501573466183450106295895889748470523981658255408119619067282064517561787383995989700723979797111114655061247824437694266883713880768008129747034407322541069703540987402865390104905230691690565693447166259446293136706372748429575802897194848848511047646455416750742580364194720601997321506475066476456659505085897510389667634056400767901565895499405440155983031659362318719899251078930812069402500387521381532226756222566429534284878755074490042482308304634977169694504656482083376551601093178222281057154431948844005573252148201321246954135932970322421877151249952992257911467771483083572757255452043781534850331515302857751785784064209092672568372695665123062132359375200918550201920163659750212735850947914583140803345074784899213166047976808955706843675827402091050277642063686785197992534258779195854762025687882082141815928252620362184675824575496279159236522701095760724280143520253391096551309239757588532295429854112517598700159460256979556121541402772604588758578063309953793264172398027538510230712611366841247874676237424982009260201875021779289843850880753413774914771994965909757902582550823887824141850812323988971635961662866385291618415761884144939500603864116890032966659940675671578618334992187545347980681709990622659505641447474937288742479158299088219507423204867469493116804653633679667311611303622251039624141516331323362184384907666688327094122037359644086071749808064761816092294070707695987046114194939468510814981025048352359867286276333972369989197454984760128031139603706397752546662290048213768101712784812821762205994132520428420201053105610232839122472344246064303004547115661164154368458418674370611945331889310933941505187098699794394514907562600117277345753365323420640337151125999895409383885440568659769874297295330592107091669666679597804265975689897985198725076039415497711823608472640293462099875575223993746469454166158277454232440889898191539950766265602808793534215424493177269819804956658491888637934042416448716900382030841938985099890016569167611004325011508784932333560816241151761376135226346964480743007476051893721323668825736446263159554353076181805318711810741254523473470513455251789901924773688440400149643446126100638328429939523251580504637395139405808140309696182939918712784430793942367546949254420453979167646324620243761086493854528649746426417392257778139447016458378099200621985725689751699241787964619347403053995431680176938072747971704118233194188028280212956601842387851393446428366645593580130418602911328085627403472646305797396820436136142539418044456105454277505)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [757356003571221733199925234149316528324170936545626627,6204260381255448438387083530646844382767142613214066297378,3410828222098855251788217879468102733014022686380717448317399393258052,166171187616185033736987177361410181701,156865455810944566955363599172684892875,50825399230713938224457339970139191497336800926617097252817831,4660955911471325873984743751156758263487354619433585897245383964535398265136647485329764831652365133463604223]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 5314042921320791639263025528996094365151174656045702957537204497051766084759482860702206057392859409686307160225773100380646735816382784243094365273272061463602265237314803634799721582269796016369495929493178188504045750780211225791850168035413722019893300425634487978699466790237320144945074666620686049148118894584039420313697616193938103662555409751794718533124822896929422682527585731909312088547161016927167175506605795223506967690103371757772242868928901092812645328074413115316778518822397857839770115811414961421296268948488683667458599120559748761983145500622817167189156144545564266845937522882201983028436755941386577583022483059614281041566243612091864062642524748785645559021765267110471527243432908404329186463819033524525631001180893420705015337284578766712509731574765473895053620999714210860653971841777320894841473204720762262003065743983091791415272489652933249622616014679577289703810534327339882732192285917138304473012068345835641275209274473056524390363806204288408678923792302631137699106393607159475546229640212593504676225861844839758681194201991669972008032219265048569738777199650118237864531307236141954312422024094781028629981458916628465701544871054832260571445508228307482429108855340687420006976217710971142607844890672383652954488717746722222584161475365387174525030245361694425933247067052312058460742197552919639695800313550252216366692847640047858495891808922283686984194171274276926579301915767672604625494829873965443952016091314507938577778825334706044614206607717337938841971915685325717750175181612840928072161088753813846817109808858338415684498726851588057280511522634283649351416352137463275363993582895927964139950748875908525464239151368344187469084023548451121709315100977478676322547772093632389149654304068796573951205782273507150511179669508538472051279170777135267627934579603046994197018121542873238547917945257607339933688987615377681106735813347781526266177861892033010420725086718911557657260398384547092112034582269337297425305729279056173061859274630309738613939197399541900305284501229210054264109952197296095652876434369513995804879673210659358456854736546808484215676292415841672364407426701480304751824109305608024064467543860870332168316565841266745537214756329706755687939877558854469778103109993089992696385568024315500388592563668848940046628777782386383721681424031061156455137017609576387947502249040778217812264802801047858491134097187995678124155368793724262340519940842462098641562853976842475245217140438186083873831545855649919990745915745818804384577780400041886468244710853384702586410659038763454600180215073716994421594743775122792935007535390032643456498464091650065451748253422287870298463047059102662019042346178019109813340297130865981294612047640771083164727536940342184300)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3367337155682124784364033822007,92450684029690152978506498309242740273938862886213,24989077512599129068293972283936070,3070215826380587320551079726408,23041718632864447039367595415981385,4485992062660529483,6204281346496569798229406734497713286155525454723550203212,36750111991717219192142,20771653705707346338470061759679824,24989166711986083212767897655889234,18287275372408392755012758042987357603516861785,24177870319380635522144524471192922,102285102427,696981374102832883203326639481998398868830,139213740610850934896288347365232899535729847389545,85080734143412212908225375046047026539,4269898481625091436,4630221644776754541,3981659298641628526,538793986903408,270832001112411451891305843,223669134248026608568683896,223669134248022210522172797,228505427822291087000522114,223669134248026611790433671,228496573277049315358854540,551988126633357,3404994012746763664,393640733724049,3404862071351430548,551988125060501,302259497341730101502037399,420030623600024,3404994012746501529,302259202013680962824392090,4630186451814731163,4630221636186819996,4630252422512397725,228505427714204695943630242,199496669594750504970538405,309521907705524744099876262,309521907705489559727787431,309521168826841096689241513,309521317409670403855240618,309521317409705596817264043,309521317409637418506407340,37783111678449780805037,309521317409705588227329454,309521316328595364502588849,309521907309106805178387891,24647768764693959986614,223660869926533203548229051,230928150518874904297459135,261155133526670053709991360,393664624479681,2684468656881683907,2684468656880766405,464033369705926,538793986379208,538787543928265,243012390822407750871698892,309521907705524752689810893,37783183744840985628110,302267467199971058545216975,499230627220944,499206736465362,499205662723540,499222037286357,499222037351894,499206736530904,33501971603159333490139,2416724952245134740109142937053,297431763849446150641569246,23319477062019666857440,2900667821904907746,2864621430015544804,35420937519715296005607,24647768764706844888554,230928298092827493973872111,35420937519720664714738,35422054412444897627637,25238064575053739511288,4305962458183716345,3080695257157225978,3080809606366514683,3080809619251416574,3369068596666125823]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 74338698533953072995057563299205600627308713706619228614130158675477037381147793323527256875349271974704210130429907280457285709645826640526258945063155156461345630991180015421486849556365505618165793046626285746005141174836696466210598328859121959702633856292274924991691094520877642114223221771657416369738965911946132518773708581272617070352501136795116597314335555043049853116851172811384098665670661929731276877245711414067787258760029464847497102943504109002255817347178995390972074337015907341937260214329257303149885598519646619710199526140519115555016764537237745641631338443426749442901953029367088614032513851935801265581808661940373181100893453754207864631190093462010457098425793642769609589505134555725990681617541588568367582360087743167271554956501931805786999922434610869258403278322349766516111273751018367135673712796048120681142302227381649316634029625946668203292095737314399202971701734526947363190028272373160959677941950776644113480071205902889282413624849291217126929176119591802205436191477968274386746501900118669585622812190981230695702817547028411352611349171212031329416160793862555752424140411220978994697409528758568908952287024384944581433685313350486442094571277932777489855679978577840377557918858372040621816371175663349826816092795771616670175199237020432910546554480832243833264059872994537653828440732421847031915316768491870093583638330560882204352963261186580319266848529770401204877189819278481043614980933899198016290387992258596976837415071207855979270142065012200503345885831440260818810741222528993966563615638237520046986010773101052555196440291752745990582512445619252666189068309141469778488731134761773776577060325798733861068370689779430497959858187101020914766067305773280823465440305824408691860082394140626122459854860287116259585913232881377884706517580753568270453299905800322938087808468604191277786111442996563228503871542450707467845257970746455205823282703723648000791418828123310898079889635387768533712739715842090095000617897794112329115429480430399066762304156027650453915493019324984688946135100949988693803790575082299497761923800901650799014876379171892333283668119702708175899889950918728809456709415100699697297070882284895054507997572438036387057152421246263765713798860212505924482824685473685360837525366293022929988556595790825499842229427826285809815746685876510691777780905312724782437481760609393433513730349145922183978432873103695398426707143587808524285202310398595372603519408521171988551381856211696768721812871309421476516755513904052005148292437969851876164729550563643138863225822181947685464235925934136330048930895926374631180020601947529756898739312811042891738364321282561157149417543414103689405172488741471953444121948410769178831023764144047792770495057409302471845398019522877356909385893489471919002418923213948100453115396364993181139458067200146064618701689344280144710649961306068949237099395819842849296366025451017829348520615608554632929500024721807651163316467229770769362017075371867958558496120680704058016241299284457360945091468310437269788569903035488206144)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3080809619251875328,3080829409655311874,3080820614368153092,3080820614367694342,3585291941550214666,2436495720376169349639012371980,302259497341747719458082317,302259497161586142177218062,309521907597407567254343183,4629977527157018129,4629977526081441298,543192570940947,551988664094229,551988663504407,37783435950801519595033,309521907741557948292222490,420047266598428,543192570351134,543192568778271,420047266467361,420047266795043,309521317301597208548691492,302267762383909433500454437,199496669594856060234288680,199496669594856058086805035,19797553283410211893474991456013868,3675383749734682157,3621327334833540655,3549265342749101617,3621327360334908978,3909557724138589747,3981646117386997300,295012731618479604097109558,295012731510465797989486135,295012731618552189046378040,3008628865952403003,3008752011254713918,3008763006370991680,3008752024140074563,3008763019256352325,3008763019255893575,4197744124655586888,3188915817355169353,285334240503047353600986698,290177175409486956194090573,229723652944902799149256270,309512757039468324679863887,309513052187373504032689744,309513052259448694551629393,280497946928765282983104082,30506893262559936794384230951702100,273246899831278692857990741,4305788717898092119,4305718349153914458,4305788723266932317,4305788723266801248,212689866983696452170703740038838636130,297423793991231611942424163,297422908439403290253020772,162181556497696453617683797966828359270,37044485240390422318695,2436488465935591700976024440426,297423793991231607647456875,28042366006442390670956,222468326815498380091084397,2179028373230283921283397471856,4630116079847362161,3332804472480747123,2535604668584400202544489123445,3332804476238843512,19959753134280950566036403993202299,19797929626854150348697509834280575,3404862071351168642,538792911588996,538793985330822,3332927621542071943,538783247912585,2684330109825732236,538787542879886,3332804475701972625,3332927621004283540,3332782485469417111,2972595670350057113,3332927621004807834,3332804475702496925,3404994011135889056,3404862069740555939,3404848875601022630,3405084197127868071,28632319499235529215657,2684437870556106411,4269685154086538924,4269685152475926191,2972595670350188210,229723652836662449083403957,3188924613448322742,3188895999034019512,4269645570057326267,2972595668202573501,3405110589701639870,2972490115086307009,3188689285479157444,551988126633670,4269685154088373961,551983293222603,302266286428166768788065996,4630177654647836365,4630243633935437518,3332927621541678801,543190958165714,3332927624226492117,3332782482248191704,393639659982553,3332804476239761116,3332782485469941471,26270001170362353864419,393664624545508,2720497445846666982,393640733789928,543186126327530,3332804476239367916,420030623469294,297423793883118828311498479,3441097576556482290,2900650252535877363,3909456569066868468,23319405004424555056886,3909478559836294903,180151495297745367801319162,538793987559164,538792913161982,4630239227298991871,36159041524852363841280,538792912637697,34977260665727725260546,3909588510464167683,2684437861965254405,3224940212033048326,393668919512839,393668919643912,3405114987748413193,24989701502078774816392750805176074,464046254608139,4630243625345502988,543190959738638,2972734221700452112,2972734221700058898,33060582938425235853076,33059466045701002940182,310729357425085795874426649,2684437870555189019,2972668251002392349,2972668251002785567,3621331758382010144,4197796888597253922,4197618762344845093,4197744116602523430,4197618762881716008,4630212847609859881,4197832090420268842,4197796888599220012,4197796888599285550,4197796883767381808,3405128181887946545,297429992853889096216694578,287752387290181798286282547,3909478556078198580,3188911411792465717,3621195377330114359,3909388381897641784,3909478559299424057,3909566502781341499,3909531335857557308,3332927617783058238,3909566512445017920,3909566512446984002,4197618762883682116,3332927621541154631,3332927624225509194,3332927624226426701,4630212839019925326,19797929655872503819723293088960336,24499978430414692044627,309513052259184775252430677,229723062036479717364354904,302259497341694917129949018,30507289400954952147174474691399516,302257725841576379597606750,14929616436357486114359244732944224,4197796883228544866,33501971603159334408037,22138362821424872443752,22138254743830445444972,309521907561374354469703534,302259201671372181002211184,36896262505542622793587,26271226347392419581813,2069001871613449264028400753681441632472951,2535482557924872072731292913532,24989800474418070210788005243408254,309521021757150937992023937,2416686261008466443715965374341,2416744297419719823870529916808,2535530919975171037148501790606,48213143994893766864832162446986470504535058754297257544896400,19473411058685072660197194968878995,138851130853265659298470146949904452882541411487637,297429107121780425292926872,27586226269958409709451942761746330,29074987313809031057307,394962075606286481446662533986300660226448713764526644480615108509,22138362843415642263457,37782318842584285466532,295007565881622818643398566,222464489172058329090510761,162184964378315537728825239904514789293,2069001871613449264028400771695840141954991,23319386809697280741299,2535598623363961233236098174903,4269685154088374201,20771406049994920456817099624206269,170159277251727013371112424793306877889,289506728549507508555955926079632519954034205107605764351552750504840681803715,87699198038342305151011957856408497452767790419909,29665679396960923832264,5885393554065920326650900060067530571981933962159874559945,229723062540843293210857420,170160656782403490482611189653387399120,309521907741384206396116945,229719371822828707705016277,2436488465935465547409900457944,309521906732505310017310683,309521021180690185688600542,35126222004113118547935,287749434874240527056588774,1227285049213528019626406442711705702065825750274887655,32025709556336937324520,19960188889174779182181084745191403,297422908439403283810570221,394962075606256555740385464389132318439822429627818912414325198832,26505456217019194270630115262108312378982137826664965580870677849149722610,19148615211295320786583016111525877,36896550735918774505464,297430878297611231344939001,255111390304446878120169468,19797810801536521937337894925258750,24989077512599571844201533911388159]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 12871354429271074569173836152399223617060513809664471780862941299439715176318230838990615199858993758198619496582720304085745083774340152914231575598860636002006308121046721421968237913033946031323323282260479634466495961608631987270552836769019217193450103548519488950572617950245163229155753899688080506976426756157832349727751581303936801583206694551089205831082324801369162075485196514114739183344730263667865082811004964765060882716039928296486847045416221700936061559539716891394804173181275652607286062158893005332189394138139738197612857776576927931445849889768923987331730350833767139687981864985023794524890413547882268755298050751222236080103664750587700395562695383240343727899785052432473130352987944116278827282437834218188213782156773916983370243305825562142219704055846625251190778336559209001284106613131781072605115740609496087674087475630830218871906079346253180189083614877249401341342229801772041237418052686550822411573130443408577741970523402862028955719304825600838123279253219618947373053482395299100253983149546475959531055205474603787017626596967020834906823976830386517887332584550231911605023485872759303928893374430678330451332015666349561046571241355082239689602239120192230918953366667283259589305872318705556875392500875466364455553784823484086846951373002784774805582629807160663241286273321546041789712107471139524378869770433638934318373569092344796251726877457380790059226668731329883831218134421524157559781692320716858526920762992880140467830183712931521648335562190232440741795338297508920545300187741906100246091404809169886164646669896508961443536224666474729447155739473213085768557753684793251087373918452540056000966318768675314243126695508776021705360363793814204641547765485829034143438137996792729325995506769555419070715510235307614827494154897841560431582599644019870659240501483244232006040938019502833341740371067916556512460669381275124820965127974866431776799876401404260166714331237981602559426164090940366491172238409814309583356696443903688449327846096331968888937546908870289956420923889963996702931227196412723235966703120964249654830197475883480759954197289621791482901295565324125212756984214714580006929601511738102745547383790989018945232323908570264853703026375621343029396948053228643233508804245153105878125204959853796947294458896907799531810047525919869884339434606880552842581543029585110123980251429188840050571470656573153419266867579663889871030153581978205625540960343077271737121452334262033096752711095226944061396245873991052434982369494236599643189088735629146185623692662927838210538060835998097120783447100084403609546003417467878896527881352051495898369461522554403607412700318785301904727848532394545576229177445370563725000086054864780084558299832729141356230707284238368193761275808532992521927746548816346977747031906746228860581590634565224427290722902565434860386969933685252040146425572342921101817676495629563867996124021412387081143146028982343437260874433038093591520415562838211687972820385864035821176179222908273291315172085727902225906198784338928499739702201306075026035525593037917774732678697750199646992127235244350411452555124432086953591519140403974660465286845226680850084097115034863497516994725300249305375125042910729378570451209345417726906131048254374436707112422297408255993406638043354279208717984856854669641559108866848405871366693972132682575821953473095750199206274735647702304960384323378723264132488140871156019425599656393219495247136765381639096191810368252799763764754100284959634203023229485421792740751051849253874647725209498689694284156569047811761784917487524198877099122040762165490156545290561764524326408495882017580581808631232930924540788882915698117884193983652702075210114228595472432559404524682085885)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [341070393287999877031382135873687638362688756696639439152338494339768302489616,27156453775780901244952,37782931336518767955996,3909566512446984222,6057140809332323080748798716178216921529981934213236969507,3370388297879916925914541006618497035422733315778049709956768505712712,20771604154251719831275347082104906,2416744287382799546939723796558,2436495720376169354037059407955,490433462784084,490433462653013,420058275631190,525617834217559,525617834348632,3070233959825105641224507445337,30830530399284500567500282699632732,2416681425305836516741895049310,696982703573920440273200889880047455752291,17710874126709763068013,102286086254,3773381488715303467134850060399,696981374102783336587683127520878750486640,3763492480381408725489834446963,2476167837747353129880640704628,170824945994332724951062966655589437560,295009779274642124650598521,420029012856956,3367337155829680722554127011966,3773381488715285452721039757439,85080734143377154059456550792464060545,297422908439403292668940419,2436459448762604279900755611785,3525939765605271714498201571468,718431830330100151832983311396068767225868488599851149,85080409565402373894641550811883786394,229722176664830570510569627,14442759427285245025228146965663900,302259201653357782492663967,2416686261895963906239368548512,116243091617,14274186590751499795348280106619195706655297700,3109852876785534289533557624997,10385851574174659253587074427441318,2476177507087226326479492042919,696981374102832845722641212280020828737706,2270080311458844844,3763492480381300652298286813358,3763492480381300652289695862959,3733781919438559667073520128177,2476148488144612541583435976883,4100204916478988746560422629556,3367348040441701879324831830198,295012141214655422101901496,78433863403456934176259075675624460490,115168039115,302263924560206647998697677,31141527145600532697295,85080896392779477768539481631105962192,394962075606169740715269734741297538159798200315384981457124249812,3773394791769313711102494691545,85080896432393559025671657032464126171,811318243473660703065553964796643552186589,696982703574168035538302628741111670984928,36159041533649530736866,10385792185695836269889766020141288,252563705030938630862823896467777966313,523473735339212687660437738,455773889440793453876891883,3060342538067312797528396550382,2436561007091750057628170211567,302266581756268692611911920,302266286427966640489877745,921981742036880834194885165482206610022229408094966005,37782823236945384198390,59861433933177877938503104520613256460077342090579264932892924,5442024358653637598002861585449728943632732413,35422054482813641806078,1361288994354340428671622123066641222127871,664309614093431903036346816948395831873793,37782823377703542739203,2535603459658580587915314549001,37783453952021460963595,1883916177877529545514623675055744482201872,111412498705,126431043286754875682499599056212092365425077997847,36159041533645235769625,19797969284462345914264404980551962,10142066510860137600106537113407776,111411974433,35420937537307482050850,25962128096456232308585561372676388,631625224633337783837866845523132459667751,516738854565390877122341783988622582852036334103823916121153524011,26947653267193727725106079211488156225290227603087700439907204356083994924,642530211029607760399231307950915949744430,28188912916191250207023,3070196483567473495281719103794,24015403058947364315243420790772020,24989077512599129068293972283937077,2436553755899925141927996182838,446026555709142460887200361753581037292002485478248759,696978715322273215515362268381656463921465,696982703006022882148513063877607265587515,2416739460830457217862635639100,9817587571284296297120094225223999,29932335470471901617862058516409711569555017192859556228452674,10385792183275918631361845849280840,4288371794185216311237523886409,28153192869368261330572568872014155,24989077562165678022353925388423500,19797929541008758921864254892298577,37782931477288739361107,80427705803212490794168719457880068438,10201218300473376920909326763647431034658673347777375392089,151636192295949433284882741298903378505458158031196,1238086332150018865164924670305,3060342538067312797524101583202,84416120086063570990265105936888648038,696982703574187872802667071093390208586088,3525804365470518820070296277354,1897354722761518368698930470836307205786360941628484776895349854828729757479129471,297429992853818712708567424,17039108837282380971061574783131665621480362370,23319477073014783136131,13793682705884182329864727951233416,3050435390384140055417203773836,309521316905196859664519565,91351301642396645926135422827269756965287271125396,459410555597603895490007445,2535603459068176440475290063254,131780146290430573385044379,2535528505667360333466458345884,30506398122813768730704140727701918,76740511675305196190107127728630299621548426183902740490244523,309516889110017669915693484,49620097510050388937905359850273242422650526331552490293481907,163505185884777625321891858855469142460,19960258221071419885235932112900541,25962742190879372964781219954839998,5397422868256738620907394854782036657358721473,3050435385071477768792365126082,2476169040031660489190756143556,3060328026086924428792954507717,309521316905056104458375622,24990355139255811107475573187596746,446026555709142460887200361753581037292037670119068108,3773396000105323967916474651086,37782246776193080775131,3070244840157428127491185922524,37782354875779351007709,1990753878692167527460882272738,4165706722150380125778034746009570203903148514033329279273706581709289,3235529323365742494979727972480722258928894286691309941487105643172334,152732541553180992604643271181354560912524445438452,3060334074257869426083951694325,18644517419144028249815057044126975326549594620,10250347962675762610048677679366827390539037240263105466879]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 3201829505732154540059015572576045686079805703878457509763955652623900644976866057210880951233015526733468589667715246260355872817299416610369525375663023253063125747009816429043500188706351069773861913785680705173111641878589072082721138120246054031532183857691627402375435861696217771301621476284093569360559443091447083088340177833530209181700947598740174186577024432512107548735568611105371071631905044841203100618750505099215722088737839624713323527263848934682130347172370206030102625559024351654672533413574257152352695120471771222238429304881490637010801391559509920332604926358024836567588852418926413763143675110566836795712841658777626517891042465616339890410874377113347811878171402516415375642843160866452460652418073751369497623331398714000427728341871376835907856731126612087570442867636451543055007467518546222464989067000176870107496802979189739174615618896460835300690529975095180226623286147411024493428381688051127815654109141338732168545236182149616580853634224803143485287022074028728773064534259076361108053432933767258250955955349425274782936999594438485789545806641564892654073739431689169193581428749808970286475732145902895310807344500217992606651524801476090809720448355016835369162236678018810990331315130474532497146051846705244396540009074445455847008695289462198831797119557162181565323665961492405565598005057074683106831639123694784764180352159975998358286010201028351399078367889499233037940652531023105039219485134776338703986633605724688576317395448545787219040385276915809385699011572809177673929873829160382892568992886398029624135530996463076452262709963141478466411628802477959262165099111844538813663330635988613025055391623447065875282765331574053630267375421823218264528354277932392882851197792521776906293487195910676606416835955726697501822052242377946183656112747055852482907884308305326338488688014758863050822376747285870379769591335121742618321253981347764558931895754102945908355882279087024011514417862415219048120024748524552207213318750218079606801013431687707411118753425218247518617742166989995958705152165065151409601252116351963595817049410964410124807492083132177998999849817393841392769288538271856181982576766286637684557804200305829798125334808051024882140012745281870076274431344124495060084600277873101362554627732150157821417368497884041901061921701584042463959753061071113164528655788094702287641080378810287945267828190376642030899726528684200083664513226689422003854887843988171115609462458234169643625533865159697372059518861718585859083212109622142367476492216318734045076246647425427813287941686193065725705531725790257782371128141116350959018648646237985986110193168930344881839302487546550346692465136312627460105711674823267640971473477748393194888389956552580760876752240559397171467954657528512570014977125871147496576889637605264063369351774195942108468345681260680156155746472165693391845631291805375967399027478364642267842940343406407117438874997576199479793120237666107590151369221633568637611664894815646089560210653163638175256419490578234808755541993182049999976518189192811668388795189124037784511359556555673006293641953090329373310053272984446597115950844962639469010054126552192667456771533689624175748193571543042238890512054318618666115845260204303275472773050384778012100966459516850352843982780298506531825197992615534437900296591371440291717749875029865131730288656920)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1778751056525909025943564237358504740859499665906680298511451442863793183576969742,4659163627484135618354418036256620144371101229330077635099,34831073929591257715229,8965591106665461183856938516129087990931575337,29665319056207732429355,309503606049121927511757356,87699956280047170760535184494934290032076285465134,73446166947294522046476676377814185596773341647413,237941385572923511346893051401599701558,83086567334034467470168429595183436344,85080734143412217483360249268320096835,170161143728586561350351380676416426568,2786637968104106747906451127421681603652883371895587859292894668930680555540763210,29665265120745282654796,127826643285970225292970816285273911353032579175186491124062729963369545904763636185616991,87699198038342305069882319441801815756978785276538,85080734143412213646149181190763696764,19959772941321579456357981559214718,1881891328335020603547405013632,1881891320659878027793502327425,16308295393163787091421410987627140,30505942512520507732438192972649093,295012731510395413407617670,2535603468218860605868668310151,5397411960608316209544642996008855171534312080,5709671415985549354707040990286425612628939412,11463263677204340705106874959490401371073172118,4060585991253355815747913470615,2535530923518062800807100437148,1990805862649948913304943874720,295006827435278172752597668,280500454478867054335775397,1881891328040485209912439624358,1393930177250841719617660561489968872870573,20770663211000237664692967649858225,4089589554484499123,309521317013296446472278708,229723062540966451398529718,2426592200061886076538619450040,194659046629931421514093242,170161143342356528699699363933955281596,45677368190949369993752153367073519962155180806847,68300752274561150891058881131910534290635939873154214868734658,1393922861709602211814303167871899021365955,30911660032862813945169569738183366,2367171069615529478855508906695,170156112561909234543367636710230610638,154205701358856307108271455250190455565,2416739460830547430605557748494,394962075606169738156705074765714788985733792060007833188208399142,394962075606169738156705074765713166373156040708244749228679418751,84416120135575130884025257987127825300,3773388737842498116879488209813,394962075606169740349626634788451845391223419458370298629233497030,394962075606169738156705074765713166373156041151020698572017292244,2416681425305836529936034583510,2535530924109403459470811223011,309513050025372972871341029,114094822374,3733752895034952956850417587176,394962075606169738156705074765713166373156040708244773418203796465,381782168697245878993182965440528141681068449965795550505236452349,18824314544744735814026500079113215]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 14788465778761341906592200396104946616888874511128164055895307748946393667645145273398389522811676986739273479484353711726308125582377777653759429780973805194716733723699684526087164172066127562495422505917200262862677346290494918511915702664244280692782717122022085619865521469157045209901561216205011094762386089373604836980883313754264556997522487751285870890967578254971616618131395566856964262510758924860905804839416770428411160704777757507092524137957505564418763563823140153425120289497158777864002772093399842367038576079775021474604298504616903634292338952396172530570941860674532321055966603239251792108810252996257799958272357816253999886711230589456236907409624401762729714807277270437292725378291174718186167947184548354323716247446264495333118106669532587072484256182305209366322835226285912574845719507061832348663881473668765764436346558886921427522480818115041381024046935948191306228631771163510229114301403727297370410472324226150451229175393033868394568403873247703689222793703048705144575998484941201721987582846891196009862111378876211982360007853863573468053780551095972488803251598445714209439095201811353511190561131497940506072117369357134015169715510461772974107339320585993199880591285148981665497148576504870629686466717322666018097350576841453691863323872183695637434575529142933484780911273320537062918037846276448319964046490347377860232753258954803972920855154156987960271836860588692788883182990657144298512583262301804490492614371546985344274607826866902797930677615969284122487223093690060922822873649850659906123889766775033267178744653182258371472598577466998821645093392469803511471490478359398231023932148314779976495977011728090334096874889455618081768069517646777251978395084424833578873603423708732740770899797443225672851297125459175890625764766705478777925253371218189994257796784172162518116563508900760846048279983268993398555272597733498306293636073221771504147373016221668595385128580805163806390107537921343261339042766231006057606840697520399321376091551468758015370035567686489611433114614975837378671209699933766287447800446942665019174885090102985699918225776964903816134794850140016633157590028397661783230844236440456057488028326030869318791011805562351523536859878897889281715177211992547940958216172682994900664569257970528497897255221602130341328511824054519414943492829916675300080289672582460201025183356054108681354388941450819952245876899148340086154853176882096080754599528326862975884485326205433853315202279276835255894792066822321306796044940556218380585143592069481978437369291051133832956498798945980709387183472959863188288524690514532181396664667045107456701108312977598566643609456440084509055797423775646059371403178343551660999946740491415706286338130729828641962423502726787971030710605737007945622378739141873484096797341654991012755198779624011562326347955588769441118207088420690412999893296868627639948620088966454091624602849253942769608641455662217105363055430214725799567077115024430952292270730686422563511139305532)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [99037871517773590297284867405674107957,31141022656657273672781,309513051142384443018302799,811318243473650769317371824905845346325851,6646319050536147369676808988569894228966823373,49017005099412220117898102602114214356354035881981236835833295,163513380423963068159845985589371524560,696981373615856914605422396938591485220307,5885393554064180525492207329954403137760699401912814851542,295012141214585055775708631,3426771580769407234130739910106,5709671416650406979227041929918243225537238492,1897354722761518367053425938035026163062410692651376755872560384910929883546047999]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1748280289680750213421416527400287813161799385676131825360341538518559188791214256407526268325913578419013648082892955762406737299117529653854069688755291724623898791356095652141300616072084751637153452658077656116579428955550047969401939810115800874945380118932651171611019643516627108186462986736053564612009860331160547700523648232114963700502319399868491745882089899355472078755785499660155222111599658194972766436440893493555649763979995056498881276212712555454358701338744015770526214627630208460025714514184223876163998931080044909480483736356424334758743645790405390175769598054373788889826915932752109120872949242614890005000699647637752433563001450690418943469764356453763537069316764507889627355872376702645292757475043028803538935889824081924905449399120644796043161140345945519356574462328502932363356119790194061723674883407915964142872822721652441700647446192437756789541013801242961131209398986209472704462136686161039458771411924154409438585970095956586914770456718081978414997234609539886215983473679715753732627687662869185162002412491284029039793291850292306925664419408789836478200296038579853699641991920986302196403041260967921891362675473028060985520988424643993979415782119916264230609084159504428773729156697238631892775266090625817329170876472840356031363016502986646703967042853029425914220595339335731801235890058954686089806665696057965814629763126078408630389801808597000378704911046013031056187945849417700623388651151536243659887366051623413028611171630129221061206150796492438033246424896009370239974930966324368402130089223734696157684217673558396420823857445735070381965530510401847319621426144400688114483915021034552169055646571293501536889339629389061021452015251941299040827737036308863826440468576680376688227120961693057570005135187226912976055758069965855511591143455763515809513803657902910814863061551789205735933562877608887318358212169472891293435277768250583898231798802650730870354068933896653737718216272240062818230938057135182701969039105326309357952466690690292199330159391978060695845592914198619223083859916342936135268077172804223059063565343310689295082475969430127414664357595276769714036204925783970249939626172142257039675394680779037018695395904415177550025998876225028335586675457306694013888653275021131746396527312794773450452691278378525934820972196403240927163801125418376547689156774194208147788457078342625089328228329080149355076388657891029042159400112892942341846275885202021519855539326758442941274936283185262652893903347904721609933078141752675138836675678156190102146198695370060920484401337489096937884075098080317399991190381862862797437357149898509938843708570888049270872860925500834011887979345219980396155380700060919697057576659042309417304198554795127333498474352418413465079564855211853146640632241552848870495238227624410035242917812482578346983226437611299948478424)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [696978715322273223973710376501420252354063,309512757039222006694499856,296214868171344270060181096,303468423089032045108418155,2476177510334213595597859083891,309513052187263525489170093,93546810241304922229275094012591706419995981174511,231610683930849403009783473529229991100023262012324467553236297844214928824085,93547077850289847438575627186150502130732411672409,5885393554064180525492207329954427316572275639467797043159,5885393554064180558169284981317100605237832955389021181918,394962075606277501980602772918771216786836505512147849373478082548,26505456217012162616998548977087440209398590616068363293264647672965158911]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 183055132870270431074866483241054938635176271957876640363460341176580102804785020974942957005431468467667410169016701102487236081802273795927564935985540430406574291502373509556576002000807769948777656098712697923241961612146338629512924435617253378835877212770963709166922360879429347713052595930753925355216915215341613665038603121047879374800887836051893216818721683936407598447168512200165719268599299506956116010742366838303018932613830042659505564477769266680444366689874123092253357068153112383940836567427685654822555602080021473528450024551804789232924138936153708692004909989829772477023574010764305759663832295715732851335320301098810256852456960867363740227757127251189394630545974367728626399273884199377136807697474966923244097802881424405796964685859141752633697895782337975199085106291097570916617718495264447409804253440915062500705944497751710585087522334530321087958934002185897065862706630029450828172472579307298852597872418750727698324246212671710187476463251304373820804281888509858146509384766361784440032685681475099613116745073091063954210523868074044991400159633302324305411853271008216115305331595457190108663896301814219614680931941687009945316435601866463045179087159915483899922937940258631915981113409515692713374397074093938443658144963311983543781848863822204737369016307395419165242143443622328722350834856057246377728200837428532654400302889902878939819909808006442770700700829443810031975227991484164913794336528437403526155158881931200586531812572153635307803003283918162469098886159749175607195447712915989629292246518019756774438802506455849262160864071485323108959292774472447097535668810599711953945912735012605328320172170546102306360368341844808198251584892656083400766198003431811216596068265329279816449736833987840096249877136960993453298192367067147785491616314404946186053360427578514953218099806424432031120581147354500826197788637353198267254085592246766873985574444074403017768691769751953251213208343546912304768357480184750309576315474111222629325483802413806688164143786143819427819840415964864806894436952539544491440990153527216673848884001362107360939557194885151687735975361093052899023953269939344436532058530244133277017978305765326754546091480765012236998836125355775899950637925101582551005845614417067661023083514641535791498312161758596098582646418930265569180928507911794287604298991496394487398510836592719756803600884034553060506078359429154423598650233679439945996697146484232085298836324306705518205838757316436021700659695321071670644168757028716509998788358560953837528895245500946807730297168213384583891408604358361463519746427566386713887957390441693644943393762672875485138940067609986160473180083535220361921869346426131268541930809050284069132918732692119887155550664518497766935581907665077504878388989851691307397202515998919698207807187709421400923183001387585760566760375464763935767408)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [87699198038342304907623042612588452365400774989948,310729357010754630154508428,267202714842255575938422929,32912612669068350838930,2238438614045159419119593085077,3235529323366600863114027741956581100138523054628889311224115053385879,28272788565777516021282519426991031634697552018754296360252128962248890523,718431830330100161803247965082324306539410166157072540,718431830330100161803247965082324306539440952482650269,718431830330100161803247965082324306539436554436139166,718431830330100161803247965082324306539385976632694943,718431830330100167121701708480448624355905563874220192,718431830330100167121863967757277837719297141884508321,718431830330100167121377110698627683364784814309693602,718431830330100167121377041363105151006957757386381475,769328624984236460660967931347243161294469256740526244,718431830330100165127535047678477195987378075358648485,718431830330296183055786366626101726204542690947520678,718431830330296183055786366626101726204591069727742119,718431830330296183055786366626101726204595467774253224,769328624984236460660886950279767746862767417674619053,769328624984236460661049209556596960226158995684907186,2684411491134494901,28041753415712228661430,27156814204506832853175,22138362966560944576696,48213143994906921628491549428560939546755493115080713230407865,48213143994906921628491549428560939546755493331277684868569274,48213143994906921628491549428560939546755197967175533877582011,51427902809841754737478851148016343155265873555121917127481532,37782246789375407642813,37782823236932497725630,36159041238945516771519,37044484954483575249088,454574999821000794426857665,265995560072443506052454594,243023017191882102515325125,618757926696768365617445536921175157889939633422129482243165313222,413471373839685868417931463,454574999821002981101983944,513445635028211178918546113093956042312574368831079541167308429513,411053227052551430178756810,618757926696768365617133299259159992004195362562924337694367471819,618757926696768365617445536921175157771093762873274162751650846924,411052636774753270959331533,618757926696768365617133310148195571214949364177548383932939950286,430395450176852902573922511,63078473457689316054973362303298655133305216565408185101244624,406487838802332792026397687548709030879988039209783344936841566420,459410703171490512589707477,295012730393408147817814230,295005055845179983930513625,222468621837166408423987418,285340734207171717782722779,309508622806799680625989852,295004169302566346658437341,170157492340253512894636853843637065951,3070244840157482172887079803105,20771623943155361581677992729106659,2416695930350087028163940374756,3050500671640475441447750490341,506863616798926354750729144861302125724222101357435243986642688230,2297882708473485950775833811175,3763492480381300652287548381416,418320949718212758110820585,3050435385071423718998961740010,1267796895158452968055236778219,404842334245011594389170734124729130540706525112716810805150767340,3050406367162404153156858861805,404842334245011592926375528348400409289458066214602545894108616942,3050580461334937879327292578031,48213143994893766864832162446986678478462248993993799571921136,9411969097029155306791018624080113,10385851615278727452317024485562610,26505456217012162690558339324270158113063708998974506103975542471290444019,24989077512598686292373216516954356,85080409585209414523171599816181045493,41634569493164047489182389633018510542320404870195244036880454942668413174,85080409565404791746280773473163499767,35340176824891053290521963632767641595951441053170904708228345086792751352,16949600934236530676075526579168256189679982841,5575850609245694561698136528190170769770600698,85080896432363334994287215801495640315,112546599326177628046681643148717228979767884732668,7307303946921127678039929751021711137560342171572425939198,87699198038342303690529908749381299959332456028416,87699198038342303690529908749381299941740269984002,718431830330100151832821012474931609266884465216379140,17039108837282381347396556389648739557519087877,243012685898154169305159946,285336157973496149828753677,3235529323365742515937297280751140893131543261297577729844893514127641,870825558235418,4139818997736120915357194606875,4199240119621819168552352569628,4238854200878951337349124544797,4278468282136083506145896519966,111410469151,4149729768505872310988493052193,116242307362,855432395446563,890616767535397,899412860557607,31878135707108065433897,28041825482103433353514,27155408843908717107499,26270433493932590258476,48213143994904364000544548592709070514738295857678066419423534,18595290918178687572271,418307077136165380696135984,280504144097781209816553780,618757926696768365617311732451313202028029464436542081841918564662,459410703171490503998757175,372364058473490014717532473,461828554846748568495020346,459410555597559907776649532,413466503827186209398774078,54446601038713679307519575409225003126750360262975,6057140809332322868396649155254674053107895045298720790848,285340734099217268121164098,518382148700174797045947815288132358757717487855343112154812176708,48213143994893767132522789214306651300793342757890110226389318,49419230254518015153462614588730597097335250957276864362207560,3653849544369295039602567114847693426358351102797539006793,7059120419886824217007519836199243,3235529323365742515937297191537269068614250958498564784899301032515917,10385851615278727452303823903480143,10385851575384175405040860400638289,10385831779219156290539107523156307,15334650573902816555840999462164821,76335442495856102268806813854482718570073109061252639397697879,811318243473601251719489758502988584606040,5122784828834227730727447913233796550950480026350224436397188068596057,26505456217012162396274288646844908594702416717688257700543729068331915610,9367331177602642802452674279763983610986750914447981599068,2476177510334213595613159971165,430396040382586855653431649,421297379818223640558804551839511083223783345133044888990489827735,3387266303131188287137970444708,394962075606169740348957530762067543678677244710651189414071163345,3235529323365742515937662566946593818651080835586589227981437167131094,163514841411177550557688542918784342488,394962075606169740348957530762067543678677244710705232609599609329,48213143994893767132441104829353948202963973570323732776278520,718442426351058415579058842436999852791849888657627641,394962075606274514672505024641797826445186876639587608642714524154,119371662599780797821700616343139111332221736945654650713781117900808301588004387620182527]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 40334363454306642985827442472304760902810532030235509668453433716684361457408458288268878014863101277715190674872936316868237370846103580113436018567386843514144501301084021554299553368761358243962899142975393058161555804546715501948337515429302338948538673310635059614812967612156824986223083702556825874034248215589488518739403162574481026870339502882809261568321811261165580363408908573401660827812742266803629241852205934972243064156532013334812310742762508739317724251514981387349236367181464695860183912545989049461731963544646913353246569620674768488548660799026302954837555332324870022319294931467849576643710242637170100304349037149880707413994099914470955797274408782643332132543916138242650092588333079203444955570097071768991683005357755016733644558477043837115440154786759275173552715189409709456534434172184234193387962506233441767255190293866637835785352360591700085311454242408089374778309483925287811774974798609605980253690167555525982864064117247589191613960994590459880081738921435391812740032698865231224507224842421322384363778490444279747528306082437221467040529010988654868337237770617117857671412070510158382144002619773676972441710246636574994355094524280006219477718880183430878285208091123304503324542740455502230726347235350130559185776153711078707254462072730097082148497922056350968375264714674927743811632614534109429492943911064047188353928598497155688253621976864208888143355846151863792613658621915004302401800158524541083450241871560734648800239664301516788719827657402282525334677269189736267094584731519025020462942475706642556797948403640266718133276403843328753180727509082524167640609883081223184324968323029966168286464727923683738546635900649138365833729487646138875045601926731257069813390177482903441822018756591622408309368256966681477766830422220500074258203256441908054869252450998070425544223088671299881827477542715669873677405666484715070242967367329469639707606221495602998406884367130731157006630890909243272463141865932352646904465182291021550174616229658040178396697787080800213144100017513336385507274417867800914303186375970516848792564093789518467263559543433453199809676849927110473990987078736098542910175629571709262554704544198777329149000802988729126549054040312630158902973463237579072722828367888776713779530575029585392818220786555772080427261996276515401738138780590174250454963048648537831769736585245654373464799840124582072500559763917746099382758739772257760709103370564040649037355988594065731766146187756167693310270858810123974378172813459663643103601498492255674839737436836120048108650723225224649040400548240997537805993873444351495339823767883832027566113666727321341776266651859600656516686891368587058403981354632743370882730081859246130035440801889133673362377494023835191345388633412379336772688375762892213512565293502209725361843589761672145362189677833007554809201088867428332925112985371905784706564226741325161881177292701764185272705205755047789360336576286776128398012328974380316040948221385808054041667669603322066005910906905925164954005865390995656302633982989000981632852422329069221885570531758024585745108635678295672099691962679378149354935726631232443986378643964367244536585028250223176019968988651871506873265349996820685758989476165664471286942495091581737345242817559055161448127214023351674901068490169034394289296837117236467671910463166915965281869889723641264050503533416290624897593979916724547929492011120920129006679303407525108051042141)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2416732203586190856101421013576,14571528655060799406048535366866844821425607333024816019124239783402421898092428810939,36454189438824588597953,2416744297419720045986912557762,61873000097525189788863810173111039520746621208391744016407237,4152226748816804698115050151429125208096420084656743258277888926866119,3451274724720412262892009105511457953232082786480956426060123205458685,506863616798926354749926236363726477973940637533205464694821378897,2416732203586190856101421013878,1140481351538145740030682645361366135895017697120508816,87699198038342303690529908749676465828332514892795,718431830330100151832821012501528420182409055837281276,1393922866821957998248579064492662784285695]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 63219260456303845995296525531895255793259169780025266325882645211754972236348410358260908213660071617958766509005928359465898123932158555788215615959110548755573284615753690248240160870821751374941598149596165657463808973012356624726609824948549663593238050510896951918130895200550933000677213625199998939836355392807836234649477228661397680377544400420431370248688091171531724063803576979760771619404205882164671902390983683152328491695475917489715308679492968821633986842555277382956663710633952902666216338582288520096052502718723603563575576949231293151714387355244447045162024588428939627666646571665837458457376089010546785572832042828033294495902110656608340235457236286404573023562247989670881612040470721574531574507854018014914883106327549522747166748257994472071199474165190810492980604971415014301225033611321876215281263505179449881386781475179279503670815821785322697892476526940913632569121307204470045716838675721879439962004309041697987995697658292872280196284350476301185010167828587335720534703028199962237823892401766571630028957789984533354171104938106574412761391600833960191894062645879982920889953671383141179639176335939833204646154628084278664076359639579759341098494751451002457492896862551537065005863358642646994691003095471962218253080481768117598267599661721959455564168533115493864358044240391637513974636441223183288344396566852562519004380928210940009100994635491481942181968667817356575213540773768208855817789197753555656072792834499274828043403517170324143447007538544987602042203574718233359764417743747717696338527139761044183741344491177305047939237251359363300613786506730135222250485390190081968997570250916671857006429477497112660441632107933138860866220018329954354473004924552771649777909923885801316227704069184835060101408233785147541192348680567934011817716904711750636524672434441464166070014618699811304218654113991164144003470213568031058227854060754703733594103627219925035157530962151274447461000687496030962025484696942955333173086168400583709446578021775435143699415356560527090269034653363286249646354225941207398379698094999521686633772241190215727713916620874206703023262912964093722388304728803165513562506972718311388060943820832799354569580410804231954781210062361207439909555677742347057996400353080901375556278306605861256979855203630599978088989080837917991053775520773104346068085550971824365090484084001017575991208479462767746433971310596016616614753345525396201694645189094340376534054703401190884560382038238304365049827888158468689812011844977236133937062543158184436475535006442662347672416641336995740091659447405459175183556143824290393793501134924945110072924698988971691527539542343629924110701270307381874273023562792814451427472036596209448542899041566360413780823856408520266707886241674189432076717383033361680953080021912680250295432759419719182672350700851383708423168855502956283732)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [84416119838469518061333089045850283015,295009779274642124652567568,394962075606169740715269653063559942419843056109084833698037029921,6277820167217010863987622244220143765710925580570800872516,5885393554064180443814469734214447993406735178993700363420,5885477363512517286734474286303753009429872874625474419874,5885393554064180558159315284570883248550964185921445878949,811314255221706436533286180672138687110453,696981374102783336583550480317240320875865,696981374102783328121069743014836098227547,3235550715528864557357402074179258946293461277779476832449453011950948,33507749037381269220240975587794277,5885393554064180558159314554364495630244373454200085863812,5885393554064180558159314554364495630244571612583690165749,302938999992293946965096350379678006339127437872982778769620233161052798586212016510898342623426094882646688665460223]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 45806264770962827041454034537616723604197238200335219151090041514720150879928073711278055281234572327417781536555559723554928135081493093711370209547557507486503591892243524362487314312260008519619137415632984880520762680746743698401342396762686317998997459463403398451245579383293172734339261660336068891355634187482809187594778047528780241768567394216403564113715642098607910070071492007690294702651094669382000878493964915051167239417552558497989883477836539051618113962182512562573843219343614321921812956198511761869407752084276443805439191433874246507229771797208328241080632614595702058652918845218993305423753963953865727914522752449022172356600321539682439935696727084335015631992125609940006219491340517953837783336937541199994556424354357828682219965280188537591871757933192561545643121047142818820062946864959469023426212108445349518687543848135439021650928493836768377215130728657482249449177469746061704288591993408375150367893233137580579946969533321372660009120933945824532134650268580591950366660234711086222454514965479570178853358789892736719163581775824707229073737659506539486678775843642446643861897723406799846235787575150873489461849814025078790225684661362696812641721513713421139729703368371636234948377862760127412940333898830593486873683504114515875877244084802472458280026907455966721796714617733981344360875386111450891283321007466937093068189096401239815131267760036498699220553195320048440249407633875081159011585569257365496328056020471878854328764059033296561930605376275993748503477634572596245943067801403979828140631731578927115354247614963216004487740782855635555242491589102425418757536547604480981456919701993135331228117921582974780756857991015497203432217278963615748365141710460039887852827443272038035546157596247511113447553262245545657630020509769966174830316121072925952258210439147854879336616051296099896205693886391269749204844300042846743420153437448436764112594990118830645159874284666378405227085884887329850170804817940198154929830141764594185517848970160170727844464016628472731838886548869479570380707495847032013631579687325160077256805827655932024625179675259431496337770219106398666029137063582016057624385812097373483110686104043499813391454787882830128417347351255887259564514279420349473666503699468409009777593982690007502733675196705185458517298081589266146411765155843212817133212207100366820668555154844632235964584742743450598192663311383909604829923944879057746767587695173314501118577205906961311212907056858906465221434277012254551721122880408373595375829763631907580694625395299344220063787575083716495578133436609560293088687863698618981091385635158436676289789467233749650870615329967029207150752848734839670823198080869351222747258396330664861373118057096341952777885877256851383215080924926963286923404204245774960374890684562733970633946588224925283920)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3109912123005168592740819754577,730414678998536768080819000676699746796266520883158643,51427902809841752997786601424651417728703016912342452997643990,3451268135470888063450053826721773804233021908697050913098148877360908,2436495720376169118737812447053,87699198038342305394400873100228542540134805856141,718431830330100151832821012477349608516108304400703402,309521316328595360207101867,87699198038342303690529908752627980979292074860465,33507749037381269130138197520113586,87699198038342303690529908749676465852522039271388,87699198038342305069882319441801815756978785279965,3451278007895360609641738770968608383074016321624328103844558964285428,718444618603514411933436147964248927216388168649465853,5575850607916872214105289998823588364255125503]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1630655540863069216785760973015046667723517746125423868550349288814455892547006259477014144994139503281706542766762435235193334436051434158530382430503229703398725986215198208671725055436734232067258983591025893641182736070950156135909848038349432744190108175237673866925363546654422707205576504409184346870373330547111615361740907081831410028770803124461510183084260159118271738573863444056126481753415651036244011932072746672321618660143679538082816018656882039515473436438189845241610495462853186448900209532561540867104389329047658034135751911048342956200535969743037988230966034054652240822803000449140108403224779742346360361461663349550493994171247965948117012684185701091474257423556170739350614019111186099781636405857564167173464431649414352648790036444955054089646268538155773842274778915214111938163658822706531085160705813944207301641810314582187845408445585176811292997257906989549015134154043166134345979090771894471805696170918543275003509845037796225158821213823409114649074502231577596915276954199806644902090986114099407767761615788282400269769588331924630178254164672821719145380920680189411900955414025306811974901589318123402613010755726381441582607138509440902127660527220330322285498368731312459883598551327325288771130706986629564796999320332270682929087859730988791441655472892479217981807295200052174320095350300672549036764867464450866322897916242749335559322717639318294547268636527443813691394914116255996065944237732305560309821744088913016982293399048740484410008650066744425902194242544003879480570003958447026814980298568994671610516013704820639233866092080884981220913346585328621508707532680672833506746261143392623122538892899101448190341141939492154511876587190602511704877793824392090180593220153856709257465492293055915478443043599263397386731260531764308436568284328117822062936897955879739406312040249437041188414448206393003320665058227056846776065045215585322886283374002417215043872560482141257162201153795143773411311785878401634504601817733289430428118272795990358710679832922569206627229455235893147125632367518152064647910794729340681849187778757782582953281321229229470879543113414022434937271804141121542113422769784419807827227354075445062170487694675588153693881876945379127400454778263443425453799758503585836014065432439291127687261352218254750352693077375812419105270278042200575556411423383983597229477777320319963717527063954255650237849853599505874880808096469566778654815720582553253245993465415389081207910936771261060180925032757190140684717511917451733686650362788368861583691321155251467315712979935084733710028712444283677001888431974868002894882658234979980981135847591016681075777951116490483378334767084002250198198730419426897064164658491490704767886288787231309562219604190018942956058464449231673234516190118996200603081556115636697119117)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [10705468510539831993472889251669490457560146000,394962075606169740349805040750040090356541410283107830028137455726,4248750463800889492696113766530,2535454752336935986158445945022,14814629083229155906508961372054343095996183224797292183814828404420886206465394532599,1143473044140947607721192526731965413258077726686765420,48213143994906921628524216536515556029284873105084686556651990,204710522983212065327464264934603612631,394962075606169740349805122427778416322698467274378253452497052144,3235529323366600776298637116975011742554033507565773248067702453363191,253892933046530587659153431943856251384,1236286067604907078053069007596942908211286800686440959]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 3208359012707889532368777751081575152016705758509184296751210204138314696153671577074314985435467610698238050641912788080364060084948080003029391423834924795442674582770764655664243141840252658154166828733003694380732759100695428508167092768073705259102976214723863287723760614572271619374625991272395523359007509012387717878768081236180286874370914745457826268618944676881987295426823279250923649673277237819623370327287686430753558290451037624907661623620584352410477105908480507748634949473315583364949676370836499691945591019578953726868844617315038256398113926891772571552964464892862229931982326393725781750022635925938039264409311212464847187648109527138786292721936512679564881683473145025110418570383178542387889514853837592975095355320916581744821305425029402882900822293459515486011578961983790696083480218109422383956038326700643632345103013479667568450509510910151696877078417221037210428734228564349330049448613574911066677772440889691470480349274182511142576038111771120613908061546995405817931753568574321543591074531271502151810351033667181309278155199906929483723919998882472626313733927542599213061624594138241406152537970418364296421140989141151858896693416282681435809289899520459064022281979249968161904325434856918902342627680494331134599384422329467131769948215774892364931038416060775115617210088678066380253004268069238557308807236647473785070988810600634522474913681019520567100232454797147594186390516570402867075540411645777473771843106486294406536712357597753105379479917511111201122781219409135218156119400921223980512756095813019942561487988535627534237838524971943407583650439660376320873815985737132376915410993650520436384734650674451853303621002786557798876948197999975889561881099529033759282839387471345036102853476269625659357146826418903906771639657386206086900674722820866002853733884744955094741496373197539922053803653046636052054983191456655411174664162370849846592101346031108226151340795736568872995458007137119856244969281608215945628378807326757256412075515739779574008943764307521075537093202720761714511487531730347949197195880086466280105749244926879954105743031654463955021964166977779836001448537096947551776689799056438611022712869333661286296719125962332857460423315047671328636009169224704099738149664403353209707902299497045068393151428107916760970073453060918537839110197016015410859420640129533826898048417668464473112829878726407760229339056107989402465311446666594726398556012281853422737509895268296153595515958748883148038565012749272610110922977823000874651653842137398314414157930190863966317111733759684066967438265878361096593561609468892857078685241313709596473955346662512793727408991264155792990219142901082015050614692444333830939315926436967663294331109363954109117046434233100740506670567099296286208401596771444492606463931176286750103413391547620291802915537076)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [5885393554064180558159315284570883248255690179952526680847,48213143994893767132522790543534647085712610439126860337963795,10618087030104005717689111415827050538953965968881645576986,49419034160911528705139482704686942792175619705298478001611548,287759176592580082392261405,287759174430843465161401118,26505456217012162666050379637628821126736608861385872091062501152847225720,42188609936386093671851852246416297555064596270462933812441740772232848300,48213143994893767132544560638432628217351098744434109868598245,182566099571367946927137772,156865455840656334165593243044281246702,2436561009454392650077930546159,2436561009454392509322188579824,1862077026182183209119203615729,3235529323365742515939488997956575405203412737374393313475704438842362,20284271680681541685658373707457535]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 64220678850547355940777081193561087144110953828282386646400734782914855322880366805837202611940880583710439207519849152833531390196010034867345447791451826257992890872103157790770996729892471644875925256862337266640661856893127826518896256053038493275611546598047078364189715039382991677173306368119972353808539552784614094748365539606579180467902982115576556714397383528663826107989977391015945289752065534327722520373254162347998946171486445748370426193614937996728336876640299114906930225204355625869093926818520677594892662406421959803926876269360648270689398574596562586188514960803529663944712725560589607839393617677538752867938717502540521712799718996210862825225261092000250644761648924028120105270814675764691352319799560473941621832308133807414023992531299441112827992400070399145295513543580024472615952616980686746747837752238468785636775931962896147718351447681885710166731643696275248472609908662405067173080985127922149124373935867234914684266479624013541520783947118467352377396711728687245754251740733485775720292614806670716549052920783168479619414857673078128809674963226842218059142029839165236670694465352278489119156799598806818913589408205323760730732570361818157595052463022272051007129994699057536039107013560764012246226527466248552384596365117924142523861069519159240155754058807705169523673313162676933456596353664034505019510149506771377121581264371900837945287922055027856139215087762816914495143725533355585103072139177076574830107687476541558200154379267786511031089572247597755102147916770254706889530905882702015336166929190314719946900536003978138487326615237638072087934615424250777767573015834264857965249755863231351817224267696403014594636639389703538544974452052601541211132906076915712776885650677014649992118234810818816975844454777803268788265506142103463550063509833690115708658619792473513885885686417213414628917791139525677266680566371487921892514850310832745355258080176202851991471041571378930409374555963442775741665461666309119927346030027861075856441667660315978201381842375236864110286979740806961507711252907560529415088661767207194372897251879715050920337190301378067149933950965384320805908766027163755459128978678232640889982181330486202790315990221676874239293747774191575367887451894741878413084026139449109689573301808410497782663146933139585654147956185043596037359488879670336076317649449898821438886118098124851386418890245460547013038447546801065283631505152819146910082611985822667076303357195002123740025093821289862528358324370921595554777275962070815177769839192472010833807410587162652848711824895520085262548147358229948546533669384028045860458209578280648941554356487131285609184853512343098643516665708511709165552089619608477603609861134020927890962795714202646209337663954018995344348219642827406935350225360942289466053168857870606798835833872442207043544075469917)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [33588878675793662202545141379064876,2535603467922793871795249636560,37781165881482762675411,28272869511445534618963672882167885252397397556782821083491891809908352263,718431830330100165790931952437071925214802549979145618,23041728512206244876067418248209811,48213143994893766195728136062522459067450431339915952973079959,217132697329763636761152007433484931495223728927189004191949908212657872102819,3235583625620010981482630525984890774604849843906365326043185568212446,3235529323365742515938758916182051956838686058688463794402572024866271,1339508261412621722247130818574853835384295,8010912967150386407298986826347446358071959042881992999774449008500530941061406313177720506213887]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 44847337520988423195947435677373473785626810550898381151717422626067035491658803943354629310704353308843737510683692110272686431286809856981507626605232248356631384024707697492743325734651352435697932837128075523672220256948819675120092247493522048214571866953464611049533613694168271992298405728427232735445120628773307351100803772922920002293636418490530598502574791867265909266807424624763006075357130396763039797082317970175307806898349548973056958768011509392955938730766049319482049851617818002420655086827273442250249265890043009816516504414351966752488095867094908492287777533897385111702067722649425858121798005080440808977062077477715315762478408492990020978682115952357407367748179968303565324612953628831024333115842283325337077250932024386050557164291174785703552135282387345877139737050747311171892200439822380703372469234891143947517733198951715958265783175099075798919686619859942897149279260133988260193398220266267453562528608587361202892255705748480000889447332794169903752616785646855516025374971976821449449080152531504750840344713142861851647689818519380974264550979073638806835304511160506614687768337275318844312240949734850397909068625807087174523894341902167156958057765076671470271350122762016991574663938676695296056287594335339461810497496656015945728213565746562921571764036192772071791112295717568377901474407427999214339234440402615552435461857177294230877287293848498023222306434919334797745854428379525786024823125145024042317013512777698900602391790195279763451585617827975478314571980934458765124355746856365175617783578402379426634590424795902455262720086021968453373447921895459069204644120308310870656392875605189154479712563329296424011509224316558678577596886425579258751304784659635223915760677763898008792985795461522295159381184926727585218092167294950547362126435689588727142794002156332007043660095793581276454796938193926954067956358586949209087540471682425107739951227771332607587923252535946074380012087285657738305602624410449378706123830387518846092915570771394677371378339196029528769132377738490281566478932841234470574619176089386329216647946977609514836893109502919751838032622670704890741076822236562654446238787536824345598332532993162861424663238114663061144248910431875599026185991228404140429976282626861584439961277333249304880232645977613557372025479095168042916938945362144278658641691577116565240167602868955639900614812497741426611475231849808603116669571112207905372329409545854686523498944444730973670997424506318308261720134675246550138448502979886446391128032666068199148994234423706677676682490182684700784102886182467945664332610162142992901917655485593762787694158414293722629466092644629989467085280369140396275535995520508730489243806301230569456863129265525900512244218685102418838010914023637676125789992909514737137)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [19960248361078190906855340584953420,309514674455893717126702674,20771663611648464424212892707153538,7699976029140555724554803326366128120743572712134942844570,5885393554064180443814469734194632489411807908478682326685,1611739474701883421101460301639597820176078,2535598632220308216141518104271,2436561009454086264556117321520,4110115682525761090597178861361,5885393554064180547270278812894462380531873234185494652833,2535603468217941781359764334500,5885393554064180443814469734194636116632132725323311540220,748378731548112396174235079842385067334933750675564543]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 46386644332589149071877258252909967361167488450775798478938395167305285297816611737883331437833070460507339130197975402440526778141967887460389768253829847241213288432136471431748829671599356988703397655546576017014918395830358329732096870038538595875138064277626769519377434080090728744257979081393548447406332926752365548295280613610621172610088113276945809933514211517617021971471276933666778636762000593862414920390370600102793192541168621976526886052031226952020403926039877414493972128229291694685959363573025992215715868313374799294097533354305628804601858213579299274762246546459783262516519527742404515430315351005675766406059825175889127751233697668292604802722521162957368184075724824827943872211434383484732839536252737539084152906127127849604433478845471404759283833408702112902175176781914298805990726934952685495495672644682453526964202152692289658468150600268067177704155739622235311737003542851426772501519303517229720713465029211750260284351119340520338927109283627518815082960856545120788836470271681453023903999051680474945487238500627204861793310850114680323643432730920728701398503287852481332383300839190533409443180958380015446912247648165699815408552887085517141506419790712801589683791734260645449682398325015496861666596117706310838156151047492318851948510455914992335864197732940152909362058813526984103636022321809515445531061418396661163597403006400657806020308671611659726511726819507744271756099121734231309555684891277096801860250383444615846042132208393324327294770490623796356400877635511866626020391764528099486353334679423808232809027450131055087309757356643636551887775669958249729401440790529221192526357239810202913831058624217755330555231927662012953999600622256906840765764339783739037170142632200554428656740530893516807594988597150813689434256045997061378348004470705335936922289999918066621507895998622501627161799325086592682605547636210043988040377645978923362972240857749820404850207812011016461078415359310522347148556969778699515498443094674309673077035128217988784477173663765022712741662254429999479268477650069426544048708757006160343694071759106299882913867544864112040672858320813326719526509620279696921657155111940942674844276389977692635799107394491272641495993507471014819336720410587528392819526834498755674124615318098245681771831977897364294580266901925493290132406958436277932037191424438635390694881094686824224554318766919910994377014270077402618601042707182413026505794001630526524919385749213701749857150394354755986299525467165969320605145682442284192632662433643877938042199391969277905457188053172994027691663822149306335591283475655976043427758163323134660947974207619230551678391086372658733355655461611863579051268117769783258984378018940900623106245322064071712050889135323607970240839161021260863632395618407199849818048708158292864972130498517272119124)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2535598625872718559214879074433,26505456217012162690558339323824115986503661483837873762717059732590225550,243012686294616089767930006,5837223415513719685281738594367852125198741611065529038346864567445747,61873000097525189788912810833947654659485494725858489048951031,14006229272341383121496802403646021176999373105,939938480119696743718770542653274935280103790643964279,87699198038342303690529908749381191846553120074195,3545749223199817133236352674260,618757926696768365617311732451313202028028251821265508904903436757,2089885798704472254186555861465,309521315283769035771767259,20771178194060565474104391215376861,618761342322838845977050723665988553271820710841120211513176418789,135597563855540179963028906445051455987,1531970424166275772322655633478925515995352759296751532386491700576142384114139184450050648568,166173459245983259073245349103929715199]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1749579313899035039548189102301213474282339211448264955029300561191084437979766501907275730686424240982887478149942943749968742477092375987740530639487169338836492443133056677436930057333577596446346178934582425722352665577666830844889380666776075592199563159603818730689823626433469989097351241227842826784144222653812433158947705929748452897280668941592740705370150077205282768084141207812893261871756454179808926621998814702831824176388720600229735042180163900058722832747144435004013234595593727531659216804160529849084372640402718694082681472481872959089248445642944452473369126898297104724385865896446949626586110038739416213441112737612956596647967908166662714309242979027031441980204938353996104333280615890643455788735907495210912177420657046382380268750839222296223420953492945548111318793264315812552462882482076621469251860023877190657381416617622385505302835407905467109826899708697698454420677189943882611181761186259633377279692880066338906887847431808645066110791032235313617327294446134980266489331961075806523771006745106605100520920016490820592783687092945229327001938535377139814339872234682603764226508772290945989495671032024539207082418193210251222188911398307970294973575911762840883442251543336223141478616122542978482796083569683388829175275971235501469100350847533218956959763041891517785775335342579318414267291930810354957525764895763483511863307301441576793533576209608412456141208996557921415620027619245907994976396412794398448616443618314792279939535341880868481524918841011626101289711821625816879602572783701741829872092636570990648247262102845568214295665678696676588056939037220458300475924479495634450519911366338497183738577909239864120453174174987940233914890523537435009097693096618216855914570596451048026841776997617265452788111103564957768089998282587392041575485206115865829328458332793163249897246058548748107728523350382003204798493584626368992531695634063254403711651601242695612015325746900311654650307704574754191700366934910129024756847486547991491943129572749697283995752416712061277623448879037206291760510365789828563518259818972091077499442464258916096257859897155565362596813298147596948961967201521950240423551113394066613018830660066476418266806591246070635268985641272969412151507407282255559149925296326080561776276781948523039246732307196245812701630551435114081136739837343070574911482037600381338437083867507414997839139245263730921827351847236724004717530646837505010620669420408030791051570146159530740528992625927927449289027418646886383834179060412087585241683987659491132392757237347705760886398506158853088464356264512959959802975596999341325448403214321609165110957085905611964525770792993006106215523068787648054541069231801851412614621359857764035637226702569789784972953282260003135470638946956549994177871408645196899926546862585476628079172156793730697641073278664987697167424)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [27610301855564390284726235249466651068197792236862373868536047235853380096,3235529323365742515937297191537269068614250958499302618633452395620869,3451284597747756190125338541310273213771686147752225043415676511775246,5885393554064180541835066755203298422985426599025535019604,159526183719609022944334748776437934677,246650828335091789369043623,1236219934611221810150358181034235354762361511324445422,1236264515272755527728561633639090366117269122737335029,10385851574174659253587075501320950,3289508455467984341441419638939001273797798791715381823974435036523473,5885393554064180541835066755114161900764125845184622554102,977878734784533599622496550981959549883763392614382276280857159542626903724966073217579641855]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2272572780837071599275303979228535000690831579767376197261236607339256321090362370069438283671251851760558202001667697172197662188629277654823061624563845659820265471978570672000503258669755033003613645545568571461688222486310372463331223772602388650688366815632922709006577077531467104069705439318155268013880731535997030515576225732037235454058933771389177807773080846960086710421199018425254941424026247017543850478350645783637447686087167234141470284093507986303283398112695376656651525253758985266494045476932924453419624798263568993031441171558863425226172498876561672599924837360586906316682356198514692857064869908809418507281465921855135707765085585865017479887371891996721997070571496187241801035465623575082286625456970933557383593502221196127282714655923797230250131946875448372927554930334228006808634514090085147530351461857435001807990198254645300691957720492941040695005250746329100988993342361962167506967534635554733342019174516921955167472903234503800104404431549285372929616628276976502906151735890363483636613499279969261951503847103592148466265761266777926955420405348351203074667421145687752071013339474050781572226092469298523456780667113166214823765122402834367392348624601461249335360241990306101841247213252113053409311482878101726748361621531402696552369341506469603198598033002984960673866584122331764873802289102940708659694209080416244786901039864751475942831958086466934800641159619374671215335439507081869722096631414696767845688903969557234688300505521827998679451944218665109657183697871684514417979292689351388186952314805738141156152228415922990137053666914632505982500231356025719353243339093453767393174197212993563987785159985013766082707195359402857404021203117071825809935977655906301617674893001261957157352366727690578187575917936121064466055574293311306064497196685708501197580463959052749767692223149496343895076943250087250454168590423501519480438490600412118345399690454294036958734728599068590680223294304043186698028120360903038434672631182942325287073574725234276769872159994575059437486028110469902288942461826782983906772508427281110343901782209676097176771879543917373597129678842994224506761605652424038529845614448786183890356574104242450695207565282606102528717431697225110650349836682172598847336425530324891361349962878507792560202243293247943510804531727621983337577515979606845974450469886121207504275897938598219087978782210330722126628652296965412993927333947093324378807466566207468343909740815700105700003350908793377290269756078532523215700684054239840360790137133886235152079144419854848084502979668481424957410776422743507703735214891605739427579623649271486649458240484904455211482226447845831347184693861501020944887127473951167720389750921992341013386866074123449549006997035918767391229928515596781170738339592854387049559551403128726672279310436666917609989355396072672351921136773153120006285132)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [85080896402682999115912317731725732898,718431830330100163798225922255146716401837842677820524,5885393554064180541835066755114161900764179914768430066962,4044386962148202138933459087806384879565503741709818313876619429604636,3451268142100292298393569237662652407841765769688802181677138125450543,2476109802223597346412715404593,39315582774950496568335728574575689255608876602920626069604790512126979487,5885393554064180558171279959274273427352871743656429546920,2297859725304740412741214956972,48213830561894541613043164181774677120398862194990620284480941,394968504118629215163667875996899725291664864589634555647424916984,1778780912597437914605145016300843865910159767268158928818422686395202796109360639]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1314803845464784707266194257480058399200133295397016222168649426258148319695882309560344301410733102804348657145789142489541316630971178908706242615557914549928459101097071381773526717177854374813380523020980428410135645438795196263889478971586065309873355109997279900792057266096044972215989538376315886663339058167656386925466330782953570485089312356119829829917654272380108207996122106156848562601329134071955606300067628208055000348400110421097988131061030271967991567917322550193800283006445661052968725067914210363119909996254430910241128749890273151882280180843246932366387997706750344577801979785012708338335324971415988445861089593412958693801242885300191034757166168610566103855052986945187989515890728099204036765417929537625901087158421971464482316589217275685153335799734706291985426097719074625278294780687781882183861497453494696341538865064500664921479815945564361875591456739599183985146798885554842755344562651390886712044105213805150277839520041914515759288925218891063172889963037220843061981952180564882225608579767106324306608278106044663208063649254200623137993042967951924702198906958153920866688179981944353438838188149554239201830746212021751486038791085851448091666893842573421257102384656150406226736582807382971191902831206166241463125914308464601866817228099687697002174588109536180791935428504585907333557056544889381917985210175049271526597100274960983122720448649534487925507797233970313761711317027480839904599050751262345130274787089650616909783156111762930072059793809481170079174310582893171509935163749183432124768584633722809505916935917373954934585991625494101208366632250190616542922730428660760900649919073284416466838923858755652146495197920234951272569540519539911977529183504089354401498626588232027242570118297515984282915615182757678520183059536735668835781421637635023293422817020877355825438689953589174828726050188488320366202670722162234852649377199951869485334560767099765910251369404444744878399975424605829257121694569983189783786256212771623228502738958762380868968475782481697689797150369846293883215136035536164819414154722416786298068713212523922599467921789519259145750360927234062373459484848924425877331559246255487292336645850669207629359570867176712218666524617044932618690370662389566544177637732421096912736489969349785689080513036572525022778882406265546975553362291848271666778892172567171554594429002107370337203045851446441930469863043678248016410084496695818487262145981583679198600403714358357704537654089764244721563679331420998845876307055967041677717957973838320368634884041859440131822648460811766340863989951238075848958650024884543173680734189049074202044516233752073512668411881471573288914981196823450536714925931751409361396898251873134518053115855945786305100769164044065106892176891336365214438745653613710161950521514893586965990608)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2436561009452933263878620212774,309512165590534122772393560,57052186015632958413235807810374757841078611117310615120146114,170161468306544416701031583049782849389,4090267542404383332259467292583,87699198038342305151150625275286464404518536671205,61873000097525189788863810173111039520746621208391744016248808,15543159564207593561482113724893818303830296087912179905788877524980909274248223059967]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 256888135664945406787193632647150441038828050789410194575362601804496238070539390852704334844789108981818985760266951148739122234652292529223766397344952292199111239177861941715451841907468191374835094091557436334054508374308875889871324331149331449935291566523977733941720032410469223496528673730159601240929437628998598943908506554980109309424017525025851540002574467759958539950665081108040053318492067183068284736370782213016218560263950052079210176357580833029710294955942326481444650190680018501455973941342947496798797767770789916950331518225273501280306254170125511228802307647799342436973225969612143660291295554561504687839896954347558866206868134459572697709841390498313703924898317303655314175591819399366049330378018469361518502387442996186456635125749641681838015354755712587686961759401560504008914236599371344196951308458577522670694457607047651031678082269867470117738804131629258233036258484614224063993973864535103379355458218004130424434308912663097608495343800292703088571497725168823711386420862945318214199770144532324997163982835842676578718937135299617153401086496426225991177532575886625203052896231252393338196148657439749313012279186446436872482239160279463224625066471504787717188966936334137176588828022853883535386246402996752107239998565258035253760254734903641233641821564245496462574792290612191415706817836659471518995148309740231279500892090376178037618386516149165881086901961309273524291026732354276332670591319912750122699509218063681965224961549123383030229398439403684943317226891501407605397003991176720901056448979414611594519986055648103344220821561673719155599480467950422933916863444025269266885268734611221796867271580290539213469471329541356081801815718731113200044804780987568826102022069948273071275207344341797019956515631725948478360782547169453835477230501838691265708977285653043952204818525580829440594291520645740514313000334542771167478963204585311332475708853724924761904240463432257071455622229839955276744922638144444139247551011488405918534496000439505007863394234210889527785805134473859342240990604581493900229746259373142447447786991914115170424637335161937409166072111838949937407461828932552300565330045960820435402269121145847055830566529163381758432618704681053331741558652018882109629232196271114565046578079909175762874641419761353062475170583130824473964425360766137948300373301274082329013559640137318839242284730133883092021458903642277649341425367796138227945604078882850230004179835054002310237128659141341845569592340873886262091515248914341638359958817917869753207358085528519063532807428686411172447612912693928273390944100590069319794409261026801301570560809514384227046332758516727910687354361567806536842602227839277072488110867811313141003362217164051772399492757016660673131545219480276443865932590658284968999023533991756)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2535598632219749591649122283530,421297379818223640558492341406731654697872251658072640467441217619,3302988428801559544587058930193202812304675320232319795571625200382067,5136264802167803050624416179117989683418232557531187288392716371554520,135406923749274460909170906,403196829687690374095099967064599952673910561699370800429843542308,6277820167217010864001581491123598936628113021484435173729,28272842544909617257557447179056978081171066626268574845230781455506797022,3060338906271708993452040155617,10280480694150704241045208362057805102789355630747166271863439836939899698134449120555651778114047]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 16020633633723623243756728850631976047192826228793513964937213522438880432115526832138081053155070844060675675266052351665233298200471679523013898785336441332586151342617779914319008644483612834228936990323660320119651539094226763029800062497910730936788066251136347767968714381317271280052017857936172325554224309269489008137890779842790060917813002382432674881814546909878835927248705737160492752588299594354293614177620283082261916645175985616018851482655724393678625128884136635511572061725961872221372457836984656190938066962423466480341965426215579098924597755508908390697613531097663454798942220526568795201059501019334635555675457652341197144610737710131039049272738111526990941094227730087790508400995297721874813525404378385756945390334075429529025477652594822342728420283652800552462984534929826986178059035312503204600967708068876024212080270240296004761012497114418154638587222071581866710899662419930665021451707289637977106023105350029504180916459129076396434603714818363368675346198812581694673721190680510942028483445138745731056800797002030703305673081971418443125846478218432410363855753161623144070163364302130963367339879348116662691275077145622673274649711391578311881061025378045218839631062076355865011474139394363403515618479614980740130465637269214847646743399571888041804488835181616668632905229879149672126619424369118874437490972969182242474954370698182799373399700915036561517399957217197246660816730916499196292742402289175985657161086422570470878609521452235164064354444338805450380519247467671240558070406222527721705686803264179251413126464320353136843950291528646662951976912737230726369989163551905906425930678845067774450081116034690919212545037126582272875197389818306407688884135384476116106842161406086298971894481748997526456283230417646303656250277239917690627892559982306469739802513594058594130515233308041472349805569287582875855314493174008918574525717259130025854470641537990748768117068112544848440279264440830705907338250808739748319955149300755865699507489545635733215109873850271321993880071182372108334531803827920549512272185308144854715255995412792515280092392226469611486525369945587611430971261462324872278795209232542829118939944414871651303938465910302415564167355290794424976634032183309333982473838257830440735686811791129761083677299671836075587609759729286487766428161232826032625224441726599808538300226044113896097557489230805989106540481821446338919617060280003567726734435136281957093126267287072402236324119001200263341457135347999226744834812882945131488465192493369199988948665307623277623876398891271228553589129281792844788958433907344136158259352812912362892184066684209553144581655185378736255254013686994224080788666216592346616558881848559858330876891596904458920590097415847741765422886766357592719371135778634669602326714880289300613271389160)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [20771623891165499599078517833134701,2416739460830547430605557756542,2416732203585614298586725118591,297431763290788651957252859,33508788911849972164056425696949035,33507749034961499083568468100477753,769328624984236460661049249170678217358327792456889153,718431830330100151832821012474931019007069917912298307,718431830330100151832821012474931018754868338779550532,718431830330100167121864007371359094851465938656490311,718431830330100164461703956652156052419108269034763080,87699198038342305232141596271015143117560753353545,718431830330100151832821012474929838235329404930552650,87699198038342303690529908749380795505596387095371,506863616798926354750372332938125635753957529865325071781679756108,718431830330100151832821012474929838271358201949516621,718431830330100151832821012474931609374988448459322190,718431830330100164461703956652156052419121463174296399,87699198038342303690529908749381299972526595568464,718431830330100151832821012474931609374970856273277777,718431830330100151833307829949723799193225359256253266,87699198038342303690589334710659643456204267516755,64283407163913675202242087526071603609515631547503374991553364,526609671486780827256767181013578576769152053637435882705030935381,64283407163913675202242087526071603609515631547538559363642198,526609671486780827256722682978990594222692828691857838542957769559,87699198038342303690529908749381299959332456035160,3235529323365742512944141392186997517282623167124349329282247888401242,76335442495856102268801371329642631330283866155009255096120155,64283407163913675202242087526071603609515483973546387000062813,5885393554065964737554590160386155208519848190458274444126,5885393554065964737567219043330332433258004186661183746911,4313986428819708584785596263832714910655250544300043076993290708382560,76335442495856102268806815848811490077934558885440332548207457,48213143994893767132522782566949688155690033083359044393661282,3235529323365742512945603339920903484297331288891770450554323804812131,394962075606169740349626634788451845371413960830554990391663194980,295012140764128321248981881,31141076592100663128981,48213143994893767177146051035493874500422682881673631542080408,166173459355001781080987942753114256281,297422906277429148981687233,87699198038342304826493404197981734621023541588948,3842701296540315992504983024597,718431830330100165792067915932520525757526442597184477,394962075606169740349582033298054784352914274326350718553499169768,26505456217012162666035417514616586115756221172253876171865620446496650236,26505456217012162690570311945237076295370394457587737706401059936632796159]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 462091493462517721066086672381139634233657727146487455919922310110919124772064108688259884822393530252657345846114608722973490296130283342282611259884071057281245510577139288708958829710018750917689851189362414478488019122584555258673516328972687685340736439579553445285246310603284578923323913143330446892290929731694047431798874962613168057181705512520545503532208304373694405511701735755553732577920314338817190186543738361227637768904970635646280794880689474733899284768219163317602212486846557344622746841695684757265261859467421604983112181807322748300476834276685851766014114337827660665760062635992599397420280962909604466799380337301599151986486418604575560395382568384477738145162026200445242963407254705201656424518444683403044795481576738495714539696917137806210803966503429354933442218041867026941713647911003120654198086619098979171681022477739405638962197507276946012181773994688358785079468271225623919477931437826586358554345275395174237901411832420543566955833559139134702620609663437477686958619628380032365829425427725024337251515438752292351113307307821825512639268333861054715661821061776218799573980543787917859484016109520262088167546063291716399206902217025106789300309242188893708647476604393384250833775258878530769780381195572818991454652294373358105957247544456749676058011825368310447362450314609320275444986147831118238700665686856075299523483986884846572514353058512985219635365053773068594684299820456981640358116282489011047691654268337176015614349793878523987166116713144118932690758784080721674626625838931143470616094428025437793009421150019896767755307210719560289933985407614178374740070846747722757805270476178038387125255834079947832408358917378051376261649000037753929931291943053104657904112258208275401737858057731824768075151309817341082410600116480204511302634811324281616363431822104874388688593894105605446386306438730547401367118358211822592518711479978466961484876259809995162064236355677427849824526023679543885417474477681072755597571081175031911423962491061628377598314172683709244524603358390869812391450131753647140999377997214536848022684942065813995529841988806429178076028212430953440866431953630573470479396841782362780137934602193208256328785194435540632142953365627852342465115408524484081613807523166941073532781789764916873403332659497775494721876884753588099774193006058147776941263923496799712432974529078868080258485000852637681531590638180747854699398674998300309316096622958917854650019961423935943097079902317896817360858978104964721147104167688659271611621883569602860581536369187424710679566961262862380751891713151670671915730003205715127031939768253160688315172941632183530922568454507161835347122228511560952747403946211391945738230801328477097014365193908470802670846377684566691407520575587441800333720060776702503245500053584169751988456657041054666442480606329219121676419835220532033551178024956955034266575972466644119109624340914474908840966502428945308101570545073957747121756517533019512090920690995187566652722302513843498866936441024849871550743857893251548528181937828517956797188917124)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [2436561006207351234392226952335,10705468510539832132140308129636442208306394371,8344701700136374318773494323920160759184954608174648722861469438324539015402800878531030167483672,87699198038342303690529908752775518883293523015040,5885393554064180569061643792776593725452859930490728019333,48213143994893766195728136729164737539190937714471321987610004,8337494174140765489621240648710184696822238616941071627674,1018639349608455686135486781827562289958365134919483870475663035626923117083097723512227001807,87699198038342303690529908752775518887691569526227,5149859968051685769548235054595569322141682241193259645107054847129048,718431830330100165127778436593721016446807603208451581,455783925712646625065596415]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 2225826077447938023851932490560665518615540120787529065140550461565955573123897277802168485767209190158278331586667278754455137135651230008778756941456279347849833215505567219853418805322690862083503015601561730461237368888150037653966081122413854181716825611676192012999951815602399866525435899439424045283159145677574134178917954861499307892519944378062233384019184023176976545499141722855416284058471757307850930480279767822507718001746772342729884514988439743944006499641323691959366116712383474032948027408182844612351679105198907092528823101863998225624920361743462160182706174784792625040907508523805687653890584847151715964266420928744822690962074026247588844714877128826323607485087537986557605053439246937487395178334602653654464346138813206609729796913654070800901490370962300761328559073080246029391782044772664890615223850809571580243315871385699076219351949319240525805284955893783387079387348142530869629028829005704431138412666779972912468615585508125192197921967363794942711395324890376205691784365590661703308779116911861767898383167356711842853171141827065343156488558828255914032926806927336038690026988043922582207924582596168197258050164300762975325064499088496573394064578290104537686025854934169285852120622162194849755327918061457524392776314139650396793348380402825268401326254066579505394290977410098925116749903605802722306550034330540913884624564729742087912069359842439349402415633708952030149928151324530178354566760013204253053676586579774310869334987648279821631421762973120083477274098179839707857536829656694125715756162292546378387247101161617790438004145919628904439216228004862277322138703259866275607170428036719181047752703295138936200396441241907409753736004133910625926322632998107438586891605638109332305449770433558858148081092440284549637049310722095715099400909583978511612681891729576970997447282370140313590587884803212437213653774232184911657608839871420477779287506372223259375318549229145356610173735035185577638821998475064810055345656548266700950480610354836172013911434508886531203613946929488292557966687196166497596272381046947996014031166150884763557710658986406826079901796828124208780534531891890339350162631922305081521152518424727088798449743056235740285182676301122126800015688508859008975386958455550669489651572535983812222406031639456021258258444163341375102400649250461654814924250938362423274958664786490324774219576049703237345481688522011130124668586652085786792158844026005605960836693498107510273062584254436547325775465221665439955004078872357455798071073334409312316745858155507474936131666041653041544018751296527095692293756879307638436820261842854902965694425103619891786721381918099703918771740313516814771096864277591830507747401967060950115535854377490257665419248266401052357633638696891092312053191263769716881981575846275698673)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [10705468510539831993472889252047792826259273312,295005645690614989957920370,137757681030514551113789514374402315880849424479862,1778751056525949465863163302402844589293876758718342312913089324756126192928487046,689514622661580225430109130090744366685225668599482350156685047432,274503512661497167424969625784716785292,679641595317652989177134800623270579000878282170559942190196258446,26505456217012162690576299717980520559819555197221058473239756704748336785,421297379818223640558760048360405229922499246293159725872332961512,3451268135470888063457362316168439643525113820797713892153223004583687,1897363772993936396026136272896158576653784738957453766711491480574838321707939609,5885393554064180569061645253258642832480075420732385851278,51427902809841752997895513715869779043273833721975079797979048,51628770065374126782327357978132214443027784614055280319952837,422942884375544846601004220523757433126438161484955571143910029259,48213143994893767087937625723500646918864690981345831402010613,112906711160672753851463044411245367800158681135103]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 596263340079378757989329527988940831975713252017427071593648943807052772433249331059453740584370070535553498721647721643139844524670706306914910454696859406888717669074530134681037501047281586594983812157368502631458635040251326593329638422417445500572176185199384857984886555825447055803007424001048146982253483965265509048501374457468481603795374208642154270092552528804269717203350216255594885907038255322933110002192033363028109201457825215781791181199603731259225163567298723747981641257759413555269820736944893138780689826969772051093789923503179415142265992825713968838067246457256080064220329394915821806223932711521378906308003313046764645431058392933283049048233474232002955327647732626133350472458818417080704623872882672377549875889393710538746100389831692309562006310637286615608373352076518601050822271161623668219616669797812533589053352617229242432913209025527588151247353807288082617572708547614650989876684265029920521035653006453348303504616527690891446629462222777220977354086366805764148333196375238400239676244527538808505932745258218977625554979007512178000057468410408241105441528038396931481584422669685044718454594596701586324138759609937386442440409132438592896586457970966866496891838735607319267592651702508070022838900776257800333075224996069598210426879235410864054313452421708977532292731482726359151908109069510389576197125434463005121582236609477273723101903372972415883929054115770890524691288089598803615208935636416698949615956681108352227896738847782422637349031559865246231915944141724861361749944310351931968143725088303264536903171534405902256463879471142844542333756255447013218353738502244198177583861471509921560884001583092188493957288540301705621471326402939484719184472012558441535875741887057457422272146851229125235329792023384646827406299992093047102857834333368950397473350056629149750459231636458287500605593560639055309682585849327978943034610638085213823896713025898582376960012184171125587815006268256927608167980647823585101279409699078141762472105001745702604500622468030021368239204132859873818769181882277783359152786154903305797259024481053762210580036285248458283923011400747352142941537420061189636727104885686987150846010197811313895117747839098934076202644746336678302341136204718383372317620018153101065750352576214260691189549953427462783598880016892993543004899154369301891748249227389654526010079685026705760281629529721686061598645890448344682767278438132322232888492170664609697312256205852518714912607506735005696886861119373649279444222833506379469522746279657136291586608367766507781106726423794144660851400943739597048990521602076041490417648009074997121926794334522402763297728559035953937140664543039839212880607738068793424166701848533192968545877809926678166688544191467141540985584962423306480214696924933267904402846191127509142765833293)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [48213143994893766195804368619661766502253411917169486612691227,394962075606169740349671236278848906617697031824270336357519259958,87699198038342305151011957856408461404179562166731,87699198038342305151011957856408461353601758689741,718431830330100165127778436593721016032467641397344749,718431830330100165127778436593721016032461044327578101,8344701700136374318768065907560469348930731360966745087989637843905405727687820434290616224774655]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 53837505069914027810395866775301726723543926141378930353593805127880425578916645136392920537351452351153201440886383601531241538164648495245401537071775469085387219902413243031220472662790950181660319806433831644030905782697079074503906051383884385966146867433261243990054436402342785226663558160344991496088735269555637940624713887793631855583868008548472037112653589244458190168364464431088458647509136184131059204755997198235479493655511407380390807327257091901824857282619548703891570572855645319217779048708700815797568193620437905815169148314933134666722685787659026789780542122353951676924295388703454237412124590362444934515128319636366673318293094065456679003018975896149561322321302105196105039442078317427565903380765187054625174621130507283547244058995232647492345241654677946701526626806553125140364641944463044566356169020954417720881944349626714203281325309142962245247105383405605063973500129465998005290602990016525716156291781909569803250656738814062267351360545076022859254736424026681812144288089800493154392137175469398671565231470779858000918173891833285613192901149552930864043578780307648595614669440723049565692222269809213670968853513457314991644102668635578063983552423932491343416564238471783012405479445718080059738372385650244899739740992849482353296239594703737465795890517310901543116116427594081849933936941412595971610585230530042798330460017075178670144799166606534358398852203135360473582128673203506694209175440769981949464692569392403909852085025427227614964571668549299747727381110372676815512206451160536496314443358819659429674630004156784951162481099422263049663023515691847920991169381518487852960716153236224575060366746904542042478484470013087355442580184746654690346492795765495581398933501754971244825063980870344768167558197684390360230214351327109077124613635053432216793534614420802906866247176112827100468107062026988708430186558836139138116254114463890783681803310354632514371642811326768823884968509844554293057890004541269190873908301966124089676777038416072655960701607891583213487567869311958093406911757656295721481051183760733963776176668067434560558315974941616415356924300772287896232927634420723650472529779673888818485719101004743474657575522057497848472684639417603382190750121651495266266932821575666430296982618681824341487729225861637393844785019639923381557099739265844025173098610503729489441269427509813441624038542565944911358633816047365309808108059164808985151531452900668729900550140987502838887347846140750640317129424590722176066092309733644335728791612683111441349377689414672912616708170739962891793460338287607405278088346606973864354902958726160114711986149489012142838164510502626719523112395987811914246847939724508288068269951285258600270787007696528216327297989975483836294847341946826475447121507534115005669)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [5885393554064180558165961911327638315260371423392472824523,10705468510539832171754389386768611005078371082,10705468510539832102429747186787315610727414540,10705468510539832221271990958183822001043340046,1125514112021425472660601627972257687929848304958765841,87699198038342303690529908749381155815557077859275,87699198038342303690619045271602492598195009289204,87699198038342303690529908749380921606385953438710,14571528655060798880237422482346093765091443611542208736557363153759699882763887639551]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 96712929291072580237702972384896147860664647523264576654737669919637523474358618809149394148208605786673627710166892284120541757506744924194187267554980016586527540161304771338887174781474498054480564040677686884380635091446629241115281352039375226765443706370259175570817828817374213777213130887272582836626484595083582992236886239189973337838942956651050510939339920713986608033633651441888294535654109537104320495873811085428877869503124001607005667082079947975470839266832539646939900493671249929203304255955433351450308313788256989367177317343936326774006687257355570401454939897505633231522808955794166283465552649486048927446941985820510580859921611744043951538538852999889823040608113899122261463478191568605571129938998035126516632859901909564412268988989672558904814832339561408955326572014432382585268866922058606786157028629154428762575174127931502771759695408628560991493563197630885391905679263437648880833439274494108483929242838077564929985233190347874099489406723229448927673854815615555088710959442213849586949570338223174134131182957379716050283183567369698860251595242260534299003399349635448936633651114939004213437261680452113417469713403164298170800521996867557539067323703722340663895294289491941364741272021718982022289567472888296627391009022344019056707527789334869701500308885995657184831122085782832121914637407341520214634615824888934117426243349110814646979956309337308198655178720347055951259424160645573469001493514200194401956664859812513433804747727967847390276965758519223699686441522990655542422614811186157309748634250774612203532076483501746124782007729228613863712152585612172201085994464747095826752257462594224993725482206018240238513132374405644910854142405028633579497580120383112367506066500026424613489354955566073185307464864618334802518111585349704776989864925526313150902286024486660420173340812486818628925837163549054460646110166950339595434652186441377763419339765192401667681085122053395012053201836979519697798351463291695283177547304075000432233328482819432509257986167176216345027742682965180691898229586553770505431990848377165240948724347996404952995638462960897135900653367965941381279341278687666878912450414068608518802366441335035658911399986213374975158308529554509628787858640366073277227073469992596451629948508079992295026905337073022724904032344749537318089252986913979959539121255307826562275010601041287228048809153496001138961182279032111477912338026362173727790591303440586056258934184452693871732121772512720888366519945052162126186846943368766551310760738487981900844171107410950010782010399453429978749049394526133029882425776711613852961336810975770642689025927278648077632924345589057920541955035891311358158313694138200769279074462753984573988666571898752022962813435697589458061258748833626187431247076865700982200603217429063531677710687341667375397370746543190924451953163689220849057)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [1306819886540506835140733551224779210423551]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 256 s54 31744 (Replay.Compact.unpack 256 31744 729752922102638541898851140853105842837334861358937266583834045921340071829585220264530803569112065994690925259589494354689993326823843960632895006747855484105324248182384406077366673736598918208694038415757835439939636513865522703026781758368850195650647976390494863033527842836088102847264694834319241517307151181036931495675621456155347825096831970829990194380993381140468185808665769760393492004717472576164668139143050165156167264158385950721326583324644995587810199198134235277773366797506503725336419038675778797360439052098586285926410409532933776710609180421805993870554749128815084904209140970083488774846142730754619204627076326616231284955207663803106454287044306203953077464968599150157902355999435470879662314144361928180403759437733196596164572485318514366566803675811462214909419482429210347299939733021354692030879890177733123145240248335575417325298318191100520269153316437039303740118380453625638860127320136413993643817590582621934546051340017840550446535611548963870869680293753826706879853480127622809132128322375742272298389265856215786437544489955607376145324504312998008473967448771778543519752978285866927299484195587785120711654108708021551320102920028148896842191571753357679376284335107675287959216787143146531360293671900913394803795647024852992861505612083018408781214676097538488740731887926205950173360238058548537267739944568447276689358188496458745355015149537349984936359871266002546483846238016835837333146054932349779907692739868026970644289384468577382188)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1766847064807309214379959326416297679842685896519198791509258933723201536 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 31999
  rw [show get s55 31999 = 1766847064807309214379959326416297679842685896519198791509258933723201536 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have choices : ∀ i : Nat, (1766847064807309214379959326416297679842685896519198791509258933723201536 : Nat).testBit i → i=29 ∨ i=30 ∨ i=62 ∨ i=87 ∨ i=91 ∨ i=106 ∨ i=149 ∨ i=201 ∨ i=204 ∨ i=240 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1766847064807309214379959326416297679842685896519198791509258933723201536 : Nat) < 2^k := lt_of_lt_of_le (show (1766847064807309214379959326416297679842685896519198791509258933723201536 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1766847064807309214379959326416297679842685896519198791509258933723201536 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=62 ∨ i.val=87 ∨ i.val=91 ∨ i.val=106 ∨ i.val=149 ∨ i.val=201 ∨ i.val=204 ∨ i.val=240 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
