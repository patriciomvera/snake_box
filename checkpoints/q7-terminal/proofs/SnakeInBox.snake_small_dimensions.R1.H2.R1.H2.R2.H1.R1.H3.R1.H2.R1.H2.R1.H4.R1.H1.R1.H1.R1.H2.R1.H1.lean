import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,52349276164,52349734917,52350259206,28589718409224,46181904453641,81366276542474,151735020720139,46182978195468,151736094461965,151742536912910,310099059052559,362875617185808,433244361363473,362876690927634,433245435105299,433251877556244,46981419030,249064399554955874580762647,50583172648984,59379265671193,182524567982106,59379802542107,182525104853020,182526178594845,340889143185438,72576089821215,72576089690144,138547324489761,208916068667426,68176969437219,138546787487780,208915531665445,138546787356710,208915531534375,208924121731112,354085430464553,354085430333482,420056665133099,490425409310764,349686310080557,420056128131118,490424872308783,420056128000048,490424872177713,490433462374450,94567933251635,94568470122548,367281180872757,376077273894966,393669459939383,376077810765880,107764757401657,107764757270586,138551619981371,103365637017660,138551082979389,244104199245886,138551082848319,244104199114816,244108494344257,389274098044994,389274097913923,420060960624708,525614076891205,384874977660998,420060423622727,525613539889224,420060423491657,525613539758154,525617834987595,164945268412492,182537454456909,217722363416654,182539065069647,437658516033616,446454609055825,464046795100242,446455145926739,499231704059988,499232777801813,30336389206,55035859032,60404699225,64699666522,60404568155,64699535452,64700321885,213330760208479,213330760077408,283700041322593,213330758242402,213330221371491,283700041125988,213329147629669,494840100851814,494840100720743,565209381965928,494840098885737,494839563849834,565209381900395,494839562014828,565209381769325,494838488273006,565209379934319,248519427788912,248519425822833,248518890786930,248518888951923,283704334782580,530028768432245,530028768301174,565213677457527,530028766466168,530028231430265,565213677391994,530028229595259,565213677260924,530027155853437,565213675425918,33021399167,31408623744,33020809345,33020285058,33019236483,26577834116,26576785541,22281818246,3664450022650534889795930886279,66311590024,67385331849,65774129290,65773605003,65772556428,67385397389,66311000206,66310475919,66309427344,67384742033,67384217746,67383169171,60941766804,60940718229,56645750934,302267762492004626020765847,274909317206168,274909316681881,274909315633306,257312835670171,257312834621596,257308539654301,556419732115614,547622564827295,547622564303008,556418657849505,556418657325218,538822176313507,560817778692260,547623101763749,547623101239462,547623100190887,560817241297064,560817240772777,560817239724202,543220759761067,543220758712492,543216463745197,279309511921838,274910928015535,274910927491248,274910926442673,279308974526642,279308974002355,279308972953780,270508586012853,270508584964278,270504289996983,560818852565176,556420268658873,556420268134586,556420267086011,560818315169980,560818314645693,560818313597118,552017926656191,552017925607616,552013630640321,35421874411419402932421,295012731618624758158037192,19798008894916531484673210390745292,2525695103050705262469591109844,2436495720376259463441191571669,295009779833293012843761879,20528215258356764188438848204869851,560802207338721,268413411801764570440962275,268414002169632524258414821,406217524098393871046938857,30992789678531565876401089637454058,115170185451,3535704258564855341206421967086,3098711854958350577,3525793483072124966550763606258,3525793483219698919154666082548,4558128865826705653,2476144861367694263810946142461,560802207469827,3525793483072124966552911384836,3459043806687236357,37931064005943440937224,309521760167618547120083211,309522350535486500937535758,20771713134087657903742970188534033,309522645683402679970107666,309521760167585557207355668,99599683861,3060335283479269315645158265110,5442024358654124405543910168334980481301483802,38075268793209763008796,3495149591802810654,38960820573146229903648,38960820608334628688162,3603213990211227940,3603249174583316774,39551188449896140247336,3675315565788008746,593748628017454,46712951090,336089347386791491111817523,336094069753274360757031220,336094070185633119124132149,26861305980577678692662,31583672463447323906359,340925640961069163683057976,340930363327552033328271673,32174472690159508328762,348184803743002940278575419,33059466045735098388796,33060024498686498967869,355432160788891122726408510,355439244338615427194229055,355439244482743809409618240,26861594246142497984833,33945143970446965805378,33945288098829181194563,360268454363168795297648964,360275537912893099765469509,360275538129070279925764422,27451890065298370400583,34535439789602838221128,367529978328344006715773257,367529978598566581964640586,35420937552734740287819,35421207775309989286220,35421207775309989155149,120960507810126,129756600832335,116561923903824,116561923379537,129757137703250,411266478346579,402469311058260,402469310533973,411265404080470,411265403556183,48110657940855061549401,48110946171231213261147,3855521139105272157,4143751515256983903,4143782301851160929,160547758838114,195732667863395,195732667797860,195732665831781,442057099481446,477242008506727,512426380595560,477242008441193,512426380530026,442056560644459,477242006475116,512426378563949,48701025817604971893103,48701314047981123604849,3927587530309964147,4215817906461675893,4215848693055983991,169344925602168,169344923767161,204529834561914,239714206650747,169343313154428,239718501880189,204529832726910,450854266245503,486039175401856,521223547490689,450854264410498,486039175205251,521223547294084,450852653797765,521227842523526,486039173370247,521223545459080,49586865893890972717450,4323948278252310924,191337842971021,200133935993230,186939259064719,186939257491856,200134472864145,191337305575826,191337304002963,472847183614356,481643276636565,468448599708054,468448598135191,481643813507480,472846646219161,472846644646298,481642739241371,481642737668508,423138205676134613663027613,423142632912737698654917022,33060583070399651058079,37487819673484642947488,37487819673483569205665,37487801648089943445922,226526510551459,235322603573668,222127926120869,222127925072294,235323140444583,226525972631976,226525971583401,235322065654186,235322064605611,508035851194796,516831944217005,503637266764206,503637265715631,516832481087920,508035313275313,516831406297522,516831405248947,442483380261475680100225460,442485446314837330269508021,35422054577399292957110,37488107939049462239671,37488107939048388497848,110337102265,551988661916091,4521756979304829373,4630248007552471487,37930991539330003734977,2476144861367694263810941391299,102284038597,3773381483992306403339210985926,10385831804612796554405292660101579,37783417923231691837901,295009779797257621170950607,424462765625809,128285755787726859144774809225102496214,37783417958417406104024,424462765494746,20771653708129330985201923576828381,170161387157183600294718227028892684770,20771653708129330931158728048382436,20771693327047029373729149726495207,2505892907717904720897030984170,39994558975562005877229,110875611630,3426771580326703399563829252592,227304030166014491901694449,4558164018255499763,265991427100947728428831220,305890847160848200053199351,19798008903380192885403207074451962,33059466041336783442427,28072112786036354249226904232858108,376077810602493,297428516934245598341304830,4233794912984699391]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 625266581503459471517942463980383012955307312174763396675758989171109048131825583049247164671720189710342504035726587803163440327123217680244207231271462583891672296782731800460499256894163011558250019714096165178139569973627786820185433525037964545185953721268739187177742787350401651498621110848398465792292046285006801833517608788551508096403908703873059182575145576518294798687454765146191237944354424715920497999348830428480786987053564631630091755928814994012238885914423368647562234708329560648105219231675139793806662267700764729276973642228961931825014828054955042414733842351888750285063718064337862589315358234728456803831096309098198487471163619279620713528841138038534237195979912759855150436083553239886083249593470038148649489201047244767039835293774673852409886228253377220481470768638058900085984784730201282331020825962363980573365053935251429325464409724184993239714061210507954436511380608612659064093250231072379553760879540832292900237179024212027633604406099315538619655891365922372739384180310912893188628680875477642327600214741134450666096607660375008591485402831477271324850093612127608235295001020249344928062101216927885361992998926448672198330308596254433853999268895867887886181933319183608695506095009522544524181879112652219462113611307538377441302872960019281039632762599098083792717461405337975640522617312754035208396339927143332778386911510026406281088945797371108813470804837487162360854416583613207544379982918215845645842903637132053568621678583800640976951024937802289532854689226055152337893399682503232623712276451407812581631227121955247611083571464422745340677938705168801199105104390628277734840743890277750306044098057776781350871344650316153287545379630600301621950393008953159586308407117311148538197913642383795903407202344164614140309866170313802429460863518698027789455411022823726892961115680691618264112049847417823769485217439966959180615992517128040979030739171638448201705372017026766240316911182882246574332518597907688929072737052393016730614843122845587888316842875653704570084075433954742951468402733204020150082454131838554096019714785589996980270423461246274723490266940636992659133563855677971482495410549266843416048238061576570866453054979139158917048256134787359149390238195834710436716613112397623248335208676960507784263444606263231616323146919040085801916979983230698256516666157578770447963968648303888983620101897268496929595386292371420338669906346524140834835021052835118166940568892595861187057459992903515459197015778293627739613917995011037091320544891354116622403311689748150535917899633911897461171368960939859050428228654085700799577925035591622245886212224964306261203096435804272889176773366696989834857292250723857369355767550026447832729094461398322497260165805488316896000127134030640628268448530196644519751546601483028116898628729537882486409366302334089822481546805495148676575218433185510589716180236213339436663790450651275263222141503888830642245287459619630568838774270710629277427364300357357626296238133277841524071542777244516425446940337343569898624162448087973239603269260834753168388601710690824352305122602768535502830671111685815882259337131628276636377317320427979443488128612609469630837792674119694933424163224861801135763733814512078459838214104395450657990322559822486070361245818219667957481355597698499657561548662074839441987417541514255474778571555663611563970129753174044194510431204735939138332946473931486849164228974704538427405784825058084984414016644664888409098929732681334427195138874594553930601151123902989346407633017622873624252732171703377755745561786395746220867006641644978234432341832105663520014440657789517532339278389752214108575392475582344333906747705897642983300390453676673816841684832587951627476136868921356386083073364992209886950201089996753130462480380758527820926426830060268404771907012992032413493822578627219205658665081634774277588515639860457141223394587589392833874960408603309958966271992401281398461914260186463420708683367485316134356773764802190434834035109443884838457704602916570381093880996744213423298981585242965934866402075007906612588137901453982101563118041408749360673749590637694296014374119596430483259796442210269795348564046844927546816903411910739865959523287849721757482714089533791624259474855619987017756567605017399190852973984078796941986727203055333986429992191111723848040450)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2476109802223597320017995993607,4558128831198532104,302266581756268718383763977,2436547708761781862111352918539,302259497341747723753034252,95841587726,29370137468563741377268976310456847,389271950135825,382673269658136,91546620442,3367337155829752786761340817947,33060546916242468639261,37044485240394988851743,3367337155682124784374502789664,275159607235239617199951386381386388004,309521168916921917546140198,2535604669322342036312996516396,37340479534194119316014,295012141214655439283819055,3297006606999294518,28042366043830084112952,116242682425,4288364540335024597697246663226,30019174585553181907322048366580283,113023029820,29370187000672422627866527957062205,240600571909508486167482597028780216894,4558164019866112576,110875742785,2476109802223687286435412808261,2297893583935381533662893150794,37044485240394989376076,295010370147111172987032141,37339687197565962162768,3387157498479257399412772246098,36159041524856930898516,3545613823508074340164679438934,3585227905355520340315736445527,4161768112786182744,114096837209,4143687735260189275,1328621886399743802755765945558942977004126,285334240503047360043422303,2337458098200963729383291523681,3525891407391679324835229602402,37339687197565962162788,372367600248352166950605415,264782796933714012697694824,3773381483992360453135567819369,3525793483219680904740856795755,284125610047548079492993645,105504936558,128152926073697919178838641,1709659702918873674809409249854381110399604,2436545287220325404174139560565,34093060229596624228984,459429742229273095254676094,2416744296976998177241022370434,295011403236843491831714435,37340479921271341322885,253900692949087332160213641,664309614093431890942956027648264696369802,664309614093431890942956027652663548187275,309522350427382521453515405,265987294814071616837620368,4090301396164705704361229619857,33507749037381269292302967672214162,110874170003,84567298708,309521907308831910357996186,37783526084392492176028,25151356629110853625134670737609373,302264220284744117965886110,97452397216,111410909857,84567364258,664309614093431890942956027648264695845543,420059349455528,35422054577399292465833,560817235497642,3837530919917458092,4125668937894859437,1393964740830496936913742152907585338610371,19797929666753426852461062468539077,110876398278,111411237575,4215499005671871176,111413269193,102822941386,25151445798270825302425736919585483,37634726994360536994509,106040890065,76168230296461541777314518,106578547415,28485069856414278292184,27260836212560645260475276878844634,2505888063750052422242654655199,86177911520,664309609712055054976368295504261634265825,84415551643765885260429475595850814179,111950074596,2080007879580807646696615268203131519111911,2535602259293131206185735328488,4486062474623849193,3909597298772546282,367532487355760606463660781,37044539281387735945966,5441735763314006054549391839901847597791974136,32322497081878637581049,20284737199339529108391023922516732,104430670589,3783455486903042604210682008319,81881699073,3441161381789242114,3367303305168825683815955043076,2525699943919648548762325553937,309522350535433726526886674,4630256821632504595,1555038873216808186594644955935,124961143136669688989549719189488997171,3370360319682103227397648807040989880626451293132176660071125799801677,3050435380791761079496077873999,309388807118999941547798754211835562483814878937774401716413404008,20528215251094944102732691196777333,3873559716936422266,15254224172486759966194489034969984,1393363316453730396849647515452187164094040534523923626579634000124804680185451519]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5343585896921518507508309527571045493261473231110340892837581177047580185301897595835611237194010684140660203914645561553977756529846954616242572136485128968010203815894742182011245471372414039752846613333367024898472491810627821004906479624498209367946724637378784718468975367757787030131981196972226185778502872307613178150699799262458108254984102346814400173340201002238718462908459796844978445647731547153074465512619777012602950961302802334981280794660074693704511483013751221112671193360068440609559244674336291380593641452760760960631122875092406411239258783596776163484606146284225193134651136840570406171064159783898723438899671297625784083879403678438730836644874453618703352293238555706442166128565444429790888179402238739934883258298256580985547034339379600488437419724303067066716782786249102082118854078754651333769852061509888932967699355826477588721905512608889166315164605210155123273598819323527268004610539554940057516567701301981925891002120915229442554528051437994413978887911766093163431648008220073335713256865564492289455444811517614686225564531349930847083381828196806258885210671796451880595167642981935886825302376774259055962800451688495131036371525525672196054649075477059177541151641971194849418489212932111165752872947466966510972700830176402290120924401413279279621674715634640710920603501352109656916354954810905802060725103763339060303488649169862425907963051026737114267120541770993440294171349690622045754487345874154351402614488208420743017396641064900411531904520881781312044034073418066069782427539999773026962061034509274984621718037273759367302804053044426077388611924157702295921810981849240989205012003128520643325790475283553959912578952596691049835661049370156613520963379456867689897468337957329456468592955009026388037439071914785336691193129308187406950671329636676829397328446164678722005933979775065161823299963525428800362582428698795389892313395676526760999609011981358644449504177458521614526473947747322821957306361960710846956678203275224657692341228996500200204831594594361453347850983126608752955364253878679842652642186869208600010615383394888206047343754028588972556194070895908882388546471041187197375742867770976501192224233217026391413774689285620116580069493652825830439407496585741999660950121597237242757625138687836214317472138463934744296660480139585819405228706472170104998755931233776667607192620491749097534760923982601915055589661560981995978742210266523581628181902372809759990953560980476563077124613832012201702392402821103046451528410511996418967411061243235712775343550263225637407037387351916924657208291674104737196719698518602133330559266935561847460302856201700803863514746487721358839639609566751354319014366871195655364056247185026992602549845988252188735753263791383265045471668335482479336906606018207492156846883638717393756113458833247223707291836225527748966653488843789597678331307675268975545109535980214128323853537498699265085423593384849846499719410963770408243343667441107371279005004907469263303427811966187212311447856401267028833338746221213035852489637715484571400124896002714040144112035498545422503533101246451649990182417599290633170217118803100447495697205742141343768157786709325958740056288)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [27586582918801562721498043783975965,50825546362254463053284423401912306841696620181387405471388707,50221546792098601834439114762683928626145213239442001961292861,2535534551182082530048075535425,560802744472650,4486097646648497229,3525793483219752962342142481486,6204293301944624776256473139629273180440944112566507541600,20771623995149945858724748496475233,3525936137647077123700678595682,3525936154175503944325675488355,8385733615221403687241037823567689245140358266,6204119697107214414130214282853857624118407011634955031687,543216461681800,2505850587049644368738238764169,3525793483219680904748104553610,228897911267031841637202562879211033968572814365870312899626529808146875684016,168167626342667077481096016652961879217,4630261219679016159,4594162059823224089,2535609513438380739713577194780,2535609513438380739717872162077,1829578666556579601084270271907670620771617,25475914821029053948445597155956002,302259940063625287484380452,4017560546137806118,302266581756145547311453481,20284766926818053041022925115135274,8385733615221647076156281643612776612155790726,642496313524927797297463729718893442897297,302259202175839138057360787,50824025749493575819647686158204553984288326871134767539623328,4269924863460906402,125834193117966333071973725667290318295002746598798303799729710336413720278097815180744158,170161387176995478397756489813611288032,2505892902699741739718522279398,6204290318654407345856545605157517754791978602708121294320,4630261235785143793,4630256836665087474,228897910903057751085316846930350610737406014825892182297756484587121086699007]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 383779587466325257679096605926245893997317827197849089525475507746783767994753491024283169835454245504580526418213237583218914036894335184858980072812722556676796006313763821608520429925655509980045526860467103644669885183228232793631491541814299072510503456328668014327610144989366579067658399567086558419394878169259307562971522489422826492070956628383579176818785780006474635472232604929382526264407992913383359576941273518377840006218713368557323720494004616776422223705677587558545301916731445566713379400611507971753847144981594659057169153379092436482307661490539169634502306755776444182421367031521893549311761167684937105866403961536960636674658147376076395081150002374320418691159797568220859048151247513240877741551772098572585606819791732954985525025147593480036011945474803350607767936857098899165420712020819736008074231986117585859096731461048012103411244846954417114606134833946135479112475103615826223156999863527457400603047337102295772915239150337718020587761187798929897900907880971975571594682969304146376975140054994027887997669175161817243350991746705009198257186083437038097269660648874113659073044236109813685745539737718944370760585938168054635968227942593350160579117002574170214805335696415738787967936489925962215105516452500250186507536095668611827768148803906241655708076975276721521019968338322557500196265126031857251313669638641203787457596287076343625704448851306770498541167658366561578837406480787292377256442531692559749690549575951057557273872700136056264768722828909998178111031422945295525216006683615382717022397263252516412499357562143276541308601015279054855499984965542259184206619070652134553221945681294000402579451994399911088167636693059629202468327292273706769974370788277897562324474051930794709180952200918155887536644949266300864088455908270002431807830644576728144169866417039410376695051329425578205533875705207413409618880619905687001277649640514701452934433561041540844693281952082738014387451345760910992790799789022653939148808197719596894390661834150699741233153705421166078579032056251395654462578335754947385382306161622516491469661998400818340885632944859780017290158835572157980568857983825779268490899393227238641959882178502118072385645573954348729730984836684866490721054301827913572542446217917155673398924216634623266566920227886683207166874937179550658051358135171499436074737042945763537501570447403164316190069519251029623267144458690127181208830759090045391070230357439373550585486444826535184305107813223759898051267321343994839895587362626725923486662946270954838913684929879936176206015723783967037290114474426783092365432939749496219778825194094300281131522288062095023635317715137963050794424886338125707720533635076782322325010286201481630075234685865641549565751696002973484720378140241708719557159846339875910949842820660782668109303844616608741333129759482204617985228)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [27941639514533215669997308138558865309956826965466874297504264528075560459,380175310435870523980889027803372368081901508836857374,110336841247,4575800174833407520,664274385007897570728988373335753362118177,25962742190879372964783418978080349,25962742190879372928752422935860830,9318530809257479547920495676271793463570971579781294855777,81092481654303595578169957947029296740,103895570021,538817878300262,1023649122951752246404358385258116279342803,2476175090564401294441648297684,115169990397,3369075193469048574,1023649118570831030401404902341422589581131,309521907741522755330185037,11285200719579447170832424554523111548472432497,2535534551182082530048075470710,30830500685095894815816458561820535,37635663859645491681144,3545602941995106185576814155706,237952582958634023889197805864154765252,8385733615221647095993545565243179329585846243,1911606726310340835601013413860,25439881650265186084166060645630037482038679907608262531766372557078670640058473453567]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 92521749230141376905816634105929303010433306334861765187296213354471180209480638455684247645406651023235625924253890262848585261450395689325548341278816847941601345396943832678238624508099456172196586358737294872608404636072744196587721294451113577373418898745053813172334564434762147285327738188526154000908711789772610737470778529602608931425742155734589505151480800703393286782935601099023788689020912794351945231072695022083133726793245430702148872964552321490209612776782615078008971946363150564810859841611612352423423828517251888605659726780070249921087583925572266635919180986118890149323814704561046951298792966173563042742733508577908355749658841304757519938757255205314417430886267919862377853345951896712878993478766106401766461035561202451634712075483203993726224476295914678796657597128857118224038072568182785812775263312582390751498639068912514141283591378778466492439002083534819426721415288068372131723869980151367769182092345227019380731040085409673566718444603969672325410392217818037732224434060644169294110174928999508145761563876709836708192055057280343367578214851719804518055728427010782977437166233783155078669665761824673905551736372162356825401308457878209074809101126419713989045035185665721417580489978928683270859822300588303677317825873338760477503903289580276739879779034227642299554391661637960868143969171682207982108307076428688128353236758780328854888422137010361615139357720692412457031658366335741936710426593305688902365157224942935451582286422159661709026386698555063706002589690937689477724482660011527131557799511101648250602291533919137756505576207011367941597482121837242832289407268714643519278027725456502016869637728177190539974717863695436528569097880031947696237390995608963105445449019528549536552847424224939882437229970584035171037159113952896133065885476124815478749671676039790579667961661699164256749733310433074730562979104012705340845953812392211880122195656101636362101022046235292088745453341614272805653458728585451725610092602472225590123746335124373344073032650476336412437537732659978742374208793828231579337607686149216783215910952967932000899297661139693137663999967203269139607551881607058714368684587268894304189645670400297825175260411532256118654145409266222847321775665362368060508703119223344506110748086612412471737346706696587850179067272469269544002537900844056068590169205300715761763061782621409014236351823095102318719138067422053249354579218465328186810741803390838145187719684924891119384375982521235732260354481232985378662593081138718069358459484425272627009150569802154094957796940352453763083669885778269566474396123691020508280144357272807107116999764666316542764069563232621590683124005048534459092749259356285823372202408082751089452006279238379797848254703535277372512083742552342640139406583767716021413231371795941007879978996083309729217227719202762)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3525959125095269033894309140512,50825546194611087654513525655154665677614104913043251238934575,525612465723440,20528274626269382640657751297890362,276500275946070775686539023609028941892,525617834432581,4558128831200368731,302259202175839138057459804,20284271691566891108210323785390180,2505817944574901620649218676839,372358007887384040822151273,36306561434251078342766,114096773231,25477212356275985773338061624383609,116242880634,613539837319292,20690533940589760911533540549269762,3367456857047645353179303516425,36749283292020107581706,36749283289817326229771,1023667732306596271099513864009804803119596,309513495017344054816709105,3477168186423908851,2535534551182082530043776342517,1938447766709179018723724070068776436374008,309521759861312199807736313,2505823989944067415689755761151]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 712165296381536820626120949964444477505243470218320540590440492701466454211961878466443150657844999605860405383541741072800871725371054465311313285597643702425139935950772251463354103382999278885744829635498977690366502393658331309500512720682083502026878737441833389646777879207568848283345188198934181898690430157414831495028353108990741586195944524579046566972580871161826666326158913189917200230683253791388287085012713233233043062617804239262665656022965156877450304316183583296514717789721875919318965206230876675711116172604977915504799281082569262203044155348138044768308290145329575815441098826840257481503994460213985452882198086177601947156888495808048026004710838590843641029437825237021550203200304063798500798385711466969950876746698185716945158679280838745785327587542211959069988312647226098888428694791579703811066582922413900112614008354430996834701876538020916517101966006366818659534899285380141704806163702316353358412677628033827425758839650356240680208435574805342023378598272798761106703113004594705000579767278589066535774001250253680797730577051711756487998306005899070399078586371085703871242205998247539698577549816971606149829956990033810590509264147329230345833237461481939004585894188772134543051147210674890292250865057186040875558304480840934503705491967485147663197979075371857561161367323640078374430697591537734804116361725653563745120337755295769336373835420202506994174209767556775634885854101987967136134426868516713033079707607683367561655184775919322083079688349139460018427470144566237246456419864975875654929006024475177355493629544141944471786924203026682569092953463703572066721501884786961065740797487156553790001011354805850128365392810350996111322417467437987112611509467221184466034560229464054519542147718006403734455877742019911664008480105662755604451109962455691007903061981120224736068616956422399087520688172763797951086807574138649014470949515798701873007166039458847589216113111499620774963178548996863230159466268350174910352834835006736457560430886012747266426361668459238613545030643253121331505905520311905946918043792439446584278956784326954752455679916711718337541675836652861459089355999407231698435682401586838895025858096389460757357921287616315600997106972152713671140436689661951897305558532083376971693160552951701745240476380475837572515861999174973736015818454681253131456364280104430161978095085774174281639503935976636921670796514695008840968663890871176899605769905655394196949535678729142250228331727872358075571625766013928644419180993270989955315935720504320631619459078491504599256556985557120861307752596653844135448510667731367997744592741593115297084763611291410682263097744301425752029048814170752382391402026559198047180040553998677994594270189092322786862711152649942572621404322321600408741386212733827785164144426995277199301285765315619909440787411748616790346495367473564090610383941405789)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [302264220284761710151932423,112485833233,112484325906,848835325663763,206039913258080851337445453150632057378,103974409429161972156930595,261159709220032413099563558,170161711477637833344659490894547425846,8385886065714255547466224423203971534392826521,556420262861466,1677079666781372448696388759858530155633315,36749229174024230869669,924978551545712013688108616971552338907806019311246036,309522350535433719812594389,20771713134087214172995318522616538,36306561434242216827619,36306507316255201630948,2416744297419774144188359219941,582753511742183,383167002414207952024024022901933364040995227887246113,114094938957,851781336504766437877321636687,3367502797705268886896246397777,290176290326257328072137554,103974409483205167685376854,8385886065714255547456553016647054500995177400,3367497961411622454869661195193,886067531774980888815791674404066524096667711112453056,25151356648453666738968737533434817,309521760131561170316041155,19473411068359431344913098601667526,110874041287,86177979336,112484981705,166172810664556368675304243158059916237,84567038926,276875449492844469414927311,279289906678977981116521425,4486097662754626514,308312391139695820265954260,51629088959133866520614798316953914578190788429972735246539757,302266581756268709793831918,302266286428096384206183407,2466271558737386050915598507003,19797969284462789410780908981132287]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 232406839751691325290545842753734205049903598408310557462671908703185978920264552337911238264660545790476693542173960172737723547023129479866682809735422311423084415587406032242553802310191232697992223481718972893697063456722175202392630727467069278851302349535670550793027104205444103290283756221190153189032009678012267847326354032937939033624529345401636436103033857094737471229663338156930068098754239220545753460900532814368698585973192865659462737816289883422054920563683980166048563644964999162249989512367671508443279788237946532372310031694417176666081443564378580721136606608110093663989789985410051101607109097733005151892279879181119189057407193063431854626564104479333690659818126503047772621863005160851178712872665306353654151725877562787064397371388729178145053197505340383692998353347741395009781869900323991310669737674108826021729612531986554816543722933430677303437073942864650420111532711328928643205073140727079627334747689870006591442276833423863791948898132340385123890504215981618142754417762095739477483412061295337731237097361589692842215247371615642860876055447717602412627371106436850330188374088930217243270404567410045959133007893378088585658670945149805748203319856102788915487000002052126850535670178679294062280012064421328706177231796569185759894960180685978729414821345305668358851181745059055572281813809887060015615076071450321879259158287688589596881349548871939941196717978319459154405248748435131083368064931906356184426299311251371455303535366422403639765723040394796887608762793012833251032649705773762724831940347389868645025369555159222274414057473822574472229314608121618563264395717446482535266969344479239184551296961812324038923723741578912265502550701533605429221992887205383358614649028684246266669390416267531913436091222683065988053911940139061571269679680007767420584486767916379414643250541656671220563529518385660100102456118837621995364952789909471619156384903763078166377022841283755792374327956333268184571872698937766974056842259535484397681617287411426429153206828452832479925788091283576938466954920619437666679620359907906053953655833321128050555782936212643188743558682948884530168840776302514514155267264862084015684536790129870124134298114298612747028276614920139719923209898671395385374915522225216085819436300369277510335614175173058846560520487377204950222780625516154094834012384426409590889049249760265434268654753426922281739413652698389764604892211570145057543588141433628285990989189521853878771791291225394762456849000422516978996563862398239592970826548476759045584115012779859424651607481424183314403116453528422126974842137754280939422619533256159652272252133616184101766807535119927243853258375057431242574464799184238654736452653330593371208651156249105198248312465547503563072573806902870981105458865479607880653553553869350499447236741419957414237468867780105176377721623116983233759114696133435324789643212689322061581737678747619892956932165708693100823550)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [19797969284459246897324015515474944,165508926714564980429170670184304548915,135413860265539705246784579,547623098326112,57260711428554146192485,295010222573165169913502823,420058275716247,124959439978832552624452371575954644319,37340479868448875388259,3070293205454462146271476522340,1938418523693341200962715290763913313000808,424462761401705,2535534550886862534259535388012,199404727513667443779312955407941639535,162184964378319173952458463128876817778,170826325673629719019530603120256785782,7602063950224085729969717507731544006716293672991536061818,170161711675737259902396982686874738045,2535609513881102505116381748613,309522350427380325113798023,96378527112,691532202716999668798188919050690333285771,57997752392816078757261,475122753861261047038614926,35421784280022890716560,237952743860952050345676086492501515667,116242750868,309522350427345136446741912,79795893108940175497633180,653698837713994273445478800798,472846642584991,19798008897335121065679019956116900,2525662466628494318340202503589,309522645683363095672462758,538822172089767,28042438110221288938921,264782796933714012692946346,3367348039703904180576147086764,295012731618618168333966765,58588048203174784409007,37783526016220892437938,37783526051405264526772,3545602941995106187784695782837,3525793483219752968948070620598,862029465198007,85639798201,139581792142278579776940956694308827275133671316935,2476109802223759511187971022282,420060960071115,29371434983276348355459085185129934,264782796933714012693470671,25151445798276433112624144624098768,3369068582705438164,2505892902848324621792047930840,20771406056040140319321290149993948,170160656485297881644686187541478514141,670714441965022,110875221471,37045061771524626390497,635530069876194,664308280484059270060495355668404334894564,4558128864216096229,81092319840687598359182690191932005865,82956426730,105505988075,295012731618618159744032236,295012731618618142562098669,309517922289964942516788718,111409929711,389273023880688,2535534551182082501458357329393,4161697735454432754,9087470332275108326302838331416053,9087519874057114649233279112322552,309522350535418326652198394,112486948347,3763604910925408868345191472636,2416744297419774144177620950525,9087579295179885899371973786410495]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1697294382863619643759271665577605957021890633171032160582002024380157585359521041785510372783447608982908604899330834006865865051671458835164589602262104731049261703181035515295654891557995993243119093338795473457288948467780830574726633371929500379632647310309866689508841043624892023037913419074869861719061427757538263156005165076113138506234197505390335770633947397617440378900373142592951864978921699491556457506680204281601468956943228681863361889912716663071226712023505927564447728450744479473177869177530712066636018942187761507402123517957927763419723822952100600203052671578858858089861075112929637559971096174147664060244185865454499999747380583903508788864527609108032087000597833822232282928980385444394242426840856920401455612681541658990199078548088038287630748067125020237320848074105447666609603132168398958301218671193548497017080670196356363066961037378231990140416102157291229725254648583187954830264153660568410951989778345056250947337515386795316959747624338832224340089022463621532249745646498447402554968681503215527748636828307911893928325406784432742586898546371932640188346590361809827275322862243351868717418262720774685096179558822908516100952220327713649149545578752611498865715635457877559534755895846810214564954832119929305680869799462738105322922394661946944974371531500775075561608981432819161848020330742756654280749382036292913702082595352684482767483444026210827256158432066529686080942964026340634851803309004143608773733680997351692137152218895094268961582721121210019151402563879427686886614516258884645870974025245446278663064829000489961588773856729892317544235049306195625268938903979978319415101099486364466087866516275789233964812956513047024186927093798980871644321364928844914527434033751729437797728815332633418683454632379313282528327539395345557227189216392894053080803415755407916542566997466748746735191168160086155843115925728396079955142597942270899044005246259687010236032842821978839195369840429069779713531052166580351616717453439035312529122006308130794669783127361735959086918770819202935254574271848397650437622361528479772603908168838347627133669651858380506560023937569769175832043073551175057207533617360846001847611898965782406666449419441105800802620630156737305516181420178004008123272584245553260475690100906103627154432455261091503252350172859640384913757039610142700827250174452724205883905311488618997216092902566609172681929333655076895790684280188224172109622066830879228401323810456514028647821158088903494019019061018383740672907009960198350410434331826817370312790389464332353618677792836292818103367394746050243072051449625927500769454934262589465917325857614465789160246731895267514344584847518230358223985527321704989387281815169623757467962194826801877928760795608542341681347069417439699008093059928987700274375844453586915478290612919957134575183072764982763752390225872700969048315386011565140630458651120898051480627230934160518540268131338680321210363984549548642488220121399336926958211826817801803766365675976718330939798405181636355101080262125820925)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4017683700298620417,2079965361398698948907810528770,115708173827,3369068596664081925,3763488852275514107709133069832,308312391085650408263982601,1306836503757139109440037721794332248940042,3109852876490368350158043454988,2525699943328902299274969947661,297430878405752606573141518,2416750341606096199809630346768,4341991255739342353,525614076337682,112486358547,31436801094388406165012,28485069869609223134741,102284238358,48110946230605109763607,309522645611279106643566105,525611391983130,309522645611279106643828253,309522645737445866371554848,1109316390876112628080234274358,3387244541138323695908881505931,3595125380450553594401579933326,20771693327047028328762075718000375,11419359170842678147421809624758929801966657297,309513052259448690256650072,1377628525435628570749861678272293324595067,280497946928769688545795964,297428516934245611226210173,163514516882745764719829533313758601090,28042438072833595481987,113023491972,3436669055422024919214492032902,280497946928769681029603207,664309609712055054976368295504257338777481,302266581576071948140879754,280497946748621297888272267,309522645683396065987633037,261155133526670056931205006,4558137662456602511,4558128862068613008,2436546502197433750092363538321,297428516934113639497572243,115170058132,309522350427276937195003799,4558128830395031449,20771663547568311732479262788132764,32765309057829366865822,112484786079,222465965343991384744140704,309513494981306463583969186,227301668694507496554766243,642511599809138600658772494793726065516454,261158971188027715060703143,168162595661240481867075002616165310376,309522645683396070820257706,309522350535363323149295531,4558172851124182956,297430878405752597983207341,114096971694,168162595661240481867075002616165310383,3119756405364967568840316231601,309513495017344050518040498,560817237663667,37487819673485448159157,309513052259431098070605753,83493560250,642530209001119204771914347996292895088572,4558128865826709437,1007320221637908852470797636146119666606021,99599753158,745363283075926961202490806819274979719607146121961425,24339961183164980600140794237689810,20771376345479197524226893251715029,1377629194836730742387641864174661268283382,421299992220599990951296769993086515829208539683391900712526815231]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12050966928402210966754972444251182820735718221432149843580896219975214544502063672528706306856868805157829733929383391771914733212759453171681593079095932087530172748469068639084723783850964370994983873411070513275622003840798153928994165706562626389073372155095582452067585564948637976627329302760512913672733577875843694893846934916163521241362462654621124395523431930175796649470571613571631882690660349516397896986510993049311045208452340553558727818381418341306996807527622699910723824920247021199595534760199661097645437223166376877549028657447765609904825240449237828718094718016343470540894893841279872912342322614423618692098107547148142900283048698428856797900731831223936919535571883742403930315823449639853356587324341751795416631630373085308504013951889592239608036048683197053132059845592187212448040761003047333711510558554700991777766810750739202989127629524496797297084949668566273096901409753831318431513058454041635654342839670255368985945141572329664311233901729660731365588952719285540096742336409715391900068385728698762722513139495153306995042581677356315884742665077655823206883109197195715090904799561543934337917865166385321985188197619750305496203834007036288423681045015347711056284301173965620916780238637903837706781666159046395445243473141321472141217525502714688693668757719628872817170837997273724268498516068972607011737314431137979707412290342503912118259204490524239449325610923075750312210336026402268547572564258943299291231853227950111581614142925349136577984617066829809015804028636123199718764013369164862884235618486262400904713061474427698428854148930875028624027452089275353047811017189039912620298030557187666153770520702281881540875565936459994634499266439021159496478560546914613014623543813592019836693937768278718716415454100542434054904040442662598117980340251860673417749277971186772665780149792341292338389332521240230559733056706050347185377075577730080176381913619811644885276648949262544001297606282112563721747981880192372982739179801373267378611261271796576567991700712915262653355910865729960914608258618164141650479152477361065449741685815199980095875267094059802325931638090572250493457851265945197575444811695090424576399058546578278098156128997798262618260142240079604346201163017091755921164628276429157305536891182066060163800863875276752569287624406261258999022275487446221712449796088349743308843367986741052942182780437964234445268878371891040387582640671751298097448813338305647409848811711431241049495974518139790887816862014894991491364931656858978834605487565537636714653148669872144328492930952775665572350262875066908828619544913686000604636704876333297511214337332645431687381003715245394145447128894191506638946116840430782620869477692869829737022241527100546195486971619046813800509612603471509935960311652303262207045839492175068750142080842759623521594460912256760851277476282827281908471637677278003540516442380653392013080013128563551953301894501157441053794220481602878502965213409952060859534876198541639058361331859746105356283210958321644075615022910)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [170159115022168004117679893565305266193,6977693646845174722000938955677715,3525793483219680904741930704929,1377629194836314743750849482396171540242497,4485992089235234882,204721639615659040896094081534001750089,27747505066844438047993996780544075,37340479547389869662285,94229733455,116070899829985414233399377,37340479547388795658323,20771693319791703262242343965007958,112487014487,102820978776,3783298311641361334880150954074,272501638120482277302895320938495058014,4288364540335078647493602975839,3793195786736214438385439809632,3783299521305050705862248570978,3763492480381408776064148611172,25962752021863695313050303571730534,30019174585550968207919423057207400,696976717179873870962226688604103273816171,30019174585551263409874401182163052,309521907741557939702276205,3109834742898240070094595465326,279289906697023172663091311,19960188889175517412317796097073266,10385851606816246733090593838932088,29370187000672274981851935727329402,110339465339,102285156476,3693398148512555133,2971270090094052291684764622974,102285615231,2436545286334863663240039080066,20528284442745120134698086261989516,551983294259342,25151356629111296455087628258943121,302263924956694953518243986,10466981253694809837531898367778965,308312390509119294735065238,3945498561837080727,16949590042545659529657117910286264813132587165,25477251970384399377074922230030499,30992789678531565876365900969353380,499230627405989,3945617310974353574,302259202175828147773612200,3783299521305050670673581514921,3387186512698982193708495610026,20609404308220521720150790431383725,5442024358654124375833349520759879645194002606,37635916100797646774447,170161711735169264629589194559416737970,113560756403,102822682805,114861236068462278218817718,29370187000672274981851931969134776,30830530399284500837753645079896249,30830530401702795198825279295758523,3783433712218764044866278072508,268413411801764535808565439,2416743088346128340199023386816,807053883809987,135416074415326476375105732,3801394362704339141,302263925118842116449870023,149815069396956313493182174110342238733750488342732,139590355628434815536266957975757792726043533353166,664309609712055054976368295504259218120912,102821109974,696982703005755452037193741849699451642079,37783490022612003594464,309522645683371896060453089,107653669090,3585207351550533532157883097316,309522350535363342746919142,309522350535363323956404456,20771564548633681378251501148053738,295010370147111160102133995,170160656782407118145964350968360608010,664308284378747433824690901242211894173967,2525703566859698082599763059015,5554170313425227856811615791365874220582740550597688198930121349800273,34125685221485996748040218421588709474040965028197386847616773281956012384,36750238127716932395362,5709682305685905060330537908524863111183278441,1233269167667595804299270712498026667696130152349704570,766340221563234021289630164967551793982989695898755489,1043088257901723160884426877385442433708462447094047208206224300902703039751178174261692867053,3451289536472071469155016626671719358445094165214581021525951345107455]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1887339325211391147720254250761508610056921590114533518602957558465394695147268719208374645374814648855384002366859268825272327782433428044176721820167881760995939244449992478525831946263394798191022466676657488564957163422584291819572970140835589529933064626743859468385444507471342469547851495840020879817344653696685391607378150793513792600407099824195558723931599500978956443965550947861844474548007835173039369918659725652619809779182821578399561889967585562515122719727370600447732314652324810243962908145287337231318799366282117225496814000973968283689716808115609558837547559043840296860955911206989732680822307968136392802375177505439170512344949833957607882231051195182023810297071133083150180408327963909540431238431563968807928595549034630694740042206904630024448650160619002326250622720863861699857483007073321792177987018811176844307436794403971472181146905334759821523014535691466795139995450640133627107776839091529454675191105201536952720519861546297593948695800523257204853818464613859296267001027195360153424097485358560842722757437600632208088039778703028788421984432647536775282350178996592089320024801226994370568455047380347577579513020403709250271281117105412912893477781336992934676753768913401573961711121610559439649049265569231047219699501229976088005844644932941204721514274323762178195108072731910591511168498423012043500541829271728633151378611398771250925424000167067735883974374896745037167764715063861813555351614269150601231267288200205008006223536285359927910884789504043429648085892372077758029405218064387197200560667551169562904192584028655923364942402232743660849668126327415119251885661583653700043501582394157825092904103127535060009640735911521092815568762013161903237108383322090768167172659277850737303239708946480157021713084114444399728164055896528009748317209358470867668886714444071315948953331339469434931470528464956804617494059117527664485283772294514230137167439530106339621102015963364051561252485032788735341391662248393508824126496476808644365290512153645917618994446829861974246513741701687847313761321349481749946949363222304195625533957209560086314868702320624040050245423817798434382937986753589212496590697802556732411897329412573764423863519557041020221086738916099011213865459648719393872075494511577381527834226928793645341894758493929775636188385146401627610702822871356311856877771945993433075745740931720544372346094018433661773236797428709927070062857225327377846447198680593996510863018950050608928011269944830129537294916643162245603079353833507812744088359971168775682417987121642202360294509260229510878240165467915892844680065396154836425220657558339779910645112147346627261366214892860282528380586960099699402559146125994713532106865432748846723005711829035363830401542604315752804929903097273642240820216445109695660063712566737232397879884764217303617404968861364275968050761408980822645071122035650838852231384676966612352578372407241986664367222997110462769680535755154909946353020430556419504671274982290872483156915837067518724383583017941463421368222599791035338051423445195261)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29045668442178144994629058490049111,29046718226213414741155517488734808,3119749143249679667988830233177,20771663547568311732479262788461255,3793177644583769981838912037816,84415389830200669419930597340799443899,4486062439456842685,1355849119775131109844772605943253753275333,309521760131561170314994631,25151445798276433166667340957656010,29371434983276348355417291932214221,547623095968718,13738653004378617801935867915124054809396257749,85080896363038693237478144737322771414,6106159686415128330886613129661315715243070654413194077154,2436527157022848391426761073636,279289906678977982727234533,25151445798269939858710198861112294,2416744297272200191594118554599,4305958076245025768,4558128864216097769,3477185772704244714,37783490024808610931692,2476109802223759500195539100654,110875091951,170161711170594847775978003655497229296,302266581756215933235700721,280504883805369090887066610,24989077562165530448401335712130036,3603317359603590133,10884048717309465636845983480311356788608639995,255111390304730586752525311]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 367758149155288888135527863955479821561109816297630804829306445224543920345842967242495581100362716712093030870140548286459483715640808379490756632002997327188739506375563469869260990354966309634033889441614478599212416143025154788035445551747512282004231480220999157500912751558496433392409984928580211580538094973296455593521456450360317064330780455291069622851816823459184317889918854778641277018449579020657634924227975234024761999464176538081686456422918108079811610992901662322592433567877981548238841064445718208793177725615159249866170140189219360341305704258300404314857655582719709416013669520828827187037085793640132601132307202332017982111830935279116168300447018657785653882113013065680229501915166705502999265278570893730960377486494602627803484631908889113492842690412780334512450454873498152767496486997048652775874288103882777062652609013575881856940309024213654078140627898689126803372800967951360334762875426603964168674866907231473453147383250650443484423348072235957159465433030972218362578979103177940098658569237283357562314394884460213186764837299603599581740405132057006938126155344627741139994538069164855187529088556406272140202815777505244169656720622176846079721981451931149415702246483987949157950566144932657625494548769074325311706630682037500686733196375265856025080959561345678620998724164633487805137333469895447785214550333418204929696955067902901432689369451043202287356940150406198781867090650623567189276096902391846498413718474640818292503966249373613643823543881351552765326216882902218863767450885201867137091448798297172198849764777041670894909848929197730379229990809701545022157350125342169719327260067034852034430812576980073148341975062396749326754480377170944844724090955640970542614548571526763838397042038039666746253796822185433180425423100121297375304898493436526420290414283313034606317416116876923900996723316690472272934793881080306197227426498329243093356369236117169906499973014338540474739369345750329238909488826050112834346668632950215998793704633794426160858981400163455169254519214053428021182394702747738825876351091650546401692434731563663723679701989166850250034579272154809259589098715302949753958938460285882112248882458833729530671172918905239682756366722470594978794242826659597219043163769060655799004243274591921687407510724458000930527565844858319469792763355274566642050062668080117984714013578852012315179066636875865676080227903697257552164846746205878927270684474710679007277044673864536103080576105078519444930402997332962310774796739579965817325654277801685562069311330060422207350713830407653972771272364006345406846548371442412092345704664185691620081354748060788023129898321684470202177879427746981319608060476538567240126226887568768714166155984507247898658504720010789583412255182314441134584085310292713608539550156836986112366370918842668897003772668176002316902220)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [302263924956459640847967232,11330139849847424168029233195932877995197539336,17850432057939780061681215542535183,2476146073245245059220046980112,285334240503034159461442577,2179007819572186591168622371858,295009779833255616561423379,24989077542822274594695097619358741,20527710125616044290699939613123607,25151356648454109568912897619567640,168167382349521024918427222964240786457,20771693327047029139418804737713187,324007026157307789566190629,115098695964167259095205001315789094269551344428077,2232333419483446381227143315794355176219701,2951400185471178791697150714935,83083889729113133654944975285611930682,102285091899,270832001112411451893130302,3981659311526519871,3981454772028712001,4630221644776744002,4630252431102321731,3981454773639324742,4053725682061681736,4053725682059846730,3981632903651664972,3981659315284616269,267190906259778867850552398,538793986892880,551988125049937,420030623589458,302259202013680962824381523,2792429696632890453,268414002007239020250014808,393664624665689,290177175409486957804692572,3675247393648321629,309521907705524744099865694,309521907705456574378943583,309521907705489559727776864,309521168826841096689230946,309521317409670403855230051,37782823437078512804964,309521317409705596817253477,309521317193497621741446246,309521317409637418506396775,37783111678449780794472,309521317409705588227318889,309521316328595364502578284,309521907309106805178377326,24647768764693959976049,223660869926533203548218486,23319405004415965111416,230928150518874904297448572,261155133346521670568649853,261155133526670053709980798,2436547708023749857408210183296,297427631382417280946873473,32765309020433084523650,297428516934219210062242947,464033369695364,2792555049548391558,2864630251073184903,2792555040958456969,538793986368651,538787543917708,309521022117447701052925071,309521907705524752689800336,37783183744840985617553,302267467199971058545206418,499230627210387,499206736454805,4089714909279233174,499205662712984,499222037275801,499230627275930,499206736520348,499222037472413,295011403236806095549375646,18418309811444052360123961214018726,19798008888871312018718887296771240,265995560072432523821065385,295010370038993982719665322,295009779743183624014013611,295009779743203415223313580,297431763849446150641558701,268413411711419864377468078,302264220284761723036837039,302264220104600132871070896,268414002007485336626472113,3981536154948084914,2864630227182429364,2864630235772363958,2864630235773347000,2900667821904897210,2864621438606451900,2864621454981014717,2864621430015534271,2864621438605468865,2900667821905028291,4053593750059754692,2900667812241220806,4053730089504810183,4053593750060934344,4053593750059623625,4053730089503499466,4017560546137941196,35420937519715295995087,24647768764706844878034,35422054412444897748181,230928298092827493973861594,35420937519720664704221,35422054412439528907999,35422054412444897617122,25238064575053739500773,25238064575066624402664,24647768764706845336811,4269801719767377132,4269858894374053101,4305962458183705838,3080695257157215471,3080820601482781937,3080809606366504178,3080809619251406069,3080809619251864823,3080820628326327545,3080829409655301371,3080820614368142589,3080820614367683839,4305887691393017088,3188924607005861121,3603317335175963907,2436495720376169349639012361477,2476109802222318075600459638022,302259497341747719458071815,302259497161586142177207560,309521907597407567254332681,4629977527157007627,4629977526081430796,543192570930445,4630230415368267023,543192569816337,4630195230996178195,20771663609228988823114350293951765,4053730080645260567,551988664083737,551988663493915,551988662969629,4053730080645129503,37783435950801519584545,309521907741557948292212002,420047266587940,543192570340646,543192568767783,420047266456873,420047266784555,309521317301597208548681004,302267762383909433500443949,199496669594856060234278192,246650385541165439238972721,246650385541165439238448434,3675383749735195955,3675383749734671668,3621327334833530166,4269845698623710519,3621327360335422776,3621327343691900217,3549265342749091131,3621327360334898492,3909588523349058877,3549129003307246911,3693384928871458113,3693384937730352450,4269924872050844995,295012731618479604097099077,4630230413755819335,4630230414831396169,4341991236141720906,4341982445419242828,4341982445417276750,4341991242584171855,4341991237752333649,4341991237754168659,4341991242586006869,4341991242586203479,4341982445419308377,4341982440587404635,295012731510465797989475676,295012731618552189046367581,3008628865952392544,3008752011254703459,3008763006370981221,3333031001673377126,3008752024140064105,3008752024139605355,3008763034288727405,3008763019256341871,4197792503169230192,4305953661016810865,4197744124655576434,261155133526665655663469939,3603181003516716404,285334240503047353600976245,285334240394947768404551030,290177175409486956194080121,290177175409447373775480188,3675383726380787070,229723652944902799149245823,309512757039468324679853440,1881896164924643519514647733636,124962361200421080169489105152222438790,309513052187373504032679303,309513052259448694551618952,280497946928765282983093641,280496766157000580476970378,3603317359604114827,4341995649760175501,4305788717898081679,4341995635800745361,4341995641169454483,4341995649759389077,4341995641169585559,4305962466773640600,4305718349153904027,4305953669606745500,4305788723266921887,4305788723266790818,4630226043360191907,4522139652303300004,297423793991231611942413733,297422908439403290253010342,37044485240390422308263,2436488465935591700976024429994,37044485240386127340971,297423793991231607647446444,28042366006442390660525,222468326815498380091073966,551988126098864,551978998244786,229723652836627264711304628,3981454773639325109,3981632903651861943,3981632894523024825,3981380005238023612,3981632894524859838,464018068874688,4053730070981453250,4053730089503630787,3693398124621800901,4017560536474133958,4017487968706700745,295010370147080373776557514,3603181003517240779,2139382852079341289008236602831,3981632903649830353,3981632892912412115,4053725671322428885,4053725672933041623,4053593714894579161,4053593724558386651,2900458905031943646,265991427100934532141819359,265991427100947726281352672,265991426992848141084927457,265987294922175630145365474,4053593724558255588,3332927624226022887,4341859285082580457,3332804472480736747,2535604668584400202544489113069,3332804476238833136,3188895999033878003,23319477062019667830261,3188895993665168888,4269685154086528505,4269863279802066427,4269685152475915774,284125610047548079488771583]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1360922172581046225198390322779989706604131191156350883576268286209181819480539906671602593246924415106971400949217678248790492631057680522853257172776686152201538679211331522946655743589964102630816610840695076239504442270803502792978840472914937332402555698534009332866313120008048865501156608783630955716008101257346612544562733459333282581913260681644676946688406684306639734686161283170961755336481758887525403769790981747806249602166198595214147881664716967728003115462629812680816547860597201771536885105359191032531381547956904708577434064146711231308847733736988600832517442368346701176658846446644588655257531951380832269686156391866189380572586849281069909250703973148128795688709981268898662151494279649274542885053839217378866497484500979272089523991456806011075733118276325215279521686869070701389534751181452569366698361502778947313353712314359319117546577682756378443422704226431349115665510049247834397004518023318450658815811003315090349458228521472471744371291414064777050190264973661391135676957634191368500535972785579612276665868213291401479944906499608952926660447480255173254525049470836364999139699594465551221025698659228377974097039440828462973789213980372130730490591333393637148321310220655312586197051196726887254774118514835950053607194926602898280807438721301336432966082190344827484648259321346672937733856880961542232942403908447438094852778982770643508493350735423225342193212804380079292754363334029810073304901304078121998481944192399558703006535814225824868899637926366058746278910122401994968340882755960886552764399769631831152217653538833022144160480986897818856845550682553271686560027466360116259175007228277002406373528061297253707209597791140216064038657905816250607244857747128153322237681385861517122411418361719739097767992574442818070235860905110605910977801766678112078874719947768319201462340336587305237411598258756353755263708960961530331140781532419742216305127551221950508312799094202690628663887327069566359914569408300582526412791324442361589773467253198226507471797477663283106891791186446546095662394832029723745729406668809604178097675055139828802585475872622698804872572909221727707092978277578664976911513257970951812051486552048600657629253606762352990364567727288271771014557225572030417836480284767609708129528690591439726189461287894245889848453779827181645495958228327452350223679762668675746940866732599258756991871601154502887458456886956338516445918944731699514045784144768748017711592716611685040318923060680346241699343990991799080312187558500086101966026514446002749560557629339140895066624752775933111765031150872158855942894952749559366264428551326043035733559646161093210777867851983500724211801034460132643751952033524417972755955521715071225342272516163757238972876035730364904719071175526538431145063889722299712834124374475191629505052172039897290171938107245344163358165303798748039305483709972713620178945981704634416124436101058963193816466030521399909450076504037940604572534202153606231480769757515717589046454372851666269456452880902899594916298620718249542011165088105303845781329216405391237957486936406401026041211022946455709879469350449285453720500031281473374744504910728474596897556385169721700503545474738291449104460896469887245767784236307786880182561953251490281474443800887054986335275439481090874844613689364796194646706020517627185611359603143760688419043014519500876629089755164883564686187426629129989447636365791338428486000019803820528677532219795324072523760368964454359246587102582125178859064518741799024706042272205091792750631483954480641666735190031332974896944915277387030995638387974205518344698231823307637007192199308629228353916140561855480263728084508200057254466464503089201149327255287572759064543643275481994396493556376098959704283894490491691289140546824750788492950984658224101137863197516481642347446183076410096362065075782256926632920796652722024369490942)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [229723652836662449083393537,2972734206667662851,3188924613448312324,3188895999034009094,2972668251002512904,4269645570057315851,4269863273359615501,2972734221700179471,3188911412866328080,4341859285082711570,2972595668202563092,3188689285479147031,285332469507516692287596056,551988126623258,4269685154088363549,4269863274972063263,4269863279804098081,551983293212195,4269863274970228261,302266286428166768788055590,287759176592791218691581479,4630252435397289512,4630195229383730730,4630195230459307564,4630177654647825965,4630243633935427118,2720363305428067889,3332927621541668404,543190958155317,3332927624226481720,543181831349818,3332782482248181309,26270001170362353854017,393664624535106,2720497445846656580,2720497454437574214,393640733779528,543186126317130,420030623458892,297423793883118828311488077,3441097576556471888,3909456565845632593,23319405004424555046483,3909562122722027092,3909478559836284501,270831410744459934653261400,538793987548762,538792913151580,4630239240183883357,4630239235888916062,4630239227298981471,36159041524852363830880,538792912627297,34977260665727725250146,4053716884894983780,4053716884894918246,4053716884892952168,4053716875766146666,4053716875768112748,2416744296533735757756079842926,393668919502447,393668919633520,464016995133041,464046254663282,464046254597747,464018068940405,464046254794358,4630243625345492599,543190959728249,543190959203962,2972734221700048508,33060582938425235842686,4017657310945814143,33060582938434899519105,33060582938434899650179,32911837981762722178694,42414352007,3909388382434502282,3909566512447039116,3909388382436468365,295009779490876475122001550,3621331733416978063,3909566503320168081,2468265076630234771,2972668251002381973,2972668235969996439,2540322671742035609,3657351735416792731,3693398148513080988,3693384954373351069,3693384954372826782,3621331758381999775,4197796888597243553,4197618762344834724,290176585041570624938747559,4197722126369957544,4197618762881705642,4630212847609849515,4197832090420258476,4197796888599209646,4197796888599275184,4197761716304750257,2297817413343613631101566396083,297429992853889096216684212,287752387290181798286272181,297430878297604634275161782,297430878405691025332053687,3188915809838966456,3621195377330103994,3909388381897631419,3332927617783047869,3909566512445007551,3909566512446973633,2900659046481536706,3693261792425682627,3981536151189989060,3693261768534927046,4630089687273318087,3909531339078772424,3333052994590615241,4197618762883671755,3332927621541144270,3332927624225498833,4630212839019914962,1677036461679212580395691757598574715217619,19797929655872503819723293088949973,24499978430414692034264,302259201671161073695074011,309513052259184775252420317,25477192395701778116195758050715358,2535530924109403459469737600737,22138254743830445434597,3525939765605271630919479994087,3367464097763629121661301303017,302259201671372181002200811,20284271544059936966893441219700461,302259201581102276361791216,26271226347392419571442,229723652836627264710780660,309521021757150937992013559,2416744297419719823870529906426,2535530919975171037148501780224,19473411058685072660197194968868611,309517922199866557123798788,3367459261469190128671019116294,29074987313809031046919,309521906696472109043820297,2476109802223398948309537007372,309521906732505308943034127,2476141237542020718676136306449,309521316436785116633442067,37782354875775055505174,37782354875779350472473,1306833180362531979692373342414268229396251,309521316436767524447397661,229718043657255400617289505,37782318842584285456164,19798008888867769306870518056888103,2079954476934089608526480418601,162184964378315537728825239904514778925,23319386809697280730929,2416750341162257288770757076788,199403428320199063127691767111513941814,34978719988140865660727,37045061771507175991096,29371276393953984314038998061623098,297427630301395024597428028,295009778626057802779338559,1881850217182659723519526315844,1344880329786006515159323618211297313826629,265994673709828714580027211,3801394362704537420,20284628258196744309849920029566799,149815069396950325314560877586387542300908100069200,20284608451149031329361088131966802,34125685216549078350128253466633357541999468932120216380940310791613884243,15253837892877082681418368198518613,27747218013295130453848,124962360923127355928342529927384278873,309512757039468324411418458,20771663541523092176202256616793949,229723062540843293210847072,170160656782403490482611189653387388772,309521907741384206396106597,229719371822828707705005929,2436488465935465547409900447596,2436527156284636284518354659182,309521906732505310017300337,309521021180690185688590196,2416712857377254680257644799864,5713523551659049642449746518930699668020058004034362746745,13738653002384612320945145921307719941034223482,204720340907482488865148876735859206012,20771604179639160962177895318792062,34977260678922401589119,34977260678923475593088,16949590042542089795849059537644881275280828289,3801394362704406402,280504145485138401050699652,3981632903649830789,2476109802223597368377982461831,19960188889174779182181084745181066,297422908439403283810559884,302259202013696357060913038,309521907741423790693754768,29371276393953983971758818305943442,3981454772835821459,10884048717306301521517017722195604377315321751,255111390304446878120159130,2179001769039823973915745331101,27156453775780901234597,37782931336518767945641,130084529792937763759405590286199263543498795788208,35421658194631855843250,939942498535286981287615120583155793744481205594433465,164174911317336032605731621361675020218,1361273039561136523690074152339000175503347,1361287664152759255295745901274572127021050,2436495720376169354037059397631]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4664112832796180048975037576864534811472080450887327185033676793055248989959121368167470216195880131152316397990307529647965512294570531791842558104676693131829909158728728536989265519674382752776126496419773909317479204824253091435858224738818029671398512072742279458137488828124304833557461195248323161544382650214568354490629335235431252050005420237692439852476214351456465523876840033039225132059099590502196676134990165963798678161273570684242678709235112562854520652954480483327355216795654255557234332158551973481747216431680646479698161619467953861355983874120660379152987511055560505404212076271190701269446153527558730303811286468800771508838481344541468991686633349299028288490582526847922068047452205909737828072813486432005093671299732961341448731678955742746070894655238201883743901262875853417628343832189448229434585950613884540528429884359465818753187464067142905678856189974860415081350467662012300756102945958309730930386548179633929014711108496509159743324345578697781454936123189207400375611212807887785758112986540496789390884401145673765870257076721728191441042196614276007602673916415896056471284234874369566173588287319507652377398870077625014044504284036936904631924172116586568002165065247484150795612317965030889888629160675926041024309981960440639387664196864528443734804681226253742575763407859224910809967144348599892146642923803395253350525095339612030055912572328153725968321266990287240252757757445475965923407162453884517160970274520708786225665304632942063625932335674093936357007150196046859612398908484213926764807474265224763433860087942921646580146856661675251326593152825490449378218815809886877029212126787119955627333487570907175362381134876031010764993934365789276825919739297166691934170005700259783126600994489960871150617743679447694586796906073459985966580901099290315004948824188499294811717080368429410238549473251602422432501661749832391361322841837581657787483943176678042220753344126109894919081644126428453540136579815776332437172995106644348886313266137164113048088157605821396885935413248867353141214740885514237648632523705958356922342280451209908614218013095968312241407537586855388386515177439400049707958917420697500047251234267357862662105346522341049321921764211678382623478531161264788921576356249760325811697714619291744467981835479255898973679826556831242643421610252920986506914308266869043584853121173177458158541003737599049258915093937546927829874808268697785394246317882747344141566384323167068732696005967572296115768547821690644021263483899920767041126386947833251616297064984756750020773314634342584942590644314323453498416692144655549393370621130341531540193238841722693012203978110201429615199062307002419797625232520151521159161606677795830595296222059511592166323350912833246052227875848360498767700363754105685547067836792372450319900368118508251108119396795210744157045748928256245953197286775929889427628771045046600323593755653464767899397662317571316699710271372758553904946882675851718327644427272207386526568674717821873249829941420236276947739116949282377642761795110628874174301087403630169044913573880061779726307856261578373565340575390382751413726929963074237075043389699842332164823270344150858501937013744905250828027524062240928826740982535372949970465492844988041997061171534898331107913493944190736278805907972162286297337480423374987296578261923886152470115829975571156490074671711471892735040491910274983248657169046243769708424422620150877150451055554229562942713721221035846575084687673742996715701768911926572133711685280374446432863827772089375576084521876959365322680329803456497611066781254565477137213128076559869)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1339510922384206520964410241282033331251211,490433462773772,490433462642701,525617834207246,525617834338319,3070244848421623517908958914576,3603242577510574097,268414002007379775994013714,3603317360409421843,2436561008569111050928561924116,2436561006207351190410150881301,245917078204851667365481927327457060886,303473146031977862053734424,102823274521,5709682307680071592390371585572525759986018331,17710874126709763057698,18012919041980529984925927872374828,102286075949,696981374102803172645335557707953472088113,2476167837747353129880640694322,20284766926823070213097807129487414,295012140674153098612189239,295009779274642124650588216,20284846096954194953845530600286267,420029012846654,3367337155829680722554127001664,85080734143377154059456550792464050243,9087539681098038489405017795012676,297422908439403292668930119,18905345133458240514041733735786568,268413409549692043239630921,81123154343234157234484361413975312597700386433106,3525939765605271714498201561175,31878676196247619709016,152338822082457667791431770,10304563498779165430738455140182108,18301169937069542582370,3109852876785534289533557614691,85080896363038693089868163350627395684,2014626477132469098090548464515938180671589,2476177507087226326479492032614,20284766926826317993051065100183656,114737781259277537400497397877519217980791633881197,3763492480381300652298286803055,957922985127706962544791792934776749784217885394675828,11151673986598575312581720436298076904403904632,252580580025443056772960608871075686522,2436534406887480372791766526077,4100204916478988746560422619262,295012141214655422101891199,2198774961369006577150989117569,78433863403456934176259075675624450180,31141526850896518719621,268413999845502403019155590,302263924560206647998687368,950852810816926770010880977034,16949600934240587187717699664110147805452839051,31141527145600532686989,285339848781620113424853134,19797810808792143773177408672901264,265991427100934502077016209,2426584941635658929392716556436,2178967920740386585916916770965,691536855907529727614567452757444868581526,2436495720376169389249349232791,19959753134278294397019377477822617,32470161110855148251294,3675383750540503205,2198847504445356001016184383656,19959772941321579456597678852155561,2436495720376169358435105384618,166168915966497547089565319849223989419,268414001088504703246739630,2179001770811053863289549105327,36159041533649530726577,297429992853889079034751154,268413999845498004972644531,4110115691676463180220791204021,3060342538067312797528396540090,25070326071847426437350425349236923,730412486746091662756187596402686178995743460354074838,2436561007091750057628170201303,255111390070404836789856542,628657069628552846337637398708335375133117972692391403465572264232,143569605752783341647817755079589144874,297413462048875367807854892,170824053489045733989035795681186294258,265995560072326963188607475,302266286427966640489867765,689549779531590243590280794871108899107544463979918713893114423807]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 434675908564004851375636540384086627884811534735290647908166490261474520762325399076481782762996691937869986322163349794988553716432886279759725252034835918880285954438163885859875336324548035647929591777003145266499987294023472936658413005221698538163459458861676593375331447005678584751109533880266209894200523638410831566702743075959577970641924651795749392692939229303282296861782457264356862887293779565820109121783091254435005334572575661391756560245562047294907152782388800338398658369834533748186563475708802288665863935920706108440763130004835211690977725788792076597970870019311336997137780277151397250121557430938062565660812954463158946188112615467219295761177334791501245080251033393247276670704328710606957898443004689643534749256966158547413824237648349098961362913530215141006268461316487670951656227736510671234734306646337198804237971973597788742222695599243292936436154944348912014211480764521804460695517770356461963075874811634488616833824919599673877945802175666006395341453847199662695560682949845907967257755376267674530818669287849534170154396605570031167347926911719972202133145499955722096846397147741211525391513067255604045374474272398734508206846644886389354021886934203759330983493501137998447532586151152560261902088927926325364059831161053815835011587660652226237410059776185626300983987660972330952783492883520990999878596778734151538718475679395845772365494828772422920904702487354638124719935314003431745610875310792154592146140537675825824886025247592790771466962442460615839154499346213235858861874724034435059778205989340921838519868129824711751717698691004821280280064696858596079692607663990894740190171392313159699457734376425957233006458102433821855783713592778918477044245311404231229830616637134948581596926322921774533466394148260605895403221463872980087151942004874067052022308012211994008248877496178016423072860570111908241090804579779504191300111269386268940585214962626083466393748288213888710853188668743708553877163633587885536708233117900225799077247463298447275706902202544673956493328676248805294590331570034357106997525778567129950263411518735506164178131558486168019306610037893444555464155729377183199523566791027727489583996352028020819774693976052532288275090211623454762754546335027670758825940595524480538404471802985286973778569611977739591634273039425168408461838816067281678678533404177902501166577050757156102966320423184688895401648481100240239738001818091387988871845653292858692841160726380402577690672267087711369804899257923801785255083206663891070031779862666517466150019702766058354334870531002582196716105191314894763469648793545889732934398978253322360368506809354879165678684022019719710916937568791309264983991750960245941541992056132130144271970708052649244384458715872538019086369735603760580224953697476786198816662541383070381379333975368662534657602250744136621509430890271536850532713328197032948387523857632354964703690217967040649046105406619517341545983569902900293084847879118237090761526419269777838455897386532156601256140520106092356714335890667957320659859826755662198395553584824995532507447549894278)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [153468823522890191405473844596498964266445067332117,3050483746679072898637832465016,921981742036880834194885165482206610022229408094956155,13738587650887928817103870001740837684383623813,113277350068609194192571360058338641766949772339850,20852545591924528074833469809503125,3675383750539979670,34076627062155976542488795828366256,309521907741522747545562035,89892387229127371689026365885560647498653076695991,245926570768699079800269880545951427514,2535603468217977900343582731195,5662095666933339265650702026017978211887493802456401051548296362503117,37782823236945384188878,7307303946921127678039929751051422907724284923166414187486,25499426570616964630780390627477796682451919015520118570237613031500340002627559238634,1450523804053526575107126556919284934899149602704660128747464042348042556318282012721990413311]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 208045693078533483764408518721630327071781827313828319961173810771381908366171192380352238458629738755114817748281564924643359191215329946296202629989769702617537351670934269986058017083353379136960783222100276126240741849093042390216773752512749994189608606645628024872584397212111195858198883675734822856856185105580661186152524275813159296115545662498958029082404365437214112948399965061847941450113648216056323865872754464234475420133846259573136763510549653670445229802158380922669889372238165586173433100561478691385753947888444072150657865357607802205775979328673440941995977422144763605182477593622381495491202419164653925409932868934362234656692114757523713868561548966657102678491775786670877078873456841566480024037552735625654080876211231683527601092244671659806246341251080481185911619042903660511582854403987504928407345019142517294531065784677473206987260049900847465662686052901980605362563253283130671733272718743170914027542860887390321449852012439699757443897807228195946538063488419243698615473464700222397764502652057655666578053195365348483768242415424149049359502633810693186409200095465615478063900075518312312953927371865818789297411086729362418478132563217989516494445883053326857763217112290109692176369157309936461841128362860576796726645541508243032121088680306920017737640998764258329368986739617369804200265267486110124438463055282510627969455167298124963612814459919739919103610951014151227921376227930359694188361214182489063591697169319028670426140933681596265731327570169892907203657042282537492254124152018538640863277486226008437304590784206460030432276780993838093884659347621125425230564996559761872473266988307307244384175489892134710706718835930886472746740222878549279981529055419338583355112946103516170186632677037222523829601826197802519899027617737860541965531163014066511658905809946023758119469361114466096803314649754960639324783360256789264434689557310381368767446756586679666178138751710396391624331240038277964324852720039264012069683783654810025090354628129556321281243178144966512579990952476855174538143911245166247090341772212969770293653441611572357638601418833014729679470939303665638721427402669710356832015824049276329727180664553039639391695797875079388499588056061995024765763986575154986226882808629324861008112291381482642453092210462691333891295522126191528702407240762780399512446227479340080607596852772074118038942055040144619177125096169119154749905272627204668858486215746072272238944264460438257531621948445557279820770218927256453018820391500729857431283308830734769045312945248115467036646809311703150248051816237394717333729940032947345685045230406682513554280759690670319101227249366629786848823305228587096282735840920415520952231647011429643839645408941318011521505797973549860749476291723038874550140)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [939895361985166384377358680243932738487116724505455744,153467708431224964710592280819495532452822282808578,748371056166408224453081414022878627087735132372479259,642526224968401390395085898611340488682783,5442024358654124405543910168389030275242568993,76335074732839408769591375096011992844879271867463250568162638,3060328028448395935792596397391,631635859755516942799583328910709858905424,421298183581263411634730241552952992198593556943796245467195813206,153468868118994561576965091834213285480227014585744,1393960088856733132930042154643655560015264,10036511480158299155853362649133634456279461292,18905345141923230134660942256680366,35422054482813641797039,37783021606457233386929,1361288994354340428671622123066641222118834,1257207467468594910909171964473313453178223052674969087]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 532510516047269256539339417494698890034690120049569161161631224804683110753621821059447594437543420646988243148955509989271004012177060557257310086276603220904124306555759181346074704380980104361889977206678723649990455344800621753882959910027805465368383980240107934835979298582184706864179939029289056363942971752489495850294352484982338179490954905664611637216353521414239245162853080508531077730276993020942565649027694284099750413804769736446817267391102271882448884284853013990615713926166515381600872243058157244330123084253004910558944361490937167723158573899237810703929713819726999888723663560941110913264547480610115128214256142698471579220546089050334575313775596912095572149052818592397287990908843364492699850607358227933658676294191931318937912158585113943039210791612837626673648313184237212961430486350383449398083742998230896180316777928984550638296236354050831854817558341200197169320218352802981113027658199597865364679952850050916389402263990957090507976574223819325152929188296958140746340344445649745168614196498197121408057420963970221585395697303176574420124466214830878597969944271422460880224182760708964109362102465104486521930670951935968260316688123440496550535864200627556165556881651575580102921365103118461113499853707277483333973222927154598451078431006078911156431996661878127874216585844381704948381972432574993690693089438512159213714825037122214846318723195512225423990860795305927000501949718807789882123936725602874600312808581390405124760074017159362710843503498455152359305701527141157688458389062162507081109883955266643233835714280991983362176111842330388965650224661892463134703933895789803435931642630644236166535598405250860532939714498087879049846434196877430682695601017512993120634105028541924256596438660480081068525863515341323844721914360811657331672423458790329893697475938004109181623130838648178581257583563498294182164796902597868096564331456920469662299448998360809531590409924349208637850638879262700219532020797686536397546685292112734537906791728861161021385961812704834331865326095297937470249221596274225096509434261604095965055237000098850201148879770906643798018987194337180788066289582375533156968849000049653353425146604488131085669750765934992752042192602998643751318489890792736876185401103333391189429912942042982838283231541081884058244184420901548982449081574778293834945915252158820298701537584215444921730066754336338867500675013776228556255689698175980357237704439641630259440069271724160430303845475651370706275331122116186187045944156305782437669733488738555566585522350599085491449852368314833221075297413483390296618232318413574033462772661890557813880505954336258462574116678705344600787207336547032779392784623970869225792664338317892462358346916469910740443427999517816128174627090350696)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2476148492572659843178085297765,18733851126858516200023471779723562543118954184,4449820340137078474,30992779772592809460152083490483916,37782823377703542730446,2535603459658580587915314540244,37783453952021460954838,252563461612305571216774341843488747223,18733851126858516556578009125670139672858078994,2476109802223597326596541132582,5263574834941144190154020529496199166144851792,111412490065,697449778460869548519114238869490995532906252169817946,18733851126858516200023471779723575737258487717,673528651660741288248677067862352437215504846790995883,170156599953823277536496227479520456621,10299118405676500958824866446278678690748163129971821129678,691532202716999668797303457309756232511439,10299118405676500958824867500963978080635025175228888002559]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 919389860336808383595185705040813792301884639460545463895540438851729456108413278219261903266408805404585935686648987694625658475382226391379994772236684686461491563965188002011030915935898123498040602757130406150762269045850626973846665529557548772836272084305461547038094290591188401516509402827848783006737779196213713073599799916848916610914091200796214563330769345350211318021750585393825863534532392216456576698746351926854300881094635807421180522978131076640837993467961659015153625941840901570167054159026101944331112115241858350541937695242594067405837268718090932152855483030840519867197436983632912750362475903432111025409455344964547500504438689965200330797189104254081260784276522204375840171071141083545227598242905002532092997960115390896138118089279739187784100361028805518222406629362632372852224004781395922126724418028229092020660521314089287809893759071700954455608010149902334234137570606126243218407497077754966471687261140725345931418063478756149906461729473009979018368591323780452274418366497299612421591557359927612290402418420539697299923936786332359118112653837105308475745461233314188697965877411856976800519954316538630222501784775439537907996228785880622911765617331582562481427327419431960725649091045492394441954053499953719612046336486061099821183187908303972459422668535118104323266577684055482087634883649488552606078172982977662360154954477845833149323458023851621042999447109281061596479714685476237946267127805521909710132171447262848429445561028630171468953912011086816740225141971811717581778655663923770800733886251057842777144263003368278257799152117821141197101245684252941568340418533034407109641150462778272320197959242730686465868949594697825870603765395885134147151948594353435864984034462753357000338473746044755027270583906955728203028488673665219810818549598909833322679563367086082932155870591243724680159254892654656600895670518257260254975295413139814154463511201812493032583854131743605393700931990906548803828229380413870933576309840425162440841211191885136136439361083137431135564596780387192280367351637045651831476298693840948431700081407701216310546798973815436464908666175436896795336688379855946547229313999749222361725256121281444670842110495958360774904109374218551778935876747921019719121914168703177839043956064948056539352202656925565469937894151365459021167995027887577433250438488833269856325567221907759879151209061675082067953328618943429168787680223496609494913616751488677314421641834722729755141395001554347862085530663181635367925717083692051422649409344742106466910517394988491073510083824732545333827126005683769072979875417315602051665446927320764066340554413108110831168720544753149685092040595664531371842279717646995582576940068844302462166109626118424679253957622777695390652578672362103173572498436836002997299624722456635613962623207045264480433966)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [36159041533645235761222,298640689741153552856920144,2535586541190936327033642430546,19797969284462345914264404980543603,673538884045802795916835781555787517816128329621581960,2286847061384096215823177707485784831832240,2198847501493588483525244235954,111411966131,92084547764,82219146646971776735618271647683175014191363666116,2286847059112070171595587541255567153443055,59179172812219939565876,2286847059112070171595587541270960316232152,5713523551659049642449746681219711237725842643298387014106,1137490751716100769174379518844774550553851999820755428,309512757039433131180962277,2535528505667036074289529106918,17850382527036777841616112856216039,35420937537307482042860,855686396402057500955147965189276053090535412668518959444651522363246391841325820199463358251784039412223]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 25419735528633480796461118401233659349131782905371343992560194473152055897486841196839912118656136045635084049744271739081693530886701981026838756000034383639309459636784477173613509234692517259946070331130484619824828703454118671239228770661335813442266268792790768071047403461296342957341983883206306819470384175157112132893025156195977888054224080840910892421369265030048762574792937875842021167574457514397117613649892008623266487192510422477714502085803266513439541879119978246691804366125537826042536167529940384627829517401536291223542980573557981872806171607637125820555449279337347569976194704469785296435343659176521991497738308307873300005783896896228197580586938084436117678011470892400779588854257804819820997646918971511730617987628016683482454974892031458079326141126143550017250173430916060922616503183477962999390152441342035387942847994703957722025075815373272512220047437787528560402641792991174163474791470645231114649441295813228479554788981787320780820662952269340307552439416005350971348204651278177811664876462308769669047845464181170161454514127709482333376910458402430279235502172389818544030717659165838407496398197009366751003764361803963886493340064828598714496726358620335341381910272913772670909016210544955220333972140099779941130465504207184192483907164874394653976209666239173628477160007606547500332926461900448434247102821363026574813650353552232983274569653527182377067758796473922471569374961562459755274146634595508322746007542631777849896730204479049451006275113436323609563990258515361436873844743232643628246469402799082017762063530079738239330180302287529395549400886210342123169458459197447071878136787091140649921503272503026360478176457470518938019956916467740162283381322370165370860745859143421357892964445788546874861206401923740640044886766527056214306209546367838446265774166288963114173495125272514780926506881187174624503749453649255765219165939825300960155087255100160623745930864547275363483929463442535822350575918198267219099611107037166581396193345367906851791526049373025017799330974102822670893163322189507889861505236299260719039021577244747442254510281071011290458780235584030329157423246993845380453263547269983458663445318182442683863625188310838786669193413189056995830162243731230309360015900694027427694769588544596960724172236544534807330245194536332742150160372668942707808571220566328135090789078693496754887472539322605936281917459099498678518479259790701824062412645279989288750227822427693518328314899219131469907433307092559218858998197007041090813034406910949341559922309729671225424048539327830771336772954251521716036827916208832572173922707421495544787992950901869152913106773235926948525690417750670383388721676369553024783729924245887989322006089154863967114384488290035559676745947143918424505392279011684870054659252709695716877)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2286864342078208165460985592239669522608756,302266285995750819978621557,2286847059112070171595587541259965199954570,166833367308899819132109202234358510221,3535696996449567440354935976606,309521021829358071515525791,245926083634334606700182138581025043193,2535596211563899018412259291899,642530211029607760399231307950915949736710,28188912916191250199304,206050379555915471951253491933743199035,25151356629111296455087628258947901,56964734724688343872318,295010370146974804017296195,24989760928043004819142582556341078,112547045079672953626286096309760521627149783577458,62274366761763797841235239908058272115765079100082871184798582,170160981439642705806057450119459648420,18256030684044911228559532281967528,4053730069639181226,297429992853818710291624875,2436553755899925141927996175276,83164855576260997713360471530957348429946004285232197361611698,20284291499815708362730145051456436,2535569613867810075644411982774,24989077562165678022353925388415927,15879459189946868638652610821632872143796188089,37782931477288739353531,309521907309153001846813628,162184639800244037890757035745642689473,82219102056372409420322761831176884660081368380360,3060342538067312797524101575625,5983536130424475905807627065152474468074458720971657196505,297429992853818712708559834,17039108837282380971061574783131665621480354780,4864166890426840030,3426765531270368714531502273504,152334099139443677098619874,1883886934536776903908515775459317870179299,1225141480355416724570103800487613110825958,3585227905355520340315737502696,18256030684044320896718177534096361,309521316905196859664511978,131780146290430573385036783,2535528505667360333466458338288,2228553225847193146053565887474,309516889110017669915685875,139588660771799726965479656218137543690561457304565,20771623972172090369774738234684409,2377126584661699606363179267067,163513948915817049500228723165291623423]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 25991646232502420050520078601696940905173713190716651422969566219030396311353571870340652731486534939949184325003174633441371789745491468927785952612695272374399748104228822267707100170536933257706900706190749239625967323559103305845214532018506204380675638092921791220412795781283491045802632544708197974385337556980246759302133799369665868879708205869877222258525766041583206886820302204897823381817262388493797343283388771946473462590850569241238771877673118252290760196369007807426455784105358199452198583186402044232789218303964301025966902251255255788074042473263177067349907890481170159619323098181394592050278470328346597829281599338399312979343013663847060070594012738506196043555854943225602729733004610559176999646418263414202850291371207896806246815151524176168822272100403975511771525306080289951765520178579809203713004717046779046886179974016012330092182323038082836008313461224967338726833759080560988310440078513892526191761706147081839846024716871359308020594597852846488264685599807976202196833849515401795716127002399772722147445294844931968276799571760230210588439199755064669383049780516834914811232741074157280276247895657830288195266952786699461617059847247260090352419398787168409196724339675359346149549756213004012118564278864291608210298470994256146083687133111710685605292158031839707135979500857868666022700375287513742173120786962876006702274423173323104758286567810388422796397835134810474050905885915765707004301415772317851751568425893928380136274170514000199818485745489196045675350700068162541416639581464543664779095607069246104049797728722040809650947303745745094703762132742664008791122877752449529122633980238539814075756896566108200430169427971839435405462431971388867232802030086535821893167923459321996104604350359578282052187626481348274707733185538478547209447663963569727881922345643325569607933813430280900272869410147986052112603658603745911036228745602883670599422633613808177139724174309484996869239676205271200216444348170550548581204193689555529619299191525781237975022405220730756340512965753651558049745321453596203920620882756419858361841926566738709718674463764497154951243302116139429491691556311238566575246377585462442683971111741710282721013147843480904376125241224064972915008705704639057421355762767829730537345376250242446767724486672436170029905486024563757818610734688760764172298763161635121476912532200773355738372061933743691550096413126289906139966583065342772851750428580783526950441544937212838005436683947563861141639695476246393118857931976563347494010505581529178253973107911048664945905358010119240348317154071717592733527424230061718176150686886135771879197503177813932644933540498726915688307268597659956007814438980858656628193496560959099612049504985090262100360188725700174018396591766204244672184947630156861246867686354048954550758657576820279776670544014010858950161136857940594603619346811934397247806201511045713762904724463263044513891649200641842947895141080618375288)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11419321042599555271850398677888017751591367680,2436535615961342428727782093825,3169280052597579701017019167746,2476169039884086536597858497543,82217942406726403783993285033655463624971102598157,2476109802223597337591657411663,10883961590397888034077320201830322174925092017,25237938357715671594209,3675300172622378274,3050435385071477768792365118755,45200551961783890964577953234679626495942715354593840994333998,149553403363691076785374878403924899215,149553403363691076784834446448640439704,49017127896624570440148723566867357419635421361493311803504035,162184071793742344596400841436439426471,10973191779157421942936594163578473958163133915,61873392479245394461299307823451419918438602022855184931927520,39537382353268525553162944765986398709658348748854486374136087407160505855]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 893997559853125998391416594101888934760474913134489033032382334878650534173358456110824012635296958446161920261475719476202026444095859129159462255684271918168387589265232841127018512725106319144200410264877745842982084366976695372754251455566834278529212141056271973340013877793473310261963908663997645363560474111809549362357708551307399598657000600857484581394970988113494340983829554346231889066195631093735537776863810227961627965130551866012476556415929605695092411677066862042738904655587832574708386658438048425611578247806183875133173082980456710870308882917579029298300492339732337701077788809243517695414559290445511726396247212939046378011838169473916528997607528817696224437555264920984563454089705115744921760236439215310605614500497861816783354990862851402340757751047275933274329867117608690899868066364637077262094543807892626740796025037897383747557405566407898164476528100653121088548744827503357265973172635869562269455392102198973742157303293232416266120452497682935903265601737012975957908451720537744297644269767884774328900403591989279495981703425522104620484199203078464713878737181734194629513500610498814383724211042330382824880513535786132419627941141674647460803073558413573533602725759182475961073443504627549762853079212743787754566076365750286537061596282418397482749412919983567669367343624946797880405832014658805922735227876527652651732752141037992634267679819763021844501048869656447642838598380696558739350205933493113928635422663233314619131768736050221057087260937728634027288015393418920406622035059877675230878115081294879712480356874382633252185959302879925184927676433002298947378330053724231207704840989050854961023953165830823500173956230969503165149892725565133301482073675288861131888017799681640390358047245095622874494494951897835909812217583915517810514735630587547284892738752443908566559460324304262451479412528590745497188638772718967027894805691146668384567627087202013439312737775278698115198776499686232843954392720287341286777509246579137493626016316871266170091215358190346999291398944598813223485198662951201415777687950078588777194715866237706863584183615872061969445606330151646225163106089362814803131859896350780070786721215795647662441797209225588450299253316695015660934322668479460799906911801302403510824748196489054074125815615712288075472574637626146374333610485473369975647295692574104579583844540045476441682073134147935699625250711555836288256651876971883964774440987442123493640308473234161245182656032241057750245680052255111745961058567374361469561447029658479819978460556958159254572118739450145644712154267868845847526989600347348504804942154521011418909152434638068328551134798275433760104378734239815827632000003060042615396404454160229413018688278221122353773376895267181371129676041679773146818829856072349733359820683748578103169433)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2476169040031660489190756136472,2436488464164001574220035995165,297422908222984191496271392,227301372735756447754925605,10151813240215179266354707344050885176817408596911779624493,24990355139255811107475573187589695,227301668586403483247032128,4159629664846835795676852827969,105504421698,108810112707629286022526789,37782246776193080768331,2535598628971771433844167391108,2228519370610879015695487481829,37782354875779351001062,20284776813419309636325190402914284,2535592586410618467304263202797,170160737585223304764186301744880170991,1393956764813188014498715750934095206430706,51428147967219367383382013825612852314514621818635567531702264,37782354875778276866044,11419342834628500075122571572026920432154490879]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 21942009894061593320599542579585049021108484096449182416063481912339615601364949773439738217125358300493659661476114378461924780614065823648545940892940821567532405456894053127374283563028334937475659164738158535558397693966174252033577300370352458943762775876465878808660641115652980999097562004711830208908377562046263399708042240813331127162758631047008065543015432597358786567624249356628238101099735382641745338910050696095451201214432479884116930758753136016786143198242475777562291643524743614753126791530773047184370664893952325712925903286027193057129306227724228786801271393256237146261468997237664561420026347519116681357029065104071183373248228425857714936281767254738741141653076421985564057385873779598732107390051030546072578210852985291586932547051287290410945793153584787420120489598189518614628548676536352959018863443499533959978665261550303406100599130280896176797985982990413810792731209388980749613275378040102024936696239470715071131899152973026979711538534592454723751987139056254225820738927917129791860350158698758345789361877976786044440847728225156067549127644576278076989117910963708172304151884018233766850974857975087094891067344413738792187356117430338980821411213182406197866692981455470845109346373669475960460365874652236437707488230047049525311781301885888861277884812014778917329163148611161530506648405311583196648004608853630445183971122520674448597668917124571321729456741568413611007032974711779803702361181251161982779006140296683203327108802024539774767434794653849753788178491602632556992382059859369451454566729691301062812734499461411775135339819522188615246136316446444625482604228383563045609139784979623526711748830113085039518695511234505928601287313833919558529224353258032845373288242293549590599384615497918575688715708715016177491787521165444928502637211318261567722160940076577319447837310542818747535827868047197576901101411603341528498264582735950258519150047486853547374631318005408608769622595937015806186794034655636203635233204798197304794424665855743698122691667276784838388251438432716406376838105823602571793545875587215599161586866021584480738725322126008701041037486415236163893949327859823388360075179822915698257416866182884858545736434328005599010151611283209771189344581748261281825869292491698559230459914490852421202714996309756948064994370425668248003195205394757791868388790019030998818958010178509096308222777813339632866922727849949850713014778035185758511980188910224088608382939354786611474795051725342694520092799439553424169093622659605163034056944722215105994474230507606302789926906225983198009914747654627886876171797347505528050886052344067297923778924160870577762986168047637117837426482031979267949507807349019428583300562885551962612354970793629563913261629904997645396082763029340102143107671571115411561224038135764291433464452652483538145513107552625758620)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [19959772941321579456357981559207941,24647570445781389555720,2297877869818151944528931207183,5885477369723319507711333769932648020634589862460994238486,2535530924109403459470811346970,2535603468218896685245101193244,51428049965327522972345432460841937300914573578055073053685796,153103715526537086161232712113599964715863623219253,2535528505666423584740206327862,229723062540966451398522937,154208054524477538946209958010460846144,3763624253738522702411986778177,2535530924109403459470811215942,114094815303,18466214943275331476379899544949477525752264781,49418641794184505159075984890089341366690927769404234326128723,2535598631481681683525235718228,2535556311550570531573688318051,437658513029220,2436527156284744351122767689829,302259497341714708338980966,146230496029653683476384382725852641388,37782354875778008725614,295012731240249820347250800,6277817181003210562813849590628840693559519564433313380469,1881896147213391255373668431993,214002745187489823534758010,295012141214585055775701115,102285817981,3585227905798224174878352128128,227291336896332418174040209,285340734387447644272867479,229723651251289826058451096,2297839181239886549533491738778,19960188939955419134294693774047397,85080734143406171230948717427214661801,1753102026095107265602266085552,696982703574227486886285674729599640451250,20284826350367532187106053782124725,2416739460830619558569950984379,152334099139434881005500606,1393922866821769808392868891541987780344006,11419016125003532513189740563555205796198234318,2337511298315580491887725394127,1306815233756130045518959963305367158274258,6130700590178050043473501594399415879598152695374133737705,730417605927205412715151597699735159711304973368047855,8385951419869396003692908111094862844691101939,2476167836270604839462479509748,3773388746107648353987053828341,10385831797360127242582434807986428,20284747107692889311801239791909119,11463889841293156746614725744880976923496167683,1023676375371792319428482425016796371007750,1290483673417615037917489573584826128021769,1306815233187826401953923448372906987239690,159523911921357847265325748906353375499,9679612444695877425342142172066816867663919372,1214252445425460963795033246619378434062605,1214274380121349917375811857277244708632847,1214252445425460963795033246628174527084816,1214252445425460955332256875023035102279953,1214252445668849870576076451661267369507093,748369230270888394732978077735073872370297860174788886,2254115479218439790570475933496335611869477,3773383906862090605970598869286,93912676501222057940079640739440908590705848236334,446454606182703,2476107366218254015482622261552,27156814204506832845105,17710423676590830139698,37783183533708445104435,309512755886300502087645492,1862084280032500920089853180213,37782246789375407634742,37782246776188785277239,36306507351438231451960,27745812740659015989561,36159041238945516763450,37044484954483575241019,27155156642330121091388,430393384069454642135087421,87699911743896972838561999616178420323418400241983,229723652836770219747555648,229718634817915230876285251,253896560878414829542324548,411053227052551430178748741,1881896163743043092480705444166,3050507925786499598516259305799,2436546495259548175028030585164,459410703171490512589699405,3070233963514562548954544519502,2535530924108250537965130758479,222468621837166408423979344,87700625454840986996846303757905087212025388349778,297428516465756881175820627,302259201815276261770934612,309508622806799680625981781,295012730969827117337164121,295013469380017607924791642,33503250836576921074011,93544490871282035794639214682677519498425618151772,2386978119394725604069360417117,437649890538265012311767391,309512165698624911875783008,430396040454651061793339745,112544011960545238957231261208162788692082452740450,2297882708473485950775833803107,10304632766596391023352523902892388,87699911711215240860735435475516505943412669331814,2535598632220398332131711662440,3585227903141820966272092256617,3585227903141820966268334061930,2476177502069603612317981751659,2357323171399789150555843475820,2139313937846648460768730397037,19959753105263778893815954571737454,2198847497360905413836845955439,25152634223134212488351133442292080,3585360887933835934052590139761,2248328834404449144540293806450,3050406367162404153156858853747,19959713450073435832349775533226356,3585225485732975656774856522101,9898984574523357614873580756515190,9412097807730112050459514830993783,24341238808618049698204561414699384,164169394204802504441398064566162831737,1312275701957166307194628183760964531665274,19797929663115727281586552215058811,85080896363007257033593075514093844860,13738652963827264846958751548161642915932453245,158196469005401442247471547499281201534,11419179475163434147137703038489445568189708671,51428049887504751966495078891403114695935648464993787279456640,664309613363294855772438741512761229228417,1301387333263741813861299973896151413700994,1197933514943941007889684777921760006650243,112546599326177628046681643148717228979767884724612,892004876333145468510733612185267472846721456490789254,15253837888041083228209765703104904,17039108837282381347396556389648739557519079817,152342363983341443143711121,870825558227346,60212190480347674458515,4139818997736120915357194598804,4199240119621819168552352561557,4238854200878951337349124536726,4278468282136083506145896511895,111410461080,104432122265,855432395438490,57407456582457373112731,105503963548,105506584989,105507109278,881820674505120,890616767527330,59768639823892195719588,899412860549542,60358935634250901371304,31878135707108065425834,15254115192654807399369663769754028,2535528496220573713094893386158,26270433493932590250415,302259199851698025460021680,418307077136165380696127921,280504144097781209816545717,372364058473490014717524407,459410555597559907776641465,3387146614605033941398268459450,93912051775402348641090548821856274763421076830657,114739074528233274082941020682271389294128911956419,372361697218184384223164869,285340734099217268121156039,1267801729533547841065360964041,160187389985388043192341384371249232330,9412127572699358420772087777081804,9898984574523357614873576461023694,84416120105830715738492218073565247951,10385831779219156290539107523148241,20284271687939375761582485588949459,18337378268825091057777920611072469,562767287414310057605522956730220491986236076152469975,156867727460613916614762632059565128153,7552904363050767721594258043526256556794265167272046377434,10883994202337850332262402235713267070146361820,14005510510237585736382369552925543930707360222,9367175513059994659399160135805362719506576208319073892831,10142353739550932664294767337060834,430396040382586855653423588,3595107238298109137855052167653,84416119996945185902975598298391820775,6130610800998083507436931804854133408763837595601502878185,2238449495706314171993752943082,227315593668648752344145008899427973613,295006827435302360934660590,3387244541138215607317457222127,1197920223475497427579114834715722745002482,297431763182829821968071156,691532203447047557782457693597171437943287,3545741970973317229144960088568,45611323471812394463717442767473218472095243242281881678461657751795415550,3367435082362934448275235420671]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 7520012910981613067357255277928394122512057010630922490664479707894131227589265285545203469368029934729305098733726594616709235697997265868604943337156802977270319743621975111420396842743353867718622388630724428516410565713385175296579662114441626400811028084918453036685050097369650864030769810871115872628899432025840235933684479443057168813903913131173363222510124733174888299582668712225072464622413352672946813725698625476708006048821152289434251334238328419738563197655685211357366246350860095977537081852091127434013532604382270274354519828177404942760581699398554663316095241132633986336464746725180441518081445027737777331987406220404969974220102257854164094154825709891373218284296157616292288667569135639910241790390936498234503107686974139404383976094371840267066741475626882755090664720674097291810419558093640779269006369044240042682682249579779143007502701664151024117973740059886576445971752050758514717288641169203617054593717000188339289058626342342617102698860300213630719434727971559868496333699939712734002707653194679842628513330628886558828780745081517579325613960844773031522146904397105660841738929796508388083126387991649918934145105163433145898523959044158870763321462426097243920426000747373949156671534603525958162290289536862811124655563719469067430244979017509129513199125514334011691111938000616976942479290498782684590472936929234539296537780524385821090215550874189818369074120467239563602055113437013837430870223718341851553672603563221226926265287849309168006808166134019988796672612378025368507937094732639801663941817984631655443306036974058796258493041397360330716105903357533270998894544789884652715698310754214314025997691548169367104448221455149314786255920279994766500293559696176009123396784527250376274267982809097769219323074095712162360534932441175231968355047682832353592931917712066877662773052319002865193764833849827430291741144370822723836195890453996036934007409042715808556454614553725580645925534020365303888207133497024832721483898601254730823514395440504551528526162004511610593327761466989819061388609226893343008758424643730362395237089810191088008846575538378383005561146648883070763017350206142468396871648072238451478544073467174698619868759003893138435531171376070037125750648357622666781952300082426796661162150581149198646727685570307337059050316413051119692078662902468740851817157739220770571988593492181874039185814447575532207895705961335385337714380228871350670191370483018740417912339983134901459805445367381014486008271848679156760561366372469769440710844160172703138252926237885276291555377289730886287084723067155526550541563288061521739023773148951419178413455159352967286862739812396798702124662471268228127674123818650095750340980585281934707326145007723486661585517392074047752316698356387883854847980590896249266456015825778214712430642009542117943759949641866031112319892559329389218652820370404903425603498941193192020146418307623162963341320287925356450050013505498026620561522952568106673817620701533142076830129119127770269247783602367912465787482304979147862105007775849708595951488002370661035105147172897570781507709697672018757796893078740075057265626319527292135896119748901166094410684729417581552754609282511755243419259844594796396761339839600717030552481573977414441629852945798130825432784162879369991644227726613307042173042460901198914855945102021286863251362202202646087572477602711491035818095247249434092550987256521425699262594194345548019547211803748153261104605389182794892746749791080183124052489476584893871083583855862424781191812279608549643450848064938443663409035372355808272726620352380623805069661568018822417921753095619501534903638001691713221164674967402888846645)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [206050379555915467376280791275568675331,139589731213013774549554010389584322763309626898949,163514841252732100843517474037461301769,69429713659280944251813236318363894965562222983700,71916510029636956583112883773360591384701951627064624851139097,5296933221286408915625347904536528099037795863438520367754,646598293524642797578770463913132238882162759290469015,2188905291271199292304166632131,3525804364732721114722126150340,625335124259001073353128796489937531817287152314230531676401711836,146897300527776076186729421916928359136,25237938252158797232865,20284291499815709533666045483432674,255111390376513269324987109,76334853969658558014447743439784188489580734769457478903937829,562767287637317509588962839999149095323464999086373780,4610189620324905038563419031921214737087864777573067963377,797442643197265088372239206314553985213084051501345878883393929413932027167663118302579743947566388919295]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 752484625853120736694024862043206943227194000290177225596258247009254925579387583528377278741724744667725349899956986265024953012304339191866239127415255421904453555368146612300407155672030325377418094140513718000222256127316806247067733775739024988550932866448674531788805313682293465481850951625069107051444140996562511153685765695737014518636202997077349736112754193266579502301934502428766250297773778068936149363789760886328255075676062802049480341713430980325879172934892525799241265226309787440860829742172748603575748623987100520892777487025893835165580307798207369252757777206872623119578860655777301629156873945269111062981098936754472302771512723704210029091059324412334036474500796368576133919131184988543047896070942896709266589158885078150156491306627824530073427928942072162274026721110201301532213880835786603592506359038647463439269310198500819868420927945884977164722246074985978494741191281275414408851573604507549131951983925046637866325023634870734011793484358983759631574689631813119005158185054171630528307670141135616090787023309185215925900426933801444582538135234273854286410169853280400591080969955713261955975535953453677427435522161388188133263455531659937852340868333401846063430338855760934201972288838179923940930598537051775427673247207640116996278348757736859934797612577052436889041291998598153272361025938564932146570335658678765968193268712088605958092819954097377747284533934209176093478212301050229634983789504544038747419554838220613791305853754675831207503298491081222956355421985293389564702220976043836708052078161322114220847160575957533162877555288427102985049102175486275022841923180760835365583306160267400489040330117402500167175192473936584405985078063196525166217012777336240003317696054024819762019464490883021568453018342105484712265756564917216626235826401034563970515804866922955631452820954477769885291404853815789873756445398193087305328944367536520635773656952618222196804246893393774281838051768849253574088749054710787373116817821385222081772268692155860281255055907457329808195894893777002208529195023981460398594765465545930439359734978253806950846299203082082163168601284182297209659366104148468320909983828032286092107281788780704576441824549370782241822062328134640770332144456135331083437279365055668306386312574024203992591556443316218235225693564975722429707449709676958845964166415197560595976396182715474609544518202877150033968804100416558398849875925137960802045415320599527068672038538777376008341621730965023733946398599028510777177400502410207514751495225713312066146049292736061396523568916381888466261290252979412910579313729297498391532186045180292235585061584037323540656149211502165042884807098176430802376355038828529464263443737018692246587481177954549479398634050936709390266122266360167064411178)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [68697178666664735057246440429583629793627101510730,19960268175372817058301346541943885,87698484213048126583405563056600948262610148408407,10973273476174827403229743978531705311156550745,2476109802223597106690456960186,298632719882639919614409916,68697178666664735057048362769743051261868193398251,213377108301503000837578412876332052543448792239488051505795087173325706609898767472213503]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 202179062076603254661122771771691939221717221305491238091133174658624707726713806890662883367915723061591239159485829179271402714910602764358824713652601041418491210576057168193455578470784682690450928890190321584472054658682868154178060232724623647503471509090528480190266373176401859824554009656479953105823231469968929745318815047674199288728513715213110617806613390041922222673475718095386483237443841735434965787407845228705589256442626951068876531284210383157034783657453275911872536128286480265344843596548966557017742421530196911032734534029057558227420314308406786252987102860301337484878739565314299073621361893973420087922071226270373378981134284720519827822685878216102030140590356052753717184110309632154992304877623562760982111532438233789469343573987400873364238680908883500172147527737916031820283712708561342196647651167243083534112849378592466908241642853092914340869318589660087106979752581581231053453437991334407195035588667583273435013192176638762047323916617061467821696542171778141027949588702301405644163648655923678527321829872644534051218080376258296550949341767269881975989666129728685948208871812426338285694735425654899759633059983841543088453583962058637767286320383372244777765386893302293600181338568996582372968395736344992129586245317340801705526109850998385573179506401622016483470674710229701255541097466106108469408988184045961331848875927586670923429569222024780267645170018209930624303149691228535226502615356769584910116631059171123819903586137767604737284432652031286781952654834972085458899826967687819645049383325542178930986954372761007615003610286426939339222239425458838045229929949948777815678213460968051794987951730470075446098049719727615328930990752700997261227734510587591489450800001724355436625265631874816631470094541028314985756282893168567929335887256232481324901410720670603092444954307905846905058714576916021422534031140270855293722781425936855702723521941803166652772311945134783283875300370075810481303313089360121751120925734314053554082874820574162345983381759947670949805899227918120448029953202748669894700522491000859738264032260011412885453734542625393194335684112482716786123006650411394575832679316725172121606469743749860270975366335456815970407505930342773397487345957685762981542276030820242484184606292906830870991303046665278263469980958329119172374581413237384824512487503210033003454845797183401875264328191593992190084710727554631232032643404669237832755302779039251224825763116543191943636261100945719910190674040855072773943576455230287624258767094118083644657293258084640217605084281839717755675610721569454313195707592153167827750207132198407845233804678612197645788306271063217844802115669346972206634101547657139859366775967732573403236177301790923808657973316965203504172988)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [87700223976093198996809571129712260209556666891834,506864421150758717851281265832175887182814425051801775819813862980,245441459721550810063748741,295012140457883555179675345,34678525879612251466447996770360594238877101327252277429688606077613817563,1023667732874523625627880679706782014947211,112544011960542580338960534970583098843065154944909,2535598631481681683530337075152,421299389520583057300218205715593126409516531411358190353538400255]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 328723272569552728175289858454830723271838274826584358661211501025745416077910487895788032263517798440542241348565603472894713646639037343162917185734668774918170879082303184999675134981582102251886203281309725998322384251792463492527070714217516117442710172256517277888946436683783720295288147185736172016820378063255573587269677169646306387136167988437277992338910186611551300886502697680729055831133937138082495819510914275008188142370401262359449366762636582599606304920760957672725961673568749310039663907456991594312866315326620532396060411432100237809888852084069855848532610470018234901047438238184370101121183738259764854227580505688808606625987989454605758394722434286984965942406525708182727923483299817293475322568249803390699357179980320393689543803579003515767859395838503191250581792935487321814834693428416514498799818348302221219887578414053074519036193706813098573845618357240576549840215923183844352000103904718492706054140075864223654245780730579899530384110617437802197376439491573816934024492355743779545910259640793361310057892022798447218252605568963095746134876902264004443551076510725282964725839878033656335450370696117708414053649672572401890063588745666932721344356694764917747475485028336220078901361352163543685730342874483676866762646938013952171980872844858829068743825664833655574562992559854583319716706735434463450908517466070509580782451972236570370442839271457231966671172018665059362905296736521129410349448947182820514301474526567855827518328537380303094897955002880610039420103093748155843903648512781105975871134606702517102227182031970932333243356971010267112415751200341857715001637538249582231152751088887925051143076746257799240172047497337549128621361684078716393057725932280972305808340320688722895553185688066009903524396401665451653560852585496381385145128542819141043867227713837873155998096549283719500288004279349101797274396421638656468898391403563678055773429664865570825154719613157022429192193776443688309049114827919227250556065493968862004002067078645489969194473914497756482557029209462217773535660710489955585989953449721327649050951042645189101492362933123741285369398088227833203034195364873046386679489239822837893238435961490391581891690553647870233459801500043987853871938953839103019445632755749117167776665116812596919241771291048576887971174631456241149467149207022702997975916278989385185338566932125866111281739238133071509766686204213041005834320943486734286007618042606293721708767656099803001236055378280596191906679580527632263859451025007564563942873689311964764039719820650194611861889058014758065909753219821288350499129811236387192923042582657160557254496806077338649367113536978196512772974254039350431687450314286804688276399050449165252206919098618468402199853308866332)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [10393323417959542542589581876528001461603155977,124959439978832554248252304797949804718,9367336675043543889605827320996965027257663665,2179022326682076012085349597384,1393958754273884029657934688505244083863897,13738282710027170451460732436983386679630512514,4610189618498027991894473715780365456380510413520695509392,124959439978832554248306347993478250982,10705648178968116722970226261694072123267367399,730417606373144093435736029560030575833386182215877098,290174814460421702314508779,921981008787899514489840518194776783116635147619582463]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 17367308858401844757373846336864461547579237645075827777901273362073646212892816960786385511489668113570963336772399872320554926443459897177010440695667158068568729940436917409289377425350857831992947784677669222209014054778305133650030939189610440540034484471223909971321527172017959011078192811488192551035149848006982484982690521646456154776249262612568951547053401180501294564382254742559865465475271362120759344209075319298005889292330682039044955054533713594326632740938998964573646160220940968861522730733728718709204357021374099539458628149308205404077615217396448073664764479628172659832682580240703239656469770958241186794084723120129917263311063485763112712885910682028619577848081855953216836832331683439180140067581220330481645194942058749321916481983962637053313128448518275616760918603272526871978378323678450329227626670475200433165317890305949551299620304110216417864098328890539163663335509348508773483675924142198173684894824567384922501943418903845464818517036308729851314474446260387162182843786461638898975200468564307723412010390490220694677372833653723059934261302304158704962495000667405711835784071830171405744605934937328842808822394542368950516903944396775724004656774871642753180678901076103981801728752597191641128652893547625296167406843136282885875002225248370452445138162503101503190013200677737330370047954139734334161252537259064653421897782501828064898341141873669796564713450624472680015577552591180278951598839601420593859728112730524817673660010775418350237355141468375039653391790944329732829153237591910405493366471579766469827354970106843649968093148122500443401981166531117841683366503180716838684144191847509754712201344115172231441757134467256493938287770079113338075410773811179389373879122614599396507938111029886293471102782464133399362125357895143510774078503093172856339275934258454117554449407453227509752345949470089740139264870584045925979840848825600951835661848525395536544307607335675878583325315396436230671350428994970272982479672712800928829758196825957882313147288105931263001148549344942490149059326786022126243404977731923201451604754152664325026555274282963385053323922357423705310771815948511385121488246011327591597698828678789358102827291174996886151956695036635865018185846698993817925450843051531569124716691344079398973390817360805107287167376367497316559525354076462407911602191259709978261190426960174664869321855652443718884829674696701616048961950633133673987008325867078213999324241547761692023884771996135791753873721241785926979458523149377874667629647163295641894315925990071284097118314608715648290786977500543851019105588250967125656708681042375823316550647696833530794638741133501385207891792523505531311685464263979064323505989270007964413596444994674017763621172986380479075754129620382096139577704555460839148)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [13738282710027170451494583983390189971038847489,6130640734379251534123747596544574379128353320124640281090,74910344799276482655480042055287787483399011058180,10705555628810454206632743588319954155852415495,297429992853697764012573211,1306839160590310099780125805835587725181468,16993864823983665632807777941743603342758199985,87700625454862257890241699985151563608820655473333,206750076470135518082777922,74910344799271830195146380289224098003515798864716,1023667732874523625630832320888162128544671,17038466314380726879079969046002444793523585956,247858868008312798436279205,166172648306241916992308029627898217385,1137483811412371159630037199761543004714866025033417653,19473351662945168397257016817304507,694480739133522553678683401600836157182805127860110329,9367271314857697109419503345110777997130543810474290299903]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 482615867043667110171089973284423133122832176343477945783757042157319076402788989305881972186109231621502564425401002349821195187115386753253505148541831513333775911187928513049927102888734830652784229018702298085488387020174345650900424842836088174081554423013142598095627969825811324734562603193966455730593925027371101981832340037744873945715582610676246310614806187712026540618222742276026414188532409774441037303206760631449984900046726081247993735949322122028215911995441878958079948788830410533549815355175833238666620378536757892667298085980119044815297101978073144856651944556914211666899750394902877805936469632469280065723025226686749319366784831189351359232110036017314566256241089043987495929278417010476711089222726871586029372544064257979715146815949862599282794073062149949111002668953605233983798965023094982729021615095722545084508191651027267837647224705097038614596353887421701809708127436863807126871904777994164896508575272349289087213864668013407561077596331709467747841205069171340766694042814215108522254616586845930706438366740256313295336959615501351777518987959083867252723537713284099332996353357254617033299375288340497982730473578323842080951564738929593206087193123549234554366147838122650614447971270666074549680408579515775389699189611249829680469991586623253506688536192816746245893279739504777961170093981202509952194678686552909679892803766051844250343532225238938003908441051975177237451070662104275932524927734944395246324217566453411019088454693133975535140600943400601254188600950335006667442010270360653667083316735791701201421855399926492323858738975260057253467962148866030136688168465045967920106816121769522663806245079011634725350546457674404825385518855248822331246473012936657850488093552948746223250997561943254562475144571893688152603976080688463619687845946406348407598078391911334200216576363086528767369454075774836438250401160328426123502040897607875390215500343310743207772307661780275181654271655675305614564265926414459704823426489984543316238366691406182875128055410623364355687386325116825411621070935667406373675291105919655443978902689606637146851599663649723174621467195359812085421360836595770358495641167888123798580773645308853649216097071645876458727998775793666341618485476687835397493860962475539737418445488932433558390553315259858634486642026883631598961083298127522464852412994396406577842790657526880278008387769806056760707370422510342185921679300364770204317221927038443282783786867272100485657146266741870665283963602368140707220513528247192981961185103578576936241613789915691101931973601077658181804805727603230422846568751983105456166455117455889769872772468602039152634705924390031792699492360566762410998813488459160355342437318926134459398116280402466291418612497814742450182939413995840269752708)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2337504043875939576551383450700,1023667732874523625627880643651596716918055,19148625114804417539684564632225066,2436562212181799795644039447915,1023667732874523625631127468793341481371132,19313773958494329053440060854731533198851458559]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 5637455755592869049643824463405832606584724222851509964126749068906075574955296085271060143135391139339284398458410355738356190886283942342135108953685466690472715352914251671870038050581071891814464486280828694919847387471535555830657740990101643065364374243877134900296758716592875413131327185893325791626662112130347804547766830355597934537763496280246478738665412100196828332715615084003740647892912584152456131001978437028052232543742738226924514814528120443053181240910065734256689727903758918106778686370919570141443584670643205995234095725697601948467726788938988787054778097762401159719633608375000512367917304520595448467497143016794988733302273348036485158920267941641287687375313244657151507570090601791501139970524307923113333419328162384914165958992925803991189355712073011788966845913801314570470628781500714010381535907334036344082827716957570115220593007172488214464599801367827971816359932616642895516830903847226122385642022277816154440703798539388591835500739962172406958923111860697291710525783820537129321128481935685002759747298543558019466430752086505915808362211912756364735428851747475362575373221650489692587317806233617189144979904656381515375898319209810433182413567815674840645536728981595154251146071250955544310978219167983441613002507896312572380147727546803892475116013438427167945258920711631107889170552275146492355511493830744729815716434903381025718268551136972124288843159834930383042594986821304694555274114834854367402230777266334501597762548773972975286369361020538799877257997161147855758322310631280798932366382092787105276869618787234031349204990086912768824996937288304009036283866779987152847117112714687129715360946699637459892261448664095350596012263241698737025136159103377358901676044953347265224197611770191127209024104477412952028590943548565021798867227844966171753779888305590743041340632611103326707360073096388686013805804486507267694417349178623700150049028909387542919640137912763134066354839762955938132907887310617434959083707679244340951642039445771836461960036843875286476558076239335060066025787629782019670005637224762117077229577772109853282013977781481255030923528322670195523619835139139255271653787910664789152751378261605155732891553049565483729255204311654433899602444492905640466217567886457506012283461890526733450073061865007201935931716864960544577942825551891526462885191825345759476196822772359278322410009593676518110751969043187591498006742323640508055821168270766928183679996187709586660068681630498742412914635762073196988521233897713980562341596393313244202139840898776008283348198845912799298440327000493383364867397700892880890699420984872207349484654834122370901476972961724099341890223448983346111447807875732036916998977186924936559431367419472788609435175076)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [139213472980127156596399954022987095874661098604075,163510459935291870470231136093296445159,1268653756363447743518648194917413432739561,15253837888041083282252956668053260,628631321361990397109395215710158336937350576663840531,2337504041660600870256363587374,8385886067708097541187124432654828560054110099,89162305503596610253422182471418954289451614750613,46773628245198139401627887883150730855820226086827,1339494967753400575945659757143551749408695,2534478546899850488094944165241733358636767187708605657198856478935039]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 6172310158105800464608842926625303458557812823270541203774357875334594780006327340873415662946514613429183629946327628507868436743600179043980176597909984221789432790254248704944885124254025438732023656910605009949185526110308281004831583850584441284356192445882899682815706579340673082173915470109504418233001299702905623939831033261598131941098233722336119688564245429613178122739606754753253866018938033400331997381391496888887566464562098581341204165678355398355430257191483002595826956188570790023673312421423868510420752564766317273925012899742187001239011210051660931701361382782677395847022305207021073399484286479207884901389412194566087015795935335424806108012139115864432967726045910085561971727448424328739682143023944550550419395271998313717819097569759506728084868373645344769237153924570160633568122825736773878045026557385629006468876559514130833124682093115504165833410321803353577421020316735002986452576055484078058562184736424040326245475290199433809119545909088985375774462689828002029342564434942112129777015479758815105859530142607613794948375161254552937812094950472874079676406677257381673896803066779588944278762207661027817217046572757825476512407379249320080868154221867184971358630091943231895105233980350358401975129259710521225563627482258635506278452393554502647822760938483748517797333568023692965710311592302505762349232174432496461749798268609174994055578534462113778563938190158344324732539726023129896546788700209681974691146968200141124707342812723348820892137197005042807117978781826602955551272898668598037887052806825932628199001969405645667271674321597232271863188956376805909471320227742032012076343343829158409136976169131030665398593507151411915643137433060677659542189850056427129034978044790833845630154691234288357766103787739142075174645208441097142276939618282815002412179262046464688120591407407480073960980705332217952429066048408264586775962081371500062110812641793869923267065610196289087487791415921858593896605785020354350739204298454121489522182310040772249129579925207723966365942358155876459215793378686889089297959982138270113396420804535105394311237850755002921427486613466029056681979355779794573284351488839536714524142311140408659662270942934084229393495981560774456624857663059356473950867942460246236625390540166151441145138823630925432173615328497813973694634180934195462107364179893315277492795731175731826453277324644036971077438408341402656161035776631895895180739500401594459856994344111099646462247277066632050381980595648578315029661041798605567883228211090531697011563028133631760494050631334073683865387625138187931097476178714204449006645095094711144185449668794845633334952304757235170643792338756382539901878512086470194842804457476820021702748326920804283972976296350355362675292785221)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1023667732874523625631127468793344971130891,295009779274642124652562445,1393921534348142778900230698388520367441939,383170293335481829411364159060878575837347261204187165,76335246372339986462887134983010871784133739562758876924102845,8385886067708097541187121185865742000587688269,126291913714787468028139021772428036430,5709682307679747054018793969006671023045822803,302266581197699193517525332,93546988734406050448039228289933838984213502380373,8385886067708097541187121185919785196116134238,124959440246230028554689245069355927908,625332914228791644164683111450138149196892568194288995490606238062,22640289521791016802688096336683702389022260231351534810760682803022416262,8385886067708097541187121185829693412359424472,696982703574187861921006024565467047414257,1002343061312208903456270198665130421117606828278868253997225549198380595744488651774459922943]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 14972960017282946534346858126317422096835301267975397815499077720053223475398518423970025905295346760301157749719205316294650272157709772240363028971261456181177444225169294222834026007745273997104187354099807537419958696353400133663188065630963634279754198215379262096823618184786166596549254268107066578813059980395589736588075817610242441371143633799244047804596614196741590722674363852859852149396565774909326505626992403786051173946427745583295035904347773147307852836195429718551376095222255028362924969844958335844862876972159804714186068363179803407885589813555068691529329078484422855776523807491319265140801317673837367755135891019853094239707862590060829490033185916730358995903216481983628827540956783309870364615276892156148461576663712957048271823450141754001919303456343235295215073910004632651314715681841216954116399871316822312172520983127467367654810942174109837741266974430713181937614490857253422724420576870772802937226970260591355187578945387284757989858735628174891094466883687715647228114899048364197665488037877809794166851060901644054306733243201482954042940314141366853425502733397888905363169106765889533372382841176495509023679796056881324744753117426139564532803842552048398520798622040952579673438330255877126716543052821249380266880656070537512534681950864292147943080078161330541120941380077267149813160265190939835520048448133879350298263667686712081393645274594091372408667840971363078507057540677808463837310000958463045001392957246406928555225603779763591666856681597461014383392961512981156032859025489113549724340800316249985080638569918079448122306215083401009332532692814452538487368058439749832824715070672994698512166069828969556497413931914708992353843835510695469520810474224452801651703339688926262861278018741124598376479579517048566072892908030706497122319794863647951063128679646789195864943921102262551215151854603298349782138212576127586572532687230671867480247527824388193124291803809371111765778346104333333040768264916308262673879897655134896817639154846938620372768939520169282497625086539147433395992959907186419714643927088489009770360944299362073424529268236699480974022953717055481339252113580338642227220301469595798026790123462452504203750185868305736473165172858861235149476888904795072073944088812609664843940920237792410878413429061908936863020101542974120125027622081044493201467743315180013055088756512320840702066161834204890852491373537870631885423992263969988738502795975161258754797028236641602931389188299314007203760460108648827055787216775727274058155385610127057728042882307069683040626082076865312543547717543622262237802380619311745324337192839712113854532629012375167755408548588528075065117326233548169384833653590974220791725172088783310629102468178468296790188355731816501790338898363950535340657218344)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [124960657200709767969197724103626082832,411417321090297259382406265574751360770338571127972699981739084315,691536855907529785649943256433321458453022,609854464553411635652247140419164908440095,85080896432393561387143131044072835616,1023667732874523625633193504129600440912523,10385831804613682916967308915264281,33507749037381269220240975587789594,1023667732874523625627880643658197276445509,1023667732874523625627880679706785504709485,6302358069418670335691495792588544425791424994038399257469,1023667732955722591110508137496656321858507,231611346309757683705795130018707752800390552406790996262847885822836783991807]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 408494387634856273895999252149865898253219462932617715916944830169749671274000840723255502185254195463490064920248076261713052286300986192722546506060700308979735558672418573724394386799405155718970214917386552870440778533340784644925473801011677371601832377374005466904522303838751774228970218429045996339322610643232084766117902024884753722603125831691689553595459658439112184884793296949878011601673888618470932242798146234271917301877562500003149796812722767929536635038274013045267756082071514161213346566854721036855524891996715513403029391185028131954042614517146668225657795234891612759951252151528311470142598941050333050802924588672441013036616149135910705582582410474335379739951400660372388262569583944427794756156128897763963536697810810890189193774737208516927321275103084394787723682286966949092896493127041410333041275730518807976597796139028892303071104601448263712835323415390608866327470598850566721724488174695982938854251152544466584632800702425914560139751373940019707536054029149367159251508072632148303948537398537751141254269279449950588542488545973066924828606204782696114650344063469290763296633478587228273820159018894163421357544412257913693098792606030288562685719212266949994079556335480395683648919494924522308439862859146991317208406873891020921378746723254192040883782341146649260757140453949402769740244689194787872835062588298187084585421531119664045832393837636369535750934386811082773927113261643943986515282495721238933633430927486968362032105153328904047722189344984329383928625990352677611152006616399518820301880386738364202791617052154737320331950837460529210531935760710769160237019454543757963410390107080921438420179300471462345598242427175097853395164984954822491168971995569014512370820886350267483489249904003923672737206752903976076073805114825636407800549371284039311075916974132095195352081456997012001057979336262982741460591175668112144287765301437007882494595450630460730382335119086965813599003822262098938644950561391528185975842773996234254089744822936191461186443387107077359003690831047173350821414262441663336699925435039398349541953546161237955251614276229850611168048003525637408029066394531410647780187779881568478299020592820466614290247440016703794959703167083099874941253253535739834242497412254611858933379449616965145719249222526482390335535580609003718046949649957711236432154446805427987948425940477498489476517800317129205146993681193097092287234688060616293963368670638266760383286438421531661473091780312222764591416768226939303541625117175332393054511487167891609346714310824410130254117743363842482091626099185146931783011568503561354376045834134829076311168744159281345513172678421806459625898538291479027910816486597565254838201802681432540755194431410112425321696299095473890431669)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [124959440048159622269028398883251571724,3109912123005168592740819749931,89161680837682546158681076864693053898363029572660,2079949393630172271258353629927531057237046,6130640734378894722200571106574309807783564898930221009975,411425156335682311883599749706766798160877561733467079270181260344,3367435082362934441677360352561,4248848390334125197405536800050,2248666973258029611835891001939064859643187,1328616566160692699643354987626535460949303,626962950462483793748347767637995939354416188065932537937934568777,1023667732955722591110508137501057589595636,139588660766351885700088064795017126688184990649846,68300997602556658224870861701508972266091394239668215272558079]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 28266999084861309295100510330678174703976682629273365482491047786955265149212532221645089424800808214648724191268393529333797655452877604497030288750362127608499185181810467992558522033131916155403468019928621844430258539257210446414609123148289751430810321441788171514613131323610611748306981830992584218577009804964946264102718567596756679860544562153404404365776193993985949900500180072938448320142380095701012938798865570587975555678896739851629846598850157972058571846847501859284821788388611895093944964253689628775282663330923359015134037981605851081730158844674282528070401245952944942880122078917917081495002779326481171647223682082792028606630401725894881891592045308835020993948899230510280325184214145281211657756142059674058717712365480466071604644597905597239329547734789026024851413718386118761520333097126544686666320303902223727399967583507770928226504916311453015230273097261956917984824554288305193961971157583823354759172024838663054602063522297537881937141987367420773316430418861615798858121068282424583373623936412281981212333085898860283126825493177312209768092050141126996165910933478519411515677487474619141441917309553682508153183496493789339239642669972047232768292872283067332847122102843428376299599518771200398065950930940979792905457904431142158348354642501901665359105643860133566892732724468485413986946062297147773300384245345370841252967284604687541596502630695829230599666605207825568420337500081090528832198109156761156414231121884603193846204230687402383513507720356961990754472522066975149281220075775807251452117132578714618672616820398642072657217194319894343169014844441986675369249252934693711070559610142679819920526985512192866325968201837505903392954913937414524051933984131142462028246359298048469954972672457109699029296545042440808363823041279668557332419210585098985210688646482051573786366471831104593640420149277837019009449138921838151844402231301935314110772001552340306218023006958122317514390204397725978434463195083780706767475588049742145619951803894992988996885320897933403795891197739798229968162149255669228391862982288037157615508807932349193223965448077427692100962321114090820386016328366299468544936307907424303184068453148928796911936029154098154959065137242826615960607428416159700387084555932377126889658807546730333320673999813324898840771924830485960467531545931823071224024225300167717505029050219931987063108507173551905606615690744534434854457885731271281644377482017602576530331133649889645705707216522029838950289926830354926860218115091137833571422001341857457648398485747819063708801388259252006494766593469702110356000784969202914904052658976896713801668900882054939968105456607547025463929143206863760419566836397450712969390093073469942100521026649170351357770838851596643015481784256150362064560842119032)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [295012731618618142563159575,2436495720376169118737812442885,309521316328595360207097731,33507749037381269130138197520109449,513811922008060474848071582,1862040757817515049103144144841,4089547767405498315,204710522983212065327464264934603608012,31879288672606024257485,162184964318869032238270308944224604113,679514962367259556966608826733560891985774457434034135,2416744290924682537270093172698,2476175091301586310101726023643,8385973193951491184473093623967083254195834848,5567633827494453484438885464674301575570611857232370158026566738530277,49419156778546251228033387326778330149227983937044022469480425,9367696354612548435691809530637125522419589357650037329913,421298184071844575592309809028608941794604549924564727447547695103]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 35228881860095618632398360354664984457633967259794005085614947459953137073574722438963537199583670869183870175473612090435354614887608685006650980672906141409832772843747450638070768588738117831384217868871355835404330955239883966441267257329086653310118654597586045689608161627647729810931271370727066032639094337645230464911827765995935194471246223761491244829542361069273136888952023139827901149101424009861987604451131897595940200852061554731645030119574331095123209774964192290643850802025457807310645254080433154050140201755451279145559374329888175204227992987826366717779132478608578622687745789611841623485109422890531448065359752671567424723318788378184867387062166587307433482037865268440351825511584284208150486785778849496367926875056358286569050046367454275943698088039739326445770773799279758109750514695505224454620282352424266083177023378966207453846089502083079135872307611967547613239177555585237501551284080715470957981278737905261109511335582433642341466077860286183719349259792840223960874732092975239825354177622750761788223800534105633598591365437729025011338287419321600541070748253749036477083681254762636674174137258477113624359471860392602886881546112276801310519921200599980371262603055961440674321580183910246176575876804222640468262609593496495375733822783166233598718458676873552857726370815604333737205144186623335048595821820912806793038459364869745823314715091073679376922011720338092023977631061076053272549791673610893729347128922932834131245412963304641252652649217375737438622597699823852201307982869123324291137827816031085727571967954336016902697757546954758150397455847244913629874912197170421550845717310041621311419299581182291244526888004081167155481540358176667624077714586388964513723579509600883631008720657576460976750461919557174991166703954482163120934894216715813634419339604774467929298910308686560097196758742787901435359315506929955054516178504321233725886394438692037182566925904304135925643366238732336445544352097337986389244160593013229506599059328466055950230910752611561381413499228437079630321561854032007080126415530018863587423398643212435922522326900996595540164526987137706882918046465963789761143510182365123512299237868042580495036268140486617700893192790782409135678398155110989341031197569283369483097483305387616856200652458443635495884091031303829613161640046582494621787608942126864155047417514365351027998890025700960360180436635716229188012699136286589544338955939501476754967233065179848616086453445149252557982452580216349797380673869924401627614226138569185490930198960885142902336843387563457859828466738645933766514932481305727501984152746527925580479489782368727642913008515343717517433485840199953296804703145953146994307100880763910646140139793937472615912158556782242507734363289816342920921388666889777002457)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [3181645628520403461033570038848995893544694043269346612162337939804169,1023667732874523625633193342000013855576274,287759176592580082392256723,287759174430843465161396436,295009778626049006687670512,158196144160014687307482380196549185781,9367753206659081024530514636605333448005962875341651202320,158197279955145441726375766886829674771,1290483673417615037917489573481469619097883,268411197021341888339988765,2436561009454392650077930541343,139584557935630017203147729012264057300520744669477,562767287681957112943105902314879764340733119923278119,1236316769308436282066324239708411671928020486096408876,33588878675793662202545141379060014,2535598632219443346883050492207,562767287681957112943106070688019601819396688705376589,766337663667667198340265071110259516762998471209668945,9367361115002315976254171226142429715514690604691203445079,33507749037381269130146993613132120,309384588269115616700434985321130381189061905448553713238503477594,8385886067708097541189538152061255720878625261,3149826186609267551898336079139081866188019927822256014330148688085940412061995519]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 497527154595166111262049468330664472935608396739080802479485546565116773611658019459147487034441613755561930058320513679574004890242731924183421493138302518522030548359999734416611265295219876948683773120596787477944872200565861195934443151137155082281709835841255225515385410747495132538629818661924089677939045356368130093625824153933091410760762248210178658767644171836834189179413675168174316414318690672810844965284638210357158281696243591988396176771360278407020036902110580011789464615118702675481039540290857755813743876845052991165374980794223626156210522297896867571815471876298256907234506930654166859650026403041957785383470501797432345701579171294601899053678352462221153953065624880920498797792742641097017237949608805276005206367713042606082045742436216052465109278348313896043994759252628529606910451222460055936086707219150499533649635903147835646152664977556597074272665343037242413494735165453159507363891525392616895715705803815566656782679108826264569326569787824521957077098204319092510064165961718177524703074115653734691147142970659887832173998377575014124136081874753215227360056900727716721019547890532047121899352030171223921043836286078829677012146742435898273351096413457291125918976988269195059076959641544502712372937409967427834101031765181036019018502168381748272768100257368126948042415224430946509682302431483827914068684173995663893727800206973520543977857459499312903683915699677253366933946169873173076397434345380108042225319182414852954356652781187465981167823911838406448287942231409373555731492981182150676822473279843874864703170172345506949654882670367013564282607301284379264265075993762355865850179127836899534555755464870889533048646000845033979261699114686741645913857358729574838076962517105046104264460477194027887628354245401742104333261356208254434032805585908782958957405811391729156241451410552950668470233934957490286929457345513209731971103930860100720396344849844444281178436942866153667886764542715710757086880834059662196547292709115883130560388296529570152419339102063253612339070341858003083743513291250830254123354172232009433964728619566034716693151595086548730249016717333403953709083471383596980270125317464487285982527751248555803881331566882957842523535921574686591943106245791288405153425963168649071849824869456509044667461418770096659031760406668420909118932240642789320497650129534633530192593644559116075380337431405713181359807927597755979734133454877215819860648282434117320055209004814861354822138577354364217374083053287110430115593271937074182155724866465799861580648045478805004319714267487486621177528371792135763313373428551055526781547099180346283461637673599595988999226748970927842891106903731999292914757170249059196412476886721685534533233721729820148586959286832812681389885588882031928722397963341208107347821038464084864041070169167450)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [124959440048159622268866269296666235524,302263924812412622494978695,93546676366069623073798904443776299277827177337490,2436553755899456908317124448916,93547256501253410070436044171134672123593719960226,170161468306607294717747093108501074596,20771663611648464424212892707148456,1611739474701883421101460301639597820170925,1361287665045284356579710550381028131132080,35422054438827807986353,2436561009454086264556117316274,158196469005401442246895086746977784499,124238523200061996398178363592808294515416804971189,1023667732793433603720352681690973491581631,2476177510334501896353759449792,166173459780896679909233674676799886018,68697178672112576160566966638389113294390760985289,5811836756508046212953059268362374589862542514917538157266,851758362486524820070412669793,309521316022363785593574286,8385886066378869545404628477263457427007624171,158215938127133296532825685992966943207313046918124,93546988816087775159631307657457865849123493532660,47377766222942947021824671913991476175888018410614507469457490765287838719]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 13943024109072558655841279877839331363916737032508775850866658183688063430151392308615943739885402753827097741263626409089104986070407498238051598664285632285582930843318615937546882098182156557806095218865770748380695266664057894533079885617491049727991281292704708242626011183226370673221946696635696545996709862535651714646868933059496609353116366020516990978611700604321270792603108312403518596980351050801454489033988789148795909078457016900544661099113341300961980710846382152685492408964721964127905633875057205695345806649271362496574684275802980661588192497481117231777558966101245268465311706811438502484596890867246088901396315185366112992237393964412730134959431780030141667541629289401194050845935242038889136142260197953730853911276009733801677720039647981135982003818109321146936315446821619516649487549554421182824115663212180708012441312485774297085000143741263838214744744172294494177030888820390077718507955156094194551169660531724288102914741421890021262103845052626906718486289485246827369637435901694989373241357146747231561995194263122146852723751141227713247678694532956826140528850988495038967817875384859986604301928235310411026996978453585655523333269065031032077090890389024332040526265075200084046902920487931218708912604977110218178318394058927572083007837366531649275139324379397430022272030209335063249253307808384513536044221342731321935000539974178704534687792003537114840480425216112235811902733725131895120208454220479471926927251962539324492211592724735412728859918371403018410704737348155506622853460932952355216399863437482946157410636807984915410192161309161814044846212300688834989696320652208395525867357949309068955586070269935392934281049904638607250658209119991262613354201136855091578798335670509668634402231220611835144207838331760564497594818885900810617360205474971529253025449725655201687656866817688007044956953292438414197725286513569438090038162334784163695374169577589663928436393271350773883407958800348443047886089800328041082845275801027492895956134861682121007657715865357609057962628893565575686977178397745851518609917336396543418815510582260490749666097756154627312468831632365712105993048164758305337171000498165885552552843234422919133093064373759375695681519002207992462623699855811984316274481990270978192371583451701710767566022954277108452510466007022263383399824819071479317952274072610465194320762409879410314032185644649743181153487088246369777680315050866209347200464638326288979141558806870016864678222321261926758311210004070106061083059733007246101380360428314422239180494109171399634689187511374277638339438093727284741217735104852571333624180067109114971574345747285202057454853022539816533784013653301459218946579584751738039916292243118465099275116373946478316669615577809687030577829160625999078676515132947306077)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [34015176391867814522324940673604326254645755729383358736506589996259366015,4152233338067113631069150780881104262432421269827637121544833085625504,166173459780896679909233674677873628472,1023667732712264348803979978608435845289454,508498674885616382337254919683501050928444043985880895835505317375]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 27178567321009572141045612787990823154672041150297232960357914789536802964075671169920396026203123404074552792012507820908919196720312635369141918727459227384781749642752545416759664573224031712228453499609702234629018248976841391451769131659634266367650440262300348601163953135149197482712330114136521944302226595488098471264153777146193885679159582227725052683306046308072135993613533966617729869558278036514484955077211941528767239736650535588405556129606313791593040123195899140692317832602071473634175596302979073279637863162104886283726177525712331025837422194881515169864314955791506882915022685506423318530830318382579317670281022019414448380257820196152588340869329719065007147885322274402097592675311479515728922979009833707844779553049674763288161945797375030199712518125439118295493756926342506743921621337540067877599847459548675861480881136197541185568369372246436612270445132331874175296361228163428144199015934771659249447245160500933258034276410018063748430572019848951245430960011878782643879643009533910738240860721441745870540315826428831761767212148104441679877747221420480315044692768421059284800497852078847970766304873884800518498789944827723660097166018089518883145089957372402194058713162202887906393872919109167112554664236028043832566574999770663006254964555161588036946008501862458454992611115644779269251410449327793284225524967960857935621460777234397607547736030240361291970385438567424258725015326341998395746568303507849088849355333209546281547524361341694854487664675619588267624070855985536893206041698088971508050797945425866364187221693526397782245251931383110753701406847129060414757983381863921834491739625305117867460756163653293051369997799664700149427713733870103030949362771069892718066361306463791941126068075731274974032475224129253721814627345932387668574454096587158638114963002239238018754859541111975683565247086998221981652767966124714266277957633285178007401508114103800170140431353496754510879285041462533899499997000445404198073308662278256980329131864664190396013988096444358912922755274693114092558439503958792005321089227996149292507409292772002774790004831754589841007919994520124181987872283246397984635202029552945060265412203567264730862230336217563870637430991620783665241021091571209135849133940095804750258261536415693094606748233652257109408598036024909792352912559051194208824278593161196505823963861553016828438444967347418664256679176797456104867813490156769905208601371584615818339338352897900004449671641944652452660677012002468108886514487725234155130414675961686277059870116544958941491808059141239305894730784912819490950488923937879035894881630777249523404050099490641630523627773214974587900633146491950804269024322501281004090812994439036718531270602683984)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [4233123050693929632621279410557446180256044698184992781367498574288472,296214868243410661265004261,15253837888041083120123373572478745,3585221858660368881321847904027,5811785858251132508010453651374553194664946729848371304223,138851041432504150346557159569170714422899616143138,152333951475410298781783844,252568572838957690408430341520683325222,227296354302625277337818919,748378729139424987823699551083072133643691974303045422,7356688042672166294786073207250694253214090968328739641137,5811785858250954063933252302560084403310708098427196954421,86237384119799225870669880592634049098900990482368,8385886065714255547517006687622518115253770222,10973229916041824776205007423936077468605372406,1852886944420961082641241863630084555717097773771604749336288060644520081704769535]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 233184899275103504118268562851056087840110323494224058651507481354581088991466116267738951457651426573560261676740691751933558015770818184075079543341347772671108702862031187447192976033508198718324047661268217675145473512086105406299402663053763604420877978120209528931076285693762968578852681420452127810984565604990920631641400507105577799893834689462367448761388455355418684882262612359081908245881954045369090550793114892074954571961751849106591146541310068156796211536285604092692804813637379286779279747407173147482907606326501120416912971983726898035292824081093026438624514533085427809660890085774911262593125755443764768553362269766774704418032474908834557133047238344030740143785729670853877605635667750180944112723008934963621229255341798107423885958608826749562517337123024458250316123142314195692873813041878992565423629747202896632361351068884789809856591387499959481158386179576398952979987633417038099576548104927251737594302357207417787308579506269443298771153096888510537022693587542590410433651326127400414469879380228686278378273460158059508495078471176538156338504710951856147087817641999750053916372228206071769065524318421640695524159417082980587221413617369304234037275131718960716199069361027731895007841155871687060608115912818568252840724724511644572057681844540902394349629030827215200483054885755132832132020039412030771708506298277978061800860690461090808863475679638169383612596350069801340682435140604215642692448806746903375888920569272403335488913867452873296270371123883688374902304722893985518074725933194189880831777332452444039340547547080019193806348911645194959216826396161558567808967349329342251069175328691874983558463805612268727724242835912003073105728937258698795257780615770194773161529053966710399679634354551230596269508102609152328509628782817416339044462626321130892220623812062440827643429457441132359518014233866389777460240439510702112025445801198615123835808285514843202520356301774196098345786662242573036884412577997945190388847756015640167922664798020987187549785115969318889270230788525137128227933809360857829876845670443427808992335922763912225333975826187038773707817508545691378620721316137629697457253811879112289751241218389522317015773913142926596746586865289006732141615519111648091957790039686451619707896936251647880196524458913987894723368632681131892047057210118519564773365934843797328003928920455203672913257393243631346208593868630954058903087265679531685443685328047189551405645189280104830765723551293784977292379768776101478489282907655568909470755233927387316021775032727429997289377892306140538721952977139493492976174629904558159524131228667630984224303360881981497136783759891763236325452767284697141307336930129693193354757065973167488196174553864479187208356795513058814428727225375652345592837957674445)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1023667732631134710390259551276117556877335,37766673369702352916031197548133707917485576015122241300617250,82964209167733902788151710609764493025242563168899954975332440,309384588244607661398834077690670861207661566980673054314234304611,6130718565919401061961172828621001461013320787974173907048,2436561009452933268272908621930,5709682305685905060341420011986984233476905089,1808422781159858804072127788914656559084390315055356275558851296321382351739967890,1285031176933482087099029345452988511967638,90256111991250963621157108006449050429862055926197,5983572054134632078623896337085410064148812803606812973502,401550723215160564835741659074890576909828753329498500226750896593,4587548275905876785994450004751291978787756471650539272823587124376957688565105889276236097556751101675330022,14936045885371337702820499017224297723426809142060412849216245549961110618289839430143]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 516785807421166515738812172761098720515485251646209313615872569256678536934784285932974786527521950029643815166216170589251794909686256482413167100648883870681578015468054561618149207754225209102372126013836033749580605200070929058951353380156994381355293862595240193663353416803179614431038581117391280794491758526902786732707017599239721028263994954122221540050680402114698005867158411919234204626728626610629447230897124209057618004393659654172115343292140783110213600548249122197094338086704181637281811864301425043289312147357529142713054887281878645658675750968350126413000922146673305058611946722529933456342146849529196232775101803318871325397443865745862326859663547292723497853050810323651405904344787641823391561449326664885769350518795380067555377020811032739748089590009531283656468798253784987978286841428740200885584866977320068540335542172769759169315326591594564242209122682907090084000048074566311297571829155521964998446466032115024380231320744361967381981427899220630396954956380301746526351859191581442817619734021528062227176414115136492478360126748713617456245076210732408498928408010037860670627474023864099537015371136874525145215005861650885453322526654049070351270877203899519636823091322956367489891929887420635817900109723561656399774075168954276598119086752839650328548173859950997277813679258737625928626818870457840899525226212375958036197676448000711289247983439879781267756995147713508159624421316294006589781225395580731841380343110551323713235866206414919284335648571390137272430801873071232577988594644726497910885910461343320535698679953652695178323134050391768126358792456688829758459023156027506273024988752099715277226693634776899823107048457232254238439597045155235273920400226797666093398259377352912824973467624035806738700298970438527732097249952029634800077291649100205494031252369436453699383933463772539159889597984599663564237347395534058906621140813010118119094959470746599010660814383222839344746910611739026426151244108034035777322974362793589944002046876190606802658863124647898818337898886609776937266078318981710881846687644631083167178439012156794882247775289385048948882958854270115485928228623420074338434868808824123675602929654234114214960943194915414874796694466972083703198916534625196465775872269692446170934314855020893226452031706375405738241213893864380179396339549614196855168227344308661334744622326906516419606353752860205605474792249165327311376767836650420855199570806601890316194309149012382533531994792350454457932933989911058427938087618196853629362119958236460046926560756294530559126749322930683455579653049546950875316104598979694053014563784084923739941228062033684859215265957531722748693729229821147791289301399409283529838787423522446588489447687785222820863137283920825162253506037513837782442486268953384)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [124959440018449061326827790631745509997,18760749381118282833703776036297213897643898223515854874381300338406070978895355337348,739395611198833189714100913058366560842615534138579661,51628868097192410496020794939578303062093907324644863291316990,706469438848721905727228476116973204207359950031051656,1306828526766254640409149136569894576085897,679631148847030792745237817817698599903143218549437838426010180496,68697178672113905388562762435184725489858034424750,19960307789447874679248118713342897,1339505598656739509397649953209207478737847,8211194360259818893938564101608940713337436260653851432829119074625500480082893642289290998078416,15178923971921194903241728753145212542399830299488831331932895460187641029993341803510,3370381710236938448879960454630871345733607007488096648988828241910783]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 194121478888125489643853114943929756039485614494925147346425337761628267782900928539420843739863236831241530863713995574009126982622985343280050453411486728031414837917453100862344396645344213203726061805711755883356735313501072470744094559881627741773171517838714778731869492792963066843714205980174796822096166866609980297967759706997919184435187883436723629630060746983251893235346132904941532737067521825168235075662370499228022717001208863636636905577177934525110019600177874149889762218589194414337934127052093021181916024354690053887729218899421188400320143435785781670250632321195308220051393275665021321605310395427604788169503819299989840627686567364261645819614968948478054966387957248609363529327995398613597525352646050012474091202459728256409435344385135025539555827031880196711910769793922496507936524705958195067801813193049849452092830524927063705075155539268526319761758604827427048578241421601201290379567126357636350302949541236454845588370284508791964042866818403183622576712846471707888803544245090749257044311403688436910683084665016979616351696879689059880946720364959667069372320023166584900363308234043240541180542716512702551336286935218376645506096304403157097063756652832561670061286638952065334351001777193416866157716927830938126468723027031813357950044008051326847075042655764285683931447514417762985635216308163040272609079823064543745648917934419791412698593938777627150004056684676537469254420336773109264777059706711931574968912976391402084603413305598608338557271684877939354440462319726021076123949398342426053774646794560621191829220069965998537299685350310315369804753135725291695550962182640452870491136284515932848679886715794531528373143208951400946654931214593523148258549701093325227231788504238864127193065528047098998994225684564708032147078622935281798500864063897588376208407243473620850932525452761358994303877294627040766656542096360979831904286428353023174152943913764055847187635788073425520728023151003410821284833504023524472660484773446777625067241120474107471261533161226768212029035333413926588213767883559380261917391497368831656403971290036709246508832713323986480041590589051868152536123373025154984725909070001007883863311841886389401472487339227039738174741887857054592698591940343996097883512924054032174964525531213896636006607502775525987521370099235901012473477673442733957425082980154748339938645430434314024007719345806657603811389894804898540829892640337808808984502357196377435388889110741267476573888479357288407836438646390403780560352271148397730659345009521171427028384421424013277696646714041372201842378936218096602913473220721018659723543125102253580606256870752035921625481204793863992467775363151473175827147680874942432245455756835295350122053461788160654566527630953404573102669968349840)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [5567538371354876254168988203562586929513875635788464197677219547339823,82962786724491063567523022942692523779171452182205824337075251,1236264515272755527728561633610073194931435230557822011,2436561009452933263874862111943,18466345632976420309059749686584845581621484794,295012139304887271432150312,27586265888879650125062696856083767,10348569439851083700914708236953384421658877394,709452726211286662450277668914537622166819763811442132,748369229914000221720034109822598201958859629046685141,10527214986811904664830296397249956053242502617,1897360154160241370838329662106352933787364513633822369266216551674120174731943398,421296777535177196514195665300282539840659266579720883861141118463]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 536747031401781290926099016602893523210953188072130235608751393083989036154341810859252406941591518587094658520189048334025204868611490976688805687879964428046393353830476892934854278410566927240969301576694406997965161465537061823312021438014799670149980142357756964760541991773829013118828974318136774459007644454764004854665196107032870951311857884528675073266138592912122366793304029667313218073690760713202432516414524787490909828357514512450986983211609354759601115479246820846019639677537336238069018077107466945390033021928539562022122929512820908989599252260448377638973142492305025020177570805829825508387166977074218743016365648101077814461780370398536261115408605322109320111146920010781054420474786675159079491465270246997911051857819105654023213040697452952682883792704741310221986240561636284854959810716467329570578900805909210993565795044689494902998959688407658265698645627220903272760676225188120194149077813030950306079518490493448078877122632824510639526085614109066941623229458370673659293678852355889443469220788724103295670040848987420716821310094256089282096188121870283675130967997692275460776011283826287315194573966892074234928416819341119581602314494513234604353262769247599700417775668795816182256927198603453490150684422646067657968525418792831577030325230791341465133083429071703895006363914897237958395825456910296684269503264875792334286303828305624807113109993219598851367116558638784296158371548040147275675599915259255086989854165680264438580835067231001741583432221159144147288128371180301730180793863445906685275954616044248109039530570448859862596208430847267216648189571073942765682460165172191081340547716492268229700134473418693504183821941217451560343323111034974986878770920412020911939378604655713583250267390440038416393040999051138551377145769651466711634088184584080197447406870238656482907156641479041569804692139417567665214477472039654541837286750585444568525005661772528676691488632296277599028331555414513784792608651318876633177668690320199104106697283288129254631470730202981085654270707737023897077111805142374607696741536323100410428610996243562019644772341833182800330886830003638855214990522435023056700807931804056110141917940648618429233153664386148466661764421437346132347133181192522395936047589386697734812263285480030428901916735991744058568481361321264269058506751974897719601753994441503338707425419652608555859852598121122582442855851307849327120903808167145086865332026801967742435609566707398299604693504817098193183676200039671841875871342695053725558354192918233503256150103898588734814308592515222286350899901644740147055940190650760705794805933915564447974531466721953448890520034398986349351261207604283046733203757184715738156922058411850975818293984946361532475555087711355766186822693393240997943959449384608317794741)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [5567584453517661870801179324358407634656491830030799821911747763920529,411424353258982031813230324158944752335863807748737181538453446324,3370381713651755352716641862036545910746273599180523714303957480136390,696982703330798957559880115786721084923591,2763703917971209715523618634512545340997432309934066016196397498261275,691534862065536111902173651994832637878052,74445125067555131305205879385159262134,15253837892877082681394175453061083,309519840661135863238713309,39551188540060120571870,309519840661135863238713312,1023691660682209777327411875371065589784553,10527220431329775399845711812108377088594960373,27610301862152837026413657339889102907461530143533945646451050245855797247]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 15232662587077803706505992528558888874692725847105964684356255384458716688906355797484928801668733332220002861466961463394988708527795735542589587053525542774920818733070684178590776992221569841856935622689917228623449661165150128531138157778600451971129772820682721248361932176777026697152515187992705515848859760509163280981559380851053353797915883689391925940215136597762783306215186075903442003324978558407786707777564674196827112738825002817511188716865871889646634813925566304523940844566852539880447812623535959664694989359379292015421920020323652623278837554918603691389854858940012527008405658738349548880982622439584530184514653727000601042367266065193339944755826125610191162398749188182746770943401823177882439110755861515862691358707716848157103638064986141871991458591698031841943294023076434445676049051608354293262477720997435225991290490172129723790271936000393751589219531135168602280958429962824972720162199701917350048196385831917513403856866333749645746749702086916510051834168608536717822611564983543671551699063200317533978907880838760497962880791956088023715095383730828359209127883534958281268310012900654117314590708790673227183029400702122347772351694287579904000139121698810639650714469402983014362960411675846927272853924687806893700720395972128099908277385662749046647512285181401105300133238225567179122581184682562570732974597222586132682892894063123072095058269781812663241717926916345060526661095390297468349964890929499555443774003130876657243027791611098083775553443011939314805464475658563564620988670574931266863042090367815075114558415294298673505286174899958472219943108644176684463051298720522956805245104541182538810460822371238430552185416244426506968994197038816982711277643377286666557321231320980452003398517874055704340013704403062529408013790611637272180697780240580921466434794132232212598506460746724114908573300186438841029136647509329045014480658987702449842368592143747696858059757519857364221779536199306881982519525813925327432290819281072997143785839217952189013272643071460460221159432561683491450400583501499668497306696658888726854957737456584843452344007972376294368101782242966060585654326790572711236394640444232466511063823179560328020644992447501385219267773056476557480412383728223986942200673180819794567424221048428445140174362868002201854674763298943826261977061606851681546158098178496569478180984833815312550868744950146122820316646264865011929203041112326907840800827236591121721350207722862944297692027685892774608857577616573594057201208479598020451979620169791940888080238794482178534710906317174042882269657699099807359822256366846063862493395190899606979624389055746234402567862775366347221162317831761915810772514254435613503688307250557378495136871699091424156908074702711522090075839808399950508497343642890151967000757759355032620)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [898015303154735304724266532686556830483143293360038012,1023667732874563242134958984987636774363306,562767287681918999988620214910491946323110908390170968,1285031176933511802495970945272827547115990,1065649910123496133073093254307824244366772033440080351,6277838140765529617998132879381557045148680275912253137407]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 368956741779265986448791636351307778341308516511474613985378562314734764479417163926771459383462772915143427656034031211987071528787196204036946947465685943274591701440491652806465306163689355432409139596663417949735116866217857900362650532072781784473867148674670801383710427855158380093628712623635274355156463860982432058899217308038124002202136307025894764056242522257305423616983070875253797282558239459130912134020460658326063900747528062989965708094303648683003421621926805998997942444489508626696162341921692510648012173261308201293619908622245622394589509311427278888296398553503189711183410732970108481413892737860066335079304280796673612940760938586836593870506010407767704172182516514638641203087479456687620094807036750700022861155492032425895086166129176840108858593928103920434547078533238524466612781831484211940897765178734556365181261270082578547015361241047311340810544661380905568102321227017759204675480451761245253089286907902143185482981508247846633089968239658325827424606993519633164679184416968242404132472060330232018007076768632814915009914220908289763330304441261175395669017706408301761751225716153466017246533276114492528836377549884089920008595759972078117557027102960006761428596155546198683081778912504728206887976892673023479289259123701060734094770107305323491498356808005087669948989078361111733615160126269437337677387464084518462709330348602393579767366685178034404010097244312932735574024605628437030307516052267999210785401583801901230238549946143673356260583556515525030771096008991577581775807098723164262766859450298747311622219312503821356897468405488310603855888001402134780235411425113654881515077224391908467862911349052755301752340917207918461213187637189260976821313499750431758017889436312069657909089590846009227791081733544556412807439713627551770899057247871981164561546364847496167449839523796764425882201245236558562805556771267989798298085738536480629786450743852160616530156983017550286543659218496492708202353134021558948211728556426953353651394181175371116002777157150070754709737695212279961443879693472010943959857506424651657590301052079717505939515241484722263448353838401322182752086996056442394278995389444136568076216073577213989863521428146232961866358156778494958112141400718619862815589513693216962475456632865005345962991930954320688562543624334558642938386935738065269487642741258717102496709913865551836149989266529856191172081624205536238669801478034117114102079736397352378987019189678787902960766628458849599118238188949884467043352685015934700113053642824550520702866368944486451439563337539423306351574530305534110529205157360981150050201108047565599203230708882456741993079069886165260084109006271190244177368089369125845588397640656162835987369208040597307151807682744928)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [30992789678531565876379095108903512,2416744297419179451306860503641,89893056077237487285258404549309989737829753578077,2436561009452933263878620209819,309512165590534122772390665,37781093775510749340426,1862040758407847007006124565360,1236241858072440294621771083328302450965747740405818230,1344958095140872463847610853280763756831627,924964299005101224724084371150438655628129731039093666,18377099074767465183393153205896408715255767973,766336932559797015696512584780440289550353969305248734,766337663667427604323893729571586728100217980342658022,112909387369879958934443861325944563686870910657515,171899645395260397120892336835315659196283558450807160155075745547831353238517,114571041504190506838235048090113443993777520067486787337207743578505895362335121381517670645767037951]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 717777780431832244168711250490794732411671496010682869689477676062167449770379632172031944368429759678633262594177144270776365383239424860952244400589930946145580674760931198262610373253546533820548823277120296368609399386481382358580240954842733843126105234470146518600919414828092829793418850004655016442698125594472897508716771071105807923966595839357908951388641900279956549258828029175463081203309628219861988100738468405502681395085997132102727952690097985624084325227874268456604852353538053490894198538841937460041299715756292292020462576217555919767713975930919593090483040105508330853234048493726407765889303815409579885218948960665101766666078933071960094379343166765294475680532946828589477909456224019604859625406083925085155022027569969099668108517477818043814110771900493205212350711112860341463054189840141677118421962242778459287081516712550581550370200592678905295074123767917193346736718565144902431046385222701956232546771404173847096654578175936887259435501804176350819947311459716746757515543277219453954872192723468338209609367019629611077747411955554615673069056777999672074193756143443628074353958075902465610112607257716502321203515855318040311777551215564127696740093695311879637583866304550749262094027878539184977624996302909217135071758707288968006589123465107767079794976635823516931409842942046167925344926136501921349237439636765111611514339235657620521829361852115321837244291914576767780060463371728292182121728447388845568659832046640903508353526425339380222618948729410308261429755520838653030644602215240164863821549124670477651877679318431798724001226897540307169035823747122131344130557259685471783646442203006829842969587757817351771944108768599095314362082318250396624133470259067437976755091625611801146962511785548115810511198626460155381119718211411660192336117469558652576008457029617912577760210682958392737028203472597775763593631915429374983066781371336010675364141268946288186423204178735689986623593755166079694606253694658159951836020884111519922689520982627624010388226844657759491939612222948359032011278076011653697015016210530294239449197422581911885939742012037725703328591603194453878117462301254699378155066025595716802442246134354553917691071463844782025905301790825585479152638893350966338562916058497538019663572632851890576332249458804663642857405118153016752141415504258467305683625785945871381325136735407499064942583328285285613033756250370277979007154963359720736152775878056303794932545849415218702101715021244595426061932088176595049916981575090839975830263444473781796477457240642560050820347937854115074510129841921651291838170557701078990231389722093713041238209463545714187879592021083087310749199326172404951190345479806760689858690741670031883953132656589464425900790589422208974528803508892264173181288)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [10127466918955872650234106575020821468772884379817506399315,1393921534348142778903182159428116825400428,1682480979793356345905423096267574361154704,2290126921626213448827958219990748452045953283579898474060684301578949073012843692,1823251407686536731153041717808189338944942120132335160518400641935170825574212831,4610189620325128056916404511125295488806993976107104789751,1268716235758641250746818078507621610841340,2179001770810855577362595997006,1682480981497167922985193465848315255874919,10928388815012879862978128948851704986130605442,10928388815012879862978129981905401910884459910,1393953439065504462922845181522697257903563,3060906017180648989176913056553497816112773154234382066473892316868307675637507535,11419310128967578440387271038983691607621920226,51428000988326477682425474905387215770725104268481128586700274,2519914513466340505454581826416535072933115348104158567646240144443526524072519167]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 12890376497159002595353030403142678069790028442814318386994526479777423821393788365864910375722626306993082405433524515898827560956222265993978183748446048780976154517426078858867216310013999863191999400622171608170420064843329243177354385298095601971391166542817787126970764214759440777335117559332864660669357533597179166220480127635035301023891849168387754624897943195763340955404847861228174062897241160651410523694287590346405622201266469644522927879760498255661264489700638394042659488477750774645105925374356509408747763121290135638162769600268979312259427778732770490135194503263679385142987823996861940998545579260905881802585100489247663536422822570536734527296711971095325444773702482199068423517009058114341545825597190226832471376317579592008043524131070100379268273794850769923017475406771460724583990929203871569006008060046718289315597850345273348426055287604243757866876356958038511769534612194384644835690750722460235039630641777691135731426706303090022986966088728429834248513005108589527799543050345624294477304370585680036312708275971027838937170042338075709822494349678642540855016949445060557369913925301502828735143315062062351872114153536325371830636469887649371471024257143427253171048736847148967271782219900457751569584765618570309465308849859535275612006022212182317077188685242304756866422230233972299044075169373461197812180827483830758357048388095584823445060542702968136063190268340264447924951230398241843263909128734190919991131938647193903157677709529472019617270984251120240816524925303669467595538937499644013863063392260447090110116849714629927742022837302187189329843397689491382738831144467791285292947191209386551758915155123192047958740838391081060329688310689148503375005040320788872526189529187609433485501320556121676998193643784357062205272253069567188317144339763939729392758384404123403721682918834719660690607512450565899977632907073117730527442918634641568263463578571599097014837242312007078862136918941428437524840092245447368174382194627005258843249766667543800235349239992409234805698294427958091370467335538381865912027203528784032630683833120215354446974350432604213642444912947747174522388444077593457568260451606684034683858070730400477585758609789127437340438118849383475215446817513582055419683094930352020166195882000771182059244378266853065043520603537435984303413144133964648309639556614713895483117269879548920880117469117109104412574564177191341607541164088205596391172809201359335520030359519478943285890266875875261415355494698874716293608848399783302626588625063672278778468263564072779886290175563255797274925220287190843082252218203185956771218128056547076180656895152644489699039653808236176354965306474404233010301349320760765640095545352721570771662274206017326539416157688287596957)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [180050440552030105195289549417883494361303050400267315267108354395391502477200344029652547,170156437298365735591827552777467225806,23192937084951337431266044561304728177354072626304974843568762316420922972000584885968,1140460886768322244297606662643717728229360555474708184,1236241858072440294621771083324675673506903852881700570,135406923749274460909168347,1393958755977487602586336796744341309515557,924953701334056623590964111997857885964635196760155962,924953701334056623590964111982138013332827890082801503,11419310128967578440387271039470082566401189832,11419310128967578440387271039452061567332280288,924953701334056623590964111980929087513213260908095483,226181494400283073065374070829396784228905926218798728577957002039164851349503]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 156517627130095713042696828290238058469984338982892440811288831204429899405663935070090461886110096689226943963854025081352815319996418277821752658646536715709192632649462909954465922907070712592508522670436651664055565258436932761020690110293837498396557125488584987285983325224025868449475769119950214899551386573753500583080197654032860918841400092917355983560144916456132751125521358416714933256966044463691475071064802483378960558708132731793252151556049624507690453417215510788368394301352957434219928247764008983711402795222184632876787301390921944014873906589948382935062199583638956133023530285149868064615331412195996724233726704889365384676941954575379628308198668735577212468976213612261480479483609294105598428565503283286226488489280628399467133861548842141839770638736473165835851497268007530125905992430780618976445615173124923438482835758694689551897792648826448965271821841939641423563825221161451303122678076272246407295485604123784896560086828929465274888450955501926674340775124060013830592191050754688755209257203867669705450987204944600013838744266459812499196751119824242573521091493660642391030886392920409610618876481225610211015497708757064599594211790864621573331531602753351098942667504483101567961870093282231466966453197467419124941649361048504383645637737992815618025738583674093577892868397764463990156704028962938636722056553559910889117667595660157908849396293644058068879398857427524537591713019449027143528304776001609264322717905003854755182706140739749217629585373026005193637198825726532739070921281026895845453816260100408150395129457623903044752192869977750061384632171742273928922210150544853481752247842542654892488818002943014306109277601269637543508250851371819100180205714183672716654723522757775742654281176350827060279423052287670118977985559540078497508798313746938967582393796763802046324046856130991732904612993526521230283990271090010414697216435006958017273077499164656783239560395284750965335727295162684344218037173659106389571994375519812250312433901028735316075320120364641138458081967045289418929574730217702707250793197922228900718488091111446763834150382690182975180295205090396794489787006111311363053478743156723205138155079873164705248042194151251611447107040871938621966660775708400281336526567684705553334009684855433447272521094914016982864113523275861389556594952192539418216995239716252779393303977228381598597216095675720025224967956983875638803052149832788714542319238389391079364159179622962554694805710871742878322834003408564226994636250350958435154450493910917946353195473670713123972031815269234921539706268941289646796494411033177748412788078994292710745683748806034629483204674326918733280973576818920732118182801679987189845410993801514682058994459139459559561161)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [220754734230555340854194176740864692302463994380273404228539480517466146105347,61873098273032470262801271112673394971870146248709985910286342,924953701334056623590964111950705499246926775505020955,1018627412029411145743287113994053610895318261594263660415851376206555150126224843787436189731,1334031837770126936398697399466022384068727,1852895991782603118889099612833600404777137354479938618960958629473251073484155044,20771049474898161082986760470686000,93546988576502402664782162769945634115148135164289,76335834772805639065869202247627649425763169236119306409765278,15433417035468408238345083956583618354758904245,231611788776494534443195518831228559618204206242585572186004836059924558408191]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 328723272553392480280067271667758818754787761558370353404752739451837522003023804957385241574348183265388713629018977029430577615489890132421731496414327975630101691222468076313800785744617532510501505592742180321761877461258020971058678611524873916665366498838697484329950967829508878619254294441920146991331714498087823601464486763834663685378964890799010034164064319287002618681623270671486099745737261495282528034256421419486689334527210364969484488339218317761202140933549364489901140889136324693756613543941445748773079666066114846395421045392285898775447193922279098636020904047519878776813682057163013343411320065471892475505392145711503233185273215392794816330678895011499854154685807707810263448538501430938226296444068016461797394623367239888441731439395939922333641385966137748752242649049449352726269020264748493842535496229196069777371053610990011992874513768986314367338627964215974848566145193447333930465488538687830634671689790852347778887367629329036149168659299903493617643364958993876344362516118688224554550577712759882224527072849905651514425586984005841635285261286744877219420888636183152807289060120651267570830826204653595700953500947347489328806281261950754764840154163218824142761624352264750411244960483832953079281288165112827560973644859921106824915996684378711887250530113116170240953908753789095876591793255495868985336243069813399257500040676303036343949361843630505331961643501670027853511731804242444665605233792615807315912022930152171119054664469048208397936205451887581996234910276557201558963145563983871042312729310950422686364974143631571942103449499298247697608126737371482526357055568649624387235090659721855577332264659357422329323179450516740840291068895580417463395799505704190993616128886455281505363550607633450802496819283544434064372730564873273324763029219672050173801919329440711483241292514648763098157533093087838929733985893910320433164559390645110199314993161548595002438408434342461899095884927916912497332062180138847784183653256955887498073790637640664989612806345735226338504717196493821756458531671502494633874558508353683097120223601910933858468058777718534685857971055222389651426197753812238666096356377633169257270322437426727977337604595790011152562750107441936364198132969585550893151777307106591024371689729368257376477164932963635512447644423349871520613523054117852370345057937728284563455275532591528808290513129243334233433144039218800297720836078617864480836015185523452093694165531512395597240464246919675444198040786616316597975427454547471744278291978222912364369843400090249713675165138090993738982777844950783668980313983874357371213359910794954450572856932349556387063258878668979238495178505727128558432469932509928519591850546411517592659933448506106679934214470124100)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [7577424291703685257569853500133159538205071541013117037082,697473894486738129899462074645393271043540467799976567,679669720460417765507741567333512850188915644323175293387264387734,679641393959882142263631585449353767693934875054283942026160696014,170160980954283153579536171515771775836,309521315175594678951897949,730417241265507038628496006799713435846047027182857056,664309614093431905454198492206451200322402,93547078084402783730944058785742125344794549840742,93546988576502402015725210931778673660015986764784,5761965168199574788908566822746794984165882956470372052236273800867240059022719370594551608882554433339288575]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1110946843802581292495866992739586969261075137781377032477430725414468427523692850458065983243806564507871502442543924372232428706816320657807857091651667703125839263260357339639693866296084940455999592063640154902584030874488633010758437825702259981524740432519901431331495241860284715666362937868003373189126718106296247256671849299261008556358608383731881190662124118034800509959224032386920950339817850406017628612974619784124762566775961370862386100947185540777425230778881960350090039799190037019252318928390884642443707551236603305389056193592080064105519531152937737346754231700073247158421620219871674424824027789057508536469129847870125100537888691525287891619863868789084619001814127813904563210738056953998583529193267216539984467005870959729359325004832182123960322648504909507968870301364135868120342421287573584723463137847414516294668650385053867927350338796746352819642078665954122434491870915550701190657179028893963963434270916869485311468760096503500034260572172799044988640263688427527841791678248451589659084087975452055020921675046889135033905840601790093050544655562497807306893433583214240136065132344691839276229744026429683190327960659634822300493176618779230243450703387265855207725928662113108906828563912446171800580016543902748018781385394361031827757526664521822568480326717107453315911940496197553119358105483231804173325284523488012272459157836415100292617127531602289727592916136374873185036133709514154030115251622918759361545473910574853911683742288018346722609298952856346538504500017674983370840893234856209394883772190224267078778782415765597744059923837611205825568114602933165377080960950221503167274914927295602314967817656660631613907640008153667844907025757490862030484906576718918129446970326854794010408589231888718277307040942055260041338493425317940359193154256688075654744174673589309981087979237988015523481690028208141326380395670995453356236872755038032914010408984498624128394551366795513573890828230589502035102146079943243586674885531326356531143497821874705868047575775773876177023141975480483572186011639068477505280194737549286062696337209158857416413649807435947915750370731160416109205112677140948155307378917196919089321106033108336710676939301438478255233482898717448122046643572639713882120153993563272917638044341426233687946749217572353605666468881713460756506575477474103011735192769791427828464360367729201675159388858200784350960796642749196102202712368160513293604353803317404187621934400251324476924466548583194413143436218199297094051511462201348934551900872902471526331030497548518565201707587786679633574860620916601410454201435232632958428024910746186007801574732067023296285822035954127607187637157652225921429697499761377638410995351052569610541604717097779095652550380)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [9947156032925944330851741203021715839638203466,81488529632752925093246630161725358557593519058014,939919478100297843560783811884010183204721157676625164,20771604120395892770939465471257998,2436546501458482927494839365007,18421809455520642857687406918070820290308238769,11630806090119660537303029293016788937917846955878443911792529773318290120691381231580288861832033603826219959356148064820912135268888015,112651957272711426302109339670997462154709608671930358423868420511806973682992989718590248498284391935]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1574188644895849580564984256754731546762952327906019229971991349942528533451126809959857817787465126377724522934233983737702980400143375719264848423691875236110337770945317148112958279234275092057313526035126709430085687319267207175782568977938123992625420869589988836383238159861328261308437030827110988026562189952910655191101743980579040985364681437684225407935203416765536616951251699727219055546229989793289761212798352538248730380047018348976618894792146444246223345514691183734101203651658487607903769157059405751979062047601446161272071772431722005961108621682562056488624201966706455882114261113824770813071480843515215461785072320631263941457059744216177347931644052365223517410602194523141218523692785415315180913554824713614362264974891553775604139592402517375267459068824867256865525128859151082293264742529593519418498109615881573740169286678184864614055922791621827235759642098035293684840418582184026643008646257743972178353070131472373527075087167397460794189458812063817098257327591043336402687903378563488587694368917714842798974148987282191727593389455115268984852323889419554304151585412385136065109447662090576800920783600379017230046307277545629886535081876907813695276988133955943732803724495155590073893360240038061098714296075646321189322502077483090534344684686552896910182616579089325371517250991761233588069591497360091218258847290268301825616317381097264958759213224817203074167086788782494943867412843396236230719620655345894888421181037003592655151579456040517386338022881265105236280400084545008786628845617064458586419210836398341455653527274866786139219178346515127714019638884450007653704432656322752870105268987820138814596929329784593494662395074770718897377671423616052618164944406387278872389348288330319089260321933387481264360026556098744714766691653599992464122857310452588544766637462451881152251017928250856534466630451927052745367497139068147775314644610817644605386187183679517488455617033236373396651459122316788477109414502195138880744335778837405338586291083494650833428138200408304890211122658019576985174818761949093297204417913383339461477046592546312211284930719692474511195093601428506641950330882626521728174402692400764562588822036136102630930634669568936953832169203408794555161656661443364012412053940536086249360030682636496520389734319558575455096698544477096722715613014431130979125338436541656008774371677499502837817033227918342630357775411585153262934227926947912254260680420206337723005265155111867244972479891320052769220093057282809352433917979894285684057075574818141455909920265218010886779991295872985617465657149293831333917803315108204127273631337353401632708991331178267900887226716576917415898201426768178529538531438932162603257573037921620393238757855059963178875863091624665261934311273538473826983609436)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2535528500353653323870470303436,285340732748020831407501008,3603312946254245585,124959440048159622268884288096443461434,4165626089211895571327075423998961368966035424716351218253067080068941,1399403277418491207691366739350229169237850,2436561009454392509318967357275,373652378917869241406292467544304558156234529405340434570048882965156580978530,625343360699246231206759286968574689532175303496496502441637736312,163514354573912641961539791053739880325,11463944325025804908398554343401751285510008715,112911885271136865681924034969253920390378356109311]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 26503417842718576802921633473255387446588961180547353596355478199451702997959512427283612345989588946397689796058087667302646812697184210444431533458865123669684798338875025379203198901766243326798685668138790987516460901574478885974435028353666683388920356206337474536888709933690383696027408529902035993058460738298840121331443734988289489422649826100072538164315991623668147562514900613985639657100558124158721023586063291591492046436673826821542107092283497374662830566597909281925879883285850613730589338299681031841400050044787581847798289426826465181495872640281318861380762525637547555934835110472747412848928912641142339824609349650330154025362053569154574438668268295699628123520686914724437853598474936419430949910441340888858205205696792573576235371213834984867341619890377095631104570992822166682893129173386929356601596685744072543804899066634792195451008856635847837793949247824789738280247047926591604467593935538079070124645861314609950027293025486556223881540220744361309457514641549754606343783169038117153755449062766574282685480340592719021781613636968358802242335902897551804735114171520507812632421477178959672674938619129817525765836300157304617294106582998672418507764023604390756484444598245719052001849679088694338655019682536567771643158385415399247589513594065561477308829066365335403742596541584048498435156160251491526329860576058678933579375077733056622111690519520535095323959770008299125904324955925971646983805801824192341844520924391681042926157403046626110799514549659172464673659211348260211504472129348461202357834278219636486400695155379539524004892145218187159009483466183217275215883311267276884579373340867503993019884091197612479418439575222304127378743137438779386381765102669463496531444077578661538544154532749267499369004189072950498163293129713611966673544517848193368148851401697176618452988584363365317820983468084548611344196154401797676016635403508519529674978269392150567270025977876105255115516001454210531811438572427685755560605249236264849792412026487278494787153254266947829281992552385070609518131723090156903216486887409258836921450946585765020001150918047739426041539757375135268076355714436382668624502138309267092643057950408906526744815520552074934336797443182450811272465723042401992338448526946596273444537916474414788766685340144870430185638608152862438582547658598408826447139890328085929113520355598635703080736827172290070680463952818853897246258252829045512747252369148404167784800640965675661820004336924152888396431590026545323609529447480761484493840007627015320972127963137886300926266476662146355256059479980332905473297089999936828536125706205985211646416295390433205700321218294034849835939616309452688132610400213119971356073656719400472407739438536189795382221655122637884624)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [295012141214675230493143065,297431763290788651957252183,296214571978612774324301938,154207973335393819805979502691639652470,625340749179805841195809619548287707056718781546826307719780004052,16949873160131689970099404807142308320774090983,124959439978832557642471233163774292413,10883787324615250689397357956712112136838345191,4165621144663042981854244281225746296637205967498241235320799805469168,2476146072506006096433170313713,343786148220671264222473244058166766949615036848150664813150119958935352570360,45833163182325202191672523648074886980782091114046889798653425433427735039]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 217726273900018601363472023400585766008921285238640434465260466170208152506720665313579765616948943973881943780276909359328616560560038371218072946227229684563505327295177050772152307097533350808820483027230624333879448821687979290532769540869359818666224017187162253543764674323654519420043510172677616426760628656652001379805443315217443008636503023620658266797935207281835300090811441503920091617678696401783527508097021028907229765421966927846079731593809690426773666482181710169989981079564368561795617352925068252647373890486997552947970410028770003025687818695155414926216848671686487337497154173974506016843937151222423308901117512890881266989197020322073752340957666936799109249922280730304701011783411559692492458657642736218799269532041640609700522990589237963926109161504278830111881082271619249722516053250650479902279355799981772476942365343614960104252909918778406980896306494900899250215629786695446551682477879359762048279364486532821439735345847081336521327473215410357255741558275828150143241337373263075501341360939416401425875473052327267688321937146084733216801597821186060940622537757464823127509140520708581247024836782094907166237396810469807930369759638860588348974075816411335259344085632298072037878408565411116193705620428745461358746859023087230318176900052027118057508926125152216597245502660105222923351963052330544560152088625399074244932263799267023398507617564207699780803971976317673376278147852372895756950354393451476535295541511534159613528703478173475731016680834677759182073126197583755740830902602129051716297624969350264256485333240310787738985836024941006824316559202079950101517500298346114512363266408424666312766606549533313745892100823271832509153303683238852827904758411243719711536954173208578586661371887971928175650838454960716960851115391514221716352613961546567418791767111795198267180682408910321035800333761201545471975632557513039236104624385342648329823875182127204754615443275741545603892894075093009328823302352309661444032299848200499272143971126596823763972222015824641915350913454268419626086479610891071402900843708723926689220317266885201828346450608472031411252662598077223786174042114623310934132464876137235759720098273130959866806252551599288109722758578338175144564598919711647430797253715168599593472509019506595872564965829253141449200212799630092206796089454754503999454310962678124081174789275833341588404101652785835719424266637313116501654317277707999714256828314081137829663611904639073171334530794233639799089885797812757398554201263561382636533613108469387909309991456834188612163571294976727895795974527163522703572578475965388014469271155524851649802936229207011587982322217282137643694540269233023212068765979113400442350393458349678565544887608328079402049029208187636326541155029204526)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [15253837888041083138142173349704365,1823251407907446558832671545615345430518301666358108525222030655532789531455419064,49017397747553945931241287490398362760781108701731646742622919,82965729367376500457626403952336482272672964061035112501768968,89159985763252786270245067550780553828432146756483,138854119153135554681909157269005451490116137546630,11463868088482847803197549851992194006412718988,4090428333966097119162717008781,7577388352644327077104275679089504899025340332434558710771,153190492889749672395548007577125292647670247932114662479941567319994684279214996605137919]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 12870728866234608795418620278307737801512189587221037891645722261261569403197138156452894208775247810161384606321245458394856432275808311848433088944799771713698858183878720352663851911329606515708118649499504767903376296915032405891169920298337870928476261004291163333133457120521935461172635258384784448225114618902454944572437709437203530803115912673525504761405273073311629575866137925040464659042503919809876879064439442923435389468344090340120253187369855037193358256980716610056224857277592203626804170653500089199851561157774120305237779503718992158849158261068393754141478980543082501239618297922939251514369483238902245676988306717396572032546510054570920531840271625391221953161758056136476134505005063782408934537870481719878366826490722865916537487308431685959041839250234877580123960681596296615798111707791048133909448991941203024989710912796882757848808045228851523407713533649399940158243767449841584481731662898949216406034834410084365911584015802079619420927449273432752844083592102068178749751360328346382228149920516067646152868522213347594788486037773940762760491988677103436296423681260651055244918957993596664016595541552691170129252934693148942406354721828310521001131400052966971120885963785566874315632538937104084565715537654300053500968114075419610225291923771822640283245156056153502016288522208087187786661641784995873185954588364686764080931637291144970093601881951215697482354014551009142102532173553000552471778558839379045637715817489981271915524205213331574056167986353030123857035702875294563241259772787070153793430212862380729264984484957376024697181505768321689941613474608336782578330669065011629061298737147508867111779191449155329166953484149708609883322591162014570526292615759581566213138881312857569703805612493822126561681955352258385912184799757938720857226962888242258199903416462905010130688167588979979424102057490853687782520572097138970708338410800844310722701650641838971072227984541580404409193923486827483819225724484900583647584572672870649859144187661333700914993991040690931445390162366983394540212841778413479952539108583918067504954637200619944910117909133778095636233066867624278550599569082321344361766900019609430032773243185963102329603288097184347737468490858146089551339387291961931330222231007731305340469467472422952863214945215644056657997563437899451651228315849888124684979201451242837896110376814239410915648461346686654807194211542054535069411551573495924451810813930740950377303665720120194420841701036977116596693426176816315797298388285626910921097408261986704401932433723379640937789955002435838185262622343825309125251686893101294773367367449521606704484239173266526960849080571239078511169078349854924437384005006317108927664817822711622592043286220650067383580880650710418301)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [921981008787899518477687101589569910019704019651294262,4090428333966097119162717009013,3464754697251205193510405370365695032038530988728459117591722174739579,1399400615392231048170742888779412906341551,15253837888041083156156571859186864,15253837888041083156152170591450289,15253837888041083156152167101691058,15253837894086008501026400303477939,124959439978832552624830722331756098740,124959439978832552624542461165789050037,124959440048159622269010397682102858934,116928516872540606167833817838211546972326380598456,124959440048159622269010384486352712889,124959440048159622269010384482057745594,116928516872540606167833820256653536066138375353531,16949590018616148160712801160769003959400428732,625343360208847635473634056033720722832659933911533926199795152065,1334031837770126936398697345418428809114893,124959439978832557642993652919572526471,19797929534960735244583577955530123,1188544551914151018037010167180,1328587319899391920983283874121475339220422,62074014580378329490912299867231670987586990737862263382636029,268395257953523514114733567]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 22570704799495743382772729587005510590404295967698731517333530953834297749795062459475139789840247127315267122569668973180169472215953444670035862607447965559428520957403960965838475298135192196970135778870237083200020789214056827989044674477839570277279409107543795707992859387569471588138096504658715455993354519689197690431363195789000181025805983100557067330204525944850276502412017181209029192956278305400747881975698910621601344209946799399196112486066930643260413275446605422573531879323527401362855221134571593451629129123126812522056097663004440625046308640860202605029521387690408628701884472502410402103693416779313900263763347041254421152313283336964485635410237932432594601007257293187208527157964739800717769022735937319386508541738736426151236482843969869466093755419227951564041032781469165824532573218812366233875035428102546906777016036163644445724188449602368660081880430796750805493160923276954950532951371230355438037885552744548478184927021754969312496206509827561913049101650519613968556422682088786410823726751356196444843533741902909406023500046090780529838119724807348818444344489246562156246781529443968523265447582021145929672430314055269682121226787678297571254742773429795754715714617402626367522037321933941527043894522922518862071318585300198643576008133259406845020681284758400506928541923982458883737883510928019436583406054727115806055101677910168811209731581185098743526710796747044746763660623550800277927881798517786103906946087259563953253696675591630961922352078886076283961459983010403084385254746507119233901669181458796564091143445100341229330204527364625612445999344207574735735567736529468965833113932360151173919287443976581994900726808158171363874067365823734748096807972087809215794174321652228358433005533139027000831662249925369648262698673170079718274357278742276863857640455348996154719647893862395598068180100590801062090751350768503758572378890929696221709499990227319421152835813561796223930217109443431894301213056866428059509810454588021176821016104156605371475245449824437466561030658748971186112440563179013223234578407475071626478138043328764034631711656702066578596321798847324290987993500699921506521049888025549314908189818037875177800830974183207255492225137821271125945322055236560975396093768246108417521787689093447336107002854649372043702908602687312440095328434652721005454000806328424546273508715187125420649718056489309053822210417411277166400960912908812600698374451132700593811373944999211745885295007019971969475091650809251963873758269538856268369808444614926064109028740610444039203430269548303583919791084644060509926554384974135321959275330111175029626400584247433015771213569428532570240541050488051003689932084158550932599099207384128260030615192111170658058107284777975514426946524051459982791249749556163579347598054419252851199292525031274877621)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [15253837888041083660561929147938409,34239318913358515435115,411413906003671213987784554825092764686138942037453938202598242078,41965826410520075811861731908631413657686648415087867092054131733615769410,124959440048159622269442736649260660679,1339513580434866874238945270910020285593551,1002343061555153698911747471625999306493788780539839764630185070272692631676184592810125359084,1023667732874523625631717656523912910895101,28884637297375699025340884260648959]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 11798486505329296090288278975135961615825684393204168822501851162806412861492464013901490404772587825331914001198408646952825878895870918495673223385539789083316230226741978900003630090092900056039146587755142208169525934483743804636903721656184058801833883604766773255410508741061164443138284052816380254301629774147679486968118182246932852998440641572392189306741615312203111417902088186608865391825537168706460196203946332527795754320285670656938484026665584754070643537639879782555322675842886644449817217827683886426798848030792131505435058328516074341902988145888017795080868198512452665041302148039465484590105650692387997825043793253850389628702831577676391617825707188784033790537124014146184858779318726688831849963426300577645775473086817245429627588987510997937264343612233978215305198550638739765830076769837149293141946485122049634563664712863769525074455831863531753487592248544307048887087533761260825167870354216839368338746886696023975659280752005869765187114078089964704697604741576897673757203371521436173552733766199145043225985772824362284642783419328806251192631697417223418931048239033249616014852644428743034815578448451515992128637357251180883938585811946686581498891885913141133153233757384927267594309939330044001065712644104929485559307082640699964330311752264836505975450969344964296618138030590453234221514170605085933838126178465009331433938951207409144713027286226865261898478147278438810448918418200124819781686130178987665988267072781595538081190732908063184977526877697371245131327639807799629977722322161152591959259353639885966484581275779843308863106311533974421636550864922819733097508968994660921283584430070870153084375231879933326240927526068498560115985974754687176798556036787796273283635726230960026913706070959397579549043971188926740959500391504015031030427120937427615247171672784861958469631986504513797989505758762434127855191563166973831576518354523273069030939407169901953748323243586747664017466090516397233983942237547262276310216947745161449840744343757948963667503418327345723913086573319522351677134751552043969853574899419330346770697140611664160603940276279829224624710272549740531057971039679018966906700315963296490440586749437427837375865241287460549081476097314788627399139507807672054594912823331020638078221704092267667297177339722565743386701297926751783775933299684429425293253781993175490773332576721848482142937841512654865038432619274237471248859252163332398175771217897501024187708800839553895247803693980880232859626353147928325326318923521314897932177089875075779790232520703641057842575077796488379802819771427193347227771413608187558190239510161663962600804140239712061592623690796150810344155767787566262145773665303931387157213815144149281051228237077576987829891405604)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [15253837896503860140244663536613428,9367336651115168315772924834473295877142935676,6130718549110169603722844032474741581683108294374347143380,15253837888041083174173169391925565,2188832750409270044937155148107,15253837888041083750633921695349120,154205701348938282340538209718686874102,1399366052218877794320957876824813270366719]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 46708439750335021195599975567689994441331632747998057640201498768004811770662809652936911039805895638947636436366531103206201412927487355604957872057314727392969048276861512142973887854996527782936771306766144589331094666982797848607772055740357251835131061380962459479013507433397574989183819324047661971993216546365602752415177136769341706121336464151306810809130294320097102543205727975271452350584897410008931516551199114132876335235761814956625818615576881513016787209546881617523475624443870557603130703787084742727191853993252925634470766446245901838318299274303830166167357245440011939656358151453877945319894795663343120151838023324639418986974856428121051351919974508925074318519567008802836965204717101507467493468637048782196995920032057523985494199497094399076451447428179206205154833671258280471348661718357488362650128265278692988743460595680765153491681725250851877507512596698701710262087501540322217867221117998227694354419807943594673513548786333815495528420225224132183009380518020565665305190843305832189263352331961196735122112748109270565578576742373378251254577755257163750043869762698899184672723110479501544494076336548415760128251381185632718850570089082973748327573065601535020350438263489610897987843275884923780444680190136893704739177508912699182887290728387859957757399262678656037860475768793861387206719867910317807758116228906708899557509118846533561359374978703414111427558325289658159063127705448660208685129108042385716058834851426308670277620156351759299134052492878570648650645051112064419033850727437208090162133776844213991631767529076751725615104453199256218658685691423666041440105223106978346515798924087179926867573571736321825124380180777878689938228018893046321114953268053444554270033237490202392526154041953625113039852139009100932231956579167871784797124414129953572903009675754046170932533915160498928360424351284545805935878946030226810322550208051289706521195058276668973885628584589202001083316043094985330666224361900859964353325302519596868829493453683036093390148851209952658261563452773916223104568979730825318760794579734323211208301440903403597267984956972462354445693068768664331001772138142961233096762430551860467498361764490343192377379985155130570258333569981305314980872614837103711040251020349598662196263221964178699910866339289734838017979452129078515623583147736013602625935239572471701253387128899106131125086883288210465592527548059919928986231670962268691362002629589229326787942761171019209315105558269303118812724833723071683124725927653268246073173926049667100303299070849204252604493507711187680211092160160196204707373524842610500816688668714407823501917323787400639000013485073664962016700712236112236379841596090353405648562999674024069706091981716591360614991473843136780975444328605184858681)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [227299897194520877063895961]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 410 s53 31232 (Replay.Compact.unpack 410 31232 898247381161484439459244757466787091221941570554219399272321154116001027854348951998636106309645162242237570831377819202406425020086378736268302067709838032982625034124429063581501628054392906620412800379139428208696989953171331540163597820335213900049162533253761244290071077497593201002847263196778489466904990867050716481107359402419030298373773919550579962840333453213047670105904481685454847009736200943978927657471062216557078512712649598015332254351357549311107663641237360619259287126048614060492874053329656083124876518707371593339792086950403789163036317881969228618325319872008446565101560560349143143582010727215084581181327768520890740195280620954953671769663013858522135929312521932284659651892792642081127449620132449969873788824184239628488559053253852701902407143977001749275537303317651033389127343122241091696073547953289648125868639227747126697360493652122920739600269570137198735925109843242637563307594905620118848767903491145512219450449335429810869729364778125497620251202863464376613739763219924893553952364555706512326427723032292881270092660568525853497832152969915651999884325888203225995134155585696520516160372995543866689859855606306203505227770889305867317174307260502765775457085850720208391252476346257314901086355342092626818889567815559577904453603719657688343631285660900229333658145648837822851216011196012591318675279331116936266919268936165515833258515147252657950381229736184446588055744185603481118385822820194235019477997651348302791225542351434448220968301957230264640317904060554005034123978595938409786664361383311475887820517050207072844243421221804836379216060540848608803423960624030061331646630145409706608322061068712190047768607740725482694064469928661122034870479123948868706797487763333713221473013530038957391607524551327333307678125923399083366815027215831833504220869245521067073794811737834749618920880678646320299185988170957390891651201688752164737504419619221167865411688809508309967063518103116621194827453663357036935112512937323252408357520059830255857792512067720957409987115008023276963400776966450182170014307758299143456817278605692839398983115281928950362537514797628893524585478854381439778558699613611360786955057)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 392318858462024359664574863915474867339898355087971450880 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31641
  rw [show get s54 31641 = 392318858462024359664574863915474867339898355087971450880 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed133445.last (assign z) (Cert133445.linkRoots (h.model cut))
  have bit0 : assign z 74 = false := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 59 = false := by
    have eq : assign z 59 = true ↔ Seen z 58 0 := cell (x:=58) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (392318858462024359664574863915474867339898355087971450880 : Nat).testBit i → i=28 ∨ i=53 ∨ i=118 ∨ i=120 ∨ i=148 ∨ i=188 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (392318858462024359664574863915474867339898355087971450880 : Nat) < 2^k := lt_of_lt_of_le (show (392318858462024359664574863915474867339898355087971450880 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (392318858462024359664574863915474867339898355087971450880 : Nat).testBit i.val → i.val=28 ∨ i.val=53 ∨ i.val=118 ∨ i.val=120 ∨ i.val=148 ∨ i.val=188 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
