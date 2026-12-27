import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,52349276164,52350259205,28589718409223,46181904453640,81366276542473,151735020720138,46182978195467,151736094461964,81369497767949,151742536912910,362875617185807,433244361363472,362876690927633,433245435105298,433251877556243,46981419029,50583172648983,59379265671192,182524567982105,59379802542106,182525104853019,182526178594844,72576089821213,72576089690142,138547324489759,208916068667424,68176969437217,138546787487778,208915531665443,138546787356708,208915531534373,208924121731110,354085430333479,420056665133096,490425409310761,349686310080554,420056128131115,490424872308780,420056128000045,490424872177710,490433462374447,94567933251632,94568470122545,367281180872754,376077273894963,393669459939380,376077810765877,107764757401654,107764757270583,138551619981368,103365637017657,138551082979386,244104199245883,138551082848316,389274098044989,389274097913918,420060960624703,525614076891200,384874977660993,420060423622722,525613539889219,420060423491652,525613539758149,525617834987590,164945268412487,182537454456904,217722363416649,437658516033610,446454609055819,446455145926732,499232777801805,30336389198,55035859024,60404699217,64699666514,60404568147,64699535444,64700321877,213330760208471,213330760077400,283700041322585,213330758242394,213330221371483,283700041125980,213329147629661,494840100851806,494840100720735,565209381965920,494840098885729,494839563849826,565209381900387,494839562014820,565209381769317,494838488272998,565209379934311,248519427788904,248519425822825,248518890786922,248518888951915,283704334782572,530028768432237,530028768301166,565213677457519,530028766466160,530028231430257,565213677391986,565213677260915,530027155853428,565213675425909,33021399158,31408623735,33020809336,33020285049,33019236474,26577834107,26576785532,22281818237,3664450022650534889795930886270,66311590015,67385331840,65774129281,65773604994,65772556419,67385397380,66311000197,66310475910,66309427335,67384742024,67384217737,67383169162,60941766795,60940718220,56645750925,302267762492004626020765838,274909317206159,274909316681872,274909315633297,257312835670162,257312834621587,257308539654292,556419732115605,547622564827286,547622564302999,556418657849496,556418657325209,538822176313498,560817778692251,547623101763740,547623101239453,547623100190878,560817241297055,560817240772768,560817239724193,543220759761058,543220758712483,543216463745188,279309511921829,274910928015526,274910927491239,274910926442664,279308974526633,279308974002346,279308972953771,270508586012844,270508584964269,270504289996974,560818852565167,556420268658864,556420268134577,556420267086002,560818315169971,560818314645684,560818313597109,552017926656182,552017925607607,552013630640312,35421874411419402932412,295012731618624758158037183,19798008894916531484673210390745283,2525695103050705262469591109835,2436495720376259463441191571660,295009779833293012843761870,20528215258356764188438848204869842,560802207338712,268413411801764570440962266,268414002169632524258414812,406217524098393871046938848,30992789678531565876401089637454049,115170185442,3535704258564855341206421967077,3525793483072124966550763606248,3525793483219698919154666082538,560802207469809,3525793483072124966552911384818,37931064005943440937206,309521760167618547120083193,37783417866033460777225,20771713134087657903742970188534028,309522645683402679970107661,309521760167585557207355663,3060335283479269315645158265105,5442024358654124405543910168334980481301483797,38075268793209763008791,3495149591802810649,38960820573146229903643,38960820608334628688157,3603213990211227935,3603249174583316769,39551188449896140247331,593748628017449,46712951085,336089347386791491111817518,336094069753274360757031215,336094070185633119124132144,31583672463447323906353,340925640961069163683057970,340930363327552033328271667,32174472690159508328756,348184803743002940278575413,33060024498686498967862,355432160788891122726408503,355439244338615427194229048,355439244482743809409618233,33945143970446965805370,360268454363168795297648955,360275537912893099765469500,360275538129070279925764413,27451890065298370400574,34535439789602838221119,367529978328344006715773248,367529978598566581964640577,35420937552734740287810,35421207775309989286211,35421207775309989155140,120960507810117,129756600832326,116561923903815,116561923379528,129757137703241,411266478346570,402469311058251,402469310533964,411265404080461,411265403556174,48110657940855061549392,48110946171231213261138,3855521139105272148,4143751515256983894,4143782301851160920,160547758838105,195732667797850,195732665831771,442057099481436,477242008506717,477242008441183,512426380530016,442056560644449,477242006475106,512426378563939,48701025817604971893093,3927587530309964135,4215817906461675881,169344925602154,169344923767147,204529834561900,239714206650733,169343313154414,239718501880175,204529832726896,450854266245489,486039175401842,521223547490675,450854264410484,486039175205237,521223547294070,450852653797751,521227842523512,49586865893890972717434,4323948278252310908,191337842971005,200133935993214,186939259064703,186939257491840,200134472864129,191337305575810,191337304002947,472847183614340,481643276636549,468448599708038,468448598135175,481643813507464,481642739241353,481642737668490,423138205676134613663027595,423142632912737698654917004,33060583070399651058061,37487819673484642947470,37487819673483569205647,37487801648089943445904,226526510551441,235322603573650,222127926120851,222127925072276,235323140444565,226525972631958,226525971583383,235322065654168,235322064605593,508035851194778,516831944216987,503637266764188,503637265715613,516832481087902,508035313275295,516831406297504,442483380261475680100225441,442485446314837330269508002,35422054577399292957091,37488107939049462239652,37488107939048388497829,110337102246,551988661916072,4521756979304829354,4630248007552471468,37930991539330003734958,102284038576,3773381483992306403339210985905,10385831804612796554405292660101558,37783417923231691837880,295009779797257621170950586,37783417958417406103996,459429742229202728121930177,424462765494723,20771653708129330985201923576828358,20771653708129330931158728048382408,39994558975562005877195,110875611596,3426771580326703399563829252558,305890847160848200053199315,19798008903380192885403207074451926,28072112786036354249226904232858071,376077810602456,297428516934245598341304793,4233794912984699354,4558128831198532059,302266581756268718383763932,2436547708761781862111352918494,95841587680,29370137468563741377268976310456801,389271950135778,91546620388,3367337155829752786761340817893,37044485240394988851687,3367337155682124784374502789608,196734181740043683186037375757038948841,37340479534194119315947,3675370549691191788,295012141214655439283818989,3297006606999294446,28042366043830084112880,116242682353,4288364540335024597697246663154,3377240671420984715371491234291,30019174585553181907322048366580212,113023029749,95841325558,29370187000672422627866527957062135,240600571909508486167482597028780216824,4558164019866112506,110875742715,3060335282298533599535175111165,287758586387112229652861439]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 37382563514048881868898868011488639874330102605773934155096300544819117252173448865878563593942110797179306583237150144811079777618055791166108524601287000752269206632149260298646199591517451175831654279460035123879002222395016751629332268656274256970755530771704209073202542254363815013236553873236703507806761189964401097485332748021103603186121702445659102137218027495741951009308654178816698102759794774686747718098871915678704206642918801953345548604763319160504751824980732191166566298332803269382401754057729862540345639130033528210717228105170224008050783984573638455377958458254088000862186300271694556361090990999734677149203683324656667249887795971236218467844578280657930253718182505775332799830106970405163998992932999965630406812515109217853834634242804446089577733511198966913144177157320794935116043463360250282738176173819636524536264854589489446264068251168459930422052797977737335886332878366248793882667847685426462249827495322658951998587485803929380870771928884121189714840894383968126757194998887466425357687455457116566164848301301305434813908543643939833944447057802969494644426025018896410044683461031035574028178855458995568104311554352878461560228073662033984584558512292860671339347045072159083930303178559594482913322471637441453351107011586830494984825790750348815014486584819527642862201276539525485961488406654905662857736812202275031809060323210684579870804869588807354321321870389617088790658675790143887407344105750646140311837700151604201581770423657200962161719750335735109081371103325556735216030033953178760512929105996530565100704506384779571602693754428786867932413844003380992301043924075212186402604571023121407580619581220405272897782120876429603453044212537337202642017973323393515175780768955887935337708608773514475119303323329258933355371128845858733534664301086272965409969177635314559349317461912102732690018788607723358025788459882490347392753829094732853738583707208181393852816063461890862042133191434360668921206120035750237587685742533079046773355366742931994254340949812926805562634559393835255992529901921405692554945355238659750414785853687019897369595098039710953508680384538223422995766617269368696007197477861361393976688815576674120671191390328854838590282014889170860131435782408889404150954729436686809197130554513680151627169756357356016567966953345231056396376878261318180791883007604361808281883640344062703375501251909369882543610768266120937343412497125348273195674458701145327815252212432510147579748488225325803733146019934812752581435932006613986321072853023426125454792246569399549107558262860254297712476453295968151547482519343564752570183828637814002208619898365014601915761290190282948392061596759069077914516879936185898759636335209570091735858845365690420888986910294789390740964440052873216845960689607440120792738196579789729062420606845110545222912738426040046045194996288079736678409875944763913560419028167141607973059089792298290724738698122192898815767538374282811850475938960896836121190237125374841656468759845798765613292215182270836031183306816965608869980435006942655811936736629403556636343803645247509490112065635824109832640456216842734444011597351209483413852428149077638242380707773881879315094273015230391622158396048272516080891700354004180070248076924287202095456529160351877374613161192556678313712614666873167908117230194650220253150492318270303745135287308735867886843785561626952677926413907657044813525373698623958682452925894473092547293398392607209104510333399519095536730704497800255961208517043575736129727942679466273317178018886186035801588858217174993078848145995574926256106988707030278518977970847748689662987844979466447561805792189203797460869689205747098536427394897935596878214163765164948628613373911531894945750797031084188052495530231803682186134407788789676741719718301771610664842778937760975288979724016103686209309461098120231819777897875380995127476909683263821671759795276361015960323717239703653427355281818719342231914415436817081319595067128232746682108046269060266632895019327402749003688943319592769564448347933883352894716733383841437629714472853200954998136234570148776562497041662251265300378772574190838856833798508310888413322804675418478518718770404137166308258393981520024655196940116594122045515090862252806779675261914818893142835517149970186085325940758692629335532109826)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2297893583935381533662893150722,37044485240394989376004,295010370147111172987032069,3387157498479257399412772246024,36159041524856930898442,3545613823508074340164679438860,3585227905355520340315736445453,114096837134,4143687735260189200,1328621886399743802755765945558942977004051,372367600248352166950605334,3773381483992360453135567819287,3525793483219680904740856795673,105504936474,128152926073697919178838557,1709659702918873674809409249854381110399520,2436545287220325404174139560481,34093060229596624228900,2416744296976998177241022370344,37340479921271341322794,305890702469599640033038893,253900692949087332160213551,664309614093431890942956027648264696369712,309522350427382521453515314,265987294814071616837620281,4090301396164705704361229619770,33507749037381269292302967672214075,110874169916,84567298621,309521907308831910357996099,37783526084392492175941,25151356629110853625134670737609286,11285206168749616406119209476876417358937854546,302264220284744117965886035,97452397141,111410909782,84567364183,420059349455449,35422054577399292465754,560817235497563,3837530919917458013,2505894115906268958720464130655,4125668937894859360,20528284530998475007214804506645105,110876398194,111411237491,4215499005671871092,2535607095586705481661967897205,111413269110,102822941303,25151445798270825302425736919585400,37634726994360536994426,106040889979,76168230296461541777314432,106578547329,28485069856414278292098,27260836212560645260475276878844548,86177911429,664309609712055054976368295504261634265734,84415551643765885260429475595850814088,111950074505,2080007879580807646696615268203131519111820,2535602259293131206185735328397,3909597298772546191,37044539281387735945873,5441735763314006054549391839901847597791974043,32322497081878637580956,20284737199339529108391023922516639,104430670496,3783455486903042604210682008226,81881698980,3441161381789242021,3367303305168825683815955042983,2525699943919648548762325553844,3050435380791761079496077873846,27586582918801562721498043783975609,560802744472251,4486097646648496828,3525793483219752962342142481085,20771623995149945858724748496474814,3525936154175503944325675487936,543216461681345,3525793483219680904748104553154,1938474340153056681988588876679491552416452,4630261219679015633,4594162059823223515,2535609513438380739713577194206,2535609513438380739717872161503,1829578666556579601084270271907670620771043,25475914821029053948445597155955428,301050571450086497807176421,4017560546137805543,302266581756145547311452906,12750720917207095992011523299108387523660872679681387114379842912159756504332002666141376185766657,8430335105618708322439353080158073335167751064,642496313524927797297463729718893442896803,4558058453864420261,2505892902699741739718522278830,4630261235785143215,4630256836665086896,380175310435870523980889027803372368081901508836856771,110336840644,322074689830852857883311056993851848025398989732547117902330264293658048730096,957900702402131311777635259868630036012553265119728631,4575800174833406968,116931416519389824403858887576225064746576994374655]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1217702258211175597381294033189857465303653545399752442018093528403450362095904491468999733829986219336726282804532090435767624147259360603169301335192050731003036766414903466750394919091203400760694334448273777535592388983256576659057367935236735055024491275351611871446911590343454136501994073890467756283823907471031072358247818286594912967392291197872360950453882485374597330434554980656564336660573830758585079536313773773132683984737868434435625516314013415275240500483657799274559964418585274058935349529988297283742451418567855755873040807304294813015939536282807418186909608738559320483391034153593406111197296352225173768191365624689118838420674690227551367401657968388834628357417905105100282636396181641702726821030433244808746342868850366222499564451131838615387427031908627933207982257572116311581241021134328966504267023417766925682404309146008741919841099643767608325489650330392618613817628887338658578840212975306584943887056871076005136898732370822444889022322833478945358550469910783797773077567133223363144623333201908750872612538960098205742916440131165776559871668695905586410914874674819542988000789383443001346421428140009414797239523620047822925829788863417155718063044060692166738157472176307866209224427376401580285827636360727837360200683041180167539796840134712193371861363491881946606402328717783036575408638274209541543647343361700723664525768681351630415439831600310008066793016530470471218278877171823202101842643878120322749578066037501342314278281719102107266886261983910894122787807950296181978292545580858969443034407940733224801108798465506967333404393875802356932944602959017094445611601482402873141056431663233977434999486044166756270591186806487706571813085799439217327031122015714272888501126965602952870632230928168305304418103550747017957805343715697827507699479586407788112247990893190137447279696020683641288992610813422876222807542722769606927734315947909134452658532262604155314707573334692690874629342213368808399428089005566544913886736209579275171896805642845463826352886825492694943768317178741106682972786173012708457102270870865017366993931129424377670572968164584207596798931691567956803102212400971785262471845565287470642426987204817010729411441453007771955469607038177324961581871026932908634074933520147432205507573139551747794510148950295099345116740798702287944855263996205588299579500007340721376520054560085027133820344290011537418244037530464448859857874865858102094524958422400012912992573556434977905893073739431638105545207610372737613562321548267123878245090441607670736977065357393074019428963088294904824992622749791086405679422700992352093725575205798881051659572079406430226360973992087384115030984564355738116731019358636702124698617569433488613740247954607325598712897330008592498970621962108235534362600329011105069338880337706607150551211376884300994814611619751053928245861909717672953634829211839232748330653618556217952500356476099645388062881527611134034008576101189748192377165024386982367680979204047687752842762382105661074713113856904763189090440152698373029462948717972958199252511872297102539167337687329223396233721401103665238378493)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [664274385007897570728988373335753362117640,25962742190879372928752422935860338,9318530809257479547920495676271793463570971579781294855285,81092481654303595578169957947029296248,103895569529,538817878299770,1029093640822487261819772378977024570725607,115169989864,309521907741522755330184425,30830500685095894815816458561819884,37635663859645491680493,237952582958634023889197805864154764537,1029093640822596230766522556759534737724793,3525959125095269033894309139836,525612465722749,276500275946070775686539023609028941186,525617834431875,4558128831200368025,372358007887384040822150555,36306561434251078342047,114096772512,116242879909,613539837318567,1377588643078285863876817983783579490096616,212696844716938030033483397980677477867,236622786837404822580917506416988788207,189004444517427536010751139179035539173549696207227637540343818164647767181561864949601790,3169340499331282292443806963199]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4495086319487202689878500692585030552663288912887344442222288526430471438969058484472302951270050671685208596971714301463080240851811647026100418822922202751962392545774765781460340318357610773990154185218822247113514039715986983055379478767488123964826837225684017609334160854803039619180316589196650736278519758573994457523478796958285817823665892300295968412775722755633570579021852540945622745251764894993509981240733729307162856080791778524538176681158873973558032956935195116535862722481943388940956558711989910464582920899035925599734874004746915333651392282590497096469108360210582878133632616664066284265036780703915488949908369309389400132686683953450565544012361211540020956763810352440920816211058741310650928704631116118604056485487849080246370950934509451426592841259541120899880610126782448782792245742951345579446580985464372916904619020541638966346461911108417710157328893995498716186462459287198816157676994903688569416425836338619019555431938243415430718068768332096605901583732309916773712429492478217381814131596636113829992059110071165813122665842396715275361993992924500169232485181329195280638386986737904549801548600576050335942384937139674648143422317829409023961236328635623104391511073409213924319391835658061479681487645960980237095294573907220235014833009883838929585942936081440975702362557274070561821073149754222144165674851859450701868701821972470622674369198122988231483002653996067904835234374160133547397229141887824261289454952735214838568144864303123827045158278151466579551309581851733589460955173863667942141856621708756121920062698647615365248380188121682929263184254543024452332366662291858484279728009538976081799850706788655938854160820962676237483456491896364558535783188241489532019764942429148845162076419476485723993521322374715957104021614280617049141549753027568437480493246383206306190780393065651874129007644680160648550865078789979247453002922341305336297867431426367872024791215715692617102483555963971981401210282603364328770908049359011251440605530780897066602516982877360476516704054236663850523712594484928766112890658432957513859819248643130678774754082070878112237890792168556878068331205246681591515646492985724397544131286313707360139498182350768578556491052194363108618940152928255814226920496306735947353055751863080981695149189592619859827901263486229772790324775845865524191250850690127682425200556204530908059282712082656926659905520578409699340747846311283804803165401978312923516109728060013096439894441554887258410442938140647110737410079397803789305738514390144527434266297788980098339144135785804831274470290772366221527072536361551123124550628512211564317885991521593258047097338632356046874560196791298365404892399490771277163565347267011152650261139417764940630470902817888182817654279918936757515071879431893620634804095212077798351904158129192106350447448028)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36749283289817326229010,125621782326963777077572899781770122995,3477168186423908084,302264220284761710151931644,112484325117,848835325662974,206039913258080851337445453150632056579,103974409429161972156929796,261159709220032413099562759,3404994014356576010,556420262860555,36749229174024230868749,36306507316255201630005,582753511741239,383167002414207952024024022901933364040995227887245120,114094937922,851781336504766437877321635652,103974409483205167685375818,3367497961411622454869661194086,886067531774980888815791674404066524096667711112451965,4558058453864945552,348184803742998541158291345,25151356648453666738968737533433746,13827855985172577886860988621878318171516639133,309521760131561170316040098,8430487556111316793739624453192351224007137241,19473411068359431344913098601666524,110874040285,86177978334,112484980703,166172810664556368675304243158059915235,84567037924,276875449492844469414926309,279289906678977981116520423,4486097662754625512,308312391139695820265953258,50020581343096727479631021767106043419461546853747235494631423]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 84779126868821226013008171194353786266616924701682712538605077959919201618740136996121056729138151246652351387104465136870511610825150247702655765088593308479541301774510734386643583738157877642026423498960561401415643606333572121697045151248154674203526919156230893235798136525823950352642966519886886106271132460614033179273330325460485416433274806345054007392938926263321249965983848715359634627200997923096129971169258692322689983120332552842854774771695468201536064278658165047159497107700847118665354618200224998540131511894824414376456970169738632247155529674130418457571524581037978241059743503699834872205467964441484081312469374688519056064645809548287155421086753735137705854304979597721941028198780267306078080306828558061291735872771064155634842594879673001375845054100691587831866538474906683421056456192372586279548358799603695160345897650790919207711766591532177634009522988574859068776762342396360883505299897836409910640254138691700050855513854027574807511562501255070741636624876413513910802810403036503070063358463357689602543152841458961098631100334127760054879164073129914100403076162610149242958627267497528299465050684695220106697448112546070465719336288700098879766904542546856449863580287184527393153070387478830626086123386180840329525484706185131429517682422555119825869925150512687730918535588681723757918698643004428528540268401409698231594335730588855751917231071231624826828180951970250309409573549969565398819648665169009275208593888390501490573868284187491950904314317972204533299655810724799836590912069937565678105404127366411423692943299341926334049427380277742260242575161829107584461494193651395313083566342300231541025433256176869992468511766962438563263972696128257448060480652121416820493747647000214344213504635470418326683575073284389855356710180353149925458175007884525106443919685046381472366552079548096871724087951277975206479357755007346510025924952195320920993099657529667082629604287287371590444100790348926474543770705594786586983037619091184901605058192320485166438510184480516148016322692073541761381212746387826958164951005102702106947385251947425508143754092538386084330115208619323959592879777269785975655746824215688761035729081104619317017508337938504041025625558346548424028647734285807773432625739901453764214978994229777227315996722036047553059550802514466753803539686434995201411058778531338828524036571416206303821580345465483727936766316524268543215311109002487162441467203802821982538466264948766713196763712250962335162847884554182498190650884640287018393980341142409446813740235380149435964824449810433117051276019598298658451225022729893751394770892652320829627056011704849744756463197259955833417026916740238178276308630664586593908027707895515746143163274383182331407902760254452117878689902052666969693861984302053594205035162977141346462638108021585456664591728037128537139479201651882732246686510184063636146019592184746666169729804109539316995500)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [302266581756268709793830916,302266286428096384206182405,19797969284459246897324015515473942,3525954288801622707424866736197,165508926714564980429170670184304547912,135413860265539705246783576,547623098325109,57260711428554146191482,295010222573165169913501820,420058275715244,125624053976725010560904275106094815578,37340479868448875387230,3070293205454462146271476521311,199404727513667443779312955407941638498,162184964378319173952458463128876816741,96378526054,691532202716999668798188919050690333284713,57997752392816078756203,475122753861261047038613868,35421784280022890715502,116242749807,104967149938,79795893108940175497632117,653698837713994273445478799735,472846642583928,19798008897335121065679019956115837,309522645683363095672461694,538822172088703,3367348039703904180576147085697,295012731618618168333965698,58588048203174784407940,37783526016220892436871,37783526051405264525705,3545602941995106187784695781770,3525793483219752968948070619531,862029465196940,85639797134,420060960070031,29371434983276348355459085185128850,25151445798276433112624144624097683,3369068582705437079,670714441963928,3119739471842978618173023197593,110875220378,37045061771524626389404,635530069875101,81092319840687598359182690191932004770,82956425635,105505986980,295012731618618159744031141,295012731618618142562097574,111409928615,389273023879592,9087470332275108326302838331414955,9087519874057114649233279112321454,112486947247,3763604910925408868345191471536,2416744297419774144177620949425,4017683700298619315,2079965361398698948907810527668,3477194574165580213,115708172726,3369068596664080824,433253756869049,3763488852275514107709133068732,308312391085650408263981501,1306836503757139109440037721794332248938942,3109852876490368350158043453888,2525699943328902299274969946561,297430878405752606573140418,2416750341606096199809630345668,4341991255739341253,525614076336582,112486357447,31436801094388406163912,28485069869609223133641,102284237258,17850630117463519574575105366956494,309522645611279106643565008,525611391982033,309522645611279106643827156,1109316390876112628080234273237,3387244541138323695908881504726,3595125380450553594401579932121,280497946928769688545794522,297428516934245611226208731,113023490524,280497946928769681029601757,664309609712055054976368295504257338776031,302266581576071948140878304,280497946748621297888270817,309522645683396065987631587,261155133526670056931203556,4558128862068611557,2436546502197433750092363536870,115170056679,4558128830395029993,112484784618,222465965343991384744139243,261158971188027715060701676,309522645683396070820256238,4558172851124181487,297430878405752597983205872,114096970225,3119756405364967568840316230131,83493558772,642530209001119204771914347996292895087094,99599751671,24339961183164980600140794237688312,6977693646845174722000938955676154,4485992089235233275,112546911607392459537644717987866349667047566907903]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1097553361672074889449738982311608704536811868316365658310551296631067471803030354943943694448569171824296912492270946222844379774881101218966650016759270758686387926283264584947988143278560863540928735261784008736041573787159944391569421519331672777572585829580277684298393889657734984874288733355888797351266301164982166148139085748341648483651595674885377684692382286562366231325839342279123751849796606823726594539278911973321773928227708920643015943440213400901724846765880181609164629639813477533611591110911092616113123232517051181393653860986205562106839331811042116449856624497532037490679507169777186375477300317123130017966904053627810207549273844030273445347543733337178768311011017754485567930555408080747935778674795047728438016037387398046540730552526565462833237142295006849133451002645076744110060338508773283569977173689458546624866790733024999686385304614818580639690950945089751759876326046709157439471294531076970176015303426324279281580000742507052833758620914038600406444406148157275245425381182297244383870092968525022405347959876769739923533090774156404999198497685918870340460006251409639506768540610578966482174747663350997215904007600723139382626575905014156592641421312122204081201949622479350194863460544387567501164805054951252501040123179181094396732044971448289415868266975404929591374104430499574182710231902101331593916958075876925243641193064048782628866892678394801074111203817448082562503825573723253288921682521902832580175425333094759706298846054928029719535785622827382566609119669028846218274346795245207566953146633499987970431871773459671173356064712871220082068446000742554592711396882801870772264894384826574878602754399244990579629994552252622170503125322106029740939975076806331422090338458661821687446541517054125199888101960192851128052538499506609323513369479812476728341540597006862764657845323331092524076825415625453826680099298460233274883313292633830321262632493447055901484312874603395322221885389710730179834991430977210461413970919081313907212922313115816778565223124957438381413783128143325761196404884771550759024243257662055414145632369691552962429653108567889341950980398399843610735093171218297375637550270459262494777419490462950494347520869628737042936972349573483261594497999474999971673077968271450892004163452501492948412037423726184181789392363492178366279377262133675811402605598072448316880646034776470984224930584346904690185659766234673208909783441783685729047368983260227090392890722323559301051025275435240380657330499814939432833620389822307855237252579759600010144331200713439728765420071604834079379986873987708410762828066319504547488548317953921537292447961961705954307686063761860179583056767468609251553399343353489178177008369977849104093938919417556833528860579391205941445638767888864126668864768751592777054492360417589294682276242160038016553018286131609787258124109542993624760408034029375420966799263448776024768523800243466634951624071819084576257451181585943247990695229622285030421128311546366860586591912102392859048249249867470644179361643303955817081130109290291415381034724617042901221004657795544151459985008020330502668550376293390807337353949776168642471416112580496901800480)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [204721639615659040896094081534001748482,27747505066844438047993996780542468,37340479547389869660678,94229731848,116070899829985414233397770,37340479547388795656716,112487012877,102820977166,3783298311641361334880150952464,272501638120482277302895320938495056404,4288364540335078647493602974229,3793195786736214438385439808022,3783299521305050705862248569368,3763492480381408776064148609562,25962752021863695313050303571728924,30019174585550968207919423057205790,696976717179873870962226688604103273814561,30019174585551263409874401182161442,309521907741557939702274595,3109834742898240070094595463716,279289906697023172663089701,19960188889175517412317796097071656,29370187000672274981851935727327792,110339463729,102285154866,3693398148512553523,102285613620,2436545286334863663240039078455,20528284442745120134698086261987905,551983294257731,25151356629111296455087628258941510,302263924956694953518242375,10466981253694809837531898367777354,308312390509119294735063627,3763566224856405286050757220941,25477251970384399377074922230028883,30992789678531565876365900969351764,499230627404373,27451854034301254441558,3945617310974351959,3783299521305050670673581513304,3387186512698982193708495608409,20609404308220521720150790431382108,5442024358654124375833349520759879645194000989,113560754782,102822681184,114861236068462278218816097,30830530399284500837753645079894626,30830530401702795198825279295756900,3783433712218764044866278070885,807053883808362,135416074415326476375104107,3801394362704337516,149815069396956313493182174110342238733750488341107,139590355628434815536266957975757792726043533351541,664309609712055054976368295504259218119287,102821108349,696982703330798930958198863463721223395967,696982703005755452037193741849699451640454,309522645683371896060451463,107653667464,3585207351550533532157883095690,295010370147111160102132363,170160656782407118145964350968360606350,664308284378747433824690901242211894172307,34125685221485996748040218421588709474040965028197386847616773281956010658,36750238127716932393636,5709682305685905060330537908524863111183276709,1233269167667595804299270712498026667696130152349702827,29045668442178144994629058490047148,3119749143249679667988830231213,3793177644583769981838912035502,84415389830200669419930597340799441585,4486062439456840371,1355849119775131109844772605943253753273019,309521760131561170314992317,25151445798276433166667340957653696,29371434983276348355417291932211907,547623095966404,13738653004378617801935867915124054809396255435,4558067285122489036,85080896363038693237478144737322769101,6106159686415128330886613129661315715243070654413194074841,2436527157022848391426761071323,279289906678977982727232220,25151445798269939858710198861109981,2416744297272200191594118552286,4305958076245023455,110875089633,302266581756215933235698402,280504883805369090887064291,24989077562165678022353925388540644,24989077562165530448401335712127717,3603317359603587814,10884048717309465636845983480311356788608637676,255111390304730586752522992,302263924956459640847964913,2476146073245245059220046977778,295009779833255616561421043,24989077542822274594695097619356405,25151356648454109568912897619565302,324007026157307789566188280,115098695964167259095205001315789094269551344425728,2232333419483446381227143315794355176217352,2951400185471178791697150712586,83083889729113133654944975285611928333,102285089550,303459124867285945358850835,3981659311526517524,3981454772028709654,4630221644776741655,3981454773639322394,4053725682061679388,4053725682059844382,3981632903651662624,3981659315284613921,267190906259778867850550050,538793986890532,228505427822304283288050473,551988125047594,3404994012745964333,3404994012746488622,2792429696632888112,268414002007239020250012467,393664624663348,4630252422512384821,290177175409486957804690232,309521317409670403855227705,37782823437078512802618,309521317409705596817251131,309521317193497621741443900,309521317409637418506394429,37783111678449780792126,309521317409705588227316543,309521316328595364502575938,309521907309106805178374980,223660869926533203548216137,230928150518874904297446221,261155133346521670568647502,261155133526670053709978447,2436547708023749857408210180945,297427631382417280946871122,464033369693011,464033369889620,2792555049548389206,2864630251073182551,2792555040958454617,538793986366299,538787543915356,309521022117447701052922719,309521907705524752689797984,499230627208033,499206736452451,4089714909279230820,499205662710630,499222037273447,499230627273576,499206736517994,4305940466877274987,18418309811444052360123961214016371,19798008888871312018718887296768885,265995560072432523821063030,295010370038993982719662967,295009779743183624014011256,295009779743203415223311225,297431763849446150641556346,268413411711419864377465723,302264220284761723036834684,302264220104600132871068541,268414002007485336626469758,2864630227182427008,3405114985064242049,2864630235772361603,2864630235773344645,3405097392878197638,2864621438606449544,2864621454981012361,2864621430015531915,2864621438605466509,4053593750059752334,2900667812241218448,4053730089504807825,4053593750060931986,4053593750059621267,4017560546137938837,35420937519715295992728,24647768764706844875675,35422054412444897745822,230928298092827493973859235,35420937519720664701862,35422054412439528905640,35422054412444897614763,25238064575053739498414,25238064575066624400305,4269828108046441394,4269858894374050739,4305962458183703476,3405097389119642549,3080695257157213110,3080809606366501815,3080809619251403706,3080809619251862460,3080820628326325182,3080829409655299008,3080820614368140226,3080820614367681476,4305887691393014725,3603317335175961543,2436495720376169349639012359113,302259497161586142177205194,309521907597407567254330315,4629977527157005261,4629977526081428430,543192570928079,4630230415368264657,543192569813971,4630195230996175829,20771663609228988823114350293949399,4053730080645258201,551988664081371,551988663491549,551988662967263,4053730080645127137,37783435950801519582179,309521907741557948292209636,420047266585574,543192570338280,543192568765417,420047266454507,420047266782189,309521317301597208548678638,302267762383909433500441583,246650385541165439238970352,246650385541165439238446065,3675383749735193586,3675383749734669299,3657349536662002679,3621327360335420408,3549265342749088762,3621327360334896123,3909588523349056508,3693384937730350077,4269924872050842622,295012731618624756543396863]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 320051986641346516812739984965476847013109772735896867735576786067422470272266915309525993768142337368247318725874271031155848681327821608739955305971734734752390584450006263455723775336985745552005684024905281480090774907060332983190495826480516684271884526049695700309411639758383132523570115252823165011158496039289408920991711836243444736931992037672890506292484640098779107701284466531971657627986441448354678192896103438334862812700803319943682343043050157838708729687292644890104686613838644805621692627917182090013202280666834422440847815986674268054269963331451577241808808557257655885169765991197506773283160707170214250843642401159558531213360659505423930660043588144836547173793099528118031066114617450974254378875433633642094112463475497262703831808242693986880652633154157812919284469804418403000173005497812063001747443421194299856826334526902189674422676490663911846681323073197332894916916519298553638641911221513651000961340961301840077437209274208179858728423992773635492499052664237076148529841038977250910750913497784840133560769752519266096555226882549449855307077225311479550725310454236210932049617010759435706314467273393638962989302659374530821990570419441320643001099108275137377127042629539344404349955090953022614731337904205645966604803662710761189899868852706933618584788735690493408495369239968163000937067931121073880300327604897512586451222901297158763348625326557624244150430490130954729645929359087856640373891936896191102744023860554643674238743895171781327824504309236269803438744041022460964035985674578918818442406255211238141090113115711364997504790972708861702783946656200048725140058716950656664438905084307745443696813224985605873243009904006308649018863662966705598623095458141075905167446567881238279144165256300576271519036791794971374201863901394249433931474292757819608434812712695731715658323184196408335423396416209318867662441086401476884101077612391281366401479103381017274806760104090789553683213943641008625627494547562953944065517829577114947670086547605112121913854121037606062150190308069517326117206512947291595552175129520560251346648635236521604520040981915533993789717077412956862858494633964839147762769696313145041312751484633945749662301862384027963950038440896999733128721716238541432668695068064815567918536211972805191067620468388495700487155559463438314013821033422520401503712441657523489712164481341727759617776841811599392380353642042496755064358683940827139046510663905097491951654548413656131259681899798744500785189690281284015952147508848481843072440414125506585275240125646261258851784235570400383921857427885614617457633152166992260735540589856297261896767369855776472768006504996008435533153971721931889603277729145538002175229596348625769425116629366128817627617791069436816334663156706264036941983239728671650729083993331843296382056704352403075169777646492655128832593983534877135729146185432882555911187284337848517691828891189700569855578415421856650531714628590566420323251207495388872245934114779190093026864375325832190201868728713006938770860939013325942844941755371653132206024053959045687680808969581940865424581486132070915795590936174027697269298065627456619653888480978407657126258638714242750872479751867813180690256295676748455227735277041300202404804566507650098556669624365479802217613478411982520878269292298694709744761611150730208102104570614110047530106175642922920274765092825492123153066801435838452250248935215102017617007157007718983587643960473555998423998710111900795701934578548023335191758408428585524168208015678620844734086031645739366901997316605923123255984993775205258026757025020804209839450366852754454589372108938585949964949648829063281810122461109259571953918132479607716168291429368471369)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [295012731618479604097096704,4630230413755816962,4630230414831393796,4341991236141718533,4341982445419240455,4341982445417274377,4341991242584169482,4341991237752331276,4341991237754166286,4341991242586004496,4341991242586201106,4341982445419306004,295012731510465797989473301,295012731618552189046365206,3008628865952390169,3008752011254701084,3008763006370978846,3008752024140061729,3008763034288725027,3008763019256339493,4197792503169227814,4305953661016808487,4197744124655574056,261155133526665655663467561,3603181003516714026,290177175409486956194077741,3404862067592535088,309513052187373504032676913,280497946928765282983091250,280496766157000580476967987,3603317359604112436,4341995649760173110,4305788717898079288,4341995635800742970,4341995641169452092,4341995641169583166,4305962466773638207,4305718349153901634,4305953669606743107,4305788723266919494,4305788723266788425,4630226043360189514,4522139652303297611,297423793991231611942411340,297422908439403290253007949,37044485240390422305870,2436488465935591700976024427601,37044485240386127338578,297423793991231607647444051,28042366006442390658132,551988126096470,551978998242392,3981454773639322713,3981632903651859547,3981632894523022429,3981380005238021216,3981632894524857442,464018068872292,4053725672934874214,4053730070981450856,3693398124621798506,4017560536474131563,4017487968706698350,265994674376409847071120496,295010370147080373776555121,3603181003517238386,3981632903649827956,3981632892912409718,4053725671322426488,4053725672933039226,4053593714894576764,3404862071350631551,3404862067592535170,3404848873453001861,2900458905031941256,265987294922175630145363081,3404994008987868300,4053593724558253198,3332927624226020497,4341859285082578067,3332804476238830742,3188895999033875609,23319477062019667827867,37782354869186037914780,3405110591312239773,3188895993665166496,4269685154086526113,4269863279802064035,4269685152475913382,3188895999034006696,2972668251002510506,4269645570057313453,4269863273359613103,2972734221700177073,2972595668202560691,3405110589701627060,3405084194980109493,3188689285479144632,285332469507516692287593657,551988126620859,4269685154088361150,4269863274972060864,4269863279804095682,551983293209796,4269863274970225862,302266286428166768788053191,287759176592791218691579080,4630252435397287113,4630195229383728331,4630195230459305165,4630177654647823566,4630243633935424719,8430373221235869079369508061011144181686082768,2720363305428065491,3332927621541666006,543190958152919,3332927624226479322,543181831347420,3332782482248178911,26270001170362353851619,393664624532708,2720497445846654182,2720497454437571816,393640733777130,543186126314732,420030623456494,297423793883118828311485679,3441097576556469490,3909456565845630195,23319405004424555044085,3909562122722024694,3909478559836282103,270831410744459934653259002,538793987546364,538792913149182,4630239240183880959,4630239235888913664,4630239227298979073,36159041524852363828482,538792912624899,34977260665727725247748,4053716884894981382,4053716884894915848,4053716884892949770,4053716875766144268,4053716875768110350,2416744296533735757756079840528,393668919500049,393668919631122,464016995130643,464046254595348,464018068938006,464046254791959,4630243625345490200,543190959725850,543190959201563,2972734221700046109,33060582938425235840287,4017657310945811744,33060582938434899647778,32911837981762722176293,42414349606,3909388382434499881,3909566512447036715,3909388382436465964,295009779490876475121999149,2468265076630232367,2972668251002379569,2540322671742033203,3657351735416790325,3693398148513078582,3693384954373348663,3693384954372824376,4197796888597241146,4197618762344832317,290176585041570624938745152,4197722126369955137,4197618762881703235,4630212847609847108,4197832090420256069,4197796888599207239,4197796888599272777,4197761716304747850,2297817413343613631101566393676,297429992853889096216681805,287752387290181798286269774,297430878297604634275159375,297430878405691025332051280,3188915809838964049,3621195377330101587,3909388381897629012,3332927617783045462,3909566512445005144,3909566512446971226,3693261792425680219,3693261768534924637,4197618762883669343,3332927621541141858,3332927624225496421,4630212839019912550,20365411157329597820255980174843239,24499978430414692031850,22138254743830445432174,3525939765605271630919479991664,3404862071350631795,26271226347392419569013,309521021757150937992011128,2416744297419719823870529903995,3404862067592535421,2535530919975171037148501777795,19473411058685072660197194968866182,3367459261469190128671019113864,29074987313809031044489,309521906732505308943031692,309521316436785116633439630,37782354875775055502737,37782354875779350470036,1306833180362531979692373342414268229393814,309521316436767524447395224,13827855981847235821748609190906284972401302938,17850293374800586830982424235482525,229718043657255400617287073,19798008888867769306870518056885668,2079954476934089608526480416166,433245432225191,162184964378315537728825239904514776491,3525934929311697362043001773485,23319386809697280728497,2416750341162257288770757074356,199403428320199063127691767111513939382,34978719988140865658295,37045061771507175988664,297427630301395024597425594,295009778626057802779336125,1344880329786006515159323618211297313824190,265994673709828714580024772,3801394362704534981,20284628258196744309849920029564360,149815069396950325314560877586387542300908100066761,20284608451149031329361088131964363,34125685216549078350128253466633357541999468932120216380940310791613881804,3404994014356577742,229723062540843293210844625,170160656782403490482611189653387386325,309521907741384206396104150,229719371822828707705003482,2436488465935465547409900445149,2436527156284636284518354656735,309521906732505310017297890,309521021180690185688587749,5713523551659049642449746518930699668020058004034362744294,13738653002384612320945145921307719941034221031,25238154653643356675561,204720340907482488865148876735859203563,34977260678922401586668,34977260678923475590637,280504145485138401050697199,3981632903649828336,19960188889174779182181084745178611,297422908439403283810557429,309521907741423790693752311,29371276393953983971758818305940985,3981454772835819002,10884048717306301521517017722195604377315319294,255111390304699796128734719]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 36899085570952095171585616532782574303777125040587059415104011448625355278207075180818025547463990368916344120084286149782612922565295339712285862079665911577283144262146791968997546761375320368525524647845679917980890149574567604523660848042544886244065679396738454618215758110777615279496014893725570149855104645481530960459330231930318471934533913570363851024718810696721232215039999586088824516283707172983821323494815859438816607403528224597293066616200506372301506046000105457651172869449169351201194813599559944732312183773371457070124637020755095047465961977434828147639812470180353862085308463851298792684571439618532535951510151695975328625517874450902684716230589573132566823927939827067403246117920187713761744337591021231156983205582239975740302783820843415458769890907730702929346913190522541222674030982492501470182772570914346814916951931542974349065934026357843360861275295416162743135501762836923076126072088772991003776717658361753266054549781271944423385792516268708421735989522429269709716568975145059666908755399177616631539928700245206890939154563196054011415744056839869712414336348515226642959122592634873125504360742808000733373766540436670506929868442219732899480206925733603870115130953074251750437011125521441420654207695229057510497040834532539504421230647411756603347017089716947533281293634612214402169299090331533608799274086080018403161654613435800335167789440394279361548880375720377373058172359241922881701806138032355442730475427821742222253922573318904707271878168234572697220570945707305158999859146990766910841632752462168190543974046110365780518628174329831244159118029243391386661369130174367324490397481103813500948121894463774740713997491343050743374679396228956179562348467712469045881673648453392712885260501666834193000083254364183839928212939651960467637035870036533088307127304839394733132452611942348428500527741150400133009990730800894034077662413227616855384371843199809565991781830623675877927009271979650258539997952302104161507092956780769139022868749908425730248688614011359553679019011163161742716210626640761621444605043193101675521038790187672570838773698803311985320821056035441694137416204351294880762322864602356776997439013800918574697239725942441498260985197306812391907647127445703749089515483017160831756637790457264013267559885578585418300115835310518254665536016888747172703743975660322009061558055168043564166063861649553195010407922673483816577344449320368306297368085995807277241338380536143732040334021967730938849741051198028803501765188911813772461200509539142430780578965735674241331842958558179020230301387787548435178862957158214756194154165237477607695627495619123537822310616535751503697958819437921720193047358680000272360239116881454884021943798312521579748172233599772206412015703891053241269143617631430460366422587783711185264290620137500462227083475814550769784128397236968456673807816534971615553640838271056071558222487659811989070007250780733178193924877035056334444901221442944363817783314193108116019706350582629474789291328956287987517558077043543578263137436850314432525007272492208162033991185649874110630554966064386860403381437355094904252063826308273212927279119478317384818517664322779135718577192095904476277346407423813089734481515712059277376949961711041936086411395291561609492779188839885491079728950394897738662494447444993264587767390537539825263875378496243977808545798874873395434238287926268978148674150133670641002546745695821115116397460372223944013849529602427092527866785330295117494175774771407409544839575355400118664108188944307596676036404410655584367369665660976157381039829495948398781990690044359968138051732188829314529404629001972824726506308750427600691308897289299017801629907823009618469265962729076889082413577033340105244926717717665923047495843391156424435777903529105782984158838791165)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [27156453775780901232137,37782931336518767943181,35421658194631855840783,1361287664152759255295745901274572127018518,2436495720376169354037059395099,1339510922384206520964410241282033331248679,490433462771240,490433462640169,525617834204714,525617834335787,3070244848421623517908958912044,268414002007379775994011181,3603317360409419310,2436561008569111050928561921583,2436561006207351190410150878768,245917078204851667365481927327457058353,303473146031977862053731891,102823271988,5709682307680071592390371585572525759986015798,17710874126709763055165,102286073406,2476167837747353129880640691775,20284766926823070213097807129484867,295012140674153098612186692,295009779274642124650585669,420029012844104,3367337155829680722554126999114,85080734143377154059456550792464047693,9087539681098038489405017795010126,297422908439403292668927569,18905345133458240514041733735784018,268413409549692043239628371,81123154343234157234484361413975312597700386430556,1143432118660368333384171032794572424130229924331920995,163510459875870748584442810905591062116,31878676196247619706469,152338822082457667791429223,18301169937069542579821,3109852876785534289533557612142,2014626477132469098090548464515938180669039,2476177507087226326479492030064,114737781259277537400497397877519217980791633878646,3763492480381300652298286800504,957922985127706962544791792934776749784217885394673277,11151673986598575312581720436298076904403902081,2436534406887480372791766523524,4100204916478988746560422616709,295012141214655422101888646,78433863403456934176259075675624447625,31141526850896518717066,268413999845502403019153035,2426584941635658929392716553871,2178967920740386585916916768400,691536855907529727614567452757444868578961,2436495720376169389249349230226,32470161110855148248727,3675383750540500638,2198847504445356001016184381089,2436495720376169358435105382051,268414001088504703246737062,268413999845498004972641959,4110115691676463180220791201449,13738587661522563188392476734503890817083121326,3060342538067312797528396537521,25070326071847426437350425349234354,2436561007091750057628170198734,1399390646263392291252788388301430114361157,255111390070404836789854025,19797969277204363813823212730621770,628657069628552846337637398708335375133117972692391403465572261715,143569605752783341647817755079589142357,297413462048875367807852375,57423958594602654997638219620855000954464078666841543671281003014266733784004400366466310505703498067702285475839]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2684107788854588635726038186938633060152576594872874855043152400616987684017008387867321127487199045037576403539434569463656801090780540704080634270932320837840252183893706396048829512390097091026827094850021114728177870430350613454909102878020628069734787802219443516451755750117520139941427527355783974392554986673806863404746434573067435673862003833956481717172362459502638791860709556261105868286376395956645496219129503176275138467366359991468207546487388357195141086528687852070639489495828258771282755954090055305102012034208983202620268558052438854639396707027311808612938573165639433916911948732772373009444037116674907614878908918088692882107087667533826988260087510704932967796407676077281988833981466308179020262542990203634806285836712479766386492910084427869307246020972622741114210249128795592919040339465201156085604583070281162203812277998474725464125290733839800575874243068795746855112037026941608202550560025887329993232099256321060179266907791737013791929855671321846236209856906208617830927065014221041662012224819320439831925362824495644615236013009063704582453143279827764774396282368271735509532475320931961437042137845250978729062139163682031697006747227033943484162298517835078662666143233039129586655279908929980190838242526664846941453111913312215642566648733916502382119178509250673845028001223938143988105840478523104577220063739702308406421418312159803261249138322161737470259891920649267359430987645406158879532502184603377841769061682967064063166593392350540951578220014805538566679773779999451519579798864215803811738723055438006213136039704533562350939692272706775898397204624683190210025011536331744877732161684139642566777539387157729121964455508911539041447073582832331500234410399762337649658134463521916975654126241543723449614578381911252086048135325856602745079368392358740202387640096913555882636639818787307490576719252286239864439979844979953304685823900303342512818280175488541687667727203900240506139787359452753734568540277308902640754705896935557420973156558260621429016873109892884830907245088793071562900309734934411710542628636953188454198720379334247476628841996581331919292142496293537280039572428081817179080091371400043165455419130514668127180910402855077464029004502633254575135106421057795821486485715077612810917455939152989337750386082934473254645316539123737838169165502122964818358084634290312594350194027071878775243611378975668359282059730288586820121015215335078358310062254050656681821329800903551677154954560116598384590691908878673517684667350501172621090196611450226036221590078527252727287756566671285594058727058761093321736362528679671082192810634758422356144828464496311555855083476758750331663058098853618544685893311443926348309699399858681000659307758557151814168420263239035400942469845004977444610574785003141258952720301600528512403461071666398910715867650667215140347540669350717506552733617900305835435027311855523522144841648256168446081546486278528274583345360851497853676529345714294030685839668692344505431842603657498452685099550507517)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4583556279622053921575366219843731789594637593844330172755859001450554,6032578974310735306799781238798801429201268443313095974994,170824053498949254303318837880379285634,265995560072326963188605059,302266286427966640489865349,153468823522890191405473844596498964266445067329701,3050483746679072898637832462600,921981742036880834194885165482206610022229408094953739,3675383751076847884,13738587650887928817103870001740837684383621398,113277350068609194192571360058338641766949772337435,751363116821051849995538570700858376907077165961093422,265995560072326963188605231,170824053498949254303318908249123463633,83967956895266505705638752865528355214502135907367828571464163,40862517671599171736532686000575306964584810294476350596358410224723993075,76938289527592836143108849947213147752100551707668859437261311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2504837001311781473133552735145726573434928121240725779671006095323170561411624600646194325270242359572605385556726757472136764934069513151159654284030672863508890289651892575447785684194286273090424493189224955780837936465349772807225074598049285894231855111440910474961435606357536179556338243731648687495583755092228152720485043901485871126926081058027654035562837931367085401213396718072288458382051469487531071163534410454713981969294387071833148179247429041153613097655943962371469480267194238629632214009277668600125123579249000476048741743018784665375382372414912261884936221048484769299006674334972464754097680892115825765846018026371244002384421367845254008083167910490242512079033689262202589321948381538862631358594062573800258937045721769924395546041885507459046853524007859620547961243741014569061162395748240645614345725179489763633337233268341818033990581148034569309413883006185233667937399340330204632941824661751178363758740696077419700082872464927585668772707957182810221291364660989314596811053510881261979795955771986343295475911325124626569679361685102535644068809401214189726257162334255634709482725205452373699729004591330445913184651555336609702636326548663812555226356508271894327416325813636849178283478205934091257671050202329776955266631769853605996688819581209558714793033170267736672600061032636377228443779606283629185798147884035693359830137454192798468199564877000807016238469337030952684543992608048699093984299100192727423597475008769554635610534297499531959617151950268276449992654678214248376460046247291717689329323273022957974928163202465881424909857785438939440690727332460884149611483546515368236334844685037352301968233787271846978819962024395471123095794677572229181498280282333253998204530430150804657381057959959244437759423923652705227230545534921097835461585062536074905995646364316681931389756822697768745924742909462282752040364031467960025679488869057991527956318602696870494317713645864919071314387274463189905170468839884462559824257340529477069698155037875095632623676956470812177137743317929131121807511549108330968974183874042607138554855630313196179637295421689864187855538803137131850084980056765740045158367244642150239995343212659110081092636888168245964549087483675039741394387528550761865241451087409447010519576420776303031078604254893500170520652788221230177834480931838719350190839513637408141461295157890522882950508708243259205833191167557026573361285059688393827482820626087133225095759936495806101088441574248566417895485190753763492838046661375431154994005819811518370000885740456763620405250712552939180976766546814912075292675131323990600928785057273960133617738378542188284567681744416621229628961006014623219281345859241786179704727733362746108457743662648450350630512889404)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20852545593133453894448098984206886,3675383750539977255,309521907741522747545559620,89892387229127371770156004300167329194442081837640,245926570768699079800269880545951425099,642530211029379977013560844921913383461452,2535603468217977900343582728781,37782823236945384186464,7307303946921127678039929751051422907724284923166414185072,939895361985166384377358680243932738487116724505453396,5983578037888959785652783369179046442643439261896523260760,153467708431225629324590173277431984356352422978522,748371056211009714850142660305950063633031855384437747,642526224968401390395085898611340488680439,5442024358654124405543910168389030275242566649,421298183581248444030997712573610289876846529782791324626053702655]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 451435008512044847373265283896969815644987353784907073465859693904635932275874546639412344221691999136773605411983682780741786822767717530616954632567826417189344277788575857519149684752334955584372803037995323551641270253086811526634727565225131611583671417877166428480491032270565959209529953804926628272418928518737379326518444544329841931164328181273636462303352366073767830414539891643453110444690351924564229029141200913686904189590562335614303351499345247314931372686161791323239165056179948424320949197978881566955597994872177176242289888230221238219591189660319331123067059560659914605361111916043956658292837105171985741224542929937718575366042169861477924301352483438235965652723593040238643500662645003260130511598870976533882781976987807861764491969263686171561848822822818706371078624725480666386629362181998190682418782070945158059987803668370919229954651740119736798177242161353598112424596921339581092262278942308129600374332448694806362716128730146059081223207961866802851481056641189073243596420729797477105042155765057250249690278124764411573216365309617259601274717850845607159671801632528068769620802401684775142527218879580323813860444159424758762452186033312941859189298375759547885224652672243244566764664141650312660094474665442862497859806272801339182550179885739254748935804175195935028182908092424960439063694390287238717238279577686751823283703030499556086433005144408760121549649265711113200764827880980614525680532727706125494848753322829424734045635356853966150887525206757040639192303239728026272019533501502976905035777893270384766008762530973729664733897224972253377446981350527448316535705895674766977261908157522965502547625236793733563812037521833181716053780631615275246034327398827108807269060120403190568041862051353001658035426979733801668158140656535489141212784175348681174569245727211368738784486545532513356582080879465318745208135911446057809464573641167403789581875809050324340562291771362310391269505722030373954753122635534087633609014371927204506987420861972516248747311839532507661372192916066343114146802039272587936235676826793812543646960553429608445795978457291857711502166459298984491126365611170921432273679030471200053389709377199861053137065279802544043587440167037930608147218990988943645965779052325314307510564980944003976090307567878805259273169327683064700435800900616251214563441515450979545359001608846626819341987984452920361979994624658671186358856512846156418607448260241114571740892089416948660849494206023000777068349789392011205254868554181376667838019904097689624067119164084026519354878623017893939228554538580394634086495725308493175073324463706410151876877657130910963468349722331299843271717477827035907221900610588904131104586113712085371988982883972324713912386670926352734847588322931180684067321)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3060328028448395935792596395047,565752769705540009909256659817469406233184547139101807,2416730996874232696703294219378,1393960088856733132930042154643655560012917,10036511480822913153745820585585537986419631233,18905345141923230134660942256678019,37783021606457233384582,1361288994354340428671622123066641222116487,2476148492572659843178085295408,18733851126858597329661886386405258332124095813,4449820340137076039,30992779772592809460152083490481481,715446347325415159151181877218882504099929808429786446,37782823377703542728016,37783453952021460952402,252563461612305571216774341843488744787,18733851126858597686216423732351835461863220607,1257207467736356327042959987210791759505343931596285349,111412487590,697449778460869548519114238869490995532906252169815471,84373565662815443605207183674554741000963551042063481820816861,691188650884150442226800953762797251801706238538537808150722913791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 41718178720698156803732034571241147345753238825653572393659128854914115364837054813596254831965959273709977448296153723163212505244437504172577615432660643631582297404404934205862287785048895765334438262148087824259134039136489799008580897038084588300381790247138304913528386844740289964951340608793393883429971405429218983020308625531044136178798898444893083536190794752167225661613856236754141378814450416829073131835338200405193127426607075525234658256883725491314259177382728182262157926517090045359442793500892220017747567272908713748581559117467996853942374882995519103435802543379103541378493672994057555000275132999028939095397782178596487488551579713482509177338570712391580907315619754561698729242643135612624772214731046094854697855755303673354211303168886668345751586716864773058472320482389904848749901103551453598546264972515144143169359429861970704230124793033694182962559811428702285512215822850584760123128168393754216370396247681283520417735737047500009246574782717200035110468643409901111768879537840202250729810473791117527249969234828620988127712609362336793735582575204957754311058257825495399660584351593817597102311127715516781331448950263285643956453186585956093987054567046485527818488017372940086028299118987277774101320921090442967833290013761196688144275791299294078097532633271051912414407443262680655801326750898345048012557817603810359905091244911894319588805306902746166714880297245781554517917598877691292213254737498207826918509348893562793329688349001413947861878388773758923957379655340420531579649853946794216317460348838713743136042719819128737565297353381205270716821155624776098925969451875286198533109859226803758790012012085956610345706346154532709798153609861420756107586926131063007665486801535653500593587973182319436619443565348696260923240844192796245442658556389455768965719524831958272074144670950148822954643273365630327890057088282240639285647757972542304100418501775688953463848206615238432347743141212140870784311096336508994122597644063726293691664857750174094465697705662112990462206171284344836499243558077984886727084917707644875893888449400739988008589513652753479373835888319293804040553925604970000984128303075600262490781395365826780959134442100732820100410338774212468821781433307598227189670448947156935821810013964340952689167220948431735971385398232523861579612435765981738396450848476358450469757881449132243658176890501796248601672587760791289177821320230024105156053739078875363832042786839532518801032220459987719046093213406844278439268098808381789736518390691512887169248445050781716338856801497596019137418639942677915679409143748890135545673704940186777934150262066921677314217997429021642911941431183387986862298321189546458558368063488105626803639072744273161520900044311466880099929247245859657753202399401983069730399453043718510115699838355021666719264)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [691532202716999668797303457309756232508938,298640689741153552856917515,19797969284462345914264404980540940,2286847061384106119343491990527984024823310,111411963407,162184964378315544961065912872419468817,2286847059193199810010194222951356158584413,59179172812219939563170,2286847059193199810010194222966749321373510,18214418224765179588294846583113398768975256203052187952316362459506482764506121152352,35420937537307482040165,84370402499228356252000999937235663882845499246099495354509311]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 391097770926149659405708719993232288397822501438092385111589507819886745156596291234827201594230596872426749711248060478363042952802618147141717835247025240501678940942484961182807897375309831818268754283600772807856931851275022813513246101208677413420638506622191718614932262538999577182079305332611807896214291374373661629377152212841601613129896368271077231433286914241693159323801017415529068524277522381043277521992252358441393410884764256281621657633314625402399118745131003699694229892106615608344936375960050395783153613003434712462126198144207272732308667935582732388168663940465760855047450767303605410461886526305188098723819747039430942827892698352055417594339151883141973363134119170039045224299078406303372678236940395138990134904707670762476007289891048163958444806975250030986734567952171034128172557482383800331540183906783478286362393902482068686635631345429613152771211442513608030650565694729487232770348171161659611176533655335628668583576698186270358093011693995421223579720370148491044980568303112136713045412335043705028622070139713964904466112669230735872031074129730471333234656961162798912874093954817953932859832542072097672004518675580747100849333727330538098655966837729268898093728811901836892037534811411550639938945786307628641706795339296244993142671248879731844992775852589662904789655230333037905451686126030128507458517243039685289959325094739071556885739789962733644909177239224951962034463770948595970814528218712028352502531542351886777272773259781704896939950515651462729293191803007464180430249948233938257361089882112511639255360906417494273295765005015078638086751821723319770375408447952035701338805994707372799620367899278537927578579503953313495087169239186389902008575206472042943616267653504213129676166184423352625336719235741211492147250695264816060103090825005853413686341594023271347586842246527793335566509841091645409533023085990991425298362921071870323895374628634255925046740753623035849310641645065159818980750896540793892457776078546537641668618724094180683819931976263009734240026849797465316348998182330866061294461978044979221551874705932970637843564581721824517238906996040594880290379435947338336171204089701602762723897966687778613481026603699350987726234865349107123173050153457980208688639496520027219237341489569351800125723522409959462012917008624527068001571728133610285505933585124048156482502622976336451345385123428298383299629207527840013299335949258748683280267526338299507990501825131689195851703707516522694291314956029470479775775949649058648127006184762452339297305262839857797696672642280472462261578092200858891107689361870800591587029835585044448050948002402421057281273715344867607313772837542040714026839469601583072096220520980355810736280756834882766492450152619754380517407234430807520280567043721316)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2286864342078218068981299875281868715599876,302266285995750819978618888,2286847059193199810010194222955754205096195,37044467094022867790088,3535696996449567440354935974298,2286847059193566268067706878620294437546438,245926083634334606700182138581025040839,2535596211563899018412259289545,2286847059193199808801268403347722100156881,642530211029607760399231307950915949734355,2286847059193199811219710374537082453240291,28188912916191250196964,6277832144222170407515916150236516734784261920875292535276,35205487527901860102521631942862693631079652639596849078212368213557937870977463396891691616649203456395282226147129268251135]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3376109924567558129144098844204061324240543275304969848363455243423909226813171706763638286286884339378778700102554583046123164534881749571240898238536586347321098675984276856751613215573819050279815459982425434456475155301225454144021554602983970104817934063241999846030446909050111145448257421085417796224288603292693005375618903575053298243430239036214448447419504288580992679910559668871534942895033547526839297661179184430542127400657933360189179085606492671541351810233017440483369504103663886136467139574185901413149381053535672803884259598490923656901895501533190654343606062215735443304207624044396302709357943706808812573477848064817152663194952725687476875622608034216312938964332922407558056401829898067939641071580637784297114751863162989824679268380232092618422265312903358388789648662453357481101080011232804773272729756044120364505261262235001625299019790698931925336111993338418843307072952563339609439866387352944982510596501205970011630757317123572915014339826578460733494956156370366595408535282017371657187554648844039116380859748459094412881226969570945506256025769525491416877811668136385198754904908938301586410359405418537709478225181996505663755007735491704196294701923427772062053953486495084363363156539145065648813816735200180797825500894744302852447739474855763639956342847721330614792198271821991908263113385097538632098070891991821638138084732469254662169249564647782231258538839577939358703697240973081030827116622447505727703210901172596998137248362468122491162027777466889935901206342417103595268273788520629085256026836367375089931966085713715598036760879702779702081763644161199791956329157975650715731792378971855860442061492282602014377555458011714370717966834915226084165957805866224889733959973737119828743017624058116514851438777744018882766678616503927348918229526293204796596783342375775225472506987052450196021124720989719503287184827780930671462047256210288760408314055167730517574410375164433187397391188653204208618460424993610757518281551885735145061831749325730558021180936905511580356173491800851666700134836201265519093679140300242234122898074720611809409230035000480532963592143949363665141502596912055135802099825807897924678081776946859413974544045822061242620522011481708996220306346034980567216373488094719945694245954380413838035769370988395669354202788604645337113732894888051840886863169654038735328431566999667771011528600516651918558009175565059246780091317176032429712339678743044163495173123284607934574586573517272462679021315840574904328113119003700631850366317733513760483326511875706393374551657793423295655972713448097010627606407004500854386935975219211848837642673140619529106648359022068733937798093372547947083501843765061280633600585101743837350273995860364178339091268501309019567107310956418669307620873306155419497024091169)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [206050379555915471951253491933743196740,25151356629111296455087628258945606,56964734724688343870023,295010370146974804017293947,24989760928043004819142582556338830,1677037126293210466808999111459748797360808,62274366764756953194488929084539418653168026724338221032811180,18256040587565225511601731474959066,4053730069639178972,2436553755899925141927996173021,151275991046068854665759192102710455578249300683491,2535569613867810075644411980517,24989077562165678022353925388413670,15879459189946868638652610821632872143796185832,37782931477288739351274,162184639800244037890757035745642687216,82219102056373074034320654289113336563611508550391,3060342538067312797524101573368,5983536130424475911252144935887489883488452439879948577544,297429992853818712708557577,17039108837282380971061574783131665621480352523,3426765531270368714531502271245,3585227905355520340315737500434,18256040587564635179760376727087891,309521316905196859664509716,131780146290430573385034521,2228553225847193146053565885211,309516889110017669915683612,139588660771799726965479656218137543690561457302302,20771623972172090369774738234682146,2377126584661699606363179264804,11419321042599555271850398677888017751591365417,2436535615961342428727782091562,3169280052597579701017019165483,16949791493028243021991214556049312854412503854,673529017036117949212531156882022876447646861996370810,279156135155419898682885036980023733116,10036369923358274043345017460385458745192000432,10883961590397888034077320201830322174925089716,673529384240340836049570881827842064724637860498189311]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 94782603699915049273537300530538935442595390868796900876868878099541009822653960206822141717187985471714022449312382147265764890323865572972766025344081428936458543519618227921519753094701625809238459713553503776343973761952500479969390197227780738373896539008519280725270928225959652524026183897968993197358896176307675464544637694121070811248120359979689005727226101705335397089597900084561293445641789895930555858251526883800693072150618898913319861887943688969794792823427498990610557496084747332541757219761270230274951959342695825727613985479762166794438004217786575563555971830270037957586381930252171614797855095731721801816283190447807509419585580162968320323305815447813141305428109532155961803268678326265157456415243054186282387708117651055366244239618680427832735169855761333614871592831259099209811829026477282386651055760587042873203548927053381156624423545611050076754506157951410536143123964900694289131827497544610716133040606232516204800780365708111548657047474756874982611756285701270792919347124496485133705854897031256345026227733897107048112565384329939991455726218838701053977969860565192526256149264689041225746691139460782927226970969308695245587658422962113445445974556235237813642740456028355286226642629778020709602460018978646973179224751572349519855533883797589882183585254017624285899305957903675560743664530034605570254021569713043364942459761614534855568963715148598602199840280107542828888365029127341850959431881244320181115825462092356696479895229962971937037345500950966665024823576121156112577394693319662822446607604660269321285834435573889741944011148439518650527453620864017504483556137536398824917282684911197811396204120375335258926663390452711502211703289683478379172597603229979240951857955229190114210569021832478830945626241998932659762063995914335404864825788028203043411745706213770210639129508977885816189003827182327410836369427717165810749781942084155112078793216500369475277454673200795444139881736517984986226051465694043468202786039093213579006763255697764789270846957184437438141584003112507025682583420567458037776549625765092351639466906907921733968373569831403679833109261807219378770871269920800189812922492143522180572241937545540855532557803128977462352081824335950873025158433318210732709144465636594066326782941191966371852176911864726178900401711954597498944385280430723899831847393519612542980352836694589440931327956773817771847056271053597414500649108262487558448417765383973146036203909948694321508848086359893079223836950799107758618949788197350462397035124760708017408500851058979841155369738386877409799518435014225408005388895484318249912244693073595680836338523168583216442024334585105925285160946686396166501660320863503052983163730072613121490010772972562401706980744592236439651477552700901495461992892162811672729334537255076096390156548092513479892901441838041298514091027533306884154028137020579126963441833890523391749373)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3050435385071477768792365116428,2436488464164001574220035992768,297422908222984191496268995,228503066512940064370994372,24990355139255811107475573187587290,18256040587564635179619632527748356,149553484493329491391570187638908267924,4159629664846835795676852825493,105504419222,108810112707629286022524313,1225162751329882342923709007922790463843742,37782246776193080765855,149553484493329491391642258427085729218,2535598628971771433844167388632,149556081047836941910131146157919710711,4179298594012433464781667897883472589853952776025741807815952924814847]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 276344772830896315833377354099657289251759417505967244286473556438172935670891304866845809135226354707523366279211902894399162169853097995203319243946926382205341758005886875076101645033171797642789844988232565522661905025267577698526440027684537707295842359488379296291359731556951914303960032604238139842029435168016387175800972813309860531588439616790807977982280106678792537120947410792651355924239701377262670284069176817858908831235520461538859299332715526569407231666539350315537823402781797785707111779197986274009378304839548103002324278575791790847104230866009136595344759268191853392685630194927137224480507799196713024694213471897441536128735281925593885910378754011324334544138980787880147436626976663509328158266458813756225513621652260186608748228878794158578981713954850142991924390794052114607777051199404161724516166185616905872568180926157868838847804402209639545877785415255149177885214198829227977740042233030117529229535244875374318488106649272443966442715807671775498419475175415748530787334287452892645082952251769286140800145057234588389934754445716692524293142595013016508781028675769321600138020440744015167464125604847389781476024222104101042225338389221100130635500425275409434465964670362528180162818115212083412243192927150557111959927856036319977940371801427694354737603579616134819873662200014579320606519530756360082932410205650931767497783587224266995146336017714183123920333954575839004614690609061820768187920948028167864919282346662117887497353309381852628445695620807099485255763401799494914587359861928360997964884491505732898116118940469953989813877346969956606643743803232746168688317635872980577904366031615965263800198794042770592608796226243516872404378816398815961413287324369616120961363614875215516507529335110442800292163673919613249234727440457014822887567139359118840126065798075262711488489600408398428546238006280396368252455900503479880167059579159859461518300756743026460589002462204435196923834086919967140495554515252725281023870979113861550797273990020544241978952300391942980549433210075491163256831562786558789759470759694382254436295856508005585054848069805544671437783333667135129089277156994364661585094267093919525822746226557806605961500943553895848848768329460763293635936395213783652461352623723980089806125597677115340260411891562981936540776233539295146224889133631480276265566588211291464373363557258033001151415466237925035216139981572442731897305194643673510217983492545329530124570951742467881382897697128626952693686097857932162790190582515165719986022795582808047925653450467324207857933242385026568368067075606406330132864639187038765005767213162720371220204518203696172526757475625781304550820910417463619572088069305530194719760217772082232282680149914615776265080326877265433190597024061356448374227331090498617681162193995952762132000)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2228520579536698630324662185514,37782354875779350998571,20284776813419309636325190402911788,2535592586410618467304263200301,51428147967219732758791346551342403235722800889390481514835507,37782354875778276863543,19959772941321579456357981559205440,24647570445781389553219,2297877869818151944528931204682,5885477369723364109201730831178931092071135159184006196817,51428049965327523016946922857903183583986010123351796065644124,278488599856680526508714047645670059628,3060342538067204693540858637933,229723062540966451398520431,154208054524477538946209958010460843638,3763624253738522702411986775671,114094812792,2535598631481681683525235715708,437658513026685,37782354875778008723071,295012731240249820347248256,27893440831004905188994,295012141214585055775698566,102285815432,3585227905798224174878352125579,285340734387447644272864910,19960188939955419134294693774044825,85080734143406171230948717427214659229,1753102026095107265602266082980,696982703574227486886285674729599640448678,20284826350367532187106053782122153,2416739460830619558569950981807,152334099139434881005498034,2337511298315580491887725391539,1306815233756139949039274246347566351265462,3773388746107648353987053825719,10385831797360127242582434807983806,20284747107692889311801239791906497,11463889841957770744507183681332880453636337349,1290483673498744676332096255280615133163208,1306815233268956040368530130068695992381129,159523911921359056191145363535528079050,9679612445360491423234600108518720397804089035,1214253110039458856252969698531704667254476,1214253110039458847790193326926565242449613,1214253110282847763034012903564797509676753,748369230270888395397592075627531808822201390314958546,3773383906862090605970598866645,446454606180054,27156814204506832842455,17710423676590830137048,37783183533708445101785,37782246789375407632090,37782246776188785274587,36306507351438231449308,36159041238945516760797,37044484954483575238366,27155156642330121088735,430393384069454642135084768,87699911743896972919691638030785102019207405383394,229718634817915230876282597,253896560878414829542321894,411053227052551430178746087,3050507925786499598516259303144,2436546495259548175028030582509,459410703171490512589696750,3070233963514562548954544516847,222468621837166408423976688,87700625454841651610844196215841539115555528519410,297428516465756881175817971,309508622806799680625979124,295012730969827117337161464,295013469380017607924788985,93544535472772432855885497754114064795148630109946,437649890538265012311764732,309512165698624911875780349,430396040454651061793337086,10304632766596391023352523902889727,87699911711215905474733327933452957846942809501441,2535598632220398332131711659779,3585227903141820966272092253956,2357323171399789150555843473157,2198847497360905413836845952774,25152634223134212488351133442289415,3585360887933835934052590137096,2248328834404449144540293803785,3050406367162404153156858851082,19959713450073435832349775533223691,3585225485732975656774856519436,9898984574523357614873580756512525,9412097807730112050459514830991118,24341238808618049698204561414696719,164169394204802504441398064566162829072,19797929663115727281586552215056145,85080896363007257033593075514093842194,1677037126293210466808556335538989540618003,158196469005401442247471547499281198868,51428049887505117341904411617132665617143827535748701262589717,664309613363294855772438741512761229225750,1301387333263741813861299973896151413698327,1197933514943941007889684777921760006647576,112546599326177628046681643148717228979767884721945,892004876333145468510733612185267472846721456490786587,27892576034318233513757,17039108837282381347396556389648739557519077150,152342363983341443143708454,870825558224679,60212190480347674455848,4139818997736120915357194596137,4199240119621819168552352558890,4238854200878951337349124534059,4278468282136083506145896509228,111410458413,116242296622,104432119599,855432395435824,57407456582457373110065,105503960882,105506582323,105507106612,881820674502454,890616767524664,59768639823892195716922,899412860546876,60358935634250901368638,31878135707108065423168,26270433493932590247745,418307077136165380696125250,280504144097781209816543046,372364058473490014717521736,459410555597559907776638794,3387146614605033941398268456779,1267801729533547841065360961357,9412127572699358420772087777079119,9898984574523357614873576461021009,84416120105830715738492218073565245266,10385831779219156290539107523145556,8430345994657938842356272912676821293605728086,156867727460613916614762632059565125464,112547045395534749731721897214070861298347358695257,14005510510237585736382369552925543930707357531,10142353739550932664294767337058142,430396040382586855653420896,3595107238298109137855052164961,84416119996945185902975598298391818083,6130610800998128108927328866100416480200382892324514836325,2238449495706314171993752940390,227315593668648752344145008899427970921,3387244541138215607317457219435,297431763182829821968068461,679661683318206588826311276845653624987185208186760906969335869299,3367435082362934448275235417972,3525804364732721114722126147451,76334853972651713367701432616265335026983682393712828751949698,19960268175372817058301346541940647,87698528814538523644651846128037493559333160366001,8430487558105158787426669964703283577434714071,87700223976093863610807463587648712113086807060440,506864421150758718216656675164901616733735633230872530733796995042,245441459721550810063744995,295012140457883555179671525,34678525879612251490967925424214815972610653761657224367588432032551448559,69062554075997460786955842142635823144804052414463]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3805853789174289018077304454582663975138135023822613386805630021787044217059147290286616420786042039675453306185756851335795331926356855185409065533792229687177781386320067045761707813690510511277296384832024032242319603735307437345317862578072718015630112627435714772492486093880775237933274331614861876504451233826126284379890999695796225397345261807103574009371145322424293772225662440408659576738966139970996593418517279998681306303918408421927669902037967661975409345801524568635962114946085168447406656131067646180174997307444150121791999593612741540712273253396132931230649657206445056841322949026053975186884882303600198974011254234499805278804753354125717003219763749890055598158437513353345354788202884452430824743965019360406979657639191222163319951918736470320094901866923268485017155900860631507846255506945608464100604446820354924406138450222316470606971503827841951626221785001182610361858621189591665834507059608548083252909100813175836344076102915342528171111785498533803258548064770438437712606754900355396519934636290233055668368984574866737834715381489692607090178076344267126547880493527447394538513068150508343568761424947774345967380762139279348473990187805689744610590383502356804213719807974311270933918165691803220852873226647806344375196467748814177633213411909836764633088124395399765178526222658140256924672766876056743272916104713470234392297974289190342668479289888260026376538475478251462858090401356397431627933498307305728481234711240876053794512496544027451259189584388658640966571861957885333721729764636922448808222140689871926108452246061290436378931375121925322042721616359663445109915424532888589519810184857462885189698970945526578699484072854776288267335597624288079330783818932592211919856748154045021583279310238878386120252513786923916405306588042045888843806801457110562929782639096094777589020511314788786778588845386413621216736233969968104772194169041946110601127819392229094327105195756671489519615045393086149645567469968101639936692259767680064943512436210465900604520009741522997401939897882636087553287856608486079084112262353797572642989011861901239209992655332015276707141643434998401398209680616591296963346888094109224480838499210438763736358209334654602249397505167817664186067769350667011472820371492825139964514893540031506109366021591438640697728265302386720155416473676848255102687311255955215239426639888369044709657938550765348593649588870527456357099677473882561318037161347570549655101543690888808603908025700135308842139551352159390977531975639589712266385900482871435084994819189774607143561273402624179632181141695802763871259722578365817450937094338720063035740398345781457405982979352324185188702899097615534375593563813020421772682965197596334103010298000531612679665345242552256096502582881333171472892577234984164447097591616595219780973296142564162496972110042774947632899559692349141680630947019720665187409259218358627422788532880555048275478090284887655462737810796991184484525182558085442488798963654260355243450287553427049480114570634802468676099416970450149232018682122904360884586673223673527523848084851717740556430788802932785756090674448764687189738299034759926409607615721371636685835289150142799903721938052656156486322163927606130491879988683896739817371509182159829032755923226470174613596064964111605404257639018308950047219976559933953151053613283412176117955057908650025945849555415836526058014892443000054425760794755044879263358443816668019602256649287001)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [204716446001413469215078411890693386325,2535598631481681683530337071191,10393323417959623672227996483209697250608296027,125624053976725012184704208328089972960,1393958754273884029657934688505244083859689,24989800464745925585923248090657003,4634709547151882213628207268214770403318410239475633139961,10705648178968197852608640868375767912272507130,730417606373144094100350027452488512285289712356045053,290174814460421702314504446,3050512753224771981293225029892,6130640734379251539568265467279589794542347039032931660037,74910389400766879716726325126724332780122023014663,1029136178552905176241060478372103037268232,1306839160590310100989051625450216899883295,8430487558105158787450849809261149468016554409,19473480343430064101025996044284330,16993864823983665632807777941743603342758195635,87700625454862257971371338399758245304609660613047,8430487558105158787470195574052220100223480292,11419010653898424307107334001910568161481896446,89162305411035817955653085036009815731138961748479]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 426818119516420567364881087715297923735582586614942402606271786639684611265939688267253764650235126246727675782691598167132395503944477042981369108373041557529531261734787356880518321728048630073372334541927781471463380815732072508165268038459527940498411204167146809610652483792225098819070855199547430925642580666601750443893153054230542785662687974738937619188501033858223300577681159368635377193496437251277994225124080854586415120284686735493107170208187964357838352021247454345066973561040019066000378487651535043384791957257723996813797181621684678067054579143762336204402070648313876282107736949598841388994055525016500317556118433276206897789756556713796295458806369309155664477369314918396332374309930298401156201924217476488581498512294511343455034599982896715820544417615712401639689892941010735755486908097679123193561289307533297810034394317157202323262876415434478870969628481033295675061661033992596129037480271933137344715674515362268257584693344643886555695828363316416336624667130620479875515387625127411733057361542425281194432247143601915076384499554979144537017317793985613484056778730967676583896200228663782539964159256448262222675183736913260545611979182701631871518224164209793837859159533022612469751782534686508601992575851575625986288189950436463197525941354684227688334774593723154065004121247473885810139285223923452775372405187122241181805093777094160475721250148959678533341031127091456539110869905510091295982816245238608907081411348779271784034366795654813123787970683110803612510374664427569148861185175501379821901486304291777241238778275710624171649224515147527796254128510177356448783162061325827150116581715070523717708739401737057244047122764996690069906162000361536675589819395587029679232508605731682998954281968382122924684925860070551479860807857016129957673033255754388824020041598435516292674090402201474772328080214249831426778642513514219315973595411826096210692506321499032239581907584445275976692026033412428991781164815743918023049808197524387828719859448687766163465515961413735070162934663030771450454998958583164631601902525241009608048640846664167654288909808084589111200892245048672928805960592957917736724632284632644795540961068957950293466277974663446515477791111309749808598567741146411066943867167614466088135785657547293325610515280764161542318939926899978996630269448286965416164500036132531632521031906845946668060922193707931067281332307759260592924400374535983986253105137892781351029719808086816629453309924341948537613051114929676103582930488950443111061213155272448767074244691629087217415017686654884324286084964576702340805986796631282560026008139003658921973579661712669240549647693012044252874939617935018020080196504002402326776032432396061040171033304456940002562922704400690989281436883160103487557373851675787206598110053820458)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1029112250745258641046246314607070419923606,1137483811412371160294651197654000941166769555173585580,2337504043875939576551383446327,1029112250745258641043294637370505008296924,1188545762906510394070421222370,1137473944625693762256071953907557108319364108426032106,25196810891110678761274447537461612881075758498362358181042950498691233065809555895295]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 9492628555914573192882834462719140520696748329842515487504474878614675875342726728337168795444352462795624269441713683101951521403819689238703560235161738021719442116881831268538688768367878311352139484782591558891953344107298925794557065551742856962317822168576927294513890317955046058762715865345615638382044443577757670173388338309662875146820833852091588565150602624648366489826290968311667826624692121764546757410214044861227678469851337151908009172092888996084317615239976340949371154359141289046551655233627118558157917364125794950513310251067581965002430076499938827550306034763473979605776477343068656562988457321683468609586850811260190070526263988569197310633551684162785597976150858522706126520323070256386015069242235408053089757936053786255475795509554299382061325429995270500494966801145579972771024874328762882391657199502784872484277776953053685411489412366363045195143837293753865316929042454119021205778817403429478200033368168422593347849953717252226715933744379813579943518188139498017175338918928698180017702427829229508469788492505725124301421982297421114619489670097880215009322420194832569325448106664018571182618299078030691732388230041885798167515464706333275963539265674994322894243835487765100700926292495711806355717203021672533139415338305297617116224536513223408252423685284535430856531616458458893613196394342864165637739556161868943195355840679162113709024902293295623417750949368641052260310911806799546983308090416574247684567021732405661785939312369955678246092952171790418583174778410568904240803666133771355814965230925830938240471589193153244356454980034588084114553189680086231526520505857078215937505151930940941033510820816009643354600439058549033999013661495351446135626964752487462254468762876318438847409421391120970067924447828403914064607684428558798194644502206876926812979658868111657239417467861347067143042927124436940986711696278601420415284387660155154219906358881792647640723099005001448586335291459795272463239527421875734317826105213123296840454706336651708585859898944742403592407232607025183904198852622984655294322631840525310721528787821360912128550161768405265793504298043294501686332089407538542969342111371138881235631462509665884701057662234221735282955847210578632859050768658804577670245967918781802299512016407166945267355022955214949592813933893026278173703612373424619108052309696252103980677218823656156437818258603140779176553438144155695017554103456593436812709324919158559581033137626364097556904305489713320932137281898403684918331945889768437415991902883901000501702008048495374260312408982676970623817857951976757713951943020518792217910189617947737370369224397528359349892688982609636868272638543906995725723775167791448430660913077881208950913104400331318806605339933957067273448)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2436562212181799795644039443485,139213472980127156596399954022987095874661098599533,163510459935291870470231136093296440595,1268653756363447743518648194917413432734997,15334967526455689963948745673192760,628631686737399729835124766631366516008105490646971711,2337504041660600870256363582810,89162305503596610253432085991733237331650807739830,1029112250745258641046541462512253262509529,295009779274642124652557787,76335246372340351838296467708740422705341918633513790907233764,8430487558105158787470192622411038723599644156,46773717464515146484861943374184734436241611896319]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 210934076622003304807321699027048943040332493013499039557585035867694550238151865502619374056429301378084883464121752136109737575653256228262750495931059240820474294019657057121534561148129362180947844382375427492345230267546811533540688129045838329416346475604038042643269816553488937100831500673735821998743313472680655984599366673617616629293586995918236870778373266654602389851361073766719163620623595585346779762344498644045570295437705957772474609210396068623185975484659288531733018084182320088131028017451015332697300987283413205865618839574696955048808115663875467434964945560678059628217284220915701880150906635629087092736136631615067325919524346271191560492187590971940904058543665368380565346787334742198663879898535001783060333428887390191362336824988560775804093232310686241614841736514318423291677130196749088342593995030853778777173118770790017100571703026909217679344666500163706924220679026156980406545036248165734306546601637545192450366658109588579968878420916006904489177774061618282704721669274598817586983380728548249883854033135321967884740646429193325066244823046544059342038529114087174120725534265190308930059254653841954171795642359780041286745574961479080486746392137827918673060071557274498477554678613043113519375981771658175593150268412720171897586602809545747110307906580344338842056914530868203607108775552778410052410047187243506379411956013289203448689044866503220225919791740977369097226998582998086585086141369436528078485647833987888348537129622879185998545368594897312290039993655916885545914306026141089277710168699626637694408087501384337528208520416522757843646833594043852406534632834146413879523430455286887371641006408833996698356549501789299315076328361158411296940680570997436750532540719605992028058317063442661452164808878653585105196046481508762661084885917172139640931117252492238715892917869999101828582726718291680090686957747815954854403605935410316120289373516647271570316855034761382812086217735942633233437830038652020920355153443428966114823871618254611624322185768253626834338746939375360043747920181661843514129649394760311442915941036994212476501621468531465625662193145820227161694632278114012828326736433548703855595514163177043362257809967467735285894449675792870351897897811555165853089340206237642513405039458917246022611994773409374484340704963211333854039038900232190275623940896629710442796756546673332842729988852880456818617583085746572213275161930354918164075093895078332906062502533851132132281783104028727719675485364301917613015032570359655835804397275160124700788103342435352553079495937181320449931133525224909771112076541769433949305598369584680309889025267084783496626127695624531398216590796987896725993828387582768117649267434597440320096363685038907111796994365184281798809789324071805)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [5709682307679747054018793969006671023045817857,125625271198602225905649627633766250049,411417321090297259382406265574751360770338571127972699981739079244,691536855907529785649943256433321458447951,609854464553411635652247140419164908435024,10385831804613682916967308915259069,33507749037381269220240975587784382,6302358069418670335692160406586436883727876897568539424486,125624054046052080205480302413391738741,3109912123005168592740819744630,89161680843127064029416092280107047617271320950655,6130640734378894727645088977309325223197558617838512387968,1328616566241822338057961669322324466087813,626962950462483793748347767637995939354416188065932537937934563223,8430487558770340712660359411778387716510463993,3060896967829254976704670568811386236179306306288993374807543406610463489148925951]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 7072996477402362923525820239825592438226248986592801705070303177082205392997899110122981604727490170567572625954101121773191394577419218603800439622102627053443026819283228355988074134346622433030569029845435815852889187896628163442877646116451853193571127899645707016096243682989022915160683100750956117266498453302825406522442339179430341559605195517123462873553884943602898046707733705504548446759660161290898745280962589352517453116680905094932003018062205876647739493427466710524086452466816646778983652866924498363551845201022981743494778408915769594411376985357994620823053600993067391381418728823964919859804194606100094154710921449240001794927577202485817327391246588095635894890420276074583512116919436625253670055312218141667102934928324986016358695992718139397381693631711512467310573764405642847642317653383829414430482056268539525038654217175054509270752658924978888204191892867202930135422233643742398980475983935491303254810116753918763314844514826344338634434187953379300725281227001015564931980235809532837116497738207349264270986095568984799883989453889912876254754037036830847213829808028468590307454141913254979594853661507153582234841362378375288521907998163984884060598117915511417477089108631904615742692741403348375299333191334509679374631457668352693541909370866329946442953699446340107806599910857082257983179597956814409642649329536904968492777508198692489974672606760062464146908706660726661339885907926890304929163367227816676869676777635705737397460459652226435135756012844953125745945693359327086487977031752716076339525996765079859002515098972874069674224824496563740625700264177982877620537967151634205122672993914921508660089627985273537640244502659765784428095407041111336006660706533035004188014070558491636187790970539246995412027177874664913749493555988072947774631944644221722274635894830284924935110873629169086070433858357677336917988390244481879783332225856531128749013705203446431067495006474379089039261350156148326866284784426827051575508349937601273613654741428425524440891259635011500952413767027663408767991258634563538766959079030044948233626900746220756028411666906559746080187287608045586839760594463293282909283015006723440617900441513547213173078976667111772563432652431719263391786219075921701110314381967396057485274271681230578294541484472776696262949565181549955253098630653617015126938348576805118717375601439782783347212131539479623667135008663748344589238114221439517258863711853699900416935822136389901307185239327498771407872793543464739855757243684038675398016477603679898452964703231411298577125110832389302443934001432683757594442292708298721691685323103203044515376262884739530296976336682493980736946956285996723806311795504420103670158863705084491345562754048967239840091463962973691224702583734131735895510354740)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [295012731618618142563153982,2436495720376169118737812437287,15334967534918466821958044727785869,309521316328595360207092131,15334967526455690324260911829629352,33507749037381269130138197520103849,513811922008060474848065982,15334967526455689963948749162953186,15334967530082763543499528028961257,1897360148969548424888796333928332374242233504935784649899078932387641465716357631]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 475068714094797519417636878185346936006542114664551127218812254357240820672817465289122212370727529575973341079839298681626871231433331978198359026268996378598589146029712398475919012299699421517113613230525560320688616537882344467302920778380837239570401006795159773358033384065658665085660029858401267528945308601554602832938533974563223253405993575479743298930068720821292386756829535577449804378087350457868318248201744338580107468975040648106813632872445533464069821392381774053064001865581637841273358491340274361307921358507238109649093660334646449910943207140660039285731244084345647837487677276416039672814980883414005542165371931491400669485554299626397720737665324268449108277192444645501656213027263713126813257191049589788276355986964561366717459864674519373003967572720778203832623256547534384511132449190272562996529354882016767382349417796089568962761405688392529661458360914958997236780356744197889728816172978456256256156522892277259826217873299271274355183651394567670520689580109244082094696586471002407798009718510943518545631547320681219161604100056953440273150239138575231483498308988266013775186094892880631365883653099984901182258216118347344397603777502469066549331775407282221646250219869084753709405850315627693960289047482685853852542402520705237193692517486629843241644634841293203113801390052109131847321242305383170078966114015905994191993673651695911253976110486046967315168492360298365706644017132484479300943163582078004014145654255097722296569286590848429565377439606797616124470492793020087680377103768475104291385450695966637287958478410715470594652913944557420901776554395701822983910007517142179888145730267031722512201444909466814750242998021531716942145355918086081405131020224230814595056068852958755111506541968723744388311446003439343379414205148118113390274524928388458551385945524122659399115403656401740115333473203503643460262022054693187462571464489906136472282659489893323187641767898036699638570802097094384927316142023552772909978435499135186831648922423590200681003443485787209034963462246813299905540489210995259525144108287915261053863372871990992602741769501189442526051160886807297806984010838409778188044964923345636060987346661044855154536228236456076798411897111722211114533048747457891087202118732474090249685586905185430014553879744943543114587758335337449376224641441145187173393007319739932571455660285977295054555922670488973485565458508291361759595137824333932679596607027726656908667786985695203062658015079904819712528723915319546185159459209520993981302514834761279837493337312056198609326747039953329459356326349419852074307170710536347461652402224596877399989765078643898152601237386153143944255469816874760158401503139922887266103849498767707544585410995834479007437142821615192)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1871944278131798091302337133095,4089547767405492777,31879288672606024251947,8430574684348552430756165060512379977207790134,49419156778546251272634877723839576432299420482340745481435711,287759176592580082392251092,287759174430843465161390805,295009778626049006687664881,158196144160014687307482380196549180146,9367753207024456433863240366156254656185033630255634332429,1290483673498744676332096255177258624236303,2436561009454392650077930535697,1236316769308436282066324239708411671928020486096403222,33588878675793662202545141379054360,4634709546421042132098244606017759203996229303580394142493,2535598632219443346883050486558,766337663667667198340346200748674123444694260214807360,33507749037381269130146993613126465,565753134991468664179957760620579079659163308839025475,125624054046052080205318172826806401973,302263924812412622494972856,93546676371514140944533919859190292996735468714947,2436553755899456908317124443077,2535598631777676265433460456397,93547256501254074684433936629071124027123860126675,170161468306607294717747093108501068757,20771663611648464424212892707142617,83086161834400034854338091946545167322,1611739474701883421101460301639597820165086,1361287665045284356579710550381028131126241,35422054438827807980514,2436561009454086264556117310435,158196469005401442246895086746977778660,124238523200061996398178363592808294515416804965350,1029112250664168619135766675409881782959088,2476177510334501896353759443953,69062554081445301890117887846568184049304744115192,709452729110399874470028710563390415773926123778227199]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 15999269295639553753677537399848487961606013564885091304477622237225295727643689477305406600079591254101786878841180006401511361266476250235315137538722655776479225621351189840244751265949185070651092275462010447223148286270956395013180988763748436968794683406537443367089372938722845677662863040365360107530291284185573783944293316049889854069533074826019058714658757211568818229650273849532343164072104340051219751716588814197182733461021041582133096321923569599114044724200034004564969588510643534479599579552652331809313442841448939410385791651314293974764598194445157817422321083564324881876648093428764348974765288156806974657399492470041627681358116420290823111415751203030105936331759028263857981044296592523343760219806182765758032500145404921153579435115480271587163748301987163131010691831335796074193087331508281741293463360716196201981709700093710545640781120554683107283610126881359525364879002138826189489942287427062677167999743553883692031779724110900418110066642135528696323709991553825773868668464458106085007034905563415142877873175546342963311967466409807093746166334196632164754797441194336906058007275289768890691713561463131863842932878939205488407361366209250515496551141246289480650149628237707528553297549590561788107981064225833566201541905637641951537137069780607351384418563062108844609950728563339003696056106678566910489088819589172509829932210192916596351215202504753726989532022057109337631002593051081564817597666095166758648658401365977603056487367613346417508593678196734993005433392935156117653416308201170565097800742385269094442896536862064736515749140042538732275391159230430587775115583283484901332306826492528085566564431425407547196417410060724405143857018050963282629892214813896066075621047932464088918610654630709467351711941017800869410569734190735851330703065070701387395435987212495885384611188687682174667072381777297015206144801655125102375292162494435281837103172669303687073657979793183654656341827815455867035819060160733350699395088422805797158745261230363739986527819314794569663917598971373637787882148806704779661828813949537274288804827358641499129899673373847513114523104826918106909625926521785535978396947777383883672310077342614200329688045264738320766629832123394762128071359622051755231903193707387428639553857799432717825082160542086163900609431971657740260719628309275916775228550768394344115175406961097725719832544972229804892016533621477691744211827124318306417895846331805211989597889358953963372825917383760032306118965155659782637405768015228046508140852232016959539132917157222767924848177998594728169917830991358936692438277879405897626767686952969434915411647717851855021505540101704268209870478842629346324718104662619742687452078443674749586618268988135519221262960713239832626983718061087553455306075988618512202674879710928245225848759241332185751714609611536291707099007213703191086894663024562983225849068533)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [851758362486524820070412663894,309521316022363785593568386,8430487556775930791687699913808754150019579103,93546988816088439773629200115394317752653633699047,4152233338067113631069150825482594659493667552899073666841556097580373,295009779743183609250069846,766332546627642774799100900392623813627429550247787899,166173459780896679909233674677873622397,10348574884368792137036792672481167082911579592,93544535276734562695827514569263418867747686071801,8430313318242710561358962089155931319749721599]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 553485710880316925747158968362843284266549809583458683661613848837361223693660426433253671291912565924135885906039835982853739730209006111449680714498224101455367006008324558292146856592417471038814728780587342962290939218739758934836802722335594840699238357930417130933426396695583375559321179348084974087629994324522633102482270797236356267413709959753719059935319104296941694069878964422543502349139635864041969461342327373957483829975881434526895797379731849189012129690586029115969469357091037662382239544970807745574228077892119486426482567653086807143516580284008242277805507433561909717134804094781554370621407684607150792968565001700988136575527193315866489523381780693534136448187834584585608003000065944154983673074960554120736548423334043168763445045265334298953747374136414874923770238863461476724556489377893411188715903870542242915434134643096202007021514437476250357578141294189379133631819724257223867714046000085951130328268489056756888227955271565032578773898641177469255843038403656192426786604044134274274445572070968023900583476922141955964093692306907845380965752665880492834380206401581729585825877915443786243622486553184155231798738597840280276167299611682844279209331035788721990377037878391226178896541661508325546751868835315224471758170328854835708046541415403606023080546620286129478533438969438166166880917912909015143164577036696414499259795252190639735613549191723725159693111241437674800963243417877976082788600272115434107775555326856391213139658591101630338962755979534681400685049556757202812378230072416227522481218949665388921174919434132645616392633390753700864158104876418594940001165765653290507380804208073826030514097963634747579280249552256411186407212664763755855435289253347018362716265851536804088370682706629687307824708566621770087972784031289408940171116135449499282226665282297597330405915439453705540477867215200238747244006072133897778619511092992586870798048567160770408120166370233424961036338510010476036431803360231249057672380854559783130147825230763278107088071809500308007933403703520939023813915008603519487800583519082505908849928191312497035714320744840056300673121422345998672054616434573786829676975004886800261090988043608574901319204333019829330294924885644179129610509923509203075292506327755537372767428553714438431515276373334005337875127440339924132293015125967845786275504843414994180461275021279437067136630044937035630477006057745079216881325935367412091440277794920008262164907660675878505475102978188205825002434026106571004004159721116940206317933177288797083488357074044888142367045654458328244211698826399800666632116903939431339045254295357119641782670670595895661540074949388070010393534895388494288974659358402194024225322034024018999977623867556629994293298152)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4233123050693929635614434763811135356737191235587940405622848422297231,15334967526455689801819162577616806,3585221858660368881321847898024,5811788851406485761699630132521090597612570985198219313068,138851086033994547407803442640607259719622628097967,152333951475410298781777841,766339122715825072370678869917872890177535555094331322,7356688043037541704118798936801615461393161723242722770877,5811788851406307317622428783706621806258332353777044963265,84775525452753797971427928575861178694454895067088,112909431971368361748028453405013498577557098741743,86237384125243743741404896008048042817809281859569,15178909143296325156805228270247140033689309648506842619334961007493632835132551217149,311030092728357108126727243238194507170662629519706069863343472639]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 7859915479491970596743871092357321147941566501661850611603123315586644427077759164042471425485424515622009611286551664518123715575245321233752992605397852979804140752179286117179544576601093222042607672826791114074530353691034256926128383092555198334339414311258467318545386963221462786021048754194242871397832163569769161536382253390415128667480170411008773107855773100904460992104971281275607118638995981602091811672232297093781644216627699425170509852368921821235160762464641049806288098156703896262611597854867667009936445801940590321733958228740283818574337630295335704465131060134233000803859709619679839275476171654519708864761691210059341816450500823567828865789936049458354763942565234250053655369696928416990388760766014610144415257869438044704775234918921976106201362762083948777512184965359276138898025266048837768192764834401168506117310856587828978687813132396758240404795571559412275823796614994384422838738596241951155988947548418213667513894558909544909964067622636895193979632150947294875113154976244155794291927841336931669133689838084333822593986204928665550179919203594855859105801854935676639252436542887913599695672923589696566731482832418587766473715004812004714206552620680154705624677000380432743527338806347636164664033789793139759870385813306725898589729274658885803535941555993345814134785190185894997615805991156580768763604911180760967667468884890055602558958555342717984301146645248815317957319030302312695148489107326414364212844985321422640246920128010749722636944733104133534124980222277230997229072006114175033055068882830335522695016258360385450107441690836254541215687070376843794555401857865392282820283582008661345221080192255772191519355395232713571977193233279502071417572906585478179355544251282290525294217694370336143586537298108788230349894487963692700572988588860959489000448346257338490284845677344233069324426251040792352323146976826621101108372588527124538169452769675646243029156810843706402904472745211725928886000346707307455911813836996303409986973986453424749767078409347818642375680468286139136926601803101049226249557143042331487104358420307753274356328909577441255542260807846930817214932224046559494970010348193674998348897610602627300014693677484165960719172205516627857419846135501821336181188321171556358662977400822867014078098244511889440488297163773348518387447887697623175766610850479031919767497522219078170308599285064974491537364756579205392604544912283815859611328434819738935352034112297424496386897537901176127395665638087769484980854859190711720701997273661905749510543588038814847383366790242805927545816545331770136571839159199693119108153728243486772580783248781778815227168277389711728445846687052950922435053231933308866286507630678878611122724902771888028041527484800134328987843793371051680654463919683511453695679808788)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [37967540625234726700473942809676353242800851389345090405023827,6130718565919401061961837442618893918949772691504314073230,2436561009452933268272908615824,1808422781159872284045461364234553892591933824870693094131062566607622903545086304,125624054016341519263279694161885675991,18760749381118282833705421540854535103686053192698412224886283074271704558758703940073,421299389471680885503064383730715091335073321245949757244373352943,124345805886381310701403128909901395200845163742150800742875346430021283087003334839517695]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 194812099918753384463148955224453484339686244513387103173404688918637079739291973283834820688626909127708741796008290538396814193843874840637465927003180167835045907438620699760355127507512810725753677837093148182468371886191074656922538557622653617449775547902861196082377884905447551321772567853179691361859974428634342513656652369055964853366109016939477389136650759491442327499737988205361708502311383493896704013548382305931635358344006710716648254973084777930578594160591011696705221991414700911429732552108396409176626672772653165590847651912293842573868416206617211916410210790433913510524892959258774366925196483487040795816779863312017092756182061273398255639890882237558812728007132446625341315812657773543090800827904522973816453693382603864621632871325510687628598413325723087618897572030124428318402619083688301325643832784027390684098831457671236846252817313151102534228489881022657711046464180086267894562805181678624295702417980679313881271547378783104318815149435696380895503817404211010535353846194740914577565751545228535705993544647564674782778561973383361029005452942592430752682905609909460431577874654661553464227253688529905558524687969758604320192639471985681261582065558686499378495681259560821092801736919968215585906386155580958878455823209136087276875145587336707780608636029309092612252251912030354700733025097792413723673539880997207395154759382558226802633643896363244929865230158527714724041989529206237306118453047514756608925665975535082369251836838416672534829562786955816232937846460933021583124161413652725815419278961506128132888184843910494200639170033103318935049097955262555247974180181472029433077856657099512363664595022778203942274402222211882593537594352849806421379942579541530033563846151134799734361778343252479134695376369191251925143640056056882820094398324992949937624313487939944227245655126026253460220257711297972450755844764486860163364509917408605714957849488580616286863716684571171491705073359996608921702744701479161419798759233248552679738299258445362934776958824636453704687178136794144423505276473070000826111070767525852862617851862398931538800450728133605237540668758572648016331754116324666105232248331319413817757462211615787108899151013516854105218003098506697554609992861410034857357565103996234282559825592333860234283040519300503984452328401462476377488801100473009331698704699916906123735876603859215646926073685865542943007890328816078342586531682753936119729748072780435334226616278778052929524594091155786451805079635208197421939600981974009970580346605355794029505449817507077580520096712376252678775326095779761938615624506232115334353155353300590997003777174861133636503975833388080236742950072091494583873606731300773617908130939148787523308130404711066803114510921868159539809254433685445)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [51628868100185565849274484116059449599496854948900213139325485,1306828526766264543929463419612093769073198,679631349714286325119022260562960142548468533824812061275114586677,69062554081446631118113683643363796244772017554003,19960307789447874679248118713336406,1339505598656739509397649953209207478731356,5567540016859433575375030358531769486864380618524329831257082895942348,1236264515272755527728561633610073194931435230557815512,2436561009452933263874862105364,295012139304887271432143684,27586265888879650125062696856077126,709452726211286662450277668914537622166819763811435362,748369229914005666237904844838013615952578537338061667,1263253770064539917895309011832952559911837,47610566745246760233183541567260093024966465446213994897359824,2416744293433421716895277401043,8430487558105483325852652490030922192558900223]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 952617134587574861402390169314279461327654584343752183634181935884920019507995641250492771945905313183476312645247383955530147913753591120023877330782209122751059208084812852522643030905462430915117691309702533079177784141802538678979154781699193588471832736487221251814497824214724494386489128774007961376877137652078365692135495602402606984930853568432341049568554778788966414521124725567352607129868497395330576649678899009616487976019092325868684026370576986074309247074147353174620209424667033739554550201406872758094215106245063974177550995138698775784796973128982430102327017191071638172968376361350547778597765556670379443624864824429897411066842421126057939524229633018784682266925851791415625446785894603846725676275736207049270861451896406903766289729376151198362699758171577396901145156941229135026138135464104212932470523506662830483825748150836010373888779921289374884934233381284594506225569432565578260530581365690191805795965013324030541368685774905819524070000733332542791566273613391165287677715401099145389996925378781150891595973045945221233326622658928666914574446854220642705338786579215123321236822171959911432412605385555480983794028802663841676067158634829472221630904153120941418719652958532624870319276593486617491164426919272282592677272951062194262469814048329531931794328158614469282740996141619652945021595113044846465217596364358169755337503920804126801843234757596582405454848084730668666818471179976656941597584839732225158126795962826126372573813789624351427902022431575372641851564087031632476169650829929258072208504079174548448716110292445531320271731182113350810721404048014968888077575718115792909966527340959728887351697315456383425398383609842701946817305711478490421490031354454045498305109624131213815738164429563380099004826319360120177408795453714634449184696088363349206773062464829139755710012183677397261762217998392070226680190765918079485765645082305648554585576821862980409164814131956653538854493429177420602787598157809714753942544407969128395833294161207178531352699588571039375987322462885311525934937458932906575785935724789727097852426364187225456007966864475656675087019019158540560059975285530879897356732051648636462999778764270353008075144303322458371150228914187507610594761949222283165645416964891132818662358037848033678519744886101122504367635189551487429633340120846369193427682047909636184478148235283544281556259839644357131309386143048569574286181481277033891660788893379086713829431400726287298360181187329303556473699992901333257047825947044214308994294109669516856797941840994831875695029934390333251793587257570184766562803323734520387246909393623441373276391695265272758157209869122009450101573461142209749307713270195163604245623229767932813678082463180304940720155057612898763441136196142979641630755295567784550886581)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3370381713651779872645295716258279644298708004127461614129912417764410,696982703330798957559880115786721084916795,2763705563475767036729660789481727898347937292669931649776260846863537,691534862065536111902173651994832637871290,74445125067555131305205879385159255434,15334967531291689363089964458198447,39551188540060120565168,898015668530144637449996083607765009553898207343166897,27586265888875518000276621644055987,10527214987476518692438151276112327355344504314,112910859594732800788605751387188126989034701080063]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 243020325697684997794581942727878093456150945637110771730070824409384139253683831684883968052246928919921275631093035312747051492461626346615296142795177147685266569850607970454160635104847016658247179903987122189876055045732603634935731875233391628388075695771428751439600235256066587022356708873183434180609869785174681675486708995398612760858804975378503716720128742317317132694763904181351825804559347832723851565545897109221943791490079107910728489904816979332555271768323450825751125049673091918562483848825340517799624131437865770145379494046466250160261823847245832978491540750112998007513499978108760090822485329223933259316046911796867880869515408559879351634815007452541784280856896966336585972723176430802002117945566525105551710543111468330592662565951033661783465653111178704546104049948720292045638474087017888552953017418788338739180113491615318758205289743223909660770984787958792638689667828666326104941463421648378739064565629748275805810196910301520576739361250022492458020708049828500043007291604741210767146218134314108435691571614241806663060190019651841975416702144264244388231409613510876536702476345073718139242594307547843205701807681604388619324475251777513929323791738183477585675304938973756132453474557808579894354325767763497806805314659723657839746750362919630425163140735789440635612248654145069356579248760835850872134531969209686510576660071053020117390396008013418405609962006372241391386386067025909591118294377894511360537961750888346362273546155571973403918424044724694838861199630121075873811009665345276079217409656851832736281288701592008865234019958894924141680712403417128780864859396255537524704389506879900450800944440047655030529526864177094959701539204580877546997131010002756887485882820770224086967008104616794390674293897120855722028066021005662719597110274680382250570163458423485843549489964986177514394938456833127916327327017154774820484927993977479080323882286701754632562385586762214951872266781378823180033775935301169277546871751564408816083152788377806446020648648365943255351185426747298750876361567596326744664237501657275132540259127095392469259513529175226355266321469790748599312790870685268536241160140362877307477980368587873855703790157792283417573932508315097915670106273894057829045218195660108606003310377246992107046826517454378412082181055692632538064545468709477415557468909979637929780701018085928720083718281819897076357034349021066184167248675539399309181361402553632354684348566413540135095367326963674619037670229722129958866562181675741228813925021012165660862125912168716230475032871565882126862387337918155636655587755281491469787247719784043290738662996112619581340146888071356656230919791712524911178965120314199451509347553253326211111066339455914496928130095828677013456230282700657410644306077)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [565760443035172689165101361447894893947366258238178875,30992789678531565876379095108896491,2416744297419179451306860496620,89893056082682005155993419964723983456738044954358,2436561009452933263878620202751,309512165590534122772383593,37781093775510749333354,15334967534919057153915947708204965,15334967531291689363160336692037630,5811920565223312720136879208451808543354877761464254220287]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 23783861376818474485323206026213058724547190595177632516248291697938155733113631295368028584401238315280338899404848420513101038896611426361482007632086302967869576309024779391250522818355090214370251177116086978081230167535074935366156767896429310200927951044387581803497192432921575909084242553737972678238238339699616500351126174172678287190013480633033992479620478662559895748771164806255158525428293974002486660490102503524830469121489597115341691266759864193959651933264534258101799477875033712679566153969994989170961151835661786521335913340769067971180405617811344545267646881139794787737319881695163975710842465530646692181607876516269982894749982894321824696657718751659168051203209735777515595511806050285545828099912502406361294441526278483528967308587889164719915387556671433961371571796160268887712297238810994671322468111561028767716500175313455891668762668252698277810609560499367485313223762473688601600485013493229387914716211232559387670274751555628540791359357589347849365069394951733837849675113688880253268550887104437211801423960251546255301188516218253957554662850634351808997639725949284051249052572392731501082703039168782474807196362393398564784762664143004980625929595050853536115326497309096520035704549209906342136730762987396923091921327596161707324385828597081214759857316029122941292423552974689142906773690067526395492403904611250203288553144680455827630800811964529833541475974553318927285899199968652752162604497484901830106312589551607533990712212839075652227829720215073773788242912828462664007645995231372026039489691835677865883831804305570152176346820731499107366423229708439924558344706508482921587028550317184083640531315237314310082851636120774348422992737327648942044033977770482252122596122615315652519743746770223677181264271178053671703764912688845505780954181199433824943188966122586355162339627060577685571427052223151969408520950072342205605831933283545453224694300145385478723553116841921319446794575665647219171055634316879777067115222598183449326623756527255624780461026197490854763758835946820115478261623963743042299260138624163715560284865969249292887151933708369458417000279655048476337238170181135994096353842513940161934924708654627906288997045352798785960346533808823100882447491567791691665904610185111033273982425071340420296317751490011092158932211464225743273921653446360032844407238751722734888302884904845749080195060175467843727797616062162323594401003164329672192895823408029722906281870824306755486957679702238025956500283296534832016797157731767145713934519535787727653275273455849071965559967223452304196308001111244424881185379855664419420191898798763552222483412813667817772230878646472207565762531509648711098052180885452331658202330004443326334566008548884049300186729294024679241)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1871944278722130049205317552174,1236242223447849627347500634249510630036502654388946996,766337663667433048841764464587002142093936888634034324,508510327540541982960279094198234375057582188208529122682873891003,10127466919321248059566832304571742676951955134731489528064,1029112250745258641046246206525084120533265,1393922198962140671361118611331646965565716,34125550413513686420771687134592499736469743387980868345598256979169200442,279556508987504119158961661006581757688712972596114540207769601755176168638797,222564869102360440814604807747036341885911238451401099346156728187181845072243,4634709548978982278650138063559700435744893802062042417547,1268716235839770889161424760203410615978384,11419310160872376862382640239534552677828413921,1682481646111165815443129917751845396040186,8729831006514453883643748488153439112177675230854081432063]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1750819083826295618504293187423256191943693314967285384713955323179128256960520955256112832452351161867595128353971205317809855398297517470174775251710009202444208982010856340994363872797460256482804018626337268512992874969536212460680774571812976878845317010324186449675246637942724519297140515368103755470002249584576129483256082879564812631867692155459441613048274247746422020671679685991947089055915989040537370454890731605678385284114417851493851608370819389080164947631353085895066788878402800514042178508457585397063669050601192391213848441901030593386043949582927661847360514487975971542492387080854716278659131330808913068216357485935101381884921539766866879970963947958037533353818404397589405348908768279172457207116102331859733683122465470629825532433140355080129805437246667319952307356762462966092568007126193567898107304378656065355512351008395525134525138586707569314222160855207371772291206812131601409006871292241314420111881262882523817451975742376319620920436782276121499117680560291859618579039161290160714315721368404651559903817111913935292079041334189161612807550629388972722608784669379931630822863899339317983246432679611990609497905386437011807659357468925194875075268482662897148849415320399883736219961455706116786955986806651475572583583021967987874477372988809107963148524833525736768883951832244118461050399322681186344320257578096120990286761924669981053235701687216128675862171361889904765712996562816682683150717420587876354685568547539991062778168051947344702078406843251578943916019879089444178654404908092592109501247351592584467520612331529351310223311637643801572400558813206133065813760792812117178131098187506775416073254808802117361452915020074864405045998320122748625370079474739621203416008442764185366619214058021513293405882324475446937638645721838297026208780843017271721064484200275893775914069205451387399958363592402749966240895397881121167180550319173384833551512999255411843139436171049112452303547413389921880446901322626983745872426457828485490170071998520968794176968352874662491920839456564892744225013864192294790069238017363817367269607462903233620134262262571908506295633019063009648397569135573768951419569879458788626849642372655178094330232492086245995209701648172016874230190815093261753179409049955314194521456801097379436403451066923735574058899454290624361114483587767000264779486242778442220470931785171891061610144295713231549399067096055886488351769027446889217670170943929845337610046490852704731122157576742787681110068526701969976757436374585232301979494107860073785224341853064861816558146090273929808235849040103271826541430920882516607501053233372916865296198829627486393844547384302866718450297727920526107159765040359891488663553661106987768788153440289105919475007854874488045)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [10928394259530750597993544362845423894421981716,180050440552030105195303029391217069681200383907810825082445172967602772763440895834770067,170156518428004150198509248566472362748,23192937084951337444746017894880048074687580169814790180387334527691209212552390003454,1140461252143731577023336213564925907300115469457836806,1236242223447849627347500634245883852577658766864829192,135406923749274460909161225,1393958756058617241000943478440130314652499,924954066709465956316693662919066065035390110743284584,924954066709465956316693662903346192403582804065930125,11419310129632192438279728975921986096541354998,127329684514902325040516304006270750717965427286913224910387300149528087221745107547868159]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 8432967667982755752587317640700794880696585111484988238082166882684934758830525828328646497011371115355774740282901615132565697479855325248339167312360257591633229010288598635216805564207715820641011596698028434825706131188410984486869040043419376167056073356520860181217053049963014437824321019106472573341012420648699692356573269545579253284090103463638863235614630693047085586921397589802656010395035197849387445880067605248470808573654942683455925205910679161262699462586956886536651433434172635862148719064242634160530456548500842035553895268829707989867160431589362954868634597761771980128163560260375020269163220692587812432337949247619870918204509425368519625159849091789053040898805782243376483164991728090110219581241391837569977755005411860322128269780791930436968944989283530857611605727662181252987826474895687781723139355686606450563553048297754953699687877123761017427854572450576198204338168008465690879123374894344777536521902771857852365054326937854707196162016136093461090709764905394316604779798260646339202355821137515265192107315598658616428732167678326777427158961146684833556746570061599224076648589136755901935727334720864692570658328573863128372485059861024246070786290923786845113857622849750567651455555795007195124580925579509458945802291444881823216336544043791511730010810378846850860774840994499590720465733530534197499846382465116571622550772806229571162748025386402840088718046450490492607612286712000707448896507720325676131163554497328667955787763847869630968385894628662422909527486313718030000676190619095978175923102648480127677321934746796503167742793390160028627203316179747149952722123835657308028184056256063270353327533138863588843311696835388044132406089606153306992520969372470299466149254887079798483432498912457916281411152369873341872323661902284045909458861810446848265593303611399808381299114860308858572926133690325394991313916652118631160612213854503064718348644712478454687394993211037297736638213343200242411665473764402872871807447259020741825779709351466170158686447343319623680097530302725668549217496934963882021512226031332774706807663278752615972488099838801748441787204965867980448436021948593300133679767386479254114494603886162394455039138505461550086697505825910045745497909015536803965818860451382172082581965216766233330963300677630346558003011024767133266352204402457509691452196525069367076722839210784401681586348564952903299283939882383069392360714031557832162593923525738391919426474655804596929826841483807979420407352421223360928086956630421470623221326923805522671564311126173614416017001679809473105991554587314570090501222410232572888912781314564859666876084519115193994232194619255317607868446726489644472470054977811883305584336372923218062773218205095410430998742720)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [924954066709465956316693662902137266583968174891224105,220754734230555341055061432273238476745209255922918729543814854740315250510897,61873098273032470307402761509734641254941582794006708922240052,924954066709465956316693662871913678317681689488149577,1018627412029418556436998302230560719438358817620366269694869977202653675411601350227733138513,1334032502384124828856633851369552524233893,1852895991782603118889099637353529058631359088213491053365905567373077028421782738,20771059378418475366028959663672670,93546988581946920535517178185359627834056426540473,6277832134355428701879355826295666353301219296952647044561,76335834772806004441278534973357200346971348306874220392893910,15433417035468408238345083956583618354758897132,8544950486745377541767879850183187507628164314543829646513502370158872925899504147230621160066553,3451185857228713545108054937945321592784126611162283035209646901972476,130088811410731483841444402544297541793405812755967]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 112857016892867300001364762921353874861541659300760961071249932681136884889379441718775778207226429027960128671421031121614993214274628324217684882798667537056840245897781467198048026030760261584672303780866018484434008953954143212158718776201188243481820696121177786599052605711998201921553837683807979856876614864976968221616955623698173954319616256439435627095449384955063239082921007042228844850166464525898564532587761682160745151452797233522478902668980124795818096668815383902410891328481376243524059209538901770498790471089729702537423308947266873732825736980577655421340882404067082686135030198170447210481073483288378826790913406954791141429564823001216303948044322455008589586800830200741581607806259687058681776350041763264272735431644857852892534478792131009262532445674276483145414237917844244746504484791859207868677369699249327112020477019722629915041811900113178743431759322299995153980767759355968193918776945249385292450558246293005221961169500977292984919238563266366233284386160582951644909459907187107824843967065931912194238626655291541054151058542555512757427089790886410493008213810110486880691910251961881060949839019067755827332857914829303354053282246254856393207863020006291026384192770308592916943679153554161303210263415706718169184810865362316014341554834493812103609749450607399898122605090127359930320599811978075263911229887354937015816235067984191437180168217656356528744722538960425630568960282867708541131322032025399351307876897345725311281814090688240644837337834574922020724988237558946258731759069675112866149022996984178943427333589638935463777218138813285620412124274430303101500883649750692896602078595843244046273307899021816261619268617654921501107965971238481274100223196473454049055082932557407098336874101556163074758720450231810689871579468463298804738122475296989697228742482613968066052775250827068603825169927031602542340139046044211444240414084646958795485393404295521367452334871940116120851544924448592298167244695649686970600827616117107246033921674668742502153154281025569767911396783696259274697160778989228866464229147757720777559623541364474165635875493442289161366994974259167241749085398904228364020207709447305510936678849368659231863630287552136663741375827671831858564595911544129694151501814582869471026167164004434494969654310427076635528715768203200690915268733247844728179104568782207353152840975316037347364093058816408844005965104876784795333445114313196130080786810390820624917841332802143655509636970869049464049694670041957658562615459912123872542889308053474398053294126848245440413414169088744709536673445364257708888123123442811195619643179320328891311192334305018173280901846117692292936381714429834810227729980526878590483588275705244926883585043656479210951244244370830210419551485)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [7577424291703685257569853500133159538205071541013117029969,697474259862147462625191625566601450114295381783105198,679669720460420758663094821022689331335453047270799548737112395469,679641393959882142263631585449353767693934875054283942026160688901,170160980964186673893819213714964762515,309521315175594678951890836,730417241265507039293110004692171372297950557323022231,664309614093431905454198492206451200315289,93547078084403448344941951243678577248324690005917,278652987569835356538232099328058129521904237573980441115595130634610055991223,279557613293970063303043355016716714462052440801496838913099983170757422960639]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 4975823843502050839836099408041300110782196752254242470066028989036892057192639774566710437384183913966220225061338838554252867482977557651646895406352700470093421982445124238001160286382121450369776903079805425503153814832300614652651591592286338114858731680268460246481790442790593193927173797495291184843241697032631073320387243314003087552995225498400847124578381464116037529643348812482976294266057065116986028826086036133730659723230594362240539079676263195399592675459490920247233277814378335054647404453833438847585590216212472955031991858047423395571942758667517873740093303905830343511240183751938865560071186803741287073248712756035494279232936401335656746958720003146740198740263794850629052513487050504346690535153632609727067414869998773342349234181385428997016410270753709283527585397926146387826609436476715739071348941542509577004366350463137529067586675232506815346704500037957414075969205324899379531364566406436041843576200547383963528132342449601205324673056164952533967818991968365584379318430428015203319725124881410205518937110612309109810826027282376112324476866512349463003159292040794837486455939799503053766519209212179399037265592892255174826655949378573438301496564748266206920823049997073383506953050321064910891118721359461594781666263071795848338964340660242469161499285017228601779585802456729930149766968022878332207746178134119937769440681492154139537653038118577695674629839401694483051214644630366739828291056059104623291014763116909275843468060417177267728472556188235926169823457542659202225686241174342109341660814365747451588522225862165507779170179929389393909130092342715399506456771480386759504042520592587495122279787000447367574439810427294335102210984356846437188590396783102802655789844341044949954583913721752211545087681490972724769837103308419342766308765409279353900984332225619316379692957217706839503798382624232211888525239808788489832066069339701792354676732171686460821188528208187749081774377651609332825458536117789092220135635845259276340398810429884551269184599913980782602294262389124946429380595840217149006466392613150811912054492142374521867212181176706000716975364216614869851944928069955766933403582144668580823986635292555069382430343408427430129217708322392302742388955501174417939361480396650145737400651428806042541168567244720220529333179684751798741517827729420810657918292471650920799719264217589600443241957552218784910116557047465289332645466347945730495285550070575941361000423903387681761276451309575411323918652517467794319621291564893552025112098791981289625642149447787173866234870503808658327409822754280884696206408455401848153432055782922178702740949436671597826147166506393076502917715880741976364104530776574785186068008455091545074106826990247484500)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [9947161477443815065867156617015434747929579629,81488529638197442963981645577139352276501810434202,939919843475707176286513362805218362275476071659753800,20771604121604818590554094645957067,2436546501458482927494839357900,18421809456185256855579864854522723820448403950,1393962748367825997154900444894299214336497,3931893432301320376473551524339,1279373985850559796171911697234728394379345632355621663526327114139643011060267262695729943039]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 42072118890727343611804186378453989288907832227061029045582257298351396185995163495673697643922143677827127648309688892559288258739050626199042750345764821137563640084137666411320890122704979941746101581284472490512768214339518702219867444184046313095101137906642839600299799232220688081781404403808324995876677301336261742934349368896564723986108075313537657341187964589423555023977283831232920347423148657063083655045954536437877682415938528938716963717898874834048068031250145118291045482105250644689717838713773580747566035338947316845447176295405362124024365207761717943110551592272425265338603044884698533127719360361184299335141239931371370343324721941531463870272841346085103446585798346328283537642875122836691701453619442917407510378835346565693911763656864368408824870956519325861147915037446916803894774243509448887479771831540337010537131170534211451999981179524974707562478158744219053233865259137982694829756904736855583749934885285216589926184877516588127722792037045634805610490726448061415521052114024789880706844344405971324472887780137434329229283704937062782431954981967189226336570476512889997670800239705847317122462896162016265916799499052609598154667682937301046461073858610377625530891140378287713998554290213433149909468895078248982096486279906813052437655077085023943292414702602971592522006919340316036075495017965418655862263008077197552947621140972741932254712823780693787164191496798999755889697481044330409035224095661873770553650525880178255953658580572967615863689705750597124361874821944129986810249713290265371960013001272519940084326761314071326173095711440769941581228417397015587944932791784665268662814429338970027796374927670442461699239180750058800430232791871380438286653556589202345825731263240383756422290950543965189550962427063305561618987622554474281855018215840338857641889000623926004261920417519152225770141252578102271044708858829774738837558189687168968042359676537744075816951481999554055437992357324300558570301478133306427448192102608804238309609236216069100177596624767114798564108042645273013907398073847066706309830284666946514831916846407755394517243993440585293662190002518052381064322001334235348408778670142415297145812486458685193758805182250099965309471948386396015200271324880250321591724022442577981841262899975033002570583766977424696067846159104921456474555495140536189958499549193131035880354638064280491296417219527484419638683538903195742480687013024491367344970106476819657214302891179744246465642906912857175077881374976736108087218277027423588991724252873058750591389770087691979114316859602800736362378287216932907754310857942046930066121585294296596666245553420851766150594477422739230495688375509680174676391487109285321116221780727769872621963789382033397179869776642856153488751930342867158046240)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2535529709279472938499645002505,285340732748020831407493901,3603312946254238478,125624054046052080205336191626583626606,4165626089412762826859449208441706630508680750031626592475916184474497,1399403277418491207691366739350229169230734,2436561009454392509318967350159,373652378917870886910849788750346713125417086755845417305914516545019929580438,1137488927203368704543427945640262467719945859095221153,625343360699246231206803888458971750778458374933041799164649690028,37770939661350624244168010114843235430155170092034389374585581685124682679,163514354573912641961539791053739873209,11463944325025804908398554343401751285510001599,508512537080352839071818734191397179679080740012605523685895197695]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 54924670577289045624224567873470636207841797338966335388953373743030646758949015769386703638326280723221282880859307269686156229075161844257149095900066357951295530458196998463364804629808650764592052822036674438134209831638497745634497698563000295139998261590606046526012068928261524789590767614316102180246037154570149179748061829139251401255828601371096190027127849729730026245970492348464332426564152336500344680329690670195932746792996160363750000533038650246574627142594072816335834628874735746353509344934219151662767617892538244312571420631298230507699010602426039457260675679824927067110895352477546430319481620060842315971917296490134724664317438874125521396504291698852824604247362884657289159560194861869043365285768048891710594224786735500093229676076095536179415073324430780301104194804930372489903868564281807999320606934180441668816723575691647541858938597694364141414776817598757420200990103724293471458248580645318808088097385825734825132736746129379908797081595264964973693899390157521133360592531265848417888217377705085728816076277466111891242633279752420963671192076582024084666607976236625265401800986934482610250242038103190897612863269982173796735441717185338141712025665982149534309054761807774140225958649241517043096199621622592551566522710103288598463513713258424503043101429616453304124388573251693430600490830535765027820929660520885998341176989480137769440021844454582043191681549617213554643271343567778350639284766256279861097654155576734226704471907880789683626316586843344908707339888588773511081054627704214844637081676965944183563786255980732929986999469773541264751116400084288319585491600329000018915355514790152012324212021055705424687165845510926768874990313069093305910168926606756103620334951904424247317103594700425098664853943384334477739081740499614249851705448373516890672161080245401126054955967447450997296761718498320906762703068683666737963235238409494704637545974104669039034181300746761493932240214393724293329280553975501997744017895768147450503313226390118414363766479335646223299451918335374447998167738152922222737112898437519461420883188349783887427297258944559962977829619285654644624809966483882520779223955933855021197616699730041293407432692436506151035639217168889739312471480864084658670358404518434520639631134936129019733391718928149418258402717475295612904948332362142383141470627101902042600482187921604290760724794804516201113766428679051718048538963889287601443502784704558384190365627896591320589179006244767682224103973840781450620928164240638612106813895161396838746171541451351554348822459853436151319258685053453411962214659310111511457511384186014083972551770371677232434893399680575217226956633981094870791683137633118562810849880982518332234371236726442239704000212639081)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [295012141214675230493135949,625343360699246230839599698239908496572784396253385308779228058757,297431763290788651957245062,343780405199258451057722849417317396778183375254210050182679661823488466769046,154207973335393819805979502691639645348,625340749179805841195854221038684768303001852983371604442791957749,16949873160796303967991862743594211850914256136,125624053976725015578923136693914457599]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 17990768526576437522298968226348489136774007216683854800344899811985254499272668066856549654543007340078419550633580119381885739183115792845120996753280893231386184436378553611610563524919587522250386842732551995030362648606888722608587016235693162441084310786179560275020451390874414536029910882389847045368913766583730801661389661618551327148338678763096711451521826855253257652731548202347910188621246487310723894492498233982666806996169863274565152962703044861789651930739323200820144911513174398473208079099550721611040887031582090016419224600770491648508565988119941799063345137980867802265205260711788437618022036527591446865888206616535591563485423160406171974946783044253994969961686264746097511545929280146046358386787205752173093011108204738791055776740840395227047572434016265798470292658662347045869051636639597007603963216473013256023025186418061738579504787616457992838622442025569480516446262659768242635827790637817858239950133240808500453787256901266819389807222291995840548846403710528633642577246628101952031107973383251058046048363251487986211428304473723753530718452041885860450359815538791926017764600660595660503925546385502368493801852349416057122021971395231748779310925892018281232560879094596242741923159504786436800393580819917466286833037608948714345956905142451899351557427083665229746692870584047147591719652398893880812374846267796578597920800638707877450148148352753923228122511464590667740021120172146399124530947792366892764456394046672036202405953936992496952783632496487607079580092804063625764517883604673043211400238713839828078052883596425860313241387172358098364664456169901665591402404504580566097843282843918297450216692665908506831920211085377067434650701664926890402657277223746823048166731503396552630518894799904188051573851227155855792945133402480924918621396262123208828204911955929013650556758398405030462029034565925000039476063787498826243549863289043836560080778490300013404786844604477235061562468055626228756590988414280689470125978697982529529197159044286561123962500291090011767903232234001959156744660713078756364313128159609358951136244189697439418714903821514489891553142124300338535616973879180151166557537544633595942360556544531435293604532764332791293206253422770263984291605212653977786861424261717201032476822009425015561076076256498846239253453969142640719608396642054628323696061489419310445333854441592549330959647578594292743480057706404996239117125372592674097890076414436243349355840187946315757074932778717861014597505868477371146456302226489687197409377274737866087941459159210050977999070973818587159217868671688816073018744685505509995423216810977704413714458566595101488631413693825562216267358780426141392133163481416199771002695049653551898535161395761386224478145573)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [15334967526455689819837962354841337,1823251407907446558832671545615345795893710999083838076143238834603544445438547716,49017397747553945975842777887459609043852545247028369754576670,82965729367376865833035736678066033193881143131790026484897630,89160030364743183331491350622217099125155158710233,76335859460357205913037072539051310338581619325338150796941278,11463868088482847803197549851992194006412711908,4090428333966097119162717001701,103904723286758724843253030175933518657514394250608801040496116125105969390169399810183894338345129983]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1932488131454810086413290901808968905895319598237094838924350440895558142041160404000305810197236369213933720003451525662454661219962935319772124812500747014509730937531616190347784529956656385641256695347924881753263251560970621394216877836856219903054562136501523467511311224975121451463374676966031244224852997908656647209249485625785957473204109063840228096419267801550999520313783742154962963897684196661134390327011746555873529210658364020801605566549914297434841424800428017878916642924328794404875847705470269004881447774202897357882341830284504666240255899265343206874661274143564171315217807750916786718733129777620564519225446790229122720150721362310643197676766339295701431761819786385780700015035185567383312761118041659148253259678624035001760175469636302884635778645151111788812634231069352727455530735931276806490862522394214830443540362799025557044620943969523166674972770162545255743382614144064891450362233951224643869676385776730343464657749381371983040849578518933281728643510749868320515373622175980509360615515799619849636836897594494718070253781780836036137424437140932872349797863309816209715952284605369484629566509037224465524904268959771046688737111460072354001417142841289478637515628040232137814120361974373840515978189674015073338961686270847635201014116437762277344988883136937260696319444810415107710754330438186800146354869853228407236129779986076941850584054465028114563017932107975328647818772970406273936433671514357420315592428672168781100068058857965504212282314529517446096758471318566580764957214609822529039621648839125664780282374397392980239014875500450340576240314980528446232580294763098860825970880813260063239056700571349232143679893408210798004372616956319476936656954813946110925389270352120913112623229192271847919481080040673238624735078349409539047598509185542666177049190467312986904479471800445704250596223124413135132138812030667561030152023599122065959192421992809021884301563339454762467448972712255064427518627118947990454440206734415651746995157971960301612316724229836701648388760580876933679317700903275185790842117010628229327999156795252067549902050562806766657555500284438045878224806508560022971085996834093026885902004979400318568596917407006133488017342982391588958032834856062098557836160492562135490836910529317567432336412695346377346096018154462970771894357733965395412759716761916305052915736144158707676109381367783213723759893573265344103487256563922383084765974485659357792917967887294446097410937654118915583096396832515331238478843358911658185490546222373340536569640700442561289484460476109284561253662871568637389062611471997475204806271845293366503795486230361639491890783593736110841025370394179203329119640101995686319760486746006351803063493098898226395781236736286457361601821146)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [921981008832501008874748347872641346565000742663248031,4090428333966097119162717001952,3464754697251205193510405414967185429099777271799895662888445186693350,1399400615473360686585349570475201911478556,15334967526455689837852360864323869,15334967526455689837847959596587294,15334967526455689837847956106828063,15334967532500615182722189308614944,125624053976725010561282625861896263969,125624053976725010560994364695929215266,125624054046052080205462301212243024163,125624053976725012037202313333256902948,116928561474031003229080100909648092269049392552229,125624054046052080205462288016492878118,125624054046052080205462288012197910823,116928561474031003229080103328090081362861387307304,16949595463134018895728216574762722867691804969,625343360208847635473634056033720722832659933911533926199795145006,1334032502384124828856633797321958949280122,125624053976725015579445556449712691700,17710423676590830672373,19797929534960735244583577955523064,138851086033994547407803442640607259730619891866105,1188544551914151018037010160122,37548048085060900429447077126913160337058809304855599268151438357027248639]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 103087777009369350739397385876811758915025493912554189398388834152239197327241733165635495757936981367475488950893271150092834089513706861061953267711256822124274407352680108497744562642068784769666869546289447411467450557443319960299644267357415460045064158813764127523115598778608598915332510903086396228435584084391982548050537094692503963955762580879166598605597817610011718483691342173401249521078475561301008226677631670061978287982219351866440783699378044212739569528015611638469294869030840357152686876829256573888880282482865235915475608138344549686567161078018650876353040471449796158201570406485149317837539930208953055506243047193377977333246804477644328542899269081759813054276021796355644897154192608258938371103578274360354281309838667962065402532664471702054384276101460110605781446283370209165064243069470766073021482343968698354244612521275484457407531383444197533736332497589964799383381909819213761407776761921131563067996668969303348556156634716921393595654421494999155281975751704033760488554729102192667621319985850905368312948540183704694464567851213124206817469387173549309921245710573463166097583982540417867585711034007197125894523556906284961947477750025500943543071755124190469206760872090826177313526695292152416966350708227563528046347418520173428582549515265680638033328894686127862689034520149426005324180154994910672863493683492074123389620616110970379050946749937490151379712760618977020807859232887344645225673427430470405184961531761528503237985715374432720113141237700267157139245672366775003084120786843386732800869970598822536300705367989309054197325300513425536192994795291035960632520810408295576051722313926979512767860780283426727109030711246672938869383089101402134796307433007479556192993695244869775481317030060618459272207178806346024619171388324518128771074401997136598610059221260773011837052384011843857892749760621388148739262110385007720224164240756694841248314719406431985090435732918124666775808322570353439561961994375088797037822845839191463148922215324416209898020825754002476908779735881111484021987971707344286764171030135623742445647665014512447824737973828366803745407832026734308980703735815011347125545083460443234409622837289016578350050169950071363291158652971698560245963352410038302196208176483595280504473009069836048192982996042294256288495308161562379259293801673061856433065998342666154412131905811772553279061419301853065875837275245973119195302540291023762701776382760704736775603525450101567386633535681414554848499427282852680758361453155244123378203576675361614771981289181575096772190590816778891345901292512502807455663875697418148332950820953143751495472864701751292159623408427540534913625711836174584242701904643186189641893665679781524488583906285834428307660120005554246131247239980489263601375649010841294835983042740538656607639920837608)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [15334967526455690342257718153075419,34239318913358515428061,1682481646111165815443129953782841438264116,4634709548978982278650138063559702854039399004277496929167,8430487558105158787471405385207470480180534190,41965826410520075836381660562485635391420200849492814029953957688553397170,10280439950446995506755378347127829720108674432405411050815613137726890863578684646872317516635135]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 5125273880583245437843746926682406209552515748647943632986071971697545428426815877331289532152502903855047385923834448914816328379275400541056000290790924528719045986356007302668945885158699343278762643733333199661600899545885307081254105004884473020297070244707655319462354382807114210313992316002165808951855651779029003995888198942589610548588873925587675991868120760151082446158740080493933118131922849028798231372129850329033064847278895249145841295764344423524655875746063240311032593693723793066174622981352881056835985640123813496340345747950441501022702353550869475109220223782797855705049765903009156985080570660295204771796747109320376987839816166783960708884831303509500176621728007618131061785544387662130647281126516256125512058491654167107137159502943386376000899755937865198872313314831638684640581927730399963252378457631438955728425780179616184554402477172359516125204138242577116846775901027718751448672898141941993020735551427468445911540990730327330442435599753351342486742418336691568748912874217280893870487813951426739310079132757967526761250135466487594941472969073442262505731485544049673155328658694097941043570248713552492552297256147951162084700589802832159230899459860972975337189813604381225353925180052857863864261404869226216733681180072759404539324828423528612694754236399204928228691275328169015300147892194810205148155407986845524947358067204085276519358679545163852773619135351726287643564834854362640842309513871641171265943158130185103125937053631124527387326952246403200204037517892615682161604631531438571790493177521174601150779307980609384327925535285097771909540545885815922679869853093239256436515177118374552439023382448327092452783443623495395006662164559562346549367515047722613773524098464373783930098417850274666471863783858474520795268931922752783013471835035226074277878064042294575843349528956017023996503930652659472026653443117105937548362195673051510281175615643684125210588149842667207644380417176160679809726165740336133414193378098285158810973870090356685817799159548545107682155219064031476088848456283354623977334524732596762993610152936431160065426326074216052865937087670734779488310281978983690751785211507159565549620207422128573458837311372698430069778591573628446024112923547085476851500193477362962487193125465297878851888446408593480014911561696077298422291454087469319927943586150920078826594026691525366799212181392236020353332157685303894708922350807970509511439028033734680644892245555074343633200342395344874519331036022590951978791089086971658061051002558379783240336249703265057238682806186676236316891615483290031691836081184645280275005219317432361997311059451748061264163660719697017927029310244234324552182809987897197712414941807559370525421020693563613931443455749)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [15334967534918466821940452541750429,9367342095633039050788340248467014785434311906,2377098778777210302394327260468,6130718549110214205213241093721024653119653591097359097144,15334967526455689855868958397062559,2188832750409270044937155141037,15334967526455690432329710700486114,1263253770064500301393544485755636125949430,679642801305916679755403799313275922566452442553686720450311839231]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 44479981342600161054137851220276981187862903881066837525470087923942515969227737742161253820513006734455330298998958840557437578890830100547762442820976911809538912927376734589030667403958918169682507061038631930449184120013933641879412902856825794520515330433238630681235369117778107098400262005118693355762538858796486761002429359065878802111725695412236330608120267357614273374034662654645348483430850627311804214365544341185779261135831535277034934758322241828650648840918184045030349618960738679770148907451128880463537965447483873498990965671276486241213580421285952230702201413380185416814316648517852421700164508092819033773278411048238333180819868245719168498646171788269267447639806531690896053604040579208282896019007432131109142071029862479925898618802260892004131666196300984675606955830051720347969821715407389159500577375633605072494306976345924288411530083495425986950232317287972923745645927668004479789113464331370921192330727648415681246680590090881606805687040550713858281036410415690285070638204170943845994035375835491146015868745906941650397181320869913011334258082233837584521848469410946639370008257432103174289368227811987513293465810677805289313461171444387961884532654728125660375399607675628686277102608932384081220664311593154166372814556667932604904466364009388624885589361249733984405676194587895199172890281579938909088668411160800792117313527333468599144840055014769424108736022880339689569138194622390601070778044523961730540105425383472120924443340814074655861077835170285141402940038755686245292862743508436133450192809478485149930192526483753949813980951000105458342280323257270161895152660118875621606551289660495025959132355542791132087535430826683854275483190801224997536682829567957780690022862428569037401492404581986345836618249923990483378527426974385126631412843530396972421458236936842058583864701319253555659754596043262055058028930605355511486232148533922789855871871211705923073100575773682552411205504727010405887310732152936532822775040202871026848932069242172798830148138714699143109266021041297072558260134548130597765165289070100528327202486725594834329120781027886512482030566412383426487535421562879216058562475054640094264421340673441921014262862004180079212178814210468504081653587078141939486196910833963995512528202863382802252266102739108686732116471800830649777010493350646473996680807552314596584315538833749969234590289000328667919590202599421924302520727318511711365627596055432968874476630142078111936229553957783309420062481441326550785833130438083265113074124951633308355936318063084083933054790538078879767736248887840666419562210081867267106339389785031565381151973327519784611143363643284918770187145729085506370164101717000208511155572016140576376533943107994739241992013626393483717724144394074032144820347692160)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [228508823014135506238595067]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 508 s39 24064 (Replay.Compact.unpack 508 24064 80302064352368787029787034018970486488554118958924087139012716204165418221542557708745993507728637649183544777430432436121948721876175502680201926959708471838599499829102036313827518560013826068434361604708983441953711545599792502210037480461956718204968085639091542661799523478582775899498903738637741526684888311269208053663012189395895256120178439313368184411344323447149309659863592811307958449328582011760548565682830449671250338005299746225567450893771474198120953509576510964160686096012439627793949367079207823296324865492906323936318634631468182528535114603621734971139972315490324067364965809376472419200973698087512102726270192972885592936511493165216749277776717146665731544368556541471256827609041536820350477489365108016780348540084691971942105087116428503035307288548030968259639529953218633315683039850677218195534417522084277224525333647502688433258930280237930712998770554619451798860768326584302232354470750898170170441108021438370661671299266324450291722226706909533174841014949432222903389627949593272843204742944750498170433561895345950327280075247288393995831697297502553639572830405489062198714610950728873257559166487559408832190944270428647191310715516786272547563925171694980987364246390142601387661001174928848378046710668507359643493405444751968393239740615570052499803563426961120535090714830093522402258157183743083648985439711638184551774500027725828810992254854945941328040267131614534156644672502166098166625542997606301761697987975297697909001311322751428258851464096452301473643778566376843678407852790605000101309348260108871379122481103277888547346447995467129001917435947397234715947601143785721567126746851745253756330068515143460853366954233959499891035224790660560537742974828517169363694669824276082053338782912176570443945759701535496552336782300020187302086675583808624635051575090280019554164279438484714264776034370286959186484116595856262396129449947277629840540879635575363497763705378545144849644139866824496441848972817558904566513957458728593458198953186856527041149127955791231058002915947550131884721129597926208263380797709358040774387609762939008803931310718835947504543371100697163197109750950784803724965158178482277335690486707385109008992041621902030407465298131533013227538101021684457932999145677931067732733924206361958443845919322774141365362363124880044247370198487144304700468348503653709129630817191539769192904756810195981086903273964762065084398767860309585576553818799979488909087051287855324462079623661318774900740337889371517460858197321594077253221676425388358486117915006243647397873728722212854122476448939045508627278915187462182564919408973988977717520652026526799324873826723920274300962770628845646744330218336681593140)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 784637716923691907404311702865954018346295570366973607936 := by
  have h := step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))) 24571
  rw [show get s40 24571 = 784637716923691907404311702865954018346295570366973607936 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have bit2 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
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
  have choices : ∀ i : Nat, (784637716923691907404311702865954018346295570366973607936 : Nat).testBit i → i=28 ∨ i=53 ∨ i=118 ∨ i=120 ∨ i=148 ∨ i=189 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (784637716923691907404311702865954018346295570366973607936 : Nat) < 2^k := lt_of_lt_of_le (show (784637716923691907404311702865954018346295570366973607936 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (784637716923691907404311702865954018346295570366973607936 : Nat).testBit i.val → i.val=28 ∨ i.val=53 ∨ i.val=118 ∨ i.val=120 ∨ i.val=148 ∨ i.val=189 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
