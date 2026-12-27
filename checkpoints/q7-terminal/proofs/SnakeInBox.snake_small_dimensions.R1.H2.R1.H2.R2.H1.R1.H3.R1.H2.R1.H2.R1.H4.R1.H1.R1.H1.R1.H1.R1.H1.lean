import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,52349734916,28589718409222,46181904453639,81366276542472,151735020720137,46182978195466,81369497767947,151738241945612,310099059052558,362875617185807,433244361363472,362876690927633,433245435105298,433251877556243,46981419029,249064399554955874580762646,50583172648983,59379802542104,182525104853017,182526178594842,340889143185435,464034445496348,464035519238173,72576089821214,72576089690143,138547324489760,208916068667425,68176969437218,138546787487779,208915531665444,138546787356709,208915531534374,208924121731111,354085430464552,354085430333481,420056665133098,490425409310763,349686310080556,420056128131117,490424872308782,420056128000047,490424872177712,490433462374449,94567933251634,94568470122547,217713772433460,367281180872757,376077273894966,393669459939383,376077810765880,499224186818617,107764757401658,107764757270587,244104736247868,103365637017661,138551082979390,244104199245887,244104199114816,244108494344257,389274098044994,389274097913923,420060960624708,525614076891205,384874977660998,420060423622727,525613539889224,420060423491657,525613539758154,525617834987595,156149175390284,164945268412493,182537454456910,217721826545743,164945805283408,182537991327825,437658516033618,446454609055827,464046795100244,446455145926741,464047331971158,499231704059991,499232777801816,30335602777,30336389210,55035859036,60404699229,60404568158,213330760208480,213330760077409,213330758242402,213330221371491,213329147629668,494840100720741,565209381965926,494840098885735,565209381769320,494838488273001,565209379934314,248519427788907,248519425822828,248518888951917,283704336617582,248517815210095,31947657328,33021399153,31410196594,31409672307,31408623732,33021464693,31947067510,31946543223,31945494648,33019236473,26577834106,26576785531,22281818236,3664450022650534889795930886269,66311590014,67385331839,65774129280,65773604993,65772556418,67385397379,66311000196,66310475909,66309427334,67384742023,67384217736,67383169161,60941766794,60940718219,56645750924,302267762492004626020765837,274910391472270,266113224183951,266113223659664,274909317206161,274909316681874,257312835670163,556419732115604,547622564827285,547622564302998,547622563254423,556418657849496,556418657325209,556418656276634,538822176313499,538822175264924,538817880297629,279308438048926,266113761120415,266113760596128,266113759547553,279307900653730,279307900129443,279307899080868,261711419117733,261711418069158,261707123101863,560817778692264,547623101763753,547623101239466,547623100190891,560817241297068,560817240772781,560817239724206,543220759761071,543220758712496,543216463745201,279309511921842,274910928015539,274910927491252,274910926442677,279308974526646,279308974002359,279308972953784,270508586012857,270508584964282,270504289996987,560818852565180,556420268658877,556420268134590,556420267086015,560818315169984,560818314645697,560818313597122,552017926656195,552017925607620,552013630640325,3723878398533908730531425292486,3723878398533908728332402036935,35421874411419402932427,19798008903380193011783305884504270,19798008894916531484673210390745295,20690098151841286565428974116344016,2525695103050705262469591109847,2436495720376259463441191571672,308312389373952671409115370,33797930334414243959022,19797899936848342219453559164506354,212695059805520153130821520931770077432,20528215268028465947680331072147712,295009779833293012843761922,560802207338760,27747218134252147839242,268413411801764570440962316,268414002169632524258414862,406217524098393871046938898,20527977554524046414091532225876245,115170185494,110876004631,3535704258564855341206421967129,664309614093530952748518178316784275427610,227305210955804590183977243,295005647204103766481146141,15741011936721846200185857597640993,3098711854958350628,3525793483072124966550763606309,2476175090564401213044230295850,3525793483219698919154666082604,15879508210546449491241298563283442841067557171,2476144861367694263810946142523,560802207469889,2535602259293131203978389131586,37339525026180752970059,4558054072193356127,309521760167618547120083298,20771713134087657903742970188534117,302259497341767517918794087,309522645683402679970107752,309521760167585557207355754,38075268793209763008876,3495149591802810734,38960820573146229903728,38960820608330601992562,3026753237907804532,3603213990211228022,3603249174583316856,39551188449896140247418,3675315565788008828,593748628017536,46712951172,336094069753274360757031301,336094070185633119124132230,26861305980577678692743,31583672463447323906440,31584104822205691007369,340925640961069163683058058,340930363327552033328271755,32174472690159777059212,32174472690159508328845,348184803743002940278575502,348184804301455891679285647,33060024498686498967952,355439244338615427194229137,355439244482743809409618322,26861594246142497984915,33945143970446965805460,360268454363168795297649045,360275537912893099765469590,27451890065298370400663,34535439789602838221208,34535655966782998516121,367529978328344006715773338,367529978598566581964771739,367529978598566581964640668,35420937552734740287901,35421207775309989155230,129757137703327,120959970415008,120959969890721,129756063437218,129756062912931,402469848453540,411265941475749,398071264547238,398071264022951,411266478346664,402469311058345,402469310534058,411265403556267,48110657940855061549485,48110946202017807438255,3855521139105272241,4143751515256983987,4143782301851161013,160547758838198,160547756872119,160547220001208,230917037920697,442057099481530,477242008506811,512426380595644,442057097515453,477242008441278,512430675628479,477242006475200,48701025817604971893186,48701314047981123604932,3927587530309964230,4215817906461675976,239714206847433,169344923767242,204529834561995,239718501880268,450854266245581,521223547490766,450854264410575,521223547294160,450852653797841,521223545459154,49586865893890972717524,4323948278252310998,191337842971095,200133935993304,186939259064793,200134472864218,200133398598107,472847183614428,481643276636637,468448599708126,468448598135263,481643813507552,472846646219233,472846644646370,481642739241443,481642737668580,423138205676134613663027685,423142632912737698654917094,423142632912737697581175271,33060583070399651058152,37487819673484642947561,37487819673483569205738,37487801648089943445995,226526510551532,235322603573741,222127926120942,222127925072367,235323140444656,226525972632049,226525971583474,235322065654259,235322064605684,508035851194869,516831944217078,503637266764279,516832481087992,508035313275385,508035312226810,516831406297595,516831405249020,442483380261475680100225533,442485446314837330269508094,442485446314837329195766271]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 126370008596780104852594602738036821938594182177578767975288277329271212959102191860002738805506288574263355057923755722883580447511474375543862048585217657914395560088173044884638216181432501150488915661307978390498975004901805103843200596254389858465642359038197406454231926937479399904059169762504004294754802441499145456643723187363056635529201510151304349637534730573529476150052306242880989706547669682679461466574796683483123152550491778700804728430895994994212156838576248915411413186675125138615391101019365363726722345472211223761143110137639134155043028590183078467816935676654447412662438024506602126288614171003366350334445048392323133792349344828507082035485146068074406619316433523264501643920567296315540361790926046442879730653788124250833396402831767852540107063741606942211330337299536839471577188612557997742968707723064366039319345737835149895375200614403836511776648402748812993325134714972030783197647953497791116443616519110399710190428791449244700914908903305167560884362143840002717531281347671309299389987163629884437819671342836424179198664631775530351975512503244070207725140610228353700580397447920417900839288511708170667406642615277753920514736431640688864484368477665369100965328533731518428625512949836909698987146971236152319668659342306228855390879551518792836020410172316506997156977841725766036205866380087730649056178639338315521479106243784438134226784410329834877377061332976892332324737473553831302908960985938379956097688836304337753725826458162772492981741654463980293186856715215112920719784992677958543410319637536994402095371729565217216437872350505383190855755885423506760886973938091738479162928149444388483841856033125457951150577830568577003375251603835339529748025909987331967537549888999500910503302303778389124939588806897727903843847020342560151156409987910163566042992430136446928553533383968160558200491161532679156467676751032642879882609552049713114489878441082016219449085247192795243936234390139587655121811188757363199477627108015512330276122652083030741937653971173202869242023705133717780994014030783528425026221834681361528526188518199556780666780348942806543463951540827310387557430543505825801556398107144709528742250245205564374739016182610759146321460183120960069532119577504870274889971764654703736712981460332033225686631684920004645197559511379095957467846623767574577476811813290220292855519019105370174310580236416646074357243902790227152675355710216935319968319269194051945319981011330177297130476858841888088629655186527915734871061449374691333682459005972224565080221620002725948779926738543845229064331424745625442394493152347410220622478991488949304064342510672881046845201640283467035813019109024080890515279588238008485602791911826439322763545931530746163271847349108354952732976730667446934999572803344520458400998673666119515210701595839749698791646796474253199238996816093002649437235338635672635915684588382427616971917358899573132325154698565009704920332827775564694856771417961001193834062495115226387645993228105992262005552215580749031651893112013360465682888257734405759334486656232510246846475635030685653132646781592723725642267243350077485333839190061387433640285830001062403113241964293968871438429030180951298100157198939662830533551694156351715826241410904199792844538082030611168677166700785084582571138153841595884439085664175711797624433923388109583840338812374997535628329922070580727381816686293635500120887821728083867303485533300565318666420852927178451909018000870620713195314503475899063333979915682637866657195748024034975995870656253873862827239657185008039246240328660984850097983788241495038052313317478075594387257093627800139798227964233590458700088404844212491525335451536601796233773278167282997669440484796975457207399767567514470148892462281136555699710682987771177461585860350736965711742654115197985043444268659471690417018419855612822468366243922886547038894329936504655437978451291656794625938250201123414643142138564587528718286910801450257027441350203690472989348446333770061706282924000349844878636036525552753090938749194022227738985487469073851071153951611389435341012191863646252380741144509094955182514260762079566393756127651172259028585576301371804017944083061771358437788989986447736404685516439554)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [35422054577399292957184,37488107939049462239745,37488107939048388497922,551988661916164,4521756979304829446,4630248007552471560,37930991539330003735050,30831580176065035129032397991350796,2476144861367694263810941391374,37783417923231691837968,424462765625874,37783417958417406104084,3763642387625762865457791898133,252568005337581484426898824344882745883,168832240092942513931475275213832131100,424462765494814,305885979562548438345847330,39994558975562005877285,110875611686,101211935271,265991427100947728428831273,4268572015819476077876124324395,137392037979602913309452565247773716846504810680884,28072112786036354249226904232858165,376077810602550,297428516934245598341304887,19960089892661984801761932023075384,4233794912984699449,2476109802223597320017995993665,302266581756268718383764034,2436547708761781862111352918596,2476177510334501907366596383301,111413072454,101211869767,696978715322273232442685178464663237694025,302259497341747723753034314,29370137468563741377268976310456907,389271950135884,170160413096382637824875289554914742865,297430878387738208871060051,164844231745512195350458477219698381398,37044485240394988851800,3367337155682124784374502789721,2535604669322342036312996516447,3675370549691191904,295012141214655439283819105,3297006606999294562,28042366043830084112996,30019174585553181907322048366580325,115706860134,113023029863,11285505692343544169766191274552645283064910444,240600571909508486167482597028780216942,4558164019866112624,110875742833,2476109802223687286435412808309,2297893583935381533662893150842,295010370147111172987032187,3733767409819642805337719968380,2505823989943995393287606899330,101211411076,3387157498479257399412772246150,36159041524856930898570,4070501609533815233887969481356,3545613823508074340164679438990,3585227905355520340315736445583,4161768112786182800,114096837265,4143687735260189331,19798008894916531484666612513641108,285334240503047360043422357,3525891407391679324835229602454,35421784286646000587415,305886717522460369516892825,264782796933714012697694874,3525793483219680904740856795804,284125610047548079492993694,105504936607,128152926073697919178838690,1709659702918873674809409249854381110399653,3723878398533872699523302986407,2436545287220325404174139560616,3723878398533872666546276143785,3723986006509288627506620666542,305893654381038786748617391,309522350427382521722147505,4090301396164705704361229619891,110874170036,309521907308831910357996218,37783526084392492176060,25151356629110853625134670737609405,302264220284744117965886142,110337495743,97452397249,3723878398533908695334973444802,111410909891,84567364292,20771693301655306472196785405825739,420059349455564,35422054577399292465869,560817235497678,3837530919917458128,2436545287220307378778097259217,20528175640648286839854092550017749,290176585564254291180688086,25963376091141152090979393569034970,110876398299,3179184782133857213496648733405,295011402660312362194178782,111411237599,86178108132,4215499005671871205,20771693301655306472196785405825766,111413269223,102822941416,25151445798270825302425736919585513,233349397187904783784350444,106040890093,106578547438,28485069856414278292207,309522350535468912777794288,302259497341767517918270193,2416692307115412004495775011571,33263765840792482092897657551000313,664309609712055054976368295504261634265850,10304078169458791172989369095230205,111950074622,102284432127,86177649409,302259202175828141595955971,3909597298772546309,115708236550,309522645683343304463061768,3333061792832951049,37634654943363300266765,3763491271455589190032745698063,27009294301716199445264,27009078087144321028889,37044539281387735946011,957878411825794898019998610606665622794129744247919397,1050916911413127788609809083911615433806635,32322497081878637581100,691536856232068149970167837660586129232686,102823138095,3793203040733890052310565655344,90472026930,2971264038381188314853628318515,5665069926253102254845053983266394977082544948,113023685429,101210690358,3179184781248341435960600040247,81881699129,3441161381789242170,4197858474404352827,302259940063625286947509052,309522350535433726526886717,3724023470665280180544914330430,30507289554499599320766981722608448,290175257182488413186954049,163514516813421121634368493584330199874,1555038873216808186594644955982,124961143136669688989549719189488997218,302259940063625279696409448,1720592608296302764940059279519416838919030,3873533337514742647,10053907142862211699668272773006059621814195820147758306173,2505885651654878441003755377534,2476177510334664072136748503936,10053919126079734516321372569945379576388819310583488156568,3873559716936422298,15254224184576757635580909577704352,91352237745530222091390352089024139573410098484222,2416686261453242209030447436799]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8867326368433020131421506914608886361710777013431775490580647830948976812593361561455014835281677339896350283422841764386368482107575183195912159956265997761933345192344733924441864444759587619425133685104882696381848039607608999111997411543652080503183415701329494090071341094093793411544859679337346215130863026714214238284664516535893207911453435981777434149924180896582541212856198764134656003887308687210217872038071904133983699198734576745806646213693683348630554595593256491433813380384118862424714205632045974265032244372315444498831787367014738041511673679432106244899587682916318399256106197959392161238299618929083477827063822775507537840974026688401133343272089636606712480310390600163468393647693749898437743623550154200586228669464332751504823545369703128152646579675704986001728623977393403622090605946553255342597855760837980041342971298670550906123273027501151680570384435424435618473456933201673987076316754975934944597674196069400468879833937694901137569669141008993035372403186132067340177022480918002593776162906106206439502839681986859113783418102028988646375957389171565594356601827004873705817688773892484600598755066629467543194742105327377995236652028954698902207286652234908268282239410537123571378632960058379893136336894770045333694898348120002012994835411683089858695624664134816402299154705203028866912319845170836646883054856598946453835339359705301976571344972603617052652976498585781119269887259616743509344523009470952297827120761222160800021269153282845865619075658687276359781615722206942431340381523544772623698728101186304843209283986665168842431955482856664783247933699756084486573512784459004802783888902994200920396863147331140339306368181272980737440268092917746105928716334792817102293385001875249933712051455943143213852190946170694664515563579842774091098056489016962859791481422231440592584564122361677208057985502183658185178346555626516422194181551317618325501411300800358211615480292548706079066631391676117462559582476545016607723777307992655560070030894095517839622501363688190091756347426114877830247176656015483070954225423710826070991247002208935481956126714842461057293571027766688436153953419040395102360592700830768247552927800776531983346683523926168503780789243335471063195708914214990728854798705840302324021475208245893916486921076450889785800030288764328526887262690982482138291251105307743114934804593364485369128661726090841978697871734374533478862989490629429953337966915662285020731837826319498645589656775415503635610504761246676543294674543437408977778205830438837192233055814009501587941076587512889225531963312997097672751258213086154336548489457699016948603909689516384219560857504970171944949621039125909237187598409858189268445707035651839237396449915245897224882612854123102395359407867932672911361070436616355822015131439667060984383017340632790836900704082558169628098947097313182137086120914844656563093587599113578805530297185619111627029604671112684031985191402333795323292670561730007894002349301096149140915564173939348445769727567069808651700784053713509049590381092857101437672966149931469862948584494507080315497764965589772402229537529829915271133140061841258429941309096520471440400945131082257607650073687016148358670064513996674420042556117700631644495968691504848437868708851827583205005814977684802507646952979766969525830967382899089854693735227832144297281575855090867558292523382)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535534551182082530048075535402,301057950742261508165866545,2505892907718823525592174826546,18377191672783826711420999311866736977729295449,560802744472667,2525703566859698223368394151005,4486097646648431710,4486097646648497247,3525793483219752962342142481504,303468865883200324841903204,3525936137647077123700678595685,3525936154175503944325675488358,168165191849323731584205404888500966513,757359659109478118858091830422259516313676775477613694,514598557029503,757359658038868120102432143180843496554381963316860043,37339470982985224524941,303476392154808790916142222,9813351555080993476217789723864133850349343983,305886717522469167220528369,543216461681906,3525793483219680904748104553715,3525939764424445895595655304436,1862084288149951202783888315643,92449791912734690813248198702848810214455098119473,1125496938663470444690948135722683090250849705025836341,3525934945249684307706268226871,30507289556917450959996240072021305,4732909009540764084163893194186825732251212906626562102595,674682582624798768240001558253367828916925660723081417891665581398,1862084288149951202784962057620,4594162059823224214,2535609513438380739713577194905,2535609513438380739717872162202,102286267803,302259940063625287484380573,301050571450086497807177118,4017560546137806240,2208706288452970494462765798818,302266581756145547311453605,1372178026444600354758884980940296705381812,26505307915917951952384963549088819342697199878284516798686434403526284799]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 158470996873132082663434388000186846548406224188610283940313510916357433151065916661662416755313715438636369003065584376786058024927599471932566108241261492128502344886552968637941177604829560964575657082087095011208333779426971278137696334644375744418108580615848388082711265346084244524897280112258012832759233880654845445511764192789325274635003631696151083884117743153571145844762825119200207732100359475104551971313805651061902696452106472926701222980630467981125268464635936401809503199642401321812833026995282973281706570029722951340264665445134966043510031215947116493138098959891797916297927651777691630477060325433666187360291564771891103342439881812406315952700388765227961342134080983430452846841817957265196605166811736270080913931289043781397471875921185221756847782024277881578158717698057180024836647998122559043557537469626203619962031080720760287561999830260011011133537972050790901935956470857545635801934110283409595360301368226619844298690436470632043335473144976149436718863376427842577794325082390964163844455380702696188293844212008427974329391603330310921314228691042273651162699984916426415791311749850636284211738626715118142249102339820491501428172708303337019634788272255464550465748537573401632012205927800112990518168599299205964133411709544430650772859211389463404689925118566674917240655977834248463496820163092554511569006400891093007124973137214309699966531311781067415427326958940343348493445425120215397269749008933424646713765257606346384178481759793352229338870628531928600669295442226851019046512145124592614340275746897775780915139316718420041162877169649353175681166675008410990525476513807367096343913221389118062965475788406315170587991717352330193583942158249850138611036780722076899314054242963772593750306064353848074821721177253534941032672592020566848598421216798980198792369547547660939755374040512656866272696167828276251050064988546803432899332820758136108342967891705155860364838721420839142498610898165875127321623415397921681646758165521088183926604767440567533052769656661732815085071374828902425176913113427533453562429222182148982956482488038566791758913235300885881616477848108830868559094875596836234135938103899108896661903418969578867724937843389326011762043014635084104984718494167774051578188796701348691551741555772970091496950962591714043879300777203487659561505488739380013072145502225807328075677233591879214049361413493390591521701293235635441318962865541328644337250810690494890995621656495006279787839004427105045403242604593477246757731632365505863122013363897791213286047776251595232872361694942437248690085498761948574527306034270390779655120612972574241744551950220999455188111484269852066727276307651244792957112240173445247903524788647999808516106079873158750413176768895967849411668911438819476277665535817201870917599578890101460635279658491692264740774266977828924514630052219389)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [302259202175839138057360911,4269924863460906561,11463971552258693636719822793694201123192182345,30507289556926305397151620656797320,4630256836665087625,110336841360,297422760919500493176936086,37339470982993548121753,25962742190879372964783418978080525,25962742190879372928752422935861006,30505982130228837687531035611109135,1829521519083689419445159191251629010622234,81092481654303595578169957947029296925,103895570206,538817878300447,409780054101398350593865513102706999626550682684877711342022825767,4438612973085913019296321498831388850561363778072738404148,10705555614185700116612899941952748224967251880,309522350427347328759076777,2476175090564401294441648297898,115169990578,6130559911145651814271203686011809111653492992218246027211,577747682096380837815577410572378506702076790925039568,3369075193469048785,1911606726310340835602896459733,15253600135845282767434741153929185,8444842378785845037794425726703100106026124939885276295866143648472979476483224780613208584820735]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 108961576609532858553125084273581529987270819254890697294424216635531311985810110186707869077354542276106424256504560276994219881699003133712874425638516726685743015765709090376722808282213403070906016909788617980073500448790020695092321259229316009585131088378323468408166417934031347465588789641177092275663173194735799317591386236704360412889501125476363024970713990372480425294730423261880559036117317083514073698407271216477011576855514038115371448223268239319647357956209831237050378331104942522826465279692257833825758279038951729907480793169727538036000955109574276571700044878768464410685987591955249518045354291985902738221411720523991722856578148698103210041225789671852275743608030881987397932957440097820392326079150569420989881657146644332385612130289150213370392463143777332317012112151828779538636623542563761138858179219849242269122791522089482738789862031184436656283086067494977107183286253712642561462714083449938832490365134862963663032650548106463191171734462833964272006782743603123404639782407075180553466312748438560766942928220614006800103962497833236337313593175825831004508632469385443711772873216803752175626506767667325127088399050556278790024785993596021126726046909366090973122096492562464726505700506769589358407505898162578009283925212855399671947857495857854928863430860583725064560246224312185917802794893605435904743533547978247757394829724565865597495157731940698822945767663119950715835485566636513055670533236527804719013198962977674514011434914327673866457514604246710702833264141012256796117811554244679797387664774102949302341179737679155479222725695843374680233889217785053218154211585882116646726002523683134576434498926626893897424787925503753872829457310849799679277014677998369923183775114695751460659818741053965711098828772641544285569896882611412996620121019093793661234679634242682356656155374292613275966848005945141126840039990146500847624942175857303740761818171383930381160853927394904012918563773788312541411544140979518790360596278024468447092709595959172363512261761867866255844351914915125458211664495172869726594964614815146846412429093191834597868991853073839762052935477830882230769185833435960142309031898702654458376964374194493630566674118352947656319612029131384101504203043229131845638540350111190308482107307054182777217578254770066969574745146883554882504045711326219503782642668367342483206519841127992144458169146712200897101683020025825372441555624531082184831708308295674277664195757600397200771380365670065326454391705523915419457078052554517678439811413864813962886217523385743808019284390455066786452680954321043837156397759526636525654709946258172245548550440317386481696334709552004277583165796331155287278235288960358105459660405745424896741511626071716056943426029957189725763320869042719053746399137219383278115747593766111800950442884677178200361586537739498578510333)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309521907741522755330185264,3098751450800822367,3260977809441560672,37635663859645491681377,301050571450086498612484234,10705555614185700235484158080593958305152538877,3525959125095269033894309140736,525612465723649,170161873994442462489728434451227777285,2254198566110589502439098552516337166588194,525617834432871,302259202175839138057460081,302259202175839142083991922,36306561434251078343030,114096773495,3733767409229292945178363042169,116242880890,613539837319548,11285483900975805087463339669061483127038450138,37767629772641878050983861421376210470782796965040169522174449,227304768017727853378050547,4610306368730698004250548581776881121982428699885858068990,25963999937959286911142716488292863]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 589268953348425311894090555569726351985618468322974033890269553769346906191678020260831808152381798257916063754501307750985515565520447383657513386514671843205821439166330149353672514035756722713559842874547721144991858053957303808220366618316591025402525424664840529603334663523173577261018458010196497812814249192874841827536937421434669721858386839618202493101111594486656716121812191350325049124743299202826630984632202906303749067756193724401974445691342451160829716124678543754867503160943498835944596314020282603348674961672200159907638753712017770669481708476671253755349027337547739208450832554373936311224344014199414858038300586786751324644167474903102734077866138112881527356439166032552034798313608430693222310126871511152841893508451282061245176416123508567474423369651549545606167034926997853109284296352845706865603477074771737448963264008607490832426615955551078204099919177843587617590078594939880576027963931297250070266810979261411190319477763751634598596712953967100251785467249301603007609379038136780733972174152579754455754473256661538137529938577905496476298762768178029780565098631313172050048482419830773674451149057727410340293464043896894163861676872074242142161864170852634575601788411886334828293770718178459864398908333111818613079218105257519815395235727993269647229558460716061591001013842422480539801269154640071586156396095415535957518861270790190076453945832931072456959421201678873702734577732785768542901322354162054765208835264154946051545528975688686521923891301429280438246935839659826036036038236508627487331057791661775218676663069476383234178293289901053119248033635211926330106104814002929786002485263853146621959016236479270478178997791885236386759647272629813802789056795962573091287111021916779240502612087899579796255019722034063720063734418632514605495597591866656541270140824500678550861309602096877014240873922544428509869322515529704396167560584792884257746299682615618170892280065140185078251423652435895674046361880550970330031036771202165749789370586883866099413856792573044025567809756000018895005003925282904225004420564493597221794130811550273081030979231020540253921385031757615039735222206931416105109714489256061828560169589045520185767984940689574492803602842758311445723336020005726977173324235502688307393055341790082319982807134216416053658603314273075754586245887278314936767707151287645874176907288444643574741117509551416606178423435636056839474616571276273633502541428621309742099889250491545019966442301697324238051531358028423402930085488201699736796683386444957167425606605262938376985953250461905437431602214823650197538617735874786690860800587472538974180128988423585941329647546711262198645692091762270018419039874975811082199255581293290668537758211876738426033335351095485680948018750944189128065166783078538408708014179989868107874875770472646295945146740686431106494033200484699833633277)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3367456857047645353179303516676,4610306373115604329678767206521967283651003436553034799641,1306830519309777846266223101412205012359880,309513495017344054816709325,3477168186423909070,302264220284761710151932626,1911598259401844481769238436564,4060585991253355815747913456341,112484326102,848835325663959,49588541268142095342296,103974409429161972156930777,20771693325833822864522363108367069,261159709220032413099563744,1377622546830671131713867458353496593144549,309522350427347328758815462,20771693290770251386862489134832359,1306830519309777860776874765693102871190254,556420262861551,309522350535433719812594416,3525959125095845494646612564723,36306507316255201630965,297423793991242611088366326,302264220284761710151932663,757356004463355000276138911434364094043912920107195133,769333376871837243337238189824741396454782120866618121,398071260977930,20528175650319398122802536127306511,718437675757020686324638847626663499806815529006701404,322075131583108350675049922366812735633023801830610997356085800070535510629228,3260986605534583661,15603934672380630611699010648285628189279180108889289710105479401157906284272368786348,25962752021863695240970718227209133,114094939054,19798008894916531484673210388716463,10053553918373566392643548861008622008417358032292610120630,316485394453837230403341399665008085183005796192567867598709132172656020288789112097173947695292538200054746056924120,1047162329793676314050793446404685169715499541412055254166427238413668664962418232801641143287,11374741342901399516867032461977740777981516799]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 45263847391735038275813841970417356993984836582929427325726456265027366780326288761341529203553339049052762902244129854727013618959311252571340467513084197179589183500446549325899227100658846964792829407488367354361299238253870542212688503230859893734885610613142369670041730831726846010119441524006139312351395607311219554006314724829544505196074442186774791658374756768521121615052226236979026488566171578136628131917404632635796424132113492078774684231025785000211017844296255488622718939849885143140211501717084197706901725012742857933664054700493173072699801247402493180008817736666870500992187647491912792636290633704128803535119482017469869019002523340502191356566934866474120539435009093155470962161969028082207717281418693341931186978032561778940400441865099352438132322710479537525475110123716849958442304226674829658325769906041590344369442198997406234023401605149188379713505365400429787696771534998737620793937098339177441425752579205046559177971038034944543583846891935457868357694030289762255585449095240457370566371969194190806793777821453638502231627535267244862556293882164717736277397279318582634129366881003735452440559590024311971471006478756769951150710298894659555434855989545721306560621523723668717838539598141908361953489509266347041290027512601043065344849024396538340777778246303416507830733909543595557219068532621524004345144457601041886362590725779211572583341984698933882274668726413399849951764375010371008156952389117240911176115848868163617002941306996639710329639354174704845189852517305214791547570626971872608638263993543986767293438600321639856396027830191616976838619232241972000066673266445515678329273896461022580515832724290686942642422788349989214695624262777135152954330718023275730956587409593237034573052791839123264540615270596842153012802575503480640005773014229082868457472411946171930981287338646074850689264588027892990880643215969979010885022537699848195447684608919434215218871090316235773700445071617213431182257178487478244057557432739710303989487269409349987131058680345270941646844835600310347592050961564722997490384820491700911178412226961196104070129132774136461774964025749535069854454452290942168707137199324999045580510299666766437179026373268357888907897046129726776328467767767916456877971857105284203721782072669424233012288879154678703742095485034685508672413659738406790636213015965496442128222142875649064504753157392893851066453019277376527862472087367940974737592379810459925012903810997879879309054619484239612542832007392676185781936933463657060040815263289761258337374587680694446916959072268637251260789067329435275948723091412431644402257325902565976385599108781566192178476301311086103619495565629267663556189835205599696657060246841656658169290035799551706824694509107366809525085356471522061113119584890662307226160701701595618829666684690146603268939546516102942801330213010955888711803111291800170089966405483214507362328)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2416735828444918131146063748229,2981114366697530317484437544070,103974409483205167685377215,855462460202218,348184803742998541158292715,25151356648453666738968737533435116,309521760131561170316041454,110874041583,86177979632,295012731618481804732931315,112484982004,3733781910583041524623105072373,696978715322273208258412699375977610353910,295012731618629172310711543,168167139475680726281934315785010060541,84567039230,276875449492844469414927615,4060590826956706340654743362816,2466195396411344960577848712472,4486097662754626841,308312833230977064569085210,308312833230972658197929243,1393966071681343049359211852261812227251487,308312391139695820265954593,302266581756268709793832266,302266286428096384206183755,1377625206584855772932120388746023237393740,2466234086612419232978899836237,93547211899800231961187214213392388523726851415388,297414348123110247667211721,1306830519309777933312423942570853353561555,282915355792095772847545814,135413860265539705246784983,398071261109720,1306830519309777860776874765693102871191007,1306830519309777860776874765693102871191014,547623098326503,19797493857452179906622339875249642,1020756962322513964130006631608417530066070702363778552,27586543299884012015053774537760252,422944691788474907555519622267905523304928158355395666324906188287]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4538616319699452154122042222625750823211909103426918166886762676189763240052397869552214955675384676715883792015781599281702962540968751023816429119043005361273230937163636045514124142037313406906094512212885507564664408217447249347961358024141373495876275377853014564130494063706855825979299686880585194363432998334243416595517567318912670964105544460446861556430600887554457365895801531241744575477282791104671705642350869337367514481735512252310597076009092260449242546792433548447767115671673308108202063645081651810715662703615385721841037658490493272231564535601308292642901617077126265909285663107861971081898963268148442236348650028007300708325754795347130953509801560272781705623232738977152891208936612864703970956933058301041275948896740020493974626534007463926541761057741919764077541798604257891169870855318473174350480255655153805135065826595861860420583417771541955722660350214959257584864071830323387597573774945557248139240046537436816223371513587005466077404343233826620424462907360563415470285890270561158376540099443926341427790941991775244206400461434831305135764510650121985582124296420615876591771529024793250100965712305140213383299769428295884494318036538458173102385583956097127307787413962277932542662701628449292805983943763287670206167755554832301787303436966803352854834505021432209501022921033064009784281295959334303264316107279926163563355811192039050519098287009481319035526869813724373803164046955582449788829111173453826696483562648968271702184641673722421045645309923594233348563061258324560635727388871962908195970258879848731803029394871823418547929007810336379277620208869538658681444433050703530515696375126103466149881306353885430344266206075331040758869082563189617565668088881802873426673726477637202233195222745832122912632689468712738396615844608202589892292316428193372505320725638701525462594579048671253802772950119076630979020220481992242004114122381605923884504170491472019226431784513929143634802702493019899641473221811957041691074450230558395825439666583094395689743837477798952679458057477270116188941957390992197017836032516287321011289721387163463562158153477770280661689296425513833321764823832763359371360540774895449657995938853117749733749862076789079026094113423270634677899516680928006048369861774313129421870418775081587237266769068998324365849287383808712496962249152878140097665253235756883502434198322332943538067470123516078108280418038420446453987285261617338894510216527393963352430820993299697431751966556802311323003283551510394376312885756198769462499640951239794870682294758962662790729189926227238861603242925810854132275173718191034787187230521152023134428537348270472943716142715073474047726059910088358644146202904142215138588139948439473473512530566738915002213946568419310282137116391022111501767697773958569837775034910397912672630731905515563925484878347311750331267795408254891477155579389)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [57260711428554146192903,295010370201167567220514312,420058275716617,15879524543437557623730047240195738077207076363,1306830519309777928476720664112336654737101,305886717450330200465972955,1393964741723012134693332920130612173348574,15165900699742871177757420676979080503212252897,1393964741723012129857186883781124668038882,424462761402096,4583612233407584117910244097972700059933422938467801118906757065350899,3367337155239348846026281328372,199404727513667443779312955407941639927,168166814848188347350005604354492768001,2297850062753719676750562336515,1904777181466124974834202250044897310112283692855425064804128886584411020368944945,305894539626554149828206388,7601935234679741121917669512485632933618611776726946324285,305885979634685230510120767,168167139475696446598315012708301971266,162185288936486913341763872886028017477,309522349994931395518701382,51428221616799990435867395932337371131056901270103392844914513,309513495017344058839834450,7602063950224085729969717507731544006716293672991536062293,2436538037355279008066840502103,170161711675737259902396998080037527384,1938418523693341162266463522336540906889054,6277859092853359439913654458770240741121063498139703123813,170161711636109879132957383274063077222,20771693301655306472229779616866154,1829526171706242766927736072412010666794864,93547078062648643788535030761087189109388104900471,27941558720266884415319686650848815046776133105445792232695299924050452364,1350403945161003216425340221478259783311246,164844231587036525147344460966173286287,19797761285142696344666353101840276,51428246235523965397612862172770058495794608306131759165808538,421300193161412324537244566919332319197548222022863851287915208603,2535609513881102505116381749155,309522350427380325113798565,96378527654,691532202716999668798188919050690333286313,51428246235523965397612862172770058495794460696108590223269802,1897366487534134808040453119439821163003446515363558316350646811393998491510972346,231612120033352657731557229839092543810050433800574253262504939647391062171592,233350430349666098893135822,1383075706306169596243650524668088471035868,276875744892993014443089885,130810061572923127296508200649235032119432618909668,130810061572918474917373493479268696228747631599591,168163001349090165161471734623585837037,22464747553783083075015320093568349703092614573079034434270143148734742149062014935036,2505888071277513198734323326975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 704096555611280951601021457630908393338103714401472099695917957577073929161814453236223361547455619875474478808795008079582519124813703842792546238650244618816184168940279881624064780666873625059687705861037336978260065186244092910666322394583856561701858508758839275659006532606786498474496921038427523169239484735025638896585309624428121661891655627954818764841584493988197440499409404660860430174096212305321769872663576405972806792697883969456366388539905327209812877917049775539602007696805809919789658071573299987645758755148757556150650350788906046900162988018343080672274504324940638938510631880334438575618637907940757567493033420308653724164714703766023435816932550237569460392646693738042581981648021143072625563039866893129015284318873353468071886495979903682802231221771613825197013079342484185518621645148748015370069776336807035591364800709395221217286553959551034042328230849637198116692001130738888950762686268666577646290077624384192058258823001197808759188162117285149974361082171285383658888361582440244996225062764452977099892666078249025196997933596864394306639923881116621231060765954547157716237991766572352245966421850537538050084784072118987847249048642752009990226800604064803577473137190152423979239034257856170740834244670315886683075525061984314635242633186320161840088278456492330533761884737351898048430692589724422160830735371373313347264499306740186671527924558337189609899235917133224200192852641161674036954238050333314661177525039692430054464983121634975443389370664059030038837285762109966152489689032371755480269675422256082635150304639065055717373793224942097601644608936008437737373959735635239731024239828732311648490326364997732134225924728174198037822405400895940024367366622687258697275644262290884589248312130086766149179636735450698856492977319289054185363254410318820861505665171572905605277868367885835640024973558225956197514676753950039911964744409465514295227534709739688498636397206566550194922414408594958087987034017785746654575666896786161747184675813487069950389125927515166552451440120619772880950078683214150938962824843231699954992452571249178396773975172494113106958534213826929707512687991505625610709382190788369992632080516130143044964224955502789483584671257896113241945344976653548527771963410093074486753603800076606938881804630280813670628763554846398618630391844944517847018867903491186797003026252584968592491143331868189639857538570059995086087892355274050164541287187775934504907164114511453517445002857273956979072912836158177365441771124388189037096689368129714111810171054026891497406846542636656149269039953907864667815257817193574774832872859607270515170007014591887982371877637656646242331583011791406337422641112990308884769135059905191172377118127090940286507071751739589873480157989673877058433037665366096309321613507788646622657767725154062361944867399921829081294324095254510468128354663246903686858765399087072199973784236136766040966088380531272)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [48110657940855061651460,1897366486871243562041602553775815448177275977937545128819688413701553130301431895,33798308702757936341080,231612119979399853301307369822623261994485461892594174308411259554174112931965,231612119979414663847125416983294809143797054675145070968605893008718336139423,15543226260449227260244808120531480151468244898387955606775565586338653978554484596909,295005647258153567938289838,15543226265879632347467391954450955102390113311115969599698693541568112092210099986610,3038616938332705254593911298552490933284626235448805058133465906548171129911288010,19797969280831141705294171406475467,1377629194593440909500384871437344129818828,6789557829291315799174309844673724571292224164425389897865192685756076446927161108760355837048950992211681513,57997752392816078758122,475122753861261047038615787,35421784280022890717421,137392617869762125636128493184473641292146146582773,237952743860952050345676086492501516536,1377625206584826056324924623715217712554237,2872143000029317639703987593471,3664450022650534826020229947649,2014643092482396600075461411792976412287234,559497062475306666801768594696487548192706981134310475413623808271,184028419225844562208991907169397597864169487046598139489126752637556937727237234175910175,30020472107501782376681581764485411,116242751780,2535609513438380730917484175654,309522645737406291200909608,674708296723296311497072832613757450326697328135925693737664127307,1071642066658293916642685550452556949141051108794016083,1507584683027656667378948347041275606157637232490622511539883658950730586423649631942870180193,309522350427347328757080419,309522350427347337080611172,29045579300823467150449069700456805,16147149738279756835104208658858953865759236465,4880227568588776957511090839374247264021565921641328838239166704787828,24502240317810002353551150207410549,309522350193149154359714167,3080149578991026791500423831929,20771693290770251602989081828237693,240610795382999844989780835923973218688,757356004284921804800507974864210484065462064683819415,79795893108940175497634203,653698837713994273445478801821,472846642586014,28883300214535773545715035251450271,290176585600294088685789600,170161711636109879132957383274063077793,1393964741723012129856891699809764901560740,28272963864672833115482368376490714832069468154740261815041936316690637301,62276107880235710299911967697588993895610304639360464753730039,23192507267432174918909117367780420119106486993623389252418596500371752113568844030463]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 59535163814632981251972854415916221090208380977471893840765337186917002699094633824149056705883457301328504190666067692565516660607332310533296486136363946591147871027114613549339938028792244550268481201189282041607497250262865904959285078566588275978311258084583859360932464013480509861814713351639860103392237086501886057552114887614541947287619226484622548451250677635037560691826510517333305727282102068207316305134625085873078617802501975059383017457404252938658350492794345091553764224240302558923575650148640565293715516029861964499614866831126963334178431249293835043770138470859871101439463409218022190948655225838940229061457512741667513652174661937078247020417509495282419393430762290322906868798484404823957782936849512522943484156514841125393545455326927549818381033055751329853621521243473697882636989937665555523470931187419041653795455774505373889047813293440435771125863678261361971095835759907011848855144882622658603264378031321347121480625398666470406687013236120643707338827792161584843009993716633066559866344137736114006286124436243285860160023034977521303962099862226366887486678925682512921393930369543288932519018198764760854182615645246787244169672427327063920211255202387473821320294281921143227513439295390957798730048718539568699237033318887585396690861692517927465858308404083806048575659801692608011152590399457661740267063211083612596702227103407211672636546667974813975252989256676516409958887710682407658881683855824288234245850676516964212225708436122871415156728815600110540767135899640254655697554479121395400645356959778987883770877874221754784892358212660515910136228161587063055784253174359187267024274315376803074852715246526171235786442213622678216271037439814671387380208393638334767756486425571995848561980126867103056393378131898061460708029183633368759847269097071582666756660280440604537962411567701389960485348882899071765019064000474555982371800578611534761255625091037020317388820752918854741335960688190507114327040500399232649564815531139424669855469118906559439821705623132445723112098491433713875078013830456127512410217129360952872278374068759910731563913533540918038337091440394254822942963719257608261672932873507136758887863097306698977286364037023156604110191307974998767046557223243991759552727509594420235372478948110741988039736400910532177013485072898432048437945268360892126513037170081406629614786453272535195449899226486263504789553434650200201537827404396878446360265399964465281142182354381159775282212992701211028354719245627552744325635541963354447902945515972050122511932515194618963354285181651176938247133099729714200369075937419924944837317677141005332009222878332342881181222833446662878630453111135363002621087418374829604534060558742829919809183006265695200256602998157013805183945395233105632422352413031778922428354149072678327308499901017468069244868132333243788772366794758355917871223873868841)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [50825497310434399068025206076334455083707357943320229196374879,315254081650103004913171882541550547003760200277832733883417668577380648015271945985810251763268684306636928501031898,1904777180582431834750815792249271678725758336425421942715557515323027092356080638,295005647204103766478005247]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1628905367163174465219971014073227602543695890175262135118672639427195496624203674260574498006097754549321922902745253143117596720210300032357582410584973385893754333229626324296930291878117274462502688785807300295199462937719143981416192336588320069873423169368904240166233365095530793216764568019659144559976747480574185416233960775186011311834121904095866246035476182260181018137848047466477333691352403316051578134456816124303645657887210004334319260623309826926863978934315591808990381445651236416531896415340789037527773186892125051781311474702798706716507577924835703632964610414058787073328636311941372511669305487847197472735181167992589929661981018445539975899374872513969662254023168832563754499992831221332516957985390274248847137539258549389808712170348995153433206535553597066605779228532774985856521299077273251852732384427621752885059074946115866787404653863526551424360543130672582470964554813205386522162859153272409544292392562384927723159190002324143311735611400625933094385769898657436973468743085800981531355033568044359247948144035830317551312197175244994848084700638385006583381060809799519226587649426594699866226163437496029904001250319142592397424380672679201330216303221775900197417039939871376283459446463362560505280338368689742140132588365267447213831133426372687304903800570401238906982018083782072476161281878817191336302669162954992592742553358954408546861896091004763580461498564941716893131198743272767417588745008507207041845507668725367391181101073408542798567004901995724265951389175881792385567451224251336277908239678228008564453926974801513690020040853814471376402375083007514101190157182872039112085621516754993531921767003805036881871730595605631666366865483827889156941756217829606936917047465906243364719125086689682495965199777812357717514147840391623156459981111753857064065211322591020366473536554348718307298135384957096823702001524700073416058110624679740621010632490979534434269731311066034163171907170021663907183225866073528783021652852478127947995384706508707079039328053677898825825763332200358082323913089293038391324207771311911026859634238543186195357769997055469205536560933088332131328556939480635536704041899188756303104688990668546173944062627036983437640845780361352910194935591264242368919720247070757804463032605061856952516155916684085984899307084183600558275976603310973786436941481728041883061314973442414367906737817332808341937424791902242646092819416132711241252889859606173440750694963039169535684494850991895135482547339839732067084125253140546888710119149881141500060329952955219065773347331238806783918753816691717433973415717344384161225778147422791752380626309127663004336435305182785196801468082090583886499624084519719591572686998207485250534653949)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6204284339652636604983545663615040949701428653084408849501,305886717522383378470020190,28272963864672833654935765999729904712580622081881758137569780805585380773,55620057634511710350637862658115161927165873423527152784774728257468995587567337692312320689454787487023417664955,3038730016986886402824756688861192087007734172351329091051928865418962523579000319]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 29798809695287180376947664343877542604817080962917359385575756992035125681958734250969639512156234612816917307533799234900165502605109830251268889082618156656823974487046227501208547420196069800404038568413143900685908053640491509696639826234667557563536267555477321360538153310201441976970872068216365358101116310606259667872316894450746714076424263927592476249171784656764442775187517870538486035588861178086452782615991191294260064482082313939481936731973882872555331199349223826316967832220130598931856970898424138717433198482536487620145869233378711728227794099687233593228284136872792853739294241721085439269680200647718982924435469142287123231038950755145808859745708835901636528698972279676688442515564816262758720094219793465544003543664008775239357096519013452242159341080315502299467264999262133416273135542192333866356951145523108156904205086497777439665682930768302935682762754955419663835754069430651847528778342012095193804796095965213546430673686831094272210230635572908126101609796891357225379921858454421199042061378458450332131255734520006171973036136309979103096053936552823492056632288234023266585612456632569486622165801752231002206738092690940769710027232068060121804502016000410870975315019580406374385405059218964105904612154437282003649934093789840375352523857872101195143737418213702322705228759439585061891695853172322312905657767132738193657577129628111822979565314162081555956776766076513054817384247394743792104692640648402596125107601733815888492202608186172108179092762578653677612744021350152380716127810900145853626787920423247315785131759301682671024237994529263291796310798551940325510592362116854450168443672144956904836621274238920856886669943530875163280499454373440454773770455093432485928238263417804847371690122706547954102420361804310093782098779848971213537443236636716690656578981676766867691882434046966740991360945645514542955099039662537556826211556471344365169750600810169068051879640831443333699500693527416151756067040027468894508068169172312238312762846348919767114021047938750178297177076029811877255551143380174270551206743029031450651123340273002700590095342599310154484917761056886394486768427540018939949696810955306641964685348541241854997499643707644527284885874910815519196498921750915719556913857815395299254235691216603037862344426956671387614893366493342662947738955602143667184907217577531556819668033684297518736507760899354941059642758706285745105922589222153185696200472751980341736942035008291856515484097500312317062889150218018333452978687160718997276812613609551759029066255503203749170583081151747703113918095163310847368343649365314826783307941021447099893011478369107585863950089123664882057540436316713192088636272708760476652873759384732509825382321107956899807217)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [742390227518506327688925021792574476791977584049301130,19798008897335121065679019956119182,309522645683363095672465039,24339961233939865276169993921373840,538822172092049,28042438110221288941203,264782796933714012692948628,3367348039703904180576147089046,124236248284467038313280815704069423618997516641949,295012731618618168333969054,257531455787389685208327858,159525534712229196275282146255543346877,1017766001898143283822995699518799653700059387113645763,15416493386690197004341560896562885,2327560624582138650465313662665,15416493386690196860138407595452106,3525793483072124966556937627339,4799430022498371673036285501921942759168006872157836617892960659973857,1328621885994055990557289749507095640286951,1306833180362581575887111288036038420342504,9318512842287101020461481351532830451086587164800569648876,37783526016220892440303,30830500685095894941915055816320752,638529690529594900547248646381724675897114588605864511887779964663,1556484491092595157190445302890544381051011408009498292435694446847118295244297718402839619344,2377115706248036692930345412376,2337507669620128715681066264353,37783526051405264529187,2109677131709927363330956437288,3545602941995106187784695785257,29045609021056702072276827889772331,237952582958634023889197812457198102323,3525793483219752968948070623028,28883349741809341921746410372474677,2535609508272337532592290703160,2416686261453242209024808724281,684581324116350216428493278393072356741075965370737451728519866176,11419370059875660704585999731650038484687955784,51428270641692252307267047215196516467781584259868568518436692,862029465200469,206051353091698075404537793223131604825,85639800667,139581792142278579776940956694308827275133671319401,2476109802223759511187971024748,3545613823950796195718042429294,3723869935315031414004725884784,138853539361006248273053850432671667397240045807499,49820964732653304000962915703800449233716357459960100364625837,15543129903335486248011297361515040010047588895276357263084477515107048114353422346226,2816387505566913975580447270311784913980624787856752092301989078148142508889384959]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 33200741398962369407047308426707054448750380328932924270373027299172389811168928704725806401511120158507703093785387440930594989640143160666416010960473558855328498628358199888716362267716831264527492153586092386710342214610724879629990702032781889772169710990548678924960768115741083465200771800622744294831680711238862203980510918349690637532554921678866126717388080748963037404845294237845961942508740963594997417611812315314610394807431868158450546886354027408650552582190352867064104254946232964086795453212801810934626454615497414319197357487938244121453960446314851016380205474187485044813856944764295276693192420553017065639077580180673392442362181481664149739931378371406703723751052353430737539499188871273576128967782352463913491252804604134430571861519610872299645160950192346598133566461335270955763616013380871571232132188282042893828519839379151241915050037889094077246734211726221008309003827797116557482433221453751589956262413002928473695834672384370790615782716531099110858797108105838189924853404682035601132647973482576317978406032062124107971304474591310605205784195795771096509753799563463799757764807996453545243669804899122683428913452774247492052330783432110286571467328209778998356668759677722973971251220620353331845180028012724313953958641974998972486686244666230519464681204092803615036292340664196217767042863319639539104988209863808346301435376715540299195858590704490010037589751140259871916681109964763089370931673269878777763594569083228336149166580689702115655940013197176553482228670175209740594223527695139167481023391535708676153864884303727468086884775300328276987108597739112591955427503337722104400661897313121074158232381873371712033312353521714844385027618285594943094932830047530450041894261628456312178742990255803261903446880530500752362536078686546852554334064331236761191516293103846202128498092792952902458039370110425176405651218666125095709319467240379305694349543391510972939948045601300687025963975737246265842190774949787643784068411611697311541456204986933877855658733261384139118537273026675239505879613479926968253041966468213029643646166785068502460089774742610280385423823466342248446406119540545570018557415005301006226977937670673855723524080464467229239763598432908176547541823759686977356601027526555243815259950454289112504591960990889524221641995987843044937999221920303826933134777198509570563137957175540082360746952763584751963707866121963932083714892647087848041332382325407586023905653319355222421178669231834316729002160853889952572844644785597640902892019949922816254278204937397208847222035926144592725258517932447164246006504516904996246752862147404730528091478527475768195868237200286450386686340668296991719119188009973513537446275534826026110063230945684478046818405563717814936490321458252005755021425025816593557273652754869546999394673471979880817913827399363531902717)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [90623807070130166954214407662559035952680868817256,420060960074092,28052107981575534951672828604728648075514257819060329516705163117559294448,29371434983276348355459085185133043,264782796933714012693473780,77586737654,3369068582705441272,124238924657035037933445530778989215924212600547839]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4806882450480779656727408865559794119167101755633451640104781582980972051036418975351996052074632737469208552468401561878326704720686799293556658396469734413010041275428547551484535646662741856205696248500014915236187854883944623869384798661434214702728243350627309930925353225693662457923830419356982306238991014957037473033361090249820513451100699132739992829161768569150851975367871573187753121249353198296765410462595116109697737523977258802758321819123336015873565945309683852865318310461335630886501465593919231802712080062705093220292765131018176022085108613457959174284051663026988413540993688139273960172361652492497566308456503184667060123755686350789888304224183837221411222945991559058920542571013866347521874176651836293990398506036398739371356219134402035492549253340617782282290733148370896682846025294221579568783597451768933316667408806348717867383232845241751131114510367268338583590057446339758340367247013623573331110538232685491406880243603419940304151382359957275487623470610634810808651766477260575433578419851003505695140890458027038051469619156112088209887426060556338655539597786489308804278116580906250624082102769787144915502536465084018928594046472399760967646348654855279336237866837933589928000130079202882631956261685757680567046451815214313069179733023874160408426767214028161931375919386342475480750631246466601631135841093284122135000324605724227599147666876405600813588958124707913800611379043859610368524990864170833906975251141833340264987634258287002555128838675728286858276596213028109644213918396914742261158206707312920122745279754033837888224848239783472833868289703899331792892859300740417897437387861404740069373026468183380080677077663655402972440693860885949505300254247408863307422969069248977280966992884097767247432816141009308641389570139460230788989501851984859828619410177142811548314652747465986817535572815729841731723426504024807838148321032084430786121764780713185711486500978301852505588238212301462119695534140880079129469966123469021384612429747977005455375077210758196253299830472239105703309963447360778602605910811864978042341012026146394902746339961946020080417619443752999126479214313501653567475455509588852143157605712995085551221216737953044390917122283676815909527762906631118386072744482031099413848355141291080261282203023111570264656457125736084398268323738034503591274383364836087278641448895972780795132145302691037205543240965082541603158745265128318866622355649688167599746801046646044910467433903648094754639070342404466059519471294115154302662175452981712417908870036902155431450462618841304776891133086794718700416299414751413885513937220695981943347368738893221030180562948818769341014246772495003313972463563756637704835974879017205996597274854548550322134)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [345606332655089596603317927880769283679344419673537370039476883990219021625870,1399409259918374648535259816136813046278686,84415795478391527476176748752240159264,20528274664969621356090937529215750,310731276174869182745193223,1393964741722655566853817956724445484690184,101210368777,3733769820882015423174544665354,696978715322273226391857163640258417699596,10053817348201613843975052647580609765153808931116121631508,3723878398533908723922275445525,309522350535433719815777049,543216461097771,51026364565966772852293724105935550174743105927371267120966454,312791456336229270121349205485207747365088860837687818810844869142829151803812069194936932142880784924960555432225725,28272977366041743943201495733098678991482077040613968062988856283967532017,769333376648829785369676058250973025429949771464453112,295010370147122172668816377,130084931228140043428666480489183835604170978765823]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 658760907872195847638802290455539237302723938173395716721551548508294315241728204533761035661899893569634195518157726791371765696746722288776316380784074975620857889617750734515643728996137030998520375887590797478322528111039011745166455390334441505899169709633287113580600463700853308316137606478163646835315756842654456595055461445000793313552414698295112180687982457264947237343127935813662716181536917340370070546805881849410842305692338572195029065557077300874732784428056543566646111829503925865793608419039418239485777800097535228150682779701156801606766809093344834836194971208537116395108596044973497131915025173235487916370012619660461662652103242822701245823699751475624389576887541705061945510903639906119422588131420304416957740282704861047378961658042643342188234449183712993483613299816941744455011624494881222345537749192770575711689905095814554822640900665592647600902047100122059648780091386750289629556870507313171689721779650351528460131943875753930038594773495462467534736196595116832707322101924766174037279335687595302018153394545657152025792196320916207597469703697243507926463532161721345280989479833411890406204493448835295740774312363263775842329715605248078327556548521622929772678219093071390754653862853988560343251856758727090534677908367781486233558690843350275269600837090082661628904617939198579694475627976641291222340390789660259079696427285648559991650095472719242977797801261461935677993192974031089222933827552142806544954308471523619384947940410233760179397804785667999302509896732847366117507732062782167735453856318736244705443284525184015764617464575329981707489348418552565135276072298872384034455351557311985722442174365987999341390501865751850038838211764601910505977177730581358996105218419627153821366679176547617156344250754060911547083239807622678182978008357012208282151778499123042935878663430524369528289717819874163767197835842858337465530205281913753489178434691904769314301940271728515523116063334947938323121597698181125630457354931041826581154661210397719474468567185908221496005530214577864126344081686211916224885464232906022056592274153072247319118135620374990187412569657370064979676152995727637644779099685111166416752085970117061029295708313110786238379531610963146856806689857076288049061976114513016956041831525656622528684412561987730865242522207712446178675169028984845591033713660228829279087356756309033711792920010615353898999866869994388517913953627823775450642996807536270598614118922542567528668923688937118037902742366078091075409876176126546889904598289336198308283344110258131680831514380220380972755721307727610774510084211773469082186763820171007019865930838089607190500484313729004013702671399092372882089580025487947751323298458202531760203636596577872297146833226791885250437163377295616565450155422648517039710372289147717622)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [95841791025,83493170229,3119739471842978618173023202360,658865096222746400382963514737704817699899,110875225193,37045061771524626394219,1328619891827385270554305462116319654194327,2416732202847744537838707059865,635530069879962,295012731618618159744036117,389273023884566,4161697735454436631,9087470332275108326302838331419930,9087519874057114649233279112326429,309522350535433726526893345,3733774664850516185190281850147,110336191780,90623807070130166954214480199288876561520701189419,112486952236,3733781919438559667073521167662,31731876988162606312753,137756342789758787265665204417054476141453024603462,14814243677395797247241272659567901394587483388660925079789784641893873524331094748517,914759430151673843012253943252513082387814,4197788104585784679,3327733957856566284409945468264,193611214320889756655511280546963835535134883551130312201745629806564233981319,15057314461881701729713682687384210087854501039013919561437368729077212095128239615393,1137469560076468859867162474416910434884771916458896814,17355382022014625886995251050525671795744883749850670133861198541274249884050137017592676319956741298853068263581446562639697336045645311]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 32834109308937335725832312511711163622308569579136492199965791658410745302322714717447503621690181297857206019189620995848182213597246665064971662630457232480421927337995606946998321318696025572460132975208625870325898052201080642904611924469980588326181929437489411898705913202175451954518867159508428096766429318066878351140419888098166007939437787000539158961876233387139089427928239556777745926187203633482022059490828194088192663905976886670995948268607376623668584429528034289791050936670672516079865489099101462552486656392699158229968676145298626540160891958324157877126196498752975060878685160841032886822123513719710102774797085291961288919605358462285361815737645256803310486762168008483797014303260391236974937440782389673308467564578858603697406206258907860832319121412783482985751342173016348376900920191192546081664872853136167601609218631372663641325511489663968818880809757276655229120494675136837988295034448922089898253972860783292758537833003751558242630032043571539399008843767888557485346013518415228187334113260493240152798760081774538652484832911438498778231448058983617454594891258663393482828571310928210230832857620243064543908340152858583353449045771568132151204286676579007855653039644266748299052049742734251991092432203019874099087974699445040040030070640333489691953142945757115670590151481938025817968473506025883683280331482005574732437047795689645352682279646615645871970541341098149702238492287167506501044107597858388156183499619192892308515799351386138436352433466154276041304755295590935085410208610586220100869303300152398780012628091119901769177615296665966403200193447369095861226691099496390252092358317649285348800758285201765002894704201135432609148709491256735981357834756548187646122576967610156660733564720243883901295679762909534786744432282041701447022335323983879712397525973529834901311210446927003253722076445124308231742677057633076470034890387061963153568716921451800239288604220384114944637471059175749157279029459160047556112914168365744909350035087203118699587470071010021102540992893907369704574435064084929338231433400990279438496326493549860256963796319398238162601214888838073765035652970060413606334079640445721980678491708765692807517144201840071952461460216521932704092150233638422989479584494284158238443064483995492101652694211335852449503014279080953886931623888713707739280428144198913582665124395024667720943031234697117273474081832639946895392052884322744487048153090380256108504669541030106675798349551525709659203952697172664840485149766348152008808016280652617353659730549213986863579897056412487375521458942286810162923176811726513219367596969197798061958449284359466718790247228950344131828422341755933739039222957604850374112433267204762067651985809078776023534057634239529915257932437011141701734016438477256383315424692652651019988192252144195154686757917725439775074780464960)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [92816416446961325804829765003419342724220158979856,9087579295179885899371973786414866,33798272643169490906899,4017683700298624788,2079965361398698948907810533141,3733781919438559667069225152278,37634835091749662830361,2535534551182082523451005775651,51428270641700656164727268836318144844282891996297378343399210,3369068596664086335,433253756874560,3763488852275514107709133074243,45677189774092763588701728783446475291034367700817,742390227518506346963055716989373036536043251297923050,573444379790738175594296456079835074782410116315029006155564763742140529168586983744899056331318481924095]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 391165421198720128161354515200945172622804736195879441707703723372177832208656457129291034391421961846583398363701434173606855809865519383951824520760945940403251240839385394142036982373682799444737085926868715657339661267485772690208709949080297596940791367269553467274220514717544831284687510021124174216231995901125940731069060113238834535414561340836646425954034108960697925981128876354330484160748794452413084611318194674479547776181240332573819115995609072465930007170140067033517467203725471598774044094344842822528975954861898020317049059772118313804664195007656874865282483900642770685707300755816743350395026162297318104454195066573481035713890331804600614984896007121390811288074610062763239532306695287620888901050940667180517013930871319796929822524855547390444766221082208700395208629107317393394371377582699616023564270256768503578960059684066205540708913138265209813959774019429927417632246734309284737318442310348269322377847368048286923994673389994526661178954236312383901650326054098235890974948568261180356916176863392953119852390051678722741738609078190428380825095773188122582124675715904574850148708043097117899396577931421588654331096301041588428687098512363748086305787463899413065460472931719524936183110380761328724888574221782191239601827384256902973589516330855540208031480666707150497157248418748004602278036046970876165667639803048892283072610579770147810903188056462121413630248191645185384229806252163422603576959078139467256133757170076695631214580323365129529716424866424103524875320245908529449831666873536569651351813265952237778188477542553650951853796379854090008924884503423475788919557082157381614587800256485637161471163833128380459469554192754300973571837850872247121030682821417333460089227516771317803113113898310359387851551248617395567062176633515429116913272190976317660646555928283922077978113816522411159620272817731728548440701425098975800804157812214932007277268522463545968895656350710069445793615551898548077616509923851334380448544836646764363171141692561960096461390192206734684393095109320246795824418107865937692828744243743155008425345232057854789770956790262184355808837421479600737492890047778463078370224248701475421651693129500723700530673321341121733024075615955975766650020377253374827516375363048102345693772516052274936794637499962894888235716748924620201758284269107143718732497123563076339061164243775357265073054022149710184071362990996984275490731051380233103687838451352262281960096255037099627177811326053488957925614555959622911634027429054735716974934740629349678822123820727722521857459758122234495170978633895932439932604343578110461014964322976320505748481076121132856873139560867506569441371586710280353450327747265949012308399055003646984900422115914743548591523797931517)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11062476448990498895778125935370976068442501299,308312391085650408263987380,3109852876490368350158043459766,297430878405752606573146295,525614076342456,112486363321,81092482189151728072975993544683892927,31436801094388406169792,3477185776999674049,102284243138,309522645611279106643570884,10142403234178928956058096462999755,276871759855834542973268172,525611391987917,309522645611279106643833040,10304662514638166405250534878261465,696982703249669319144240344297030652997852,85080896392779477768539481639159115998,309522645737445874961625312,295005647204097173703241953,15879459168676624240752039384354393350372733156,1109316390876112628080234279141,309513052259448690256654569,20528264761445174479822310774288620,297428516934245611226214637,28042438072833595486446,35126762484450406379760,113023496433,664309609712055054976368295504257338781939,302266581576071948140884212,393668919439605,309522645683396065987637495,261155133526670056931209464,2436546502197433750092363542780,297428516934113639497576702,115170062591,80425920792703791749186790071731007748,227305210901715206843019526,295005647204097169408274695,20771663547568311732479262788137226,32765309057829366870284,2198841458487731985228906574095,112484790544,222465965343991384744145169,309513494981306463583973651,227301668694507496554770708,1257893373368916797515665027349,4090360634119189770460926128407,2505856630941142956489244815643,261158971188027715060707614,30019174585553181871258062949003552,3724005335744968292979558854945,309522645683396070820262179,297430878405752597983211812,2436553755013400604274502840614,114096976167,3119756405364967568840316236073,3332778084201673004,309513495017344050518044973,29045609021056702000208238735569198,5397422868256738511929983410149545717218881840,309513052259431098070610225,4485992062123258163,27747594231172838625596443376529717,11285467536179980158020959978836072547340136762,3525793483219680904741930709307,305895130300688867732271421,4485992089235239230,27747505066844438047993996780548416,116070899829985414233403716,37340479547388795662662,20771693319791703262242343965012297,112487018850,102820983139,5355100878553040998004368601133412,1110503754860671430350814516052659290314390193138610546,1644750936523973486896595330274509802958037564398745042029367052251551,101168356868988340256441022205114413032566428020119404652188177044863246189845461763498534896094982655]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1225540706002577566966504902660442643354194357855901267094190315486718922647032683345914246698090458988638270724241564933023794839670565156016948431915024093246424503965157846834126192199861842762079520629598925151709584232559437656104284247328154868118144373031784162887782474679773396111898023875720476574780246557952559632125384246323398380592270097969336145802094536468999289792130978124808085304298668732280156495134343584692029245629739339178919064889256817593354620421211332182934918668289330372301587357146936893536113978456990237798408782426961157127287487006629630283117632504043421928083630222986890940348179637118178261391722231890045911431181401712103224080225262018227615483378772116009722959271893512109891831737803962097869986805229624943227977932022584142399278980099570358696939586495979204526896458107919813578548839038785926042414614526872436531745513428059147499573684004413773376772004082392065128051779645428203056541525460904901233316971041237308957184685855376172993769485860562297882415717828197251080843460139857068957636464731004544077405544316911404937113013592264370373134987477451729408805601661386813101372618965628438329444237047293405798604991252755198474220939809746999872273041555405351005154776812119720166569057431223339064624055228601018234200935108494767879991964812075703557480920137093158774449586539330416452377283058295489009175289964136939121498180983319747982300915138962473888903245882822287746660152064382594070476803185723539028465198619718454160535259194380129351206234209147354359708477937100388204595642275537577840251405682419075795206316595397374813756415624704335617986295586276481881416102472135601032689831340516163837893364844518357057736692199621248627102074840704543343402023342589852671892026253800116544658594990405326199992135529626347435675797495230326088247343158935154529314605760332607901309129862053094811965817991059617871934687652875380212822953994179396635745841144227258071825724544248606928241127621500780286439164372980174766082217793156767898870407951197514776814076713117028723030650804705296487447666062834682451789754182889603152192846603095003185979048606428960652330466132754992868424143718848504966674803902211440701174684294675546933166017814566167758392823363594570471542337432155983654959537341922481266437902231071023455960074995957470153247817518286192728975636682720822181759627402041021238017678242886130922564823709139295577453631146843164252824832956922820815418432887649865974020178155840920306996148163883642341257447080641206685459529980107072825322090341613853318059868832058853805314175149119124391910172732387727862042368831873350173877798048588126032040988138013956889092412885874219921920265593739728903995101249260690905596896423291931350972177069830638671881205346308025599645799757905083935959075619652950834533061628256846166574255756559691056455103264840602661850987543354153863371224108606299138397852113052188393784973569092439640959944738887027859885261238157046502318281773045137535006614896525880)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1778765529101001655119103205046664888662240876825209471145701395384766520294683144,2505817939410822077530714190346,3343428352015842842711679199259446683679871892208217566842642374734352,272501638120482277302895320938495062548,3783299521305050705862248575511,302259940063625286948041240,25962752021863695313050303571735066,13828062789775710030798570874986193712182931996,696976717179873870962226688604103273820703,30019174585551263409874401182167584,309521907741557939702280737,3109834742898240070094595469858,279289906697023172663095843,29370187000672274981851935727333932,110339469869,102285619758,2436545286334863663240039084593,308308849382854662269252146,25152673844469024538194510049129015,551983294263865,302263924956694953518248506,301050276248127125393650236,10466981253694809837531898367783487,308312390509119294735069760,3945498561837085249,30992789678531565876365900969357890,3945494161643090499,499230627410500,3945617310974358085,302259202175828147773616712,3783299521305050670673581519433,20609404308220521720150790431388236,5442024358654124375833349520759879645194007117,37635916100806236844622,113560760911,102822687313,252568005337581484279324869556183085651,2476175090564203125058901193301,30830530399284500837753645079900758,30830530401702795198825279295763032,3783433712218764044866278077017,2476175091154787176792901366362,268413411801764535808569948,3525799529029460675010841686622,2416743088346128340199023391327,135416074415326476375110243,3801394362704343652,149815069396956313493182174110342238733750488347243,139590355628434815536266957975757792726043533357677,16815458862395664036590736605380835039489110646,227304768089785446342242941,82761919567740123993251056446425484006602770675134567023948431,664309609712055054976368295504259218125457,116063667679364654914351763,272502124987514565911864448116556018328,696982703005755452037193741849699451646626,2139381646253133347252847030950,7724436088838974329858800338243235925203574128673521808089,3723878398533872666537954620122,11285505692342895013797282228003923165563597539,37783490022612003599076,309522645683371896060457701,696979380179679841139998367530663976448743,107653673704,3585207351550533532157883101930,309522350535433719812600555,2535607095586273032705525002988,20771693301655306472150580147270381,295010370147111160102138606,308313424175327761724486386,36750238127716932399865,5709682305685905060330537908524863111183282938,29045668442178144994629058490053371,84415389830200669419930597340799447806,4486062439456846592,309521760131561170314998530,29371434983276348355417291932218117,547623095972614,10385851574174806863568461122810631,745380821095596712766393408207460688203457361728975636,49820964813468498628015506256512196033725728732741882988081952,2436534410725430145565474992929,25151445798269939858710198861116194,4305958076245029667,49820964813477269243514937332800805444430565231838546403144486,37783490024808610935596,2476109802223759500195539104558,110875095855,2416730997464618722010925249329,3723869935610143290387059749769,170161711636098994815561566755671126994,30587131572048587532328062205768660,92450684116797121592665174558858255832857550140386,11285505692342895013797282228058001545464132579,3464769507595690115473746185845655879984331889410981983753446691320831]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2900521267401714609673701129400067805260304111080749023119459827362869263106051919509879460017249409232847924897000803109047505691968713947118367634396366145136906783607134307009867737320630881990324571174071878976447440315095401007082272831126504515302699561495688177306060019752747046571873055342230062262564667493650668100577498102577232831389110721149409555557201817268357110115431192753902840897782709069807278510163740899192900701192017046108754708278188750323133468474630189073862912794408765216341744669282009839424798253456658600101950900717488067986976848001135171701987659530018321768530725051411907151591058885344712536666631175264534066923420111600780050830237819059652487817213060447460772120018191510945216613443086567847461053382642668152007932196720736637031973646591511902957456157420863197147420988753780226108912722282852772614723685860573516807626457921388607837312677201238659897917618576051886073386746050320725581813316113249312427855357467487341790137261293065486783526389501118013085762132252121223290354267299113513772521580229162304488481331131290123162677512774492578705200053736415208831627011483958143161937827171169972611958227914281392710161807715707912134420639919680924115677449205641229268304224303718540336550520600645349727862883168480792691865035102483275036558099797206046402905120602438551377930945236094834691742966711972435128753336922781995395266294993245092208170468654133236915864848057392543103682484599440151805786066096762847551820923806835882822984264458424365084564219108144462949982265251720855110876520970175248445051318012767839994494337249777958231915057662376934624823717910747657977533637608999407425870098049244866780169634974968062791482598733356940940978390487397891882732794131039086853305313903595585940912101481935391634559507367196589318430852664111197084359671150881881790343026317487300620313911018642101449063463731241476259859576358984230969330880154906627272783252829764339670642367425359670526656901503321014187036075529549927727085507253190764634255004796998786582100463491724293126322706305436655919026669325872356085510373742468064856922555112346888279085858179766072250119531508429889286757930117812871674648152596197858257785812896647755017741583509008387844395712493239600655088110491936650644982952791980292770620136543962720175801336330358368421722545983829024338969335453312490330586621031445259026637088243165864437664855861378011874636308112740465344666055456645563657629950515756188324618154121824165418161891311580912545135853172405129386307210568839386680453931875443367385797023108318064496488421734384548047527945195397676587556227599989236535504231297714080022288513882043113186377884260581741409346476386057799332596280900428765572381003302899005659197695071106252387954967844243776475412601546921612778126298912405786172123121344105277619933207654865818175655711741162963975993612604043853508880893712691911218794691441399832400797577235058235613745935159379323958520344361092823715604059006444794580748060320336558719544445226773816571158893888506599437281396686034914842093239958704286689644670098070650197943621531484896)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6204290325963744700006028487620089468037265782860459947035,757356004686362438969165185000562547696228943071687721,302266581756215933235704882,92450684165815727413228168365490934945621813900352,92450684176710746871427071032998417886876753867846,927968783315713774876109641078739829908613660150740091,280504883805369090887070964,287758586387105641174185206,20528066658397891581307948357006585,92450684165815727413247983870371684143883636061467,408133343751948919692634575401436903677616833735167572854480713079,757356004284802020089465909152959227373176330482759042,38032152339126925887580121431517320236584106887583449017850632801160753833637116111089631542812171413796619695615]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2055210094094991853951614704899310551405721460546558353837090403555427592645852708230278182151469234547744152024276319546045761500669734829276263247219998580761683148339698613689108323346820798312783500836804830701329446842217893684888930770843330578367487414659624737205355643301723154605935362093826318674407024340906264046457068681125979139474772348582723161388592204325048841550034059034320284962109391173798688249417906302827182005114452414225085218497071238774636000311454572390457858866921866824346059188610752680229374339461957272280383326233737483127609391268339374934097625493143323692672111635989699365684644579972657732238273064452527445857455727688864515316256930758445402708923744885510917388669445071431601719589694768207597358231737726454714341824620305857036884262646844768408401448123446414002749624347566968382915183914812316394672135952665620644587034591885875603503897196319220396364675536903761804605648767346440800582538375838652886166498184549625915554678569781877660195749928685582855469879893372512139308321836817297584453424888819278748541428882570732013061543627866798714360480249881228443903880236126776627439998936970283680178999886100341559759192583939162756919145534941716884543970138623333120736326907816276067478176070836715313970122277979785872961682945659480806431033090704001838288490585268158692304610747530558879985781320015317740935575908888634055545788226802546097534872834124113124642397388616274058635873274139458193769939011809611398215304808870185448999887775405280696780334024735390263052951939661345753607482817695640653676966908622573573134878990526036478106431570235118203673329289727958670446825009363272219213130649607674630604720097583746238441053050160172036117429256570044130066626108470098105291087705190557101511578041604684162735290109524953068860871607239747088668302504307207496248270033464651335125358391172898833094266369514788254768882260756498683470542655461438084546672184668352475040651176729128789090246569577960195612141084214488467467390916122272030945135530137500304814739720414446486141110109057714408095671751174754182684123151155318233266963629042106922929238872969042356220557554435201786348116786529474776192204775461362927846366973293233848173239719973800996122978479922374659361768554887576035274504983980693681931154994281345048504260832861280520940180734910079825368211311700784934231952772751499717335953498127557680278583564607738417148274188127418119389765608839787692647135944625550135096499062479688019073905862817740771794963309623281493796745866733571538091400679519835378815997031449767776735590646466664811422731425844516029370346226813618477599369868698289969457332545058400968979261548715736970305628868791895632556155536030875042879874762632859645)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1050916911413107976736281306650273521481237,3603317359603594817,2198824531017067825437763909214,168166814848188347350005604354488547123,168166814759019183097962837334775707473,255111390304730586752530261,476331826300078344664856410,295005647258153567937771357,285334240503034159461447518,168166814759019183098341335416544573280,29046688515652914812053868636321634,2179007819572186591168622376803,295009779833255616561428324,168166814759019183098053105040392861546,11285505692342813884161286210957282963689977792,11285505692342164579626277660672333477837682643,6204290327425736953745920993204075152430689526808371410943]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 28380831608695671313533168766048602524655949377992515463886020273707457137385486073804335092682325312957851179766430028504239363134663602766593955808476125308983011386136672536008107148993196537331546944004739039613831305749474054090236744734444375441920360437354749544335263211118431568965679871613788166353979695769380782775311710315580796803291336888031461043016859520462285823753761162064219465749388551379895433938668527170238180480956789333331048348863907081902277244181286689738991132379031189014820378417246568373769586380422281137372377386730949895566385806092761307360918716248979020269181482453412407901019558498668408069555703040048029495315313424312331212986416836048631420591548715541389291301831733193671648813864957718886337397137335550113265235961014537656963272902984802626887173488969585676106586893927182834552957407374333083432630325146874188433617631762062895849929406893453273240688396073240124031257994801773943340434464023867451328316704694999695422293954977451432799103398718985952703773135973124137388646444483297889753920433918519130921781384773930640368638539665655286906510028929332225395284237516740764995343713636686217132763011937790472296004120283357147679731100755464849188132498150850592534950805456296673965881934259408092493430497069956341434614629152417180374007043791545602912717375851992799153045527618827079491794705868437823685590658692886994583253889321671613359233514518821568065595715814339759658633432245513792726553861270001431130766603009935815274272975830700466516045583623419482650964918367594342341871112829448593487865850375774467357487016779675913894374257428093191737650316770873836631581471886047152769234509857876552974027621275992151867326655265431368185973737067538897798379293271311200839312971708864661139938554873026486247931584946623924517070245302179611460577660290497224728573549752999953171669241961325953241261812119083386714681124400848839736579990675145966006556981411972466990297791724403833710182725892978376639513612975429212536809808965788911698669723062653097740135565537912995159306250771263175553218390076871282420557305011707893136588480163264469028660726250972726479417173865390552859692438247288040903224980411485535688349138614087563003285978160571161982090834847621984491517926599826134476597128164775471581277761343569793615898595579907883354109114203968668577720946564681018198221388368931385157687391463093780483500993087659472298754239384520641689190919023460175574862394499640245796153003578103668090655984435336283866026720450385655548882043874084904167234748121900304393233533456524388324769682315157656392054875100386866189426191880581258594457994235856116036743157714372022656533195898950448219053232776476975964708359294865541243898428373299656194319903714821229936961219287077788666335305983740999533476378178464781529)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [20528175629763083874263039787022501,3070215826380587320551079721127,4485992062660524201,37340660045455560849578,20771653705707346338470061759674540,2232333419483446381227143315794355176224948,2951400185471178791697150720182,5872883049152297143,538793986898105,223669134248026608568678590,310729355677684741332580546,393640733718723,551988125055172,2234047114514249926,302259497341730101502032072,420030623594697,302259202013680962824386762,2792429696632895692,268414002007239020250020047,393664624670928,290177175409486957804697811,3675247393648326868,309521907705524744099870933,309521907705489559727782102,309521907705489559727782103,309521317409670403855235288,37782823437078512810201,309521317409705596817258714,309521317409637418506402011,37783111678449780799708,309521317409705588227324125,309521316328595364502583520,309521907309106805178382562,24647768764693959981285,23319405004415965116647,23319405004424556034281,230928150518874904297453805,261155133346521670568655086,261151591571659518334744815,2436547708023749857408210188529,297428516826132819005356274,297427631382417280946878707,32765309020433084528884,297428516934219210062248181,393664624474358,295005647204031198442174711,464033369700600,464033369897209,2792555049549379834,2792555049548396796,2864630251073190141,2792555040958462207,538793986373889,538787543922946,20771366435908350049944696190679300,37783183744840985622789,302267467199971058545211654,499230627215623,499206736460041,4089714909279238410,499205662718220,499222037346573,499230627281166,499206736525584,499222037477649,4269911670932191506,4197854075283454227,295005647095979992025807124,19798008888871312018718887296776470,265995560072432523821070615,295010370038993982719670552,295009779743183624014018841,295010370147111160102140186,297431763849446150641563931,268413411711419864377473308,302264220284761723036842269,302264220104600132871076126,268414002007485336626477343,2864630227182434593,2864630235772369187,2864630235773352229,2900667821904902439,2864621438606457129,2864621430015539499,2864621438605474093,2900667821905033519,4053593750059759920,2900667812241226034,4053730089504815411,4053593750059628852,4053730089503504693,4017560546137946423,35420937519715296000314,24647768764706844883261,35422054412444897753408,230928298092827493973866821,35420937519720664709448,35422054412439528913226,35422054412444897622349,25238064575053739506000,25238064575066624866643,25238064575066624407894,4269788524017236311,4305962458183711064,3080695257157220697,3080820601482787163,3080809606366509404,3080809619251411295,3080809619251870049,3080820628326791523,3080829409655306597,3080820614367689063,3080825021809441128,270831410744534701980825963,3603317335175969133,3585291941550209393,2436495720376169349639012366707,2476109802222318075600459643252,302259497341747719458077045,302259497161586142177212790,309521907597407567254337911,4629977527157012857,4629977526081436026,543192570935675,4630195230994348413,543192569821567,4630195230996183425,20771663609228988823114350293956995,4053730080645265797,551988664088967,4630195230996314505,2436418337020992345457514789274,551988663499164,551988662974878,4053730080645134752,37783435950801519589794,309521907741557948292217251,420047266593189,543192570345895,543192568773032,420047266462122,420047266789804,309521317301597208548686253,302267762383909433500449198,199496669594856058086799793,27747218096864454392242,246650385541165439238977971,3675383749735201204,3675383749734676917,3621327334833535415,4269845698623715768,3621327360334903737,3549129003307252155,3693384937729833404,29074536852686927870401,4269924872050850242,295012731510465797989480899,3008628865952397766,3008752011254708681,3333031001673382346,3008752024140069325,3008752024139610575,3008763034288732625,3008763019256347091,4197792503169235412,3008767426697640405,261155133526665655663475158,270831410744534701982792153,3603181003516721626,285334240503047353600981467,285334240394947768404556252,290177175409486957806533087,290177175409486956194085346,290177175409447373775485413,229723652944902799149251046,309512757039468324679858663,1881896164924643519514647738859,309513052187373504032684524,309513052259448694551624173,280496766157000580476975598,3723985993964836027866144324080,290176585041610207894223347,3603317359604120052,4305788717898086902,4305718349153909241,4305953669606750714,4305878894226127355,4305788723266927102,4305949265118575103]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1453234594136407443655071535484237075164880151897671449606998241678767527300636417071646198053616808634054726842252252620315069752861770727988228881835041244742581716864241169827077878293543125495812186236376706356828320203482801608869720137472949621925088900454997790973234583830260946412260151467102630454214742578759779426032823188601811790796730408907462716786824393175944181081372251729580409001265075266369363018105324702391991778068189775672171349241563203898867361805973558147552396909123214085003024767326973003892213637424955886514995075214128657708279721318621545634939351344355696311492915474881540065002124710457113847097822651526982396346907214863613061326269764180256608204341321505804257452884848431470668595046337946290616007100628919428035056252233184169765975149561942337614356879873546609049356045408060978034276025364237145226803083196963895030481142491294097991109481280117166864342741895401340754847647932641307014725628816201265630770195112353083753251397636818080307803788107718814269211557804526750884891172687145613802197239362689602130107657259420021289534666894314983370022965731853608601204720881524498738651497590458894670662134303164483655651084463595563774015203621545945347613790741672263561359833988776417251521454697775524383837199817441057680465280347755839239021621637440459062278190113930394345469657139231377886477151309312061531675042370794883615537630840385875053149080228785864392022739898226904238174945749663406635829956841374546946914003605899921535081254421790677828752145094800613664158487178564038801351034909658293786964917400194753617817175757917446422617059631023614918712515726523105376738818150582169805106807994283449401650919537199963239463799815831339296377683235453226789698856002754489171766379597834091896836622281941348564322837663280284754594325215832693922417184085909430871544763778900905382741107413455043911310077151145413094529383921583281806179483031558874954636106144771243329972700179773823798950989859133921328119562605354308095796238348062483683827510901063671910626826395776620657486100567630728827062956442854322627396428882630684270915219633691159804892138820695345046051012317888670886712646337616649650254630777067430582619304616389613196661989914130105995147896024092224979975327429989443426549799964332759372219894743397585074297270082874431681462397429082270154602027974992675351517721355322420687805027179312277752625457021931122059851998681014706688387944643724644822595247445683139603187703841783336871261007262153044805294098729369831821531993007053385064032988245367978351384224263055591216801136293858368365319040697280406701348424537046843382101294620719776624781561471505814766575846620349165040075676349620203184159887249592909432581133767862120873944828476569713338783970510899996114937470828462921541131496233316593035933678390133951686141454466381981647995687508553771959303741656911605136200685780521586061458605523181229588122916671266800969619509616852686930867223461150388287278328181388460635152661106849939093682535842117253762664292709128291272516789877092441755696294833309402687592403640112891214597436518864679327395734523500124379560320991889950898080222246090697597396758219229634776986856175530749520387604625509014449965272064893177429671659460214892864555047242701217570177585937118710950647254259491233023807285133535423464016591180626195731325464065680222091991399197793649976192347525324853536963839871681870074552986290986149021650282847680509021341298669209470480300277055413543617716284938666748)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4305788723266796033,4630226043360197122,212689866983696452170703740038838630916,27747218096864454392325,297423793991231611942418950,297422908439403290253015559,295005056800169633320155656,227305210901750399536609801,15741011936716975845384022949902859,2436488465935591700976024435214,37044485240386127346191,297423793991231607647451664,28042366006442390665745,252566706857274159915996392706610051603,551988126104085,551978998250007,229723652836627264711309849,464018068879899,3801484528832035356,4053730070981458462,4053730089503635999,3693398124621806113,4017560536474139170,2545494895878692849612030163496,4017487968706705963,295010370147080373776562732,3603181003517245997,2468262877875452463,290176585041610207357352498,4053593714894584372,4053593724558391862,295005647095979992025807415,295005647204097169408277048,2900458905031948859,265991427100934532141824572,265991427100947726281357885,265991426992848141084932670,265987294922175630145370687,3332927624226028098,2535604668584400202544489118276,3332804476238838343,3188895999033883210,538792911583820,538793985325646,3332927621542066767,227305210361250248761031249,538783247907411,538787542874709,3332804475701967448,3332927621004278363,3332782485469411934,2972595670350051936,3332927621004802657,3332804475702491748,28632319499235529210470,23319477062019667835496,3188895993665174123,4269685154086533740,4269863279802071662,4269685152475921009,2972595670350183028,229723652836662449083398775,2972734208815282809,3188924613448317562,3188895999034014332,227305210361250248761162367,4269645570057321090,4269863273359620740,4269775323435252357,3188911412866333318,2972490115086301833,3188689285479152268,285332469507516692287601293,551988126628495,4269685154088368786,4269863274972068500,4269863279804103318,551983293217432,4269863274970233498,302266286428166768788060827,287759176592791218691586716,4630252435397294749,4630195229383735967,4630195230459312801,4630177654647831202,2720363305428073125,543190958160550,3332927624226486953,543181831355051,3332782482248186542,393639659977391,3332804476239755954,3332782485469936309,393664624540342,2720497445846661816,2720497454437579450,393640733784764,543186126322366,3332804476239362752,420030623464130,297423793883118828311493315,3441097576556477126,23319405004424555051720,4017688096197524169,3909562122722032330,3909478559836289739,270831410744459934653266638,262366419826826023682226898,538793987554004,538792913156822,36159041524852363836119,538792912632536,4269863279803906778,4053716875229280988,4053716884894989022,4053716884894923488,4053716884892957410,4053716875766151908,4053716875768117990,464016995138279,464033369766632,464046254668521,464046254602986,1399404606646546504401513669888231539948287,464018068945665,464046254799618,4630243625345497859,543186127371012,543190959733510,543190959209223,2972734221700446985,2972734208815151883,4017674914942892812,33060582938425235847950,4017688109082426127,33060582938434899655441,32911837981762722183956,42414357269,3909388382434507544,3909566503318207258,3909566512447044380,3909388382436473629,3909313615106947872,295009779490876475122006817,3621331733416983330,3909566503320173348,310729357425085795874421543,2972668238117485353,2972668238117616427,2540322671742040877,2972668251002780463,3657351735416798001,3693398148513086258,3693384954372832051,3585294140304997172,3621331758382005045,4197796888597248823,4197618762344839994,4197717728323451707,290176585041570624938752830,4197618762881710912,4630212847609854785,4197832090420263746,4197796888599214916,4197796888599280454,4197796883767376712,4197761716304755529,4197579179926240076,4197744124118711117,2297817413343613631101566401359,297429992853889096216689488,287752387290181798286277457,297430878297604634275167058,297430878405691025332058963,3188911411792460628,3621195377330109270,3909388381897636695,3332927617783053145,3909566512445012827,3909566512446978909,2900659046481541982,3693261768534932320,4630107279459367777,2476175089825666591841625684834,4197618762883677028,3332927621541149543,3332927624225504106,3332927624226421613,4630212839019920238,302259201671161073695079281,309513052259184775252425587,229723062036479717364349814,302259497341694917129943928,30507289400954952147174474691394426,302259202013645754293107579,1485706988234969883054130871167,290176585474138290246663041,295011402660274974500731778,22138362821424872438661,309521907561374354469698439,302259201581102276361730954,10053817346372060588107542149192943001104655317777549409163,229723652836627264710785933,237952582909043873633280872766581816207,1938418522962619742026151081375017871752080,15416493360085563678425631231196050,15416493360085563678317877480799125,31141076592101200378776,19797493857447309551723772366175129,309521021757150937992018844,2416686261008466443715965369248,2337458094067632117149362174884,10705555614185700799999327237119811479357078438,297429107121780425292921769,2476177507677305785915333557165,29074987313809031052206,309521907273073609574857647,2535530924107241705260320701363,2476109802223398948309537012662,309521906732505308943039417,10705555614185700799999327237119811479357078459,22137642267475262979007,22138362843415642258371,309521316436785116633447365,309513051142424025704905673,37782354875775055510476,37782354875779350477775,1328621885994055957908470479686167373429714,1306833180362314116759652536682714535705558,309521316436767524447402968,1862040758555222777031263140826,227304324917462142935251933,37782318842584285461472,1881896153411857591699128597477,19798008888867769306870518056893416,222464489172058329090505707,2079954476934089608526480423917,433245432232942,1328619891827385270553862415972960985562096,2535528497106413758602353982453,199403428320199063127691767111513947127,37045061771507175996408,29371276393953984314038998061628410,297427630301395024597433340,295010370146974805091040254,3235555648827458952964738951965610236778606116346738507258671727000575]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 63641531918938116438447453473883715777491631883710151851803732178243169425124264360001753176208647468773748408490100458969578267722910995578180465432253433945996490076647825665969066203501951843728190863261784369483326444797882320217934084816457761407134556189991124144817162981179463717221990086131842340570322091989734306913832514922301254338572952134685213393507914797423159592251146155882929688793135716591854951540595703918487419649806981558864194280820781721604032985879576290780036800403538436038572565341158466261036326085872417608776471131991635989342185187728158722895914973793995118726406694956286783481034793972344981144755529150279945867069696404386291778879768204083366802744253375719399852985098879566394065014001912207206371583300129673630057445538335083920674953197003435785628672555126703186445897379330173366072188304516247555948293796890061019129447601628662489617045124791872940764623684072043593020013826006393935240836460499433245603378025160074801993336428266655661645612947925871085793696292854894220179857070686559216381940909356658715032812237271060604626110918202177255244837611449903330273877582473438149866437390113369561580437464152344408266768119867596192706291519697216180274924602883345238214854654993444490354214913195391991057939948968515278772758212636589789430353917485240609654070580607689206372402731612351994897814867150899853768257229868546250050271135392046860370184776813042813969572355464266636678679305229676528656295946001539279085364226750314552581499447867062339513339388706861011593464752705058326975017826727951972965183740812932839383416709392354490854574705159956310383262906034071600164710011240576156816809505577833871144653736489648268241159906932367663255203555463086710864802789108561783881918950168272063987442265248279064637329540591166520742844510921218603328261087222923028415955762139480599837812178928581153555016299860289598960419769469474255163054535923524146238281974390911742673062838388411575333552342722630947415860752057314568451402945795966929398795999561041584110279948470204947304762609152514762117661767297122490592890148742985266401522563170203920467491177362835278878436213176919484056189541086712902639068718777223504795105616422820931590168773442104516327727034272154720178734873717158753735113880310532315949728133142786272343501388373285894634239451548322601704693534485529387499640840285420013443809193674913637413224869388445609939350127201103743291861118359856057488812709760186262258015238629218803392475708294495648784726190462542772372791333707549330341091235043213216495040747222464933189081224944425774144550811082403245770727617092813404415627257385198011576461640278279208250872443375188163525095057928595010990374610899254631203015296363680517194249068839096906891470843604953506444219946391860690001895908036364620862001314158088932027239671570962656558382960532118580658175522095812438826446705346079951117305784307698750852999539932745079935360520715719579131515574196715248680737202019733284300120696570512242418920575187901587765936922889318916088144097438288558834791458642961222647563328857084821158761362547528159763536311008184361567620778502375957489234695777782892550666063367924244237195550330875517088640277954338219687188982436897792448300478965755979040399366729053033227673905876026494718975874132451660074736734118714055493686281392892437488936272407414633446520311898610102990472081352686177962546419099665473242704137892233145873940111974901571601906167643724716926263505005641825852484460169330252787118881186553803723165130433095058168082245581503101455920856587505290647321739481279398267284359077558640848318944045682990209041510520066981014119989639066002732222391466864627955727308301446971093408370923292177)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3235555648827360813384458708324189835570614581320499110334999091264512,2535603464381019009637916720129,265994673709828714580032519,3801394362704542728,20284628258196744309849920029572107,149815069396950325314560877586387542300908100074508,19473292221274643142732907270781966,32469656553758813600785,2179001774352630525294454389778,309512757039468324411423763,229723062540843293210852374,309521907741384206396111895,2436488465935465547409900452890,2476175087464789762311795194908,48213536274840843876964728655746398108505756348712853594487838,927965859420235053970596363424458243299410729837050912,2139362302849597357913981860899,287758586296978642708413477,309521906732505310017305640,309521021180690185688595499,35126222004113118542892,10705648181624706326745689983259210767008185406,2416712857377254680257644805186,697451605427130075994314964514758534001429450305780803,20771604179639160962177895318797381,34977260678922401594438,2198824531017067818823512243271,3801394362704411720,280504145485138401050704970,2476109802223597368377982467148,1023691663035226816721130058656385518550097,297422908439403283810565203,227304324917506123400232022,302259202013696357060918360,309521907741423790693760090,2416730997463645801534766857308,252566706847370639454139397917740645470,295005647204097169408277599,29371276393953983971758818305948769,302259201869332652513442916,163514516952075234504828303810550348904,255111390304446878120164459,295005647204031174551420013,2179001769039823973915745336432,37782931336518767950964,130084529792937763759405590286199263543498795793531,35421658194631855848573,36454729870773164326014,20771604154251719831275347082099840,309521907273073609576037507,2416744287382799546939723791495,1361287664152759255295745901274572127026318,2436495720376169354037059402899,490433462779028,490433462647957,420058275626134,525617834212503,525617834343576,420060959849625,3070244848421623517908958919834,3603242577510579355,268414002007379775994018972,265995560072326953523887261,3603317360409427102,2436561008569111050928561929375,2436561006207351190410150886560,2416686261895963906239368674465,139584558077202107406703599020824748016689953258661,30830530399284500837751455720815782,303473146031977862053739688,102823279785,18012919041980529984925927872380084,102286081205,696981374102803172645335557707953472093369,19797969277204364354459691942296762,2476167837747353129880640699579,10142284407655768475475108298308796,20284766926823070213097807129492672,2416744280889203348413743512771,295012140674153098612194500,295009779274642124650593477,20284846096954194953845530600291528,420029012851915,1339506269275241865133924959069085042949329,10385851606818608204597589185871060,268413409549692043239636181,215212115278336835681139929,1339498958359005776103998986552193365785824,2436495719489068078540102843618,1881896164924481601069192854755,3525939765605271714498201566438,24498825486919315242218,23465807840782350695659,20284766914733813602392319940476140,31878676196247619714285,229723652836768019916864750,15416493375801599333402616362581231,240600147714023214182776048,10304563498779165430738455140187378,302259201653357782492658933,2416686261895963906239368543478,116243086583,10102773386195403491975807269573983173366017276139767872800,143572851334538120660470005216385449251,15254135027501468551163363710090603,1862077029724300360249434062188,17850382506482528421371235298852247,1197929528071230216945777770080289042611614,272037384977107919432203745,1399400618394740796721687814071276574490090,1399400618394740796721687813989912714034675,227304325205798090457103860,3109852876785534289533557620213,1239246707223031934603785292722901051933643064323489277,2010610492658575921486200978943]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 15243112357849721033470562196038387875904987148841320382856034865517623280317120133077017131678530926926348516463045759922882126702571770559326866243225063338520613973588102191198090404673339482621905610988372442446848487984463268754198227714520264666126848404828714283977389730602867291058243876568498832918852843849584940875280776190862652220214423739609481314016509557253384807683255061351065263142718326328152080730978125224300809112885987273171657508117568874446953727539575843557702531911719914302463351051405061937510880143965139094068728234484726588589385472873860674012914970585494851435314965256880519901929321776504821099203160605884433710275374479535439040698613168628732286390121029289973206408670583410470721032016445647155791816955135111698180656596121224295042393387493031423019844534428939774361872460237948367017889690048816782668493319472551280507670176164639655292833934509288480196436782278939073154433989364156955102678451974950156684811408127544142745297020006539920875628787463500799863390261893848540801705655869475580585207888367918383750456905703116323051657435208440889814752718716563764717968959587611564791015714535662962685838611963391238494989860986093174886063885803730698150441424184867934963641070183483274893286601738120842404713382486405399883236349218683535465050281530945987795565451709172584139389958526617054891201047393425526671098090031097896963995919658887317591066368446487309178197144113560626536164592007379622313880811538319258290849424200883111870212251498225325108619273422481620127165325589779624688182190830357013045987412669970426658342522558940279637726846332733127681192464181830236105492582541011559070399521728794249716398042417385428257189780580901064749172595922352530735898818049987935334035462248653338158290306300015830881712773100535093380608154987787716310350736370092851287314311438773184244629512639699149034978056243433586754338765370406045664843723306988011295885542800105478567494373777936867893761115359199733900313441869996953810086411813125139491506751749160780710975837162396662362193991828271204250431885719911313943557317063055279038352189440330780422325769126751807813120263211924522852810478303045124615303901665797858666640466671141829110395576841206873245983460765848929087000609881300482486900375402243834200348655978332640052033843813925017798811573320597732450579441666630812261062611985441849861080983710125063949935076133766066213626788207425551407978819084934289626107058405653622486165107557636765348997803034802542756076698484073800972609953294156115931739675749600987509639780966198767390937975025013221929455127629486592224105457894657497320608488927677008039265788264253127196993624863363105929857187724581747782975759736983244828652155987635035527180888316731937835499795225887684660655136265032243325019730633400815630591924356364177343399446451852271754766288026655605713487467909999508451705525806116677618031052665937554470009554455509039984887431550205341517681071079210666497046869029534528244555204339826030106217829256725834227800880658420996968148243133093526341619395320340911136417317747565862707115167340923691888837588056793487384380568976782314431623353977275552)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [9318285345674858374848445962961209751670439680482397273606,2476177507087226326479492038299,664560879487679063944069052582327298689705041011293933,56638898117989138487064947144862130919049509256949,27746173175982286585597,20852694189470124195839262944280429,18596497911470689501039,249907682958236634701662633875260194683,2139353837858769795998779457405,20284766926826317993051065100189566,365208071677332019274279177273912197257085764353408895,1725642299276078537165395913201937604821210451205043146762679621533570,114737781259277537400497397877519217980791633887111,3763492480381300652298286808969,957922985127706962544791792934776749784217885394681742,479958603758922232188977039,252580580025443056772960608871075692433,2436534410725339961403142520722,3733781919438559667073520123796,4100204916478988746560422625173,287758586296901676894470038,287757699772188087848484759,268413999845502403019161496,302263924560206647998693274,85080490744589824357909921782606413723,2436457025451485512928756678559,16949600934240587187717699664110147805452844960,85080896392779477768539481631105957793,265991427100934502077022114,32470161110855148257191,1197937504413057736552367654319810304294829,3675383750540509102,2198847504445356001016184389553,17120235596810344966567393003061173,166168915966497547089565319849223995318,36159041533649530732472,153468823522890191405473844596498964266445067337663,20771663611646841038883549943381955,10973273471522043174977209702726560434432655302,245926570768699079800233787977258057674,2535603468217977900343582736331,37782823236945384193996,114733320505827890597429503663312237067249038704598,6130700602967616770254119000323557677663873894113155629040,73116221669571376234639780162105458677,35422054482813641801718,37783021606457233391608,2476148492572659843178085302267,4449820340137082877,3763488853160957843047259717631]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 604431416355817129064189471839568436994687794282155488470308602552452017374133273960271806305365193670235862629423593677746503887126609856691547876294508155968107323198869125368006410999897679110727794278413913429313992193074767273376870893070065977731322021866268553232716390957137169261367534289156139713467901698231418573808506082282053843251213315986052203925258203859063761580197207496747249980080301962480867683424821288106175424111221571177470014968430585490067712306250228616482443302638849349452107688166643671211032300395995485560258934888670581296682295085135495033929422980577528435047344534962788338070786075218961852949590908117561968621427668433122434513878636453206355308431963089923283815810731494734501896886341842661211946515405930543631843134770035256889641119138543023166089951588761732115057827002264964047750142358378431081064076850474736238303205449238341663081684247895270014041702033612970861004224779058985262279738398533210652211843984104588311950282476648959639245880164644784074335462828187337558305452914358417321316090756322341666348005510819798928110899176483364535312849484132882064399161778075320919423374242330564592772309031964529772347373670033176902282117325772211312945059442779712542463581679586708841849974326101911279057122169189761542314097043659936026864225790020759920276245338891438265619354846717601836110472317286649480155684863266295566360423907460998466726905995430053978007665664786447498687448446303377261950873078567909482941070154319861472121749014188730440368224640454170587073013187815159531016623329540919822965385690142625037695131982490974330823409863390422241596182888624467142789030626476401785715245731611099430885712212457388931838957047873611447336499585194835770416235130842084405186508422675504938984505437147841121626714168596163599053289145552090237376172178552545425586398595544120943443836242250762108324972931571769250723724686114589531246857858549604644649680585603108119311149866306824256172036896807751272110265356804346521381709879083091853777125015547167508625328636446755187514766217818672479982475558790109325465120784610601120985411887692013446910214198665953542708683033982991059893531856682204899857611087953039342808276199045595328700695103947153288510344294557402439176148543580799332551138928698572635880404347368983712034824995842825408051029488028698427633317723870488182681141936933695908051015393902131459451943105749996155854734265487985177976040621930079087214252469680712598975212094808776914617881629060391694344098670131831900155442095875249255723464681106291910952017005042124052776587406649387389094728780177976951112188402901551824954220830482037861632731960915397247950294672009677826734848657263155752549139662368303110199445604441917631705529377466912501658296215384606449703343372228068318148740675287440824427349920862236532800022593013848956684153329248080521320153561482740748352221032834725333955013897670857)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [30992779772592809460152083490488411,37782823377703542735188,2535603459658580587915314544986,37783453952021460959580,2476109802223597326596541137303,11419321036615513578699994377698223551241929150,36159041533645235765721,18733932800610700028231639661590241810702025181,2198847501493588483525244240351,111411970528,153468377502602852359247547880156122050675639992805,139590356815381587149584289566588283666424175346165,153468377502602852359247547880156590425036886524408,76740610221980548494507662102238378154683829507233098029122047]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 47936399428703776563936999048862131636235837187800060099506439908754749825531990366130531360938251347968992743556914425507221767468461413776120727732478314387160199055421130288757985623767771756754032025437656693759062146247370781100032194915980981691671479251701098488001425084978090916912846843241192833113920170062663624080890617354146516612033735087430937031470938045407640362753508487746347509345200345073252019043508108640723063832170591721974360796533069820718433671309849941018565579168869333093950185907854883906329740014644073555195595271844604909615285067950040048455467344116012608686371094295836189233536740253229192695703918262815429635887895841542191896945106400865934003940645807006022447421716367201713158680672875117019419222180376909930430040511144756704472743384973434802984538510101097362735704286477942642882529196574699286200641897254316063313844235833358889705938597960206319348013839600888892848070926868471940314694753837147613011836030196587366346532245508238062091437807856709440498907070574200179800185343749155366592030773862886877518781987733531252823783710623685811497953263141000668437927061493034162088628290744711687542149662562447195944042887200790919584401527530113094198740821288890318549438061179075271531229157627402434078725691355523714719137757403900409566842619311806343484929747484164233012488245526981646533841108089936954239105270240923055202420489355217101675183894927713353272163431963959934833082987250801021034184322466530333020617556699366431953223501719108921621104702397861973115290249054836580462808440104214904344279216187047373146775114638793195350346828087322761981640771129573104036030895767220424190046389137494719908800810466080646686355772018498060738431640251745767642401458938658818850763110791298108808677449539576275503400747432823475769064428705179859139189599980036839140190621277481609487311698645323512843356956669247746703407138447433762418652988820264126367415620949138162746542672411466671300013306568551543610072899236373739075040254718688314850076626194215156432765221409789118823741763707797461292917643303547908496556349165126364315967779463388177168394471280127611440143228502588416883139463829078123880375022653593983241032526832240511710319075557837495197056428213752670956350843897524388667174230887776279977545970693939829707999196412291127314388936401059611929985262057849123787265309663740553779786808838897859592200199726425529509535340436198463319267528387723963010163173538803399987969307608379902596178749243546640199670365279792442637073042361240096008673609656663287235317735777830792096361090689351162241576566919477228953323476532780416642176857973341894934358298798196037314998676408525012472408305312670937097372701684260240740160629402565395165678225972924921740021346293246818128685632727354262340722844739585731826092413178906130370813849943014833515516460849)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [18733932800610699750884710434589357171763200523,18733932800610699750884710434589372564925989663,37043332189123848618786,18733992700276893769594232552840350495807521657,18733932800610699750884710434589361569809712018,20771663611646841056831953595351956,166837586763228216692570516773430772631,309521021829358071515530142,18733932800610699750929444084188201947264599017,2535596211563899018412259296235,18733932800610699750884710287015415577203065843,28188912916191250203636,76737569433541676399229370357494269953839408445279111876592639]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 7926600322952905462055177870950302979424281909274273498252974996860589918132010457775065885309176404613478953163665908268949821189286986945510715072636322763946275720925158594226033649245195219353330864730831502301308692769123197032546892662893651014751001267465583639605538824013471607734044780378778553118792956552379108050300099120815161332560048375999084846243502463140389864958163598948699581548666739677093058376723189283906041099726666381235799197079532318838707581537304151776329633275498683869688268466936099840674449072269499760926767510797078510695996154632944263779847782302349785647918604532502106376850380483711187308992299923828888519342849764490792112251245823385591955191547986812923511605105290615140409213259497354075434081501484230004636320455564117075736144772131763273232349915031168493966331552418304094819041627076210658061657520168045809663958229144917387990203163772913633935766859541577924327606947251312997377101574096152124499200323144591146595850761170673495978326893374458069891284003748792929667469810155206251082224393138887791945015189704912752395267193547472068253967284798651593981391296897238526461700678459273379653662421464335674370181904375225030131612789773466442244216596281363767020415352222195401164142279658495838541711893467411040196065713904958300338694181037612540860480934408595866983743259941224012520526324901721721758995599645577104513884651630877609093370322354970011358594422567623247409126148585230095570797211156909042501517648231410887357182689167617740172568129907387418547937520339706552964272929718786089071066686495174953281266513833011037144753999831206606353427416901092404953296299798810466117597945476481185932147875652895640936224203656241580354845559754288257900919924420409435821990080861266019570405691743290600972667558706531065191867935835468862562246661205520951513844948699826742114431186518196287061728094235648055721033445415098814674519762562601038017652761252812607211145346643472402504418787155628374066811567925080338125934207864187364165385419225530002658914652088289192015697019773027920995177893428597346991303957767376518111547522883176548380294023972395668445372940038139250880757999977638800029916005729757944473930769593617697499625295526392274850722500428796605992654913097945716936294988791728562474963533495807113247651030381788070016298403400525209843785239142221016191984674052437401152587211182566901553053929944786746360636705473879281524796764531056670617470929453015271520961726650772343712800861493278826832277411124962279644585077432112239326901642283006338226063524867203951012845346771060229870574208434798630298658608645589310948240105835473617089927536252638830801263105112534999870833019683071564600864336821542716520492869180845488292596278982743254004792503428467040450547089363666301170880284641)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3070196483567473495281719100462,24015403058947364315243420790768688,19960258273060838623463327134336052,4053730069639185585,297429992853818710291629234,5394947071135566104368176073664546730908368017643822531766,3603317360408904887,696978715322273215515362268381656463918265,33507808469384373008935360128828603,229722176736945350964364477,3545662186444177354273383466176,20284291499815708362730145051460802,33205760817673542583494,2228558065387196072780221924551,2416674169685748170642470749384,5394947071135566109821998540389864807429849990359677748427,2416686261009979657590955328770,19473341777567744176193129505768763,2228558056236566177106734368060,10385851610446713522673250233795906,927965859420235053970109021090894247086743431175521605,4288371794185216311237523883334,19797553278573622883063954887296327,2535569613867810075644411987273,170161143659311498392143363978646209870,11419321047916954290241949067181881886044308818,696981374102832883206425746529584380888403,83086648750906403705108201687404168534,37782931477288739358041,309521907309153001846818138,93546007354588080982933212703584788934342948996452,3733769819996553682239638685029,80427705803212490794168719457880065383,618778417756079825176496908580098527179023283479194456200749729131,11151679433110287902617967277548676535741728112,11151679433110287902617967277548641351369639283,4179186699702633783302439975947104811263689719856637611585409284621695,49017495806316475124335713357857778474106951028893422413825424,3525804365470518820070296274322,421297380210503601155331277806716405057247839132328580937088386470,297429992853818712708564391,297429992853697764011525544,17039108837282380971061574783131665621480359337,3426765531270368714531502278059,152334099139443677098624429,153463247770352723202382241422094245039581254469043,680645826567474810608463695609443868526006,1306833844976311994707232598245345038583229,30506398122813768730704140189877696,3585227905355520340315737507266,10973273471522042897630279294467579507836339652,302259201815496165171086791,19797929663118384279347273222735304,459410555597603895490004425,309512754877480990343316940,30506398122813768730704140727698894,1306833844976311994706347046443415923213775,2228553225847193146053565892049,1822462948467096125061457397204,9220229558764872214079787491191627549186338559130037011937,10705582858046110516129419258918655725753222626,2179001770810909748125364012515,16949960295012875125350915864517583297324991973,76335834868564686819565784645447617083402166666406564398319078,3169280052597579701017019172327,7847095608737412411421448226612741183987013986202774554092,1143524203031605961929475649616054507810689480415823343,1035719452360549567468324851876935250007753303048209907,6032620888352199894234809797748186609277410853165294470652,51427535058807911958395806832771860103078186815235208006813183]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 184436455204575902708448718565810609907953282078058937425686141452671346119321334360811636841437966253089553255963797529316699729334809018322040576941151898839413166229405905535698051165538370498134358567629674518212328910926108888001888535959710584715295542451993515673091238895354667172869337465948884400992292215620845937330294473165736037398218817567868980779432307277885898476683925114871640018819933711334710623697398658669463301638536841645316334250579537853978904743229434795879751313918800920832460964659299918699118818584021435079497558920029679227341128956635062717236673977714921652069571854261762274656306963640245711087939065123890424646535350218388733705791759316459538701350279310027933200811234023547343062628271196296023790529252260547434921500330877636461127493948638605001767854796306484349554782255031126352888438738298752750332355614109154088495832933716827693487062478655039510928639439037653132996915477634669747146502706415545146378386876226892758320262731989892895931353822428135914604154390516971669955565422156337425286259235160664076427064932868801007324827676430678860001540778070312855000688985613064602988183853691592712970446835885375938400564199768729592345049110112294412548108865679641846549803046698911730598762447291350938194703445615382787500367933062238284570387212974672797329416290030379808791872905224123066636736425937860695693468239389352304028684579805097338482199503661458927235934181083140280180252487200953130845049340885392820987864941599814893337442551586151946751276693351931338118805219511405410297031569618172725837185648892358103894454525318223801641185119400607084577980970207231775863592579733836091494258744117383546595988891440028753566596774809380184300870584338073480499218898870924940819366909092838139888855271911290170521627207820847261197242961161994961481175035467507455390087851505775443996411509303821321800346608836687477003394209735430793451242538534755780815946705948815775876410832221014764422599752001783134015755650928246835225205966553385988256232954467874328524202756703875348766361221144925936246201663715144541639300489645397302376095104006144668626032559110992649561465788692190009111175277199139929748427003415847643392898894408938300036046523072442635852200436047875931136769620572699196524411908760778134173235187973163471822786877423058922797507510838484901938648702794598861511152681794628263591520737819629709445996054614600225454288340469714408706774211139989822102096629974270031025409676405104490571150260376645821675042430749801721939552323350336652595654708261382531482000912140464043206031594598201739587797667343207943817638968848072051873495459059298707122270222012812623996710400139734841358854362065069089468617631976835813274979807866258377727430493821989033862700581023824776501050472316986821657712852418956325739382941603825283599698066746779915672154993086168813428853235834111407320652997021091518220768122421844820210006364861051630003113753649961356062419595385062212163499502240935695675461)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1306833844976331850108140107497522047370883,2476169039884086536597858502276,87700134773113737348072766936819359037665550681738,10705582858046110516085887154820610174472734527,48213536274840843832385018326525371780594813766949271696623434,411424352989271790971637915495915271600528775325593344745883453279,5397411970580690550781021666573469459076040557,10705582858046110516085892910799304498829215611,1852890562813631849906603725274289498164815747781120227881908820177265958299846531,44581197350565778476273291909685739966241599866756,1110550528488410228505675339091502187722496809091417996,1002341071655072159705837716346937891162321953952534772535790748681989970576488669423625521064,1306833844976331850113454283022215427278761,50423566595043090455785264242977595193646862924464551180847023,718439504061347736355412225628575795164767141153884083,411424352989271790971637915495915271560903813735616269919386912758,3732473280703558419376156236776488986050891245826553041442824733937222842892583193142757742598763188014223063914602252287]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 23213779238380936473221755247423519897873267716277685731123234443544830456650083549820588947816499745147369200729238157700932911253614326243322203784481985599326175656568128930352305018523010720314528448404093599048917970933132294566874453141398889105404058232044829286818316735067808178273077515004243492091693169403787700821474545471224383965822642770006323050026579311624669586223248389153710092211930846634758309300977710068046676751836969238797975166907111533799274482487038646579716211061168263202447919902451162544664969602853223738385205361168777832743454351546556790400113477209293690136118175634842344085258377098433311575352486669384804274810517572455074844678050516316805714537987880147976539077749629763403286332125184199599334703580048576414514009309547969964032657379793087898992403144135161935233933219725892272251034723183968303105440556504634131418702608386392148520773556456778333838320178002091590757337179000728932288117062787030455553061771681348714828594568823384820746015202674152282224169283290739529437292777100748129557024038345017359946889007126613335673155289294112358345171591897005101305839668489425942955046744051361459180629407222232592070555700542666968343511306444193984093089454690963901909078155757480211510997696498206297954410273341509405110331237153545790479887658370580153847063341359155966280952054246373302770614871883175265059198529056140283208507780752168622621887100620356902006369795058874855105163055965822497347450331775539817043550902774971239583584465004180357024958589423354092789429695957294449426503387951853817575780572417966042988724822695838132315328234111553532265342552442064131046288463188875690021472583485749595234970025327954813228750841843936026643420829680428943029924363478872170280720235588283399270543993573793693109505875213509297038534073253455242864487325885162618697657854651659500697321504442627488341489516988839316713555023922177844280507721705230395049081855020148649851664598209640135230326682309736086209975191941566785052515401471916671814148607517983465860012862608205689634123815235792880368264079630316015441715950237366109389030298998393970328924491827849424755064028951348842327659529882534122077112436125852054589433912961443429532787401673342552758532336956975893851281337564512061450524545434077525524954055902040335687981518036819924418212509087058257435700997859993164159788645472347873933056730817918807948086558164638322243267508344994021681391214141422504460514336696937541609236482608828216830018992225636185902364204333475388334163016936364352789366368821839159500192453971840944261014046727991469435150783369876220075620689838215083609710987322926316479256414547478394779169041832801352107896367993390711725479365269361174730581594065667997993848989308158207476454790093455097964)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2476109802222300069999921743894,1306833844976331850108141224541962239887391,10705582858045948157773859669431993567495997538,1339510921816655627152133702871965716334885,159525615841834960290707584166262524201,309521316905196859663468842,159525615841834960290167152210978064697,3316468406353813226049396891016391170726481962487748476897628206713197,89893056278708575661172341518682866464661160380873,89893056278708575417694294592034273997501408004575,151278711404868149901330652497647455114883478145508,114294197600199406077691263715378841907984834141890161575990467089250076517828738500395192786136910335]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 28169314152332980153359057380802829649381592288278870919480606099753212491342919657920654678412355866608335112625887906682261853462446422681217083695577888464741749267701371268177124971463802275356577404112828418106202640184138637076392027907639960902943792328603771475841796818979117787651536428185111364405806695154096672042439623783596521545855411463577805427296917862908086364990938872290841147077159305852037735848040183799852765433182707719910126964128325228552031917107887282691523126962645054018466036426314761691234925605051525782070511985350977488583735362435842406000339248320451757721685093316212235337208711562124429745562066110899104255198978056357999154636185154079795732922994096174555589577332184246687861834227214681098958930960550452654483952407886633171536005569189241387453855240263303692904874515552979436066975646006303958163805513067671352005602796467572461871449210088469848555591136643540082739008509880966474673980397584493533940702341144776164063469955794736888986483518207366142650872115842502952863956551434389905548245078956055415231530267160712782821720808949468390353036437373946219301956225969307361874466419303402926517392215649590485888834633250755028725096369453102747856209000938536164686691734056051384509041812030647747067067299175769846066776954575165305582456529548544125889043168002828419752371295429182676835527280634860622572957507660654634263306405084135604781312169306717459842142947922717852386137790640270964247458512921435205422785101045457828428158002706152955985737337219519387275908365808675880429472435510441791298193618156445928157394747230877862972028633949215762413855431114716787371790802771225395557195212384927095682798509265754545644967670391434815407666226531773654818733952669254990069168526079421694229038536382002935867963807193220949494171709924480932535912180754191980041569055145295768957768202839042453599733395404289888378162319200209356455068752953544018173756318540334752327220498767368711447124535105808695115200621504770047899600541123460314688481246935980546870029188475491974880034879477302520167613503959323962909237117639907949851195609101320581561072336561323089612402294239792690378963578217999601132277046304249979547047240073078102941682806548602548330321313405592194311439746648488275573200509104573692732918402714813294824396313358235787194765589434068708121284897926040255173489135072600787446751703312733979037234616876751442480797458979183453046079662397749822849151058594627859947526669540245206776669747944041053561265773824059523762588865011218176993218844641870931042295479790347640744315105761731583467185044099392284317024180164357839252114620290992320040679139206472640787901081368849975663213252352867669177160306257768608361284819841038658855563302043538349043758171058456909108659252637980443125)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [272040778349181411073346119,1107593915760681498560791834706872430948584086360083028,9318303287800511981612901702157885473013111637978658785878,2476169040031660489190756141801,10705582859377772401037757340598305552755215133,159525615841834960290131123413959101316,1339505602713875144689261292103374764592007,2476167837747353244242734893960,87700134773112404874326869816362154716713443970047]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 685685202797876288718109745122706264088862189018855760318338732284107574040351808875273315542704840126595648716509481334522954675179725100988851323673546293201906693088724063293671459210127902233181407255217755212564978899533752425166453193745931949138451314782384941878184409480774277088570118155635435020686052372126188191067172569387965957445349266532031687906052318212676492582704692907000302055233153722634278143202869086562842213184450792243161469536421613139208475184855023112944390760546638402946610962433373370240028185241463143007211725978156462908500030198984847260240746941078220483274494465387325521966262347209236972535299404441771567393350269385522008702064840688038025208106958127544965042018767988288705256487798956348148848534794644670329192325744749116952188273069270635933566220642902935040268448925530806981820774144824139294385562311084900550258291156199632537160955315320084450107565401604689562937954202170651176919348373171798996828052198424701764333806397813501674316903571135139188735398003348610995478876410757825458927253104929560099761256111799793430433313812343056996222252979636852732370134768722205429858983573425334829850630822861429048376151918650669592496466179286651412686705824024395061474254030712442304125853548693102469377260945768427256924329811904518332571959490402818492458018821678036008487523079379376437880810532256156353774214054928902773082126980139894813558057920916607204800197204937273266977598458028963694681022169334035079955545466742598357531881067603950057347848920892624552054173408034449407166693094213107118717959599022365355660016522784220442114551072832610477633986399569963609613733224323618789373976140544995861864215778191767374915724941598242268555152029581422235084753395525680015339449590384222236720181867371452078974796289203224250350561215912833917321436828025380842217371685229326669324189806755396755577194287864472596244306629666260616231746060898971151153692311192219275458202621807696746030350867096871465919570831134337067248433810244287058740199927674991291308103550736253693322788443126399963066612632286856017971974086007474644239842409855400919119573713461061308608359614115040216380729589098574912843902768011530480645307086903895288664085377689499220531264372051725599885840537038144916456652882467432860758752368583731530188282530777694384896776691111428038506205021570311334818662796400440253773530502943959620912056752491659294544652952977382469366057993434270956062011229281242237280756840986794735958253701053575937351913778502136686155462821521926508049338404882306148280332120763884204769324527854578802689784218052428214160038793586859477063237458374633693536975915293588721302885920113545167253732744212629759128363745837021449349618953319745972145659265279564360241801296143004)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [309521316905056104458374146,19473341777567744176034793388821515,3603189800952450105,37782354864787722947647,1862084283278010962363303218262,137389539991189183217080676907944286459004844657763,19473341777567744176061188110437591,3773396000105323967916474649990,10660616522472395504304174045724193712174222781,10250024650010957941923677463925648631797131491822606699977,105504427466,37782246776193080774091,3070244840600149985260215160270,19473341777567744176052392017415642,19473341777567744824764252405255660,9367331185276374039113595846555399069652774906971818970623]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1103133681708343754807831771411408470395235402516220513858444268866097673697689460490647801214519781618363075385027054242995725511079735427902530050732761636758156760133378232369818133152397246036583386425553495677961164222974867615893494894921894068970738139763004919040149265351863788617674108282042645038470397665339505249116342406928891999732141099245961023682106550829235292821053761624224902181449085066350528890910125707768505735729545702403809836553413442680921803954170352893451563668898116422322743212622156405182830957220300910341901331486115321590029603423212728653079782949503577363705450476034882281727253045323432435188483259451284222471734993017340529887100689135047526984050986105713455083102735733514616959939595989210024942309224186743632216091585035690616906582886032111187152165091123205383231140058347405011659703496644668213653271025022326539679386495173770907980214601755867948575914497910518354552720620780761943450255773939245661256357400493144071005254336577077478492180446912392751008971758540147137739288694419033160534625853949061521638126044595373029222798691376953810436512077436573254127053961487927573106660436177097013374211480793076160409651671744177658173979216351374189067338584495524272023545493660293187122362870924734412036904752609086207075318742751250958407378552030808664208726511708117976081742339338418096615187058633605567773859255003874072915420177157913215453198043500225657365034281551516691272982291189373990324517448390281878458263148482020417015754820727596526640545092581811076242644446777687400184491707558968834130301544315987552966949839584286104721111544051401996156194886590133398329542710869259470775851158571980762727922089411067840002013614385713902976615149295941093448774037488514982290764417411040819928907782817682866183663854398147053708855641046603002556983451253629726019812804927339005337196175569962004602968126862032414803952028324685859086764497874612618640803561698680273711852119302378373665316245787514791599768360600164007066641919038933201190349022684838750538747774748809220029457392426687098044065077772936675093971033360229578995463495879154030108300295429293958771613635324208807330426532111816381879245188836135430224899650899735926257974081184378254026307110043086606567243902690673581295489807613316747656204680777002018880073792961129843153333747783162312600981389068458219676175840426060758227966230291104849594865090470401051942475588068014273910445424704922062336327379014662155526342490330988479229575705139120433801697588551486793547440242964438152656674018000603780760898981027526807008209921459109887943344413561592854381415378024340020469813235758034358173173015845952252995787381622898844157883077341074029062829839225088769390075774767272655237823653302271703925188984128807181554388866446399944539649142874140157973508011397219097325072)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2377116916207000021488622259736,37782354875779351006745,10250096494508445854449330358128078687323424618133685227052,344690663409041090917107150223081507836417457026044852451335475580879562919520,19798008888863045823490538482323041,295005647204031174551424613,85080734143412217483360249268320095857,37782354875778276871794,31141076592100663512692,5068864938713483885358282493808334927594534235596770461348674107395704,3235555648827826751894546988315385827517442485014445074097848550477448,2535528505666423584743965216394,2535530924109403459466516254347,2535528497106017415442033692301,159525209876681876921478757448254639761,85080734143412213646149181190763695763,19959772941321579456357981559213724,1881891320659878027793502326431,10705555614185700839667814288205348487352438436,295012731510395413407616677,24647570445781389561510,229723060883421873315270314,2535603468218860605868668309163,2535530924109403459470811352750,2535530923518062862379751591604,15416493383046151068912369560997557,1176142151667682206936470973597905098395327,229723062540966451398528705,227305210361072125729853122,227305210361142497158778563,28883785507585421141353158126358213,766337663489195895226817477188781082707078295638134471,166173459562975708271173596099074936521,45677368190949369993752153367073519962155180805836,1709737466732633083214445516422029432508114,75531973521620382901345873994469499925514212470968730856083193,89162305432813888464631408743632322936765336571771,1862014157021292158857088225149,2436534409839626010100528533473,87699911591409260953792568805358791468762457231355,295010368921859365391847421,82967420931143169485755490570368874522765050073729984785436671]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1976852603906391810746551665405211723797468745806749465230858453433074473843384922939211966134671645975214523518629888631277059690892909182451759771838645113405099665573019852935047343239825437492768225327338330267876803803882873945664752580456275466482208391924151111257551379743570879815321299379800733615294708880192505736325061002916872622905882028965676005273464191095188228210802673833615287605229571860353138784556330013867501699419527408929475491478836085752755088919806107595276425879146836591897130380308255060639230444167645428781703106121496232179298542699435712251612817048792918288547209468873185976447817832658928482574025123780390826997239371323612827463862660707900759908246063960120984702948090129002171811717211953226301029805273554533566851909732819615523837514197203681035042148681551376468921407014594376776751990374780143874551083375337451208898139117734993434247945349736791652329057578868890761949055705736896146556949424999316767069783747870916013549997109503186997296948779393261502112594136479156646024616999984013177059047450513808627237985658255942841146086668380404906667116573833103781163971964308618217881604893607661784216419121968516641155961428498702041145529060623898128575985551076630229460004016840817843172528630950970666595306795555001704454813102349643876812400356304100781146750648356223359056594638712650992359502912524600018644714699593043264539109855440063766272657889252296380752293373080463043600082113591314410086939473170868574144963784146546693908439343106550099756109573101201950929046759293952971169752577452447661774681084823807352170695295029488605740984631359186286294644286384060619396249584217316478179710077110803498653047403928680099023327562468721233753218489100755874053672804460864928232559941583768540399030129713250810555451540355384058485715792825462645522911707743437624223142142684717492619109406596082629316571018294378863659921170589589776344848208490860702420580106428029325036134852506816949743344768084641540466454155695644450985903914024637793671939396870172675550003186825734857696696756068879977000342878096144612018380576326714704058648930244960677189245847875655784525087638475682737423036431529911214518856864537676213668043953094198208257973833186313835835642708261760830854471115829470222292822725001673104764123444107362863208680866090589185565368824177633932326880527767178086334812576906108861750562340419737558339759397116924976102153168967156830931288015934719853330537784587207392718960532246171768726894104532682363721550575853110613332330423851587591006449662247647352671782625544142917759983545067102466196443046279455853360688852576142993073382590636624129224774055885564320021871280015028199658194145433490143789874741343085174731089060511878089147683548971818727224998521340291886442081357191024996685160407597359804364472453572235860281353372044224246021437095773660363313129421189549995731111354745745435772963323767066800612484)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [49017005362819756786349543346702391649665213946414283782639622,2535528497106701988978505699460,730417606819289665835246132786099958164270790151655562,1361255759597547905756979537075232370872623,51628770113268267928068519267396132586600440361439046845485370,2535530924107241705261394317679,114094821744,3733752895034952956850417586546,1361292980740095095535101652621376889770374,130084351278064548341862396329020401779780197699977,1306830519309777929687417947689174537490838,85080409565415667355714291141016506777,730417606819289676471017368852165601317214157460623771,437658513035676,37782354875778008732062,295010370038888412423049631,17850600382717270724209337495835040,2535562356475411121396685492642,3585227905798224174878352134564,229723651539520202210169254,229723651251289826058457511,227305210901715197984657832,227299896545883783735955882,9220211611524944300013336876236898541183961270262701019566,2476177510334213595597859082671,20771623987892996181564493293900208,309513052187263525489168822,85080734143406171230948717427214668218,227305209964768555344744893,1306830519309777929690369498809557219955134,421298585904531151275087909106038842480453369197703649820656030143,87699911602324886366979419545308725542435175551455,1306830519309777936949384652743150295470563,1306830519310144392588455337211733105070564,20771663611639756390074187405742565,20771049518419342006213766795907563,8578325282191195111956694196743315526543397071553233269876723768601098445725688449707189098729983]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 4538926681867145776816159894617901739163377894014141333059848697797614820671016333974680231881869029637153308626308511396308785314936765546888660431112308312269085157225947821686792142121525156899936065902762113345769807651462864049827791115551975479073253773831803068675628874710933200799016998873849247696763618311276089057484982521372770125710672618833913211648011804822430948003954622701737922080983598716657839516990778241492851259702027803464449957403631436018778116647909003450093498727148017892109767789672637610673311814035815532032063361915907768694479469270023042792345479099225958675810495631310409951039081401977733140814623027651610073394702666751279128255820451834595402905036803248447729834817129310245847073939380708037380227569387180436616819300816927557790447984924439075039130411454750217060534536042875439671226824392949392642320996672196248499613446831720694578453162440284702604908178054193040753907336707080252224947522863157085940338267512574749425597195126387694887221414947789029163022624029767030927642171590032534955929839193560055917852317152496116556700925709572705155947070475370718478254517167738122219718907038042931791858582717108106406442923226959700927724440346776972179252422524941818613568456950301362370098599314159702206008945505630519329183169428618307716086542824637152413516441413278924794271353967343431382739498903184899026087275899641358921729696818476073241769365144062974574328179409342215671215288560776497629049929241429279820709643882280456193382834253797100393789866181527281716879128212565330636175784897142188734251981487834414255261820509211794348456182678892725060737288862427724469628126177207170037053801088509608695093832250760852563363129326109026450296407715105093725354311291880245408427649654399829731611700102440562388334202200725750102575108048978842402709319798926856599433597670726990063381028660373921663398871499015278109394956464881932946433836261557200515178637334546276176609815089918868696481094231943501200055974074023231225791779969682492350804489294492780851327425985114154422435434930725237745422361652878934797996051143095834172204767596680151559068477469900954304291735586078974175496732850532593649206487126548962583934850456419658434481304867993129985659056873218669025003681583870312716639621569386647855726743119240206807802543921861881305502168601680526322245933009581194825707224703322576373472391877498295111530446940236911468815870568747592538052292298625428395852019483140681133894081802879536124592181631926163772523300968841194795460646941687514542495550852935841780296321582692551537930581677004852526428743025715005551482583198272474107112919086537224009878027121435504194381866350721457057489681541293245729148838587383118932494394603539935439251375148986469753952325749675050892232234226621252605968541524775529414714595383928331713760571510514957781197043189120787207799092504)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [766335470344546754065540790125697508927704148013240856,11151712090245868227358754838207489259605381665,159525209876681876182546136191720116772,696978715322273232443127900230069263684139,1862055269059943681848064758379,1001897638625817272491177152393459691967149,159525209965870388413583489315342537420,159525209876681877069016681240912089811,7047732464774637142325760099853637229181817557,2476109802221435370073226105636,159525209876681876182546131793673605932,6277820173062437757306172795500182765397261706215323030436,1306830519309777929690369498791958591362040,231605162318054550415862782060274655109833811468858595645165366284448917312511]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 338894986914997304866707161972478800024404400716686408837115959252381666237106876362099111145585333844133807537082171265496190645427691189770123391778508663258591014665499892470453447769817616689297280625513001938649863703450597116408570814425115429686032909338276681130594732436778930289362066172474959877124669854966476159861370202834646497429792580350604501949745806829952515984666045403844174845063723906955053037324600479285861709928577773791168619378089933155696230551676841047897117755709695741060013542200444911094487864782059665126789366838956618978544739684572964562617576202432818620005584456932620431808828613653252215234494813903281617145479828122436609818693906462191724519266127267090159068458542013179641448642018715736505904155147291780559807510951635606816662638022969712026260127969053386863199229816650139739879019095633708341515127167537786912325615351964042935630842388918689437158556479977696425601652164041502435960292966862953320966064346245141394403269517567822817171727680787385413913402009295159763895559589380900437239314225155807597140255796989671582170669550832439836111870577132578741342716217210283387826680516842000065873419699343391377352208077502486751709928962344802140506769758900243511170134956839618541616053492571911923914735379178718039150776918735656824278288426397682668434661240963200416016109632850339415527667945729656599032401187290763672770827140911266175527769574671047437621173136186546958696145662329685744656481392734055404983155726334358328499004256912206684619763415052579293472736050368280085451750953207047783410332355261648315475321671544009397921230821497527443391948702909312940833652285663585835461736458818381670614738900324786657045756743159927113319166165001471310377888154143849912505669330178361073238018291338100720392960007235005232412002661616850647474395577467122303756065616770323339976898234864640082477993303209241017135792510553003426914276729181279599569612567021685836441036420187639508992610723830709043005842412715202819063986916602055167179677181228974630608157314193782131504706261168806438302207172685434783172162878875359266145781794865971169858134705214923253385259205236329769673817363537174828240187450597719545553572373198580605298428610777789284017459608770557401370176494297574090665650546823113707535492270383583618216534215625747695231334260241149984486939638719333406184628198646050610619649928613275878768750835262747537791881022455713064854100233530027744075649674245509887184091410812473532411554027676881063039792624973910705965800343320828477836473754353050756393092393027275625692245752209792777884674457382967782757320214134230423466576337475800240537636240728949396206266607736361440094409762004175466606165577596383631639239551513615304735042287263151554612415951681071695440420009860526624261382248212635586011202227318102665938861)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [227299896185569422582502459,19473292221274643088689711742342372,927972071962039393522264035053486126741727681436243196,2476177510334213595597859149119,309521021180690181393110337,89162305432813888464770090677736278351727385531719,166173459780838647189238670690522649938,20852753626308931515255332881519965,232515972680985419566933294369228546964076352922137668307939754559572057937271,10385831797360127242582434807993724,20284747107692889311801239791916415,1386501389537128545670594505250662898084424190600705387210974593468827654442656478029821119920768898145649928047099625306153127040410,5136281264445210597752152038677470094347512983411148902673912128001447,10705555615518174248792039370215027806363768318,310731423748865750737016319]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 63688546417506881313653044979944225072324310090926445526905182668314367339499103825959814099307763304122174873724420482445591864391286723605014661470247010731237556550909488789796090369163023689049240789650729081542611745306070775956703346606316111244073217407836546693864950548859295442828126593480866544415738307441544005861945666434321598358807951702781313364128945539044994282943303061614162917477930847203424097343500185386035466918187016213685472006074932627740151751509015759442677071518397446181043178163018450985903564501890100772018943678538808297143510257047872806934529270769920214162297322717628777123069381768838559615241633349868317522969542519834326205164358827477835095971758898614355996884997817410704696488417300518080140371120781634415842045096322677426637270470004385186472082939881639914766257758885739388086360696227716292074036166486718839708266528002152849758436111893998079085030998497669372810362738563251542133589417223253236625170272159000918523011443548060074264810022244031072489070283043952071418605206357415457480811824179031961005372366731720058283515420916630511895943992673789037762965769388609502467976425879947725129740622907708258095153474939812283241186848730125660309655712156654100904524277200668651633045605914692375645858894588501037610985706616937700378810558617159961416788418291034711897782806816393411320905386876823541273250082108956379117334763524986415364361350577720156497578753439077035670925692569864063949560467071644404037233434138194963335040348553029831925551241113750223947204117003669467305309937099242604660096536963154277625079075884235957636073319846935585970722602093255679974168512661376175266732958838085604174425046401013207678521167837152338539776511079741306483525004746919413388726552092955826701108027118027873946627595900529117053614746180114290744233431601123587394844252468603760253478163704322202530081191958856135828273537406706115753425093877003764759518343572681776137578847915792444246304827323212105276683885580292473126191228344493137782448575652076582044053273632296948936570741239962334548416864665569142301601732899185586930212793538837771931509694714151946475084011202158495674027623958867959791988132329378639191753934087483136375910905151055401562850864393734941435772095331625159538982244025717466946048244461045080720650377044472764655894186478545882712469315528861001957816881996795649064091700752432575414985622728112969319749253384204898322405968081241103080557597876485973325199332107679481262691104527337239291534402330868746017898776394173796440271995378519836833785867635063926487304519035068394541683238912539428628009848500534845531857701071090228562420258168856274385855175261766562898707037378675585684188545203246578887808948426228869842092336262654275156354840674948)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1399400617988775643638465474500464858781186,1306830519309906720194155255061965364319749,1306841820344405594806521441726941298054664,10705555633463726143715587360422126132457690633,159525209965861920029023392195607942666,10705555633463726143715587360422198706667673099,19473292240625131255207859799873036,87700669991016446660674125533366244773229165827601,1306832515748316221883865184155658097677842,1328621885669220457748291742014829944002067,1306830519310134489068584424528053875398167,1306832515748316221883864535628515663304216,87700179374608122093167755471180261859937479448092,1306832515748316225510641526021069684397600,91354557888810243978148047256671808757201114125857,89162305432804583868819403300761552076743772100130,3525804363552057436403429168675,2254115479218439790570475933496335611876934,766335470344546754064161408009274388623011402822342449,19473292221274642061842601980254006,159525209876681876182420017807014909751,159525209876681876182420024407037466424,159525209876681876182420017803525150521,159525209876681877364236769358628411194,159525209876681877364272798155647375163,159525209876681877364164694172404438844,159525209876681877364164658988032350013,170825270750582964311317968950314030910,159525209876681876921442713258072889151,159525209876726610422368579793818769216,19473292221280103811324289525634881,446454606190403,170825270750582964311300079896130115400,170825270750582964311336108693149079373,3386981830708844366,28041753415712228661071,27156814204506832852816,22138362966560944576337,23319386932842583447378,309517479477894420363892565,10705555614188702864084624794128804912147781462,227299897428562918662494039,37782246789375407642456,37782246776188785284953,162185288777981011136326317156764374874,27745812740659015997275,37782823236932497725276,27155156642330121099101,454574999821000794426857310,1306830521582021904566317430625016224831328,10705555619505858394628508314950969057050777445,137391859464719060012015767162394778930879746955110,413471373839685868417931111,13916971834402418618179065815200416583708858216,1862077032085897965829149579113,253896560878414829542332266,137391859464719060012015767162394508721502127282027,137391859464719060011946438891203459286775083456364,430395450176852902573922157,461828554846783757162076014,459410703171490512589707119,295012730393408147817813872,374779844185476006260037489,152339707363964456038324082,297419070489683290152425331,33502674305455872431989,302267466461288337593030518,93546810344791975387067413764932967914919632328567,374785747035486605189797752,437649890538265012311775097,430396040454651061793347451,1257819624170995367112986548092,3585227903141820966272092264317,2476177502069603612317981759358,3783298312083885018863823181695,2357323171399789150555843483520,2139313937846648460768730404737,1267804149599607110458292787074,3545613821884706816270802409347,3585360887933835934052590147460,29371276390326911310962161881044871,24341238808618049698204561414707080,30830896833163349490908916144691081,10385802092843223898330745412343690,718442061956985343352872815093861744034501106953246606,143572039641911601036169980231834949519,20284846084862131555655709886142352,84416120105892372283584253660419348369,48213536274840843876964728658261654583846844216120039221122962,84414659633743162039783881108589172627,85080896363007257033593075514093852564,85080409565404791746280773473163499413,154873074428072942082504217645362665366,85080409585228760140478706284349249431,15879459168676624240752039236726390954944550808,1361269052039596652557357858184139780708249,18466639575789568931152323799840187464849381274,5575850609245694561698136528190170769770600347,159525209876684298018682067772704053190,159525209946054879400889653361449523145,268413410630692301842307023,870825558235088,57851007238912851859409,60212190480347674466258,4139818997736120915357194606547,4199240119621819168552352569300,4278468282136083506145896519637,4209121874843355889023790110679,111410468824,116242307033,104433440730,855432395446235,105503971292,105506592733,881820674512863,890616767535073,899412860557283,4611958729795688429,229723652404356467274700782,227305209496394193561868271,302259199851698025460029424,18595290918178687571953,137391859464719060011986056601746807502282924382195,87699911591409261278677581729486087611800208955381,461828554846748568495020022,459410555597559907776649208,413466503827186209398773754,89162305525377338407105599013730691520233214990335]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1853441375080952567054319653969699096167824105303282445079439777996519771327657353332051593391927568469214774996330377124148302039634208631068521953237172661648733694938424445359408272510271225702591349665615487917145553678504290451929997715772113721249272677356113642714517687060511315111029420149339385921826155939807816293259799955204068410978593778722314378433927871907337254307876802501185668349415886522689579226867750037873741373212903527447891177473381388715194816613029841925630850719577192988700556533764356862709269147811174468964629914526677744210353396186719303492706306880789831852716776617135342017091820564527632956868668749864855082738543055842432752302219097712912027134157052553336012894413985363943472907306554518175770305631128377577972286349274654640674489625628325075385641103821306257952410864531868196902775138913893819245310448486117291295920409938029776001805347567016632759669741741745224047232836008908941635711737420520634597233291500899915117939150475669845827456188488114487714733632864371950022125546863409251496496668320759897940295069149401267414990838243066724496783195737793801075785792935191334097901908534420873771308152194630091665941780875729760772234049239813416578089019215207198591782919065050910333259943326752296189401017269336240632114819372233207706207255115228751829441845118483396628322147900571326953350614261130666071829935150628745366205001786101755647937803848484942605116611682133730773891387804999998562702500250927981469016911915403622840286041015401202881018010852384332568323262479059531310304333178335864771759101496425552785433814846303409421565326819092829612636478264824969800099095944882792273484467739540299161977159962050702601449547096549650696861912333173964980625708019018342406118932963125367646038928852521382733061504056379976156569442684135702220476230215498581343728080470159335706271872323421275914795859448942113724706690376148584868789701173519054013073532660142121198926486119543837602405340498328796369834339415028308838718146375172870579304423710416762662054800058167819856370055904785413566786182265569266715962723603233851335868335542228793252559688686754963531476422743453690183207102642566744344262900344851592451602333572050807232606404887336683594930314426886446614607132566835211274526095706962197673464877547643767476596190353084434305874332525603685569468182947460354125172929610752278253638862585586399870088480265399051074321707881735361508398740438026452757768241931758085287201730117444939166626673045725577260092634450660831840266884386908858179420965447925133160148803979031043170236175476957036400821626949686842686138539162913186170192033985364350182155409827989847920924485816832712756416089063735940289883412809977535899715164085649142154779345835179468518846448477573203133359797233978297673997656985635635733538452004142074948757480987871740162181048221551143151498745783834126442583838561266991422080864838480755505239396573737925295372587888766533203730028937519735758177178322538879478075252274914405269264165801762729720974337011869916144207072718205717551910296786705437200075378792335283232304098075488570186529550945686989781760080225633388689736577320292573995043391702325507157153911895959602540213945676633234802030440109077626796391673710995720337841985554431880311166669424200907229272)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [10705648192260396680824218037427321221329868800,942931636186503499853002096109055277427477206977632258,718437675756824669724154933479752021571468333184604164,80390975939267368679348556400760457931990770735110,5885441439799907699824795816403651855413727008561625454600,5885441439799907683491907223993279217500524861217007523850,5885441439799907699824795978712500694648790068781026007051,1125514112734978563546159740923120749958688164014872589,769328625697914778114386140451251125842388697048045583,10142353739550932664294767337068562,430396040382586855653431316,3595107238298109137855052175381,27748485555254974164980728077277211,295006827435302360934668320,297431763182829821968078882,33588878675795875973998756677376035,3525804364732721114722126157860,25237938252158797240357,19960268175372817058301346541951016,6032620890910095531852443273180549342838265861139575232554,87699911591419896968685004406281413602050552256562,87699911683992651507129668532061556355520575461428,718443523770833107033921252546926231049444127033677886,163510459935291870470231136093296449600,85137912409772784932369874008124622980588451813444,2476165418419596213107202807890,1992930153414579487374048997461026210469976,10385851593519833838892952197585192,9087519874057114703353447971772776,1109316390876112628083455908201,10385831804613682916967308915267962,33507749037381269220240975587793275,3109912123005168592740819753412,2377110866854814704814770772468,513827860319205930141112822,2535581698992746489152565303803,17038978160877304277500798785087252707893991934,19311092338966962607162762449312255]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 12429983598732483454091572553718579695838895742520653353842177878949251904316627481398545840309792443501237944313598169341858823745991754607582908622318048811883730945428953174149802675159817246445199131272934218513522395724877039073748036026702146365764202753994813560374434124384161103675842027199798267027692470560845659047533750058600618827105677346262772553980966470026703893646735941490059356206647797813973201880663059902803401549743712259786991413889137763656662751280101826243739443538421138048402200149650446990094763870372042493578007171750207296981201628411239771028228371471961127584325886167835119406050888688846754252839860819831603356589109662918888666724728362794843955714853894759287810849110502184668070367882990188740719193253253871945796236095714832515586744612969651267431594968238475673476433063939269581190026537988466726465566865341320512220597919649748234684278162316199484802124815210300553478706809324614335082433674118550442223513300191212680028985419306695361987436577338259589837924884017323647628625997139848944802054763700002421718846620637405578078459754870635498433208940812433779992752493968327400176610160520975627552560563444425978895353991712841174530167641202827981369427544459347580471667141531072587254034642290009686295738267144006094922695391490259281020303597925973219549460081270926079935852916021119788393451769149555490310350635513360802292993862997729662641184151207534872412127663427026262151311817949906656336537119353035123775985418652093953333299522907117183985295025697044890055192234227918763676169045272184431941650431605454671812697974338421004506440155664559454677104097608555109682764352883266765052750899241034717806217401790816404872970755765595159699698334479302873924945318774918124939802188786347632511442588769873343545498183575897539209540446785053343300407494328926402076888765194627281106928384055336505423215950121194173626826861137920375767320625136178426242831521397291953105813249427472781805621712224772252080547411614282661780206865313000028793594697114999623980629462776046896297165678983756283867194293549804890493187419227446310224061932675541646423051576445353971335064199303470836153001742961041253716184205910923389525464883963973985200729728707473337090977545439146460298667475084338163569912477180175156055147318234299181311726352387382029580789451104409464807183509938075540989258897475560149598801347605661844576725336670874436921677204882682987293380255839927605491063507141276060139258401637511379586179243041403999753289000925161294947081636394532029652260243826840028769615499022819555845671378037640822792901469782071584922404223660079972902233728914753383050365771831807137485565909217322383818353944013535879523341493301419971931813203584179808070228667461110199213447532632335532090501073983173692596153094497623751700983416709715487671782966608223784243967815578974641153629951017117735599677915073875394466415483926429432394325156084761239013174097628242783887063569998793000303121457892)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [309512756012533250499172873,4089547767405500939,309521022117588447667247628,139583755141444721993204817654631894151166434204193,9244731540178798418287938523014397402121434630780993034805,5885441439799907694380278107809101253014589275442875620021,10705555614185700859489364387844108459617180420,10705555614185700859494200091122566976316005194,10705555614185700859463970304750273923795278691,5567633829101538762036011994862573715249762383478112568180946672442217,10705555614185700859463970304750287117934812107,10705555614185700859466394797271430505297763301,8010917049178721642179585444984486298942589840824877409895790222098846590191034504848856373091327]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 81507689672569349004620013742678256269460361884089246439998914339981399927926764177196752824779461095772383296994251574300313342260414714725844405503513186107876744464197216801820939605089012256898272096476820994841970348393264021898207945313533341569597717964208083327780959069980629245248336506368711232592278994511154579411750194720137872682449417776347340875513233243451108211318874825190561785172260928608970982046093503714991237832930054382075978971806480833573287952361547778553619382322329738638111679461690664207703546129969914270926109210542499130924119890375826682742841795738088502089851056138729004231987515566255803003139541952350559029922066178144694971695062430091394836327137323878544848279938669685258697013355424062001832210740422144299343209637270555363515843978068856150096413887423273096043525037439054967813346667572528688752112281273573675718259370706969304892493647391699941968789766099740599038174049804802884471000691036691629641558064564974293368448673543819914102102161255895354999135391828290909705891129023371296966804726552786614793409462215503754794038038769058764649873282919980625506072246128464391382504900649282382540948958436671542065712861032117463928766371956969319649033963295950671010232293158815747262371842588865109023373251660118205683655214639565998979576797359152189200427674764879829553181965604855690903486097246729806905129841360276001417581156679600858234997555310920350553146768466828686307127369437932101698399434453129882467164376897978455936760904651781696697043637949915437100294319242910188981521391446460145474997483834192549848783106521850889477224225579263290845765136928626532302841393257719484545026051122393317949931956511825199753265377675074265022416720974465701051149395144398888206016995102760615196015980767841641559928201814196910915456203626975244280383225774364546048504740565458833174277935781480812586151174705555073950435952724770127078485498316760946364643987484674739129224197714488446753097938979374332542357996132617132480943148752087301965439214177629510747893546456570537968046718226554216091052727482093278662637780889671354905438349165000033104948579951472090127079398650777905813133785470548933963777939577275219446002059397757381420759360300939406078899567104633772001852569697037803361132985290728580286081252125132096544302219440221005138378986200644233228123342589434407738822620381451138375228793276863210677261886421921361095817810615382371262978664246399301233234074305971943888100955284259476499005719585405160984507469447685104047571907080069584855684489980521734471532064708412807282826104145128058478319658507248932855363923266518548542442227375019379627341420339799150983164883001342463957597068788369989624084987088091355462615114586660726917977377426739649144760829092697265898949395707706362434637)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [1306830519309777936946285437591585366629402,14936045885374098832784186317752823430143400060035781135260278863954895390975168764956,287759176592580082392259614,287759174430843465161399327,87699911591409261440976512540854310416296258198748,5885441439799907694382935752613193016726165066004311203064,42186790139990480549282809601135673369742372909304515989905529746586754352,49419230353301279363116536259457609839657147502745715253075258,139584290326691624142260068026700716120948950916412,10883907134586168014017104812346427728420822336,1018639349608626149281162297897288923696174175275324352605266791356371109256427373609941359993,718443888566248813439727492702647220316938255146573234,585848638626978672869271552612568730311870518975855133544784944588,1328619889230979301388256112517718943358416,23193433597813030757985045870265437616776901588793478034337929740059375749059974880732,265985523422118650232593886,130084529684026136100069702963420733663930435919333,1823247789294095131667096707518814645682717097303180161732769779490214031041060351]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1051335183066506395164635229567791964009136684807382858561675156046437174532820945733677839362569889769883594350142938112256554928043058321740130459232494452946711771175607073153691956530424482033818006922001612362063046484070086443982281282589908955004414915202578072201614683087063828939337681445792679290214060499944709155343905156952717513058751301599067495248573512165473627050796591930247771596707293919529168270293358903569231162417591736395808344221475404018926324147513535156625227999666391674558188545507079772313001413952089495506377869346085990424127153710872092526432985909617831313274004811749137543447451020454841581066491682141519488238743819900081759584294221057837264905304438746173048022442179384754272566565495977700378345068578572872684895904288401257449862163028991656816468345149916325645399945751503147183626405740346562831650162985373777995987420897901145383102477187114321138484269774586431736915184782210299294680410461344651533678072674278267310839233870895684588119051202481705174976924367029860932027641149141581628135486292294718977278160425099673517944524947111812246152719901906916735936648150135023015795929321040393298731583891657020697066871915629679526790637831818572543823819256302566597946272787811681506270873243699663711399686438286065601631268275001725326723516079384353653627121246720279054950457258407208392849385881679836877913184420325953668989118270186855799521653930499345868792820800917451500331701127513194951536969273686493209048073568756526443147188212330109774785616791104269147993426541553316772416681083311361337241296834032897807428216129576385622839413154187559353626214267871106967495016625628931476571021979319786979110018078161522379404157862911579771613968939472855152562606795634750968669840279614142770053790884340284134285471239740831191249100070622025662030998950639160170473631105031733055371134412525605059316562335528285537011769985317533030502757836240750118193672457376840047521456115373378753969188263355926797669018491650214559691915748609444029234255242379157517723259987365698984445705175009607697394901849018297117130333163364109227258440034018079910399436627020556206558451381062449931551824961731887163602673911760262373378595061934520883107624586545025972771339607101278513657857523908059928843171337623971469691440448415551309530370069545076460008114077025853083245679411595948781391562017686632540670193395387154899617134708245113316361075874246638901210141516036924994140004089566717398350239483119518330764450236382337749194173251428004400479262543754716494391661857872414037639221549568735104779084783074515485484227924493048673114291658266936698028785359594568366838552273144691772962341086181103268579415461672759738618686987161967601473988676082664917370159338683186903434391081020813)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [9367753225661813949271717787749877833987667293242997497427,2416686261009979831313793179220,3525804363404447340667524603549,33502782352260217528147,1306830519309777936949974786406327276953518,1306841820344405594806521441621386034306997,2436561009454392650077930545080,2436561009454392509322188578745,1306831849592251038863998386674943667265473,718437675756824670389255659683886953304755187326279661,2079890907517138952771629267862506080002035,166172891804057193919143039121205649398,77103087762776847129228059804575898265176593195007]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 85930074865542875972772605883720207042136147465929371225687701607271522162675220400214474086984915910177155787598499402782604667655170922125733518200819656019074766651290465888578449868961523573957924992216000005508580989747651266905029717612775127222307504795719739811198027684777761429041698155055035648818690554098068733173181978323796704072778921271792314232054423358146792207475774716108501882055092363977379413527932291598676833961200761342984821137867883337641104576051368096250222474934598911266584244233216161453414237720178687189361104466878249351091805699642774285928835526628626468437436769190904995384470405001268986264503903892965498008926628232204533963379598022339036709840707454678416355645068035312532770031936550695772013141113589548030410874740270401900500424508929087203659172982992622053080491818713358255967121286305019323090871338411739601655461336058631744674047934120901153570876522949096195642293093198236820870226835126923170214359443137761068604508049985867229453182178628203215034135606337482560627558655093911613666538472589767968362668628864166287419083594558376886632112102783765611862404537819422975892645550842899646704498834757425687265157649075240668008424303085205661176614190371837172170695595308067828348102748428639104686837757107173277214272381273417308528300445150591040065617551046599767603986535175373129029311147746833283622491910642320305345183417812379610274569222051308762575275172525339099233254711150313752762763608769164706798161109679112840146326005110806249460459087895553911940517647513748404632854110986981892622653123104281095928053330008515582365800254440851725024505181918978969228263607434150811959329253002190639614995261497236444185464070011724162150822220235736500708345213123934466067893241361719481546321900423173184149005975244692067650145959440993789970800716626501310439106426674195202321982491446741758975481999414108650464422389681253499630466645873431550060464715289861542090352657520655474595359881448547025736850829679994677020023963095372837386965814408049332515480241314658021647400214162346548275852617547147888627317334100210051186461114621302018336382554319650118002165717063164929980147886666798872832449313681198201287766643654682866096619820082868208857267245069431575249172712975939317792801542494113464170979502607892328828024415762547987258444518124168756055126318931137805698643693887331665776827277472128959236451987679620930773665037909869911337912625263929918259990733057275529169541040614147904865935025862635527838726692649813990298772544837783192179291134893475548953025664943290365123616232374115822440184335989767813625078255108873085356662501836834450235839154834013907682057083653299992023106086898762113726832737373481140956228222727480956772338240071140277577081815694673562329962899873980840057101812195298)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1236316769308436282066324239708411671928020486096412767,33588878675793662202545141379063953,25232525919089173987878873849225362,5442024348684184131765652776895278862872404115,5885441439799907585476623869574237600405417433683307946325,2535598632219443346883050496342,309512755958450453491376521,159525209876681877067827704548054426027,696981374102832885623539588053488385712556,1306830519309777853523763002254849158832563,394965289163496193040273484911463894858297876888930909067133477311,217136341708018414211917057482827669476309072613618944110327523606322496823807]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1521874363801006207894228188247217160947470868662620267731499019538708109886537903119371630804352176093421119373921876011839718637165470609526295585155832765209293941420667330683533832531834127859179457318832939913936948521118166798418278150226473914856027329901696915721732974274497827323634236090110341947109593210224504121213014558009438703753178299658924720083106878652068391265031991121446647781735121757004728866301332054832549831577809781707186361521711739705851792233551231540294662104924367871366208708006402099769421823840857561274051604521901946515636553547025745795429038248167062670251588097398429898497600680755646767060748581532485155537841993155713591006666461548773051977369501386135238342215015715449125441704106497118210845550260316645092746533249499706221565149460326981508504127383196832231581853814837646304658432631307797901994776115921265830462056872871501054134657201452086017052885629528886414051212943243141719672165468622488811740961213880796989755026808048368449823592512135790794222848925189016144520349663915562373379476915805542922958962822407780944460085934878862325065918995188379936316714364430464585043210878648675933089859959097232244987609491602142066398977375247299957236284137918781743020652023732449483088765688015296554390194582107148585241933731416934271123992493656806012802269954596950715510319710410991036847401081221690510295893756954012410703007340212908587893073715406508273407393536953322042313961415285083441302891937790438480256044653566077114945582949620436659095761101378310736226971784621118633364718194619386708677322750839367488620253739245201190310166937606769440378234330883546635861033450330079371733951350676328388283362730142698354013064489215895001028961246326200984683141996897954606386132698549750921831295730177758957272601780993394045401172016429474203270447991273696285989495583250150825524261074352971880088932992508975366469750551520216228650399247344269258012463514844016501634604861204353620067315398330089946843936965222114023642844778960940856247206847513114400721255661954681009754975246146551200405837918933887098456730279610451932814408156629307314502818565015515834285825860232670299842080742437356112498910139615825694561578456104434390114317171392332050858226880276654562028549730988620052505069394480763258576732598069372847449795447489897019196984897947105536333681597761400026946057724599916252925824425602607719533801094143355757483939168083523841651546668794048052885486727119064666023434137959689860668173199010104745082978694729947232687878388721021909606920042730564061061287793112359635313092503766537309138291539445720475399419547358924392248810524087021602918161053199141429455763957453659943659588826938717552090435225185275836130899171284723727079654786061128445060112646730957326080451781334385166987217927274544)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [19472757356220286149391830022939273,163514516238900872653389720038103376522,1306830519309777938148570375278891388265136,33588878675793662202553937472086706,4305931671859749555,309521316400666141406159546,302263924812412622494982881,6032620893102348004192985654594629988459594777682022130404,10705648192260396680825420321806491801860596583,93547256501287973487297106283837820845643852047209,10705555614185700839656929676184189525409293190,421298585904531155294217215726156323649456417329255023595144242064,11196280920181682594985452365785912479866315718,170161468306607294717747093108501078984,20771663611648464424212892707152844,10705555614185700839659347527823418783758705642,154681855099893456203917515882072290894685210367370478640258949153650105609908075952825343]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 6392252863639035617977543979106408205634593140671433332632440072170299943565564081507398308047628332624643457755403803154807930120840444767672362338188760707888791780599232408297580433600976192407173331129023605011272345717918942164588831170406313353492219773307389910828748094227778834356312363591698718207246512806566091722838212883070384578868124127480893915252159145624811749517444035040704411356545608413954163012871275767024097882150364149545506105027499375093741849132352822030014031739479782591054567789213071678629773041948350907514728034724527334256424922867325958078828317596203163861295035077426810636400001091324899233234363488169503521404940625534708017351189744921465883830874091584901096855915313656876204339350235514349129255906821670453384461185415194511806199606503080950052282397958204594225736646711136602149806035078944280911336825382478711800264555317039778394496922964158407683163307643733933724009331979923907607739568115319591517960395927431941093821654562659291629721433768794112881911843397401527422070088835299706021394406401053825130823765922064840136957943091799585475752783236919732392453570553051291997200419218989734307717791575315811634115545841361665021710403634299120543416798141007025985054752699368982743001397120220827929078398021345180246028080021555904737044593387426949242527429195949190405904024004188590907114362864039511404640833046515493700718389785538855696447229367951232525135275679686463041650577195001692493382748065162693405707402015276732721635667584249511862818286540699689001787589922167832099985368339860542167356404040612937311794825165319784827709625430591603851453445104288416831806144187186361940523274253809366701941591064215237072535272291126680911946688345962384326037339748922236259598189462969208107198608101205562565882364293977443873519354574163975285268026286353135064848542956594622020615046143460537049101383976754213896379769522255171577717861519026475585291661659838513535829888407885134570820211684800081038212918524332932566015022777559576361840254281679794653502289271758598215733503334188225272188323574640473771464891319379032755866461648974560589237726769627087986449984307001461855652097369852988032449789210386515484221080064979131097309596778064010631191286930365558275638687905308008557691152014392658708126649485901804958939175145525851344419193385515714313635834463484465517818606368319198589664170322463166410946453545484360003693561840989282732212981901388659516652816297950260872205281180834185853895017797959288485886961405699502941266300216244643158241078775506998624208080961394024286761550725573096236122001291310649340718077216658478750657324368058601009923416137430238507301810766912014603180587236577808759527646473721197519679854052091486419043106291631672373439104808)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [159525209876681866442449057303638205579,2476169044754063022817587913973,1393956100118040628222755071839891295724910,35422054438827807991170,1306830519309777934522235692353560607876596,84764310287041850508024221838544751058840733724906226313218962373181101189296610093871858550945244671]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 423784669336101306305851059531444361212785094429774586435974406451765565270649191581811878473783161746738897674175338485845805899675289293694182704376520828030297571180333660131317544186630881204570211541505967234424072849903028600734287787411255440041320921020164963605824782820112203259615602713633358910051492413354065360611128403753744861877737001943103851279210235128671067347657009618579908037668372647499668890217843649510204624960461385503926381034007099483128321830231317892508615721353731597421390490257527505216720702583051757916948332660184477332870806672799773662996730256196944108842215864671306744721319929474680675536308211774082132104844864960471399678041060259548976204346378113955170651155930653986276660413995811811777194414117157537184343406516620830191194482288795644436613972024645077713531722294907541425460942926653416225654115997663024149834870456599329922948356673664554356330879918474319236652196719194548028302525708176875932832278323256616996860513894003998995557345211553215291581258887837515194706473015417118706939666837127756087892196835357829893040546369769215704655644247412041982125950243745808430639768488518675248576237630810556523187951349633852529182703256161437749023919553519581113430823110866765306285541028085736059421285774753650224835157671939165683529123488541664755928185271976513950978680076545861906223727823981664723780390862116896096816605756693811054575052141422142581824840366940312414864137756198076254199761255671557623271662164465794880869001589488403178988976181516849749569178595793467212984788532599067166726227866064804528880248253542192674170901050274002785798435832549833476732483517110920924852003039301704176070765340850969658388167203505311196508399045527151369620786929291752172661202929324463496763721269991766300442944183585320994525466745003800293522282796732970475580754265466570833857932528766069181457101411619227412967491045322525215687682774438067348802390826401278641516423727938194540622735733364069473693348557119130928295013627298860052095483599627913754059795865435041730049698154570072873550171732910350580557634603272334408150822761251159356033973999772997469929550134158558475537265752435405351681850862223999028304780895062496894442311105734265750475145579135337135491505789176226069953677656150689585995813520530461312635022157946790214487949451904811553935406867714238131083978143410400697302894946673345155651889464644131076716189185293750371333483188605113578606416992814271151820244898462270116396887080509259155931937839777691396726383122839246239477983093453694022342724518107936671673965502925471108427352647128467855293065231877718317707732349132298036226029658890069855635228001535197306478681335162658835781983801640138900369374981792443500728768308280038957882633779413175799395250350429123844381268)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [48213536274840843876964728657044452513681130624480016061064968,19473292221274641899713018884679474,4233123051095958496596086493262232632318864468817350484927250915288889,33507709420880832193175630598727482,296214868243410661265008444,290176583618433142689687360,3545749223199817133236352673601,1125514112734978539618189775681509699484749126678931266,75532365900345605388060723189323442827180660335575100935792456,19960129472884021357195053181331360,87699911716668401958905895251022479814187289569192,2535598623954257175536199165867,766335471103000781834125001559418482424340875528005582,30830530399284500837751446056658895,48213928725424450793383180201239816084649634268816353207937023]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 9801279148396421056122261635471249421920456072320595065239379346972099218604019168367374725265809969787068402202594817176690100782520478834518596145888485286015575219218366645426254779873986412415809052000781129140762338722378594020334653464818086329705013256209931626171337841922092419266363989521129558728688166884809176432856482376243743356888463367416299368068158458435987628189669186217463254601365810873657352067566791634796951009564900191157890935121510823534127902595225763300863563773076660451273362404720743051940978521105764766537927647660484968110107246440575095309852026601803819449068220505331806366406684774770276043189990337550346466009835367506586288832329441980355511921738737878019686070677980608193539865376242332137250891754074465001373294878074438884637524030646562280093102138590035357082601241236924820160861671288194606883232798974795538123558919173643592350875208579190123995124296233571821510614359479750517084088317010398938652493933012675264612008495123278944862444716223929243688226495448322878145447468113654297438925309615685690965032515355178705809123205124348114267855640423208092811497072426715549592502147006775956532837529673775192402329369111146423547175654163532647345013783949171757893389251406261411615610793078885056795973752146920620922066707849198169894757843907035333579797675578661144631561381910449574113358948892149058699001133760133666311067343781442690539997375471475265940022577478676087300102213775846587711953283948208191476281460897149271469493026623291502421458320807141939263997840472390351586332059563160720568269091934508238906966857757804136407608964171504954563566885729318026428912959047067602960525238499220123579119199695571609350625120731802545077367960058640068431574908088458155078383821812604089222845146575395827137435317952721146142486076642343818887078390473300711746243557174694597149190465797789886505740449001101567893307638505048771314445428659282288183614226400530427921688953541214505060888785551491096834874763741123560205568563725035514501001262680105888473006950110723201540107331907980499406141342668850132563422527655965731072668174374744296854259953356544045458481068674602450409336798796983813009697840390459289437416663856069684744403660106991098400804866801424655697231884516513762761646200871112824194798203343138993328877849227016748591740795151148419913501598086742442701454700477095723792653309180201547247948843886824543437823586111757476632307706255326203137129813328770777793147509787695929029768900466315667511377667271161107567642381711261204719227970270317492033438544386866301662614675160207418217864079171891844180930613035042108205162035878967178062169124273790921391335428448333725193296668269348113809370382646286882378876165900192755676001846806061281844354205136719522532206752459310144483023991504194741675849268766410074084)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [1393956100118040628222902627778078972864568,227304325205798085088405616,6302340107929101234382962216178681372530142846308330662032,138853361102049962930219456830814412466647489997033,2337496785597286351205071218925,10705620969671043005743515223269682127519508720,7356697040044832768933505214177632702619015558530413258995,255111094508168491182614776,295012139304887271432153339,85080896402682999115912317731725732216,2307781378915409260107904346498,19473292221274643142856052573104519,2476169039884086272687149574537,1140479889501246985500757807188103709933778456821000587,526609671879060774333422523420058793442243277640286616742978677138,2535598632218290350599304931731,20771623922597570891108249540290967,15879524541439171201557897476721440560489064861,3060960288095885902702074512663793057609787407065607984266236434303872145925499301,295012141214675230493141415,297431763290788651957250472,5122906603403205830185748367998364057181255892171388284125127822436778,33507749034961499083568468100475307,170825270750582964311336117489242106284,159525209876681866737651023267215763885,159525209876681866737596955882431506862,159525209876681877364272806951740402095,159525209876681876772787885760832235952,159525209876681865999673158538103777713,159525209876681865999384897372136729010,159525209876681865999673162936150288819,159525209876681865999673162937224030644,159525209876681877067971835132245862837,159525209876681867623166796400117574070,159525209876681867623166803002824485303,159525209876681877067971826336152840632,159525209876681876772787901155874073017,159525209876681867328018891224522844602,159525209876681872640555041877301979579,116930836542086419157164108169478471370821142997436,116930836542086419157164105751036464264813956983229,116930836542086419157164108169478471370825437964734,116930836542086419157164108168888103494072306395583,5885441439799907694382936563988807743896827415684306594240,116930836542086419157154280811343250097670280079809,1328621885669220486762512115276894471875010,16949873181402583365504095862827823404331985347,48213536274840843876948357881721990887624468258997569508305348,5885441439799907699828783662224428432101746115454645987781,957897412952771957035549584745143351821282020051282374,35341120482266384104330316442157936796129091210933208551568678952328849863,13827768853608296125640728531162934371863554504,113277082448759161861644985313080621266765529967049,87699911591409261440936824708776501793760253667786,33502962621582926834123,6130718567380367443295687458524064947909058576704101837260,139584111920715414389321301661334484118416747555277,3842701296540315992504983022030,10705555614185700859488153543563110161159318015]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 12041242634844185593291941657259698821346585133396786264663102376414062034470896114089247153409736142196794050930016031028676240264803239927926146832595409506329708565111863181732186260555715561825230592151294731093417429485028894622351031805202176755690758171816694465597147822463686223757751392370589835016225183072160190940669406462641802929882695272829872574444128837451054887390567208888269997622148296283268692856876331432941263908770257801783028716439591828127912877914775694550385686492505412567853422515040899160014667271171149832398542421537307123513974903970057042053963683836922097322725998772206175617030097781037661829473026753998791710129388376774984250623384247244632221234935747591849698253667368037888881313840585343685577332102208329475822803258533266349389999323696069101912496377060313183871117200091195273677839210920466985772268339271622022337198841388977517811023141826254231151203129765959535224674929716998474302939742036301253829155415423106220064298920481574143407552401389637249055973434025811893655477753804774564535147796535361307775549828732558355950426392388045946840130058809234128200462038162561420500465561857323344322040327947401761598624588896007580525109963043307770012961231553900244362065641667627290946528656237111445552702585302694649745017450232215162073513843209283975430792528397800705277858487081030698536849010618552588286684805185933652480856469607960672387885951879713110100159289318367159800935158419543849673445181245000600076788435313176605897250039933453587293100342419889788179263582174206800136034732227307555184350631552828211180483870753841505900256547393489495927833443784680038186759069594120296627290842444197404564745412090927569187209047847034263074337256290681597498362238084653980980122924205197522064492356429089098768242817682744484548135966137360457826052881160633675252485048204818789544078282770703492792169124829087485362283766012156647616435803590498410549381507907221389904507839614632796179480926912446917033827548248210229731596246928186069504493351282066468912913577849652472738540956141281297657942962759965839551733986002939582980947597467054421943084930151149390492457933472549713999551948470305582975607134650715238133795769850648448654585135703421654943667182064641455776050244752650425070109457496085439969409037235979109694500661765270099393598556462844949300147143176313442751164664735093190830004864485642024166403559023998376234444754522206680966093652883453195108193266669195319412142559816425520078581597146922892040656308378702460023812968310226039368139452708125229022702254636534027278305846104675459689940348414850467253893600379325529056411088675718520067969970299675355988634355502259379914921133058117030024194490872642259899584073220491478102944986680197430253867158301702456900691745330899478623212761756302736920429511059989867105235720825774498513978911175530846026903387239650373977395478746497527798747172936085957039947219240938178420212383421333994706747710911926382941660267861737129450236272788844140572987854019277048476919042934950797140677769992431569)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [19473292221274643070725890767743771,2436561006207351234392226949916,19473292221274643196899248101550914,159525209876718147942640156280336837554,159525209876681877216572665611567393786,20771663611646102952741077437344764,37767556149991250301772054992724370346837523830159021702409215]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 12074563360580124666005129482193393276998810089416875160285109224301930015921287823568497935386070875226234416270899974826102582278067704355226974545722270364268789581299316214607758027804938480238491603431372983142837141222338538533981122163688462007126357366722064249383488954199587352954054900749812718917316298081817567212687254911941910632358782315992052020827609491270003436104118631097939615651817148316470143569784293416745678776526519818732461095125690798658280514839709913810839421719976061594133031501668178713380804752597395884673982155543871225290090288354021298184895707897885740250097722690732071514736176462915317192469265167323957933115003375955402654422258655669996875952150862621490720498487453192954522904097665962067175597765979688277390491687606060606882583041411257058191134273268126102086142064411754667954218635073423954036413262157345223404859235581771167295167056190685559444872259210006825314002914773108592171774178486957246796722177138932105580135944264151959692183365335993619660014420400795741137405582522741291275286759675312422258378361742795900396358911180011350034848792375452846652450855975247862277746547413370348904785369234030753100824557342498491655821550811666148133447234075204960313458110174014303622634046944906235519505933137683543224043357118136490490209618306392513536475241272623735064869552746681000017034359330889518538082456533379900811229225591502669858782984612778888871696584975976058472223879882821082952341270366016608918339926546786706848500885745437125711982539770752819433442948094091939233814363219799873524688406305013011593498760394426304082128248728975466608541634823902970526104437330507868067431534592904396515902158258113350610806593819225843123110682676833474672258794543245678244879807745179668112899100566109650447790322441704830538328419086613196233958426527854353117692171752148529346860228560427833400404994528106183101161783984452396076350899206778229374377680665497103402111817519921767290802441855106528972845903583349059316285443709232638058054830451475777453843890180700549370473013311327049611366279605654518450136823529635855052500919795859450564112351434947999464246509279487098672810030162016874384230757976282124553886085423196509099344468541039881923466861893885426110974093361738669328181036958245429065963213000195669465899036006744333298252798126872492309309939106349680977885097867106112114959527161221279081584051553018152280116233273566861445824071223690176408791658884237886266611304220647301827903563612138570191826013304987756017114188454982389811611727410406504923560679051785109322953299689794405136810907570637260969354536274324824715595015651234027292941417474619729312275386167674699376363366424579552482099500529176718635285044251785961204505538533856514829498048144819547599862976754729420092885328275029828789816921841728132546843794044059316606)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2377110866854814827960073088032,289514901646123463049594876837429151750994404931736851837545287619879031827497,82964454355043435501863073996942326049002379200790081072688176,10705555615518174248790839447037099868515363890,159525209876681877364254645218672798774,11151701221150980791211097219862444156853840951,2476086827762147314934342315066,50222699324533246018386143504547575920386355319724342741068871,18595867383332258737226,469079748112831542053760075,1328621885669220443238083538124865398533199,83365796523304478487750535905168908530718053965686051254987872,48213536274840843876948357881721990887624468259032756564946018,9220229577765999370830491599302421062378480589956749094146,1328621885669220443238083538195234142711144,159525209876681876625646285334332206486,295005645690614989957918104,87699911591409261359836934335945201998184200433085,10705555614185700849589470851596443470971956727,3370398165683804822269191721595805806763449387477320913127069829000703]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 33915100280720773383962617250738699020604727224888365065905591626180454736982418626247976045899307088014757998365529697305729624914905596826159885954605529536157592527858220527466323208171883767740777574864656100561862133412044157002574690250615038130989681090573667705943035734951098323089657084115730935869969156846722912952940944029666383314346308993702589330237259139755853473115936191671943982464227261603532741853975377408352249375014877860772557869040111892711664037600701131019598850758267596976042973895306042205729617333221687796643625915387449001129754953764991739216947774623273797233191344680944951885622797393546158824227744186798836778265033334006806606700237206981812476111776257796813803252674439317251096644279701231826936606263085249686836881467546017780556705631657026866056807610392858074447918372553046431226293893012239887103013199600432576997551795216232979235125282883039015250285911137263580185682332294297631927805680587474588982315071751292299906435588834617908091047977629733840604004655186603661403127822292250080557040291363635241755701440506734213903669386743988423753830271278010705053898705172402116261463075946690648666999835958337653750509954803754553915729878384731863708942323728405587485515548291452389662340335313559948818544092134937372233596177264546170709332413032131467980612744390922336065405991722948017934287056946937531539982445601157308801025095647302721813862820975180828626649212749788989254751924489455928168783616264768716570093389144943296874759922994628084676050520275042916563094808508508676349886503094954963593938343481294582593046785000826692728430805914703646839941055504737472700503701243273983671555960491209083251368174432073570740388695834057298264239502621609160134515082836496578751808260907425293555101422778606186350637418700988528063422390161339245495952375128670370908280300449372560287886132865493397073849985869851208432391953255030720258522770207220390893956213557075095940011486779231595277702786259160285210145749411571430725242339551417123376829829778586051208079889924549987548790534612303729101049778278708858165223646286988534615053451750903448125104682082930000602756876403782190576820914102595038862346636175695071882544508230659328813382080428473653292609448712321430298738874374553247716274136476975572474851987363259451003732613916202548139317541070029810136354082545228813381944830373042442519088025584402558679689541215437495362958488512366318114952528406556958839169122806403200133872914588487857367296553792715575752403157863136704061174694875296192042593158496924406265648476045175166762690095352457408029375296452717171660847755630850773789864798186188389540146326223515533216320079536878484049370952261571801499020530281097479493538013542196279833572586485224129658431673493460382833094806349731295247574929088553629164012513946307139364)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [5885441439799907688937754079315368144671079660694914625035,10705555614185700849589468932612574078682689038,71516001586844283868075167299837617027263468637229593683455559,48213536274840843876948393773149566381920203057849747595226922,19473292221274643142779086759161667,91354557888795618088579892724840234609207053020998,48213536274840843876997398424104058029053673983233800971120457,2069076316089182539734238407382261480451925,227302258882020331127336808,159525209876681871165410039516304928674,1306830519309777935735294123085853098930101,1306830519309777886165498109723368523460579,41965853373760965953322264455556517255252696501675735480430509548054147071]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1619964101130222240279411352832067248539190927426496768188043110171010257728393996157753957626901185719152369477328266955100466485665110487844379658336300711040232816460565303678504046432446978521225372752515128833543865788813435259635827329249595821685705930362455989423362245610158389185028856766888336885457959590873612502577773092628930956326108342661749069573326890654363676131031020134928980761683705438776366287155038946814505122327783485707979325339990566971883238262390525157250491955036437772777612974234673251303527680508648912082592123511370566780064262925147309480998033905365295590992655660090999033006060853634305087418562552076398196243152236142117146615214565443740649614987820732390583023104257296931042147472187910651654311801207405870707035520676287651360033326063637431867483491761521998097642867495715500483144058851286038712688355054651292801349116531500404853183839628818685325956856076071233324468828241886833203541599975876377636510782714785624185282580524119347996055795501747202952767253227520235552330298019470826202715286194204961919306692141864430621144041692234248659773730379804660278019320647267130639503821468563570290253806478721786023598097295023556253829718274715298311579038317620003506593099886213713753579836788540850031636115214572392986012309216604930065761253766367606711240629704399327327928636487711489063521221521524663173743832104961073330789755820295380358020891826629159220123557294992212762612232929465161155401321805380135283046014250433698675462764817901295563323178437699353164840712483368287769816881493728479369502594414862699082287785013336109560653987178295904627098177165593297602198526419972210793373787282420808178892410574498054782925947609654766879447509098136548234290372570486503028847872754392379916537205615807403074548537656846101275689175179206039806920204312654982662594081305732642093989279473573150898451715563314321919806910697755179573766320233158750803774648790097976945067525042440257433751715951178041475285290033162924565596126042777579417032428201085561291337576335013689337014014437962970229853722040795772951141615434735124346440042586012774614316423748985496349153948715459157157469604021171787042742118322752972211636004701575507220035919298622469060685508419904739701381303994949837322184879931713169852011489480275609626175213334933970717928619993965579432983692671666173429651558795039200503323795920500702019827255563972865560814651066131311098827722827484918712408806427195326675351339502075962118954402131684889258440982533633684949393099706672229452095354360812135988939129403310988099496369448725192263077708817799448767894522900011078737110551516729766898929432872453845982067420625921325835863378638786624602423357411546288052825154406825540423608336558633501470695189305149792259393971090638835113132080)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2377110866854814750994259145149,718437675756824670388769020537743152295866630994194880,159525210154055408272255545722002108867,718437675756824669724235617460961411335873190073102790,159525209876681876625916494711683445192,1306830519309777935740901969313057821585885,27610274895620936740449767657883147143949028375240819475646954311043150319,124345745148327510846490067832954212097729257694543250229297508070781107965011217194316287]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 47779623497819726949481667137457214561537072351181071273043070727178030598062880222892911460122965165930365690133330372105850342156757830461295162180135305190694439141268153409304805265983828607833375039673770183990420361585642661598983452238936406270188189088071915567917988168279056157405467041050454376297363938399741068600797826879036482829240076044756186547671380675765934924911680921144574984245927276807211505121824249345425680627088747858596192947998753769920915833349037676227091606898462467101757061671533306750869880687985376949838394401389863131867923953868930626389987575681136930148989161473069639540476885147596553092096773499214883792016072449695871730293115251615297365027168392176358099529035316801884813538555071992948136576148787843087619682493712195469182320235304713581176122070628253753912683534965348524200568012279056102760238327953277059826926856580552815928643086971010277566022262952869499746832938991157025165903825061713969108918109764103353809980699558379633735676970993380596847408679583972204350797805430920834463557750702453202394302226675891696783997519558813942335205878359623835552311955939632894185554894248842215070250558874273495297319534128460140407243737280928320374490825965859565142821815904039295996206992945744021941916000735802222376196912200901151468419849220645311183721460360020622700593274983489617728764520226617301239462469102707811319413593364291692622353758563173049074881276886139682208970227793056461905633605930241165393931697670189238866961057392723928109607131422130191540837966244602479543728173297518205857542956290215623061446155944541550143660967798245517347876298887537897123077500352527868605362834870177635431670152628886539880247013485831660173520143931793340169685409210168826286263971014547199489260164230025863278517608332045238875292099718242500036661366841195303946305247406062266178047974809697021565882409067041870410825611186157708879908200525398157079023359523911878986559835778024377753864962657108383680598072828027065412658620984969715663232834089055246153764621532219680430762214953207884708747637210058834098345233523404866326624556671113845326179005697016925413751864453062284310723689711410994011197072418280848705616273314768045622548627949131121485441995300994731454480665499727969635753163763780643441489382732963809215791884763634523120054008151095718346311333242480246684784034564636179231204556651619225707964250792229400108678528862132693596409945828121186031137462892335617165065934231323485499307824424427426965037985829431203194006452783285556471061099898702525144773711860830120594586992688000769179432388134077232550776542285674641335001470066994246506181354868901613173748894237700258542269937809298294710657755831184741248815113739346965675778249984281297469553749697839721904449150136897636276)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [3525891414623019181109364748931,2377110866854814836756166111987,2377110866854814821363003323125,2377110866854814847751282389751,2069076316089182539731434790517831826830075,2047298244606242478066826525924873577755390,10705555614185700849567710481973202756949668610,19473292221279071082071255895929606,19473292221277004758306712181437193,19473292221274642710360951542936406,19473292221274641953756214144693161,249914336499785458749094462645494248427,41634623472299362307357589777413736660207510579410027709238698748945527807]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 4473466085553735134086473820522941713665956017178835016302955583366464168717902904665261709922502881703611254052240877221016096437972886878528910496690676981383413200699696327045660196283609989834165791856887555058536022330604377477056111662184083436421024902271596373482769249943413863877872859108915926808870713060761722571043971642880997677490020586704288067421514838181617684480272736501274037966700737407972853618324834967314197414712610969356842579323435518953737478850381950860211260150924436344911040984404632109973505347976029935972136900866942968739052641325414130406682923433104426611583864100976755809835866680258000935899894814076126907664425308629229404894810639643424823968317623785299478754837855220181070192438497430534853332689646166508206405616874500696473016938458014445585031431072844688561698702955379559854848093027835004293406443159651807259536999868124739936556877394735135487752162628570188385626039292125394724932045356810466253583031433768419056579526492695095575649638604194594160667849315244939139019505833511831948761785657463020904214467839072118880797196325053781214893283887026300107713433606865972963264960649861180798632467380736290081841829537394144354353407352274250954869692685612442308573418376179437444718477071399986840506314787109712793942321914408294828035485628091460257158873594990385936576781788134732255845525521224206625962707554635683061262276184161745049151701548336437260521154445776708742581333437266122286032079894039093302819104640793295647737276316282990787945158435357724510155702981126020468463802029016859290474907400809029027899139693470917375739127838510444215401541886576510321167268393619749031106864276273034050411107693001576224675381059650590306899784603023438639104399070733556368561622494922162613266112130260829981073151619812984374084305798619814016056071533311352417853782183034713954858517393481546677538825944540272925921107887213716016128793857779335416422121429909489030546749310972298333878761013926677253438374416661879163877484047430560237556895318807314108631316615455376040292114024092591973705901559151519749121464850844172681917959067581787460964830052514405526612001526694372684881118682633762121795027395962377746592215334672981245372416143441789293248507225720802109167920853976602384885573028753328030234028714236771045295693046480765644406282829383396966942220894712125310959703484077344359274917455081579613916487696653177202376378115124262802174685925742804995781817923121646981646964227532044050018981684254685419111752785494443111310514235152757260579557568955220422433354460915696330072398791538369326483080842193387956398231687522960851988240161120291310421894301374270070723434624807747405238966193593035638103651225983713899353160526549934412036330178175364853827359876350056830468310176465411310205304691788248485485064613818535024)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [290174666364113119924352402]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 403 s50 29696 (Replay.Compact.unpack 403 29696 132727083026245289246212746549068768686957168845478131757603277210856134519783788374501084501147297178899350009707386751982874488806104136763853147339243975996980371894978958606016999700084729736741659970520706204778035585526593395148523510500401359689042790581795510182511427625352188120676245095738409010026620605152986558567549952549292418967566614678068600337729073648219742139934419719876408870007426910059574611399717986805066815756017151898024993528881985226107315826829098418755296990697692216638407403675214848606760892788913664836687344889911732818519065750336246285821028012968736629258215455647244708332834354875037322001578861569162514089021730771180254439450565189956452386008411918316537794642772785101510547916162406949135725038741653121092953305629623144920292397665942082283823930873963220881925496083266623467313720600190893192731402750450744106855103196786082890927728817899926907591918623210932130130665151724451958386504863652037977720107236284881590712297982583418443281448079913533320987760417389611110613812047400937650516849298636110775279757965780912868906559684425647697606509208661399649192469198685664077228776148321513964173171642019763237101988662992950608578211459375267679770835324923647348334432771196387549732315200620867007102369448223803132993213816079628859907502261284607440491874559467633578691760636189626949611585349049160025089744936324397368887457303025021725015372458663892308944261387784792766981559651489102469270540836878837247992650307896020694822173648658382325136347208823180240089253710835736663900016351780553517792571118584263879299395846452951966016358580182891285787640088199061772106698577261605625061556703671158999258996548153126184494654776510247016006974518925848127795058388495047731020100271371156494143657278671955770236357265089477782907234877777379468005349817566895065031797071265473911525450344216034105304959884211263431912200563791697474862096446970988224028548191399023770168340862864234073535576767137437640400732823783828779837745933362880472821762327145531200095840124505978346585017650603220216017864484738808158780314581453260602107090621696340535407445176617291445006748565266802422602084997627212557907511561552761312604003016615962315730030959925470916524995748257764409303800495351107232470823257134587999083942236077)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1766848749775051418817143129455721117467729919940867865671478933261910016 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 30098
  rw [show get s51 30098 = 1766848749775051418817143129455721117467729919940867865671478933261910016 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have bit3 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 120 = false := by
    have eq : assign z 120 = true ↔ Seen z 55 1 := cell (x:=55) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 110 = false := by
    have eq : assign z 110 = true ↔ Seen z 45 1 := cell (x:=45) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (1766848749775051418817143129455721117467729919940867865671478933261910016 : Nat).testBit i → i=28 ∨ i=52 ∨ i=148 ∨ i=188 ∨ i=220 ∨ i=240 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1766848749775051418817143129455721117467729919940867865671478933261910016 : Nat) < 2^k := lt_of_lt_of_le (show (1766848749775051418817143129455721117467729919940867865671478933261910016 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1766848749775051418817143129455721117467729919940867865671478933261910016 : Nat).testBit i.val → i.val=28 ∨ i.val=52 ∨ i.val=148 ∨ i.val=188 ∨ i.val=220 ∨ i.val=240 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
