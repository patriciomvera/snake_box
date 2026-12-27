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
def a0 : List Nat := [5100441600,9395408897,17985343490,9395867651,28589718409222,46181904453639,81366276542472,151735020720137,46182978195466,81369497767947,151738241945612,362875617185806,433244361363471,362876690927632,433245435105297,433251877556242,46981419028,249064399554955874580762645,50583172648982,59379802542103,182525104853016,182526178594841,340889143185434,393665701318683,464034445496348,464035519238173,72576089821214,72576089690143,138547324489760,208916068667425,68176969437218,138546787487779,208915531665444,138546787356709,208915531534374,208924121731111,354085430464552,354085430333481,420056665133098,490425409310763,349686310080556,420056128131117,490424872308782,420056128000047,490424872177712,490433462374449,94568470122546,217713772433459,376077273894964,393669459939381,376077810765878,393669996810295,107764757401656,107764757270585,244104736247866,103365637017659,244104199245884,244104199114813,244108494344254,389274098044991,389274097913920,420060960624705,525614076891202,384874977660995,420060423622724,525613539889221,420060423491654,525613539758151,525617834987592,156149175390281,164945268412490,182537454456907,217721826545740,164945805283405,182537991327822,437658516033615,446454609055824,464046795100241,446455145926738,464047331971155,499231704059988,464048405712981,499232777801814,30335602775,30336389208,55035859034,60404699227,60404568156,213330760208478,213330760077407,213330758242400,213330221371489,213329147629666,494840100851811,565209381965925,494840098885734,494839563849831,565209381900392,494839562014825,565209381769322,494838488273003,565209379934316,248519427788909,248519427657838,248519425822831,283704336617584,248517815210097,283704334782578,31947657331,33021399156,31410196597,31409672310,31408623735,33021464696,31947067513,31946543226,33020809339,33019236476,26577834109,26576785534,22281818239,3664450022650534889795930886272,66311590017,67385331842,65774129283,65773604996,65772556421,67385397382,66311000199,66310475912,66309427337,67384742026,67384217739,67383169164,60941766797,60940718222,56645750927,302267762492004626020765840,274910391472273,266113224183954,266113223659667,274909317206164,274909316681877,257312835670166,556419732115607,547622564827288,547622564303001,547622563254426,556418657849499,556418657325212,556418656276637,538822176313502,538822175264927,538817880297632,279308438048929,266113761120418,266113760596131,266113759547556,279307900653733,279307900129446,279307899080871,261711419117736,261711418069161,261707123101866,560817778692267,547623101763756,547623101239469,547623100190894,560817241297071,560817240772784,560817239724209,543220759761074,543220758712499,543216463745204,279309511921845,274910928015542,274910927491255,274910926442680,279308974526649,279308974002362,279308972953787,270508586012860,270508584964285,270504289996990,560818852565183,556420268658880,556420268134593,556420267086018,560818315169987,560818314645700,560818313597125,552017926656198,552017925607623,552013630640328,3723878398533908730531425292489,3723878398533908728332402036938,35421874411419402932430,19798008903380193011783305884504273,305885979580635437106598098,2416735827854622320786284351699,20690098151841286565428974116344020,2525695103050705262469591109851,2436495720376259463441191571676,308312389373952671409115374,33797930334414243959026,212695059805520153130821520931770077432,20528215268028465947680331072147712,295009779833293012843761922,560802207338760,27747218134252147839242,268413411801764570440962316,406217524098393871046938896,11285483903636939030734895478266934326882603296,115170185505,110876004642,664309614093530952748518178316784275427621,227305210955804590183977254,295005647204103766481146152,15741011936721846200185857597641004,3525793483072124966550763606319,2287986440828785048594321346864,3525793483219698919154666082610,4558128829320761655,560802207469885,2535602259293131203978389131582,37339525026180752970055,4558054072193356123,309521760167618547120083294,2535607095586705450869198819680,20771713134087657903742970188534115,302259497341767517918794085,309522645683402679970107750,309521760167585557207355752,38075268793209763008874,3495149591802810732,38960820573146229903726,38960820608330601992560,3026753237907804530,3603213990211228020,3603249174583316854,39551188449896140247416,3675315565788008826,593748628017534,46712951170,336094069753274360757031299,336094070185633119124132228,26861305980577678692741,31584104822205691007366,340925640961069163683058055,340930363327552033328271752,27451601799733551108489,32174472690159508328842,348184803743002940278575499,348184804301455891679285644,33059466045735098388877,355439244338615427194229134,355439244482743809409618319,26861594246142497984912,33945143970446965805457,360268454363168795297649042,360275537912893099765469587,27451890065298370400660,34535439789602838221205,34535655966782998516118,367529978328344006715773335,367529978598566581964771736,367529978598566581964640665,35420937552734740287898,35421207775309989155227,129757137703324,120959970415005,120959969890718,129756063437215,129756062912928,402469848453537,411265941475746,398071264547235,398071264022948,411266478346661,402469311058342,402469310534055,411265404080552,411265403556265,48110657940855061549483,48110946171231213261229,48110946202017807438255,3855521139105272241,4143751515256983987,4143782301851161013,160547758838198,160547756872119,160547220001208,230921334985145,230917037920698,442057099481531,477242008506812,512426380595645,442057097515454,477242008441279,512426380530112,512430675628481,477242006475202,512426378564035,48701025817604971893189,48701314047981123604935,3927587530309964233,4215817906461675979,4215848693055984077,169344925602254,239714206847439,169344923767248,204529834562001,239718501880274,450854266245587,486039175401940,521223547490773,486039175205334,521223547294167,450852653797848,521227842523609,486039173370330,49586865893890972717532,4323948278252311006,191337842971103,200133935993312,186939259064801,200134472864226,200133398598115,472847183614436,481643276636645,468448599708134,468448598135271,481643813507560,472846646219241,472846644646378,481642739241451,481642737668588,423138205676134613663027693,33060583070399651058158,37487819673484642947567,226526510551536,235322603573745,222127926120946,222127925072371,235323140444660,226525972632053,226525971583478,235322065654263,235322064605688,508035851194873,516831944217082,503637266764283,516832481087996,508035313275389,508035312226814,516831406297599]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3576545825151158187601318629721723616808277476364847059684108943297088215499425148537894515654666806114825906199490041477946135009199187063015134946865071524498284809813092424964798275426736231268793277412347967165991270573386224782235928500391862418926364203374113896974919167901319140028867023479605391424994702150093172755611429419813559678023182213436169940832291844986910267697855812444475059282662535348541912261580736151645365501218949101872454225212987239603095304474896773210070896027875552918729541006474979930958071111103152389465551562478838265801873021015278834066356420709533689633485781179237799574261365549089617976563711487637316423551431708057359621609515416959632814415030932527428456052189050806490354644234923970238894350457947317012581099969394047125283890422895146623288230847218550145021684439297298549259225446499905161126120818704465160590435932916574310481401632875607615512336646272029709566278802630371928378414178868216629082394880991977360772987571388626149524891633627788625638976410867090454149393477500890065599603559781598666131014311840999191703171611598106957818942888047943490952181125470019577408106239211782004214439741496282913619844443330438576555665308989157072763054984179795919079483739081822963476880588865548541095374219570965222900923415779527706906224639948936424895302305096733608532718413350200358365100644824225183010114967842570564533897896440950361489788034991084377223129944549849612234512570359291367492808076936226785791034300869190349208617984572685080611351521171259872890352599274209178460939501896915879191913869053630507499807027533766296659626712070428849840518396605358689476539782150847465857335017866799923253570943714316811127331476631023535964262660303931858546619622577784632623885510057840605665609424159540649556989819145378065176181964973836266857068227461448410216717720180278883793119552059438828847419592035901823400484738883863094673174549996759718078067085233872569130800701293746855057556256386129624615130301482436768387873252610058178726756657228057313812407820413588154087299313901904310259356192450715028671290386635298600402765733294075923121433425580557156600959792584197411602189159734338358851337822375633876233586910487943829896023855037913686392352450093187192118309963957719632828141372220218437159292979555800049577440375581656287317406153906717931813963176618342896178085275481573744862097684080960818660592308394498883722854548626042866661240565098327420291643803951219413813104375969010717285954724470581286424154800585925989041867701457765221283947509788117386289259598609940441579244590282540244005151214015012655828116932513388267394492198305491534811402376840650535608034661591766482470384558809643308869487440572914296490859872193148609532776361748526626658492523241295599067234735179389039421406101421072768254177650850176252176122953045637291362646790068671252247574205558992292068789249374404142157342601691978538252242059588989781090303659595803816780711008110609208721668061598860770866240236446874755603372071010406392970360892678881471887830324644264364226173945975057859586919362422126293031155492171508200665870853243137211749485815488033582873862356160866932318728604071704668186201351626020082817632854485494690703536694249326581779608817372972054252450245214075972733057988223274139112964866221316591726211204528158559248501819627148162675494114534466866248884142905718742498962869982479962774946216003246578035713760150670122275102704503618093721398530760513618705346228636969891865199820229949294482321218988000150288138067352688978034856642450068112595809610052755685581878709895533155346029485377285782270183874837357516555817048152161151165870208220125127473409513060432621246547680593671412784928426672447934504547221417881886140766111680113564497043574248245948242532378718577478468019073975047021770727598696090593794323819315012585213783259653323056437285711609334821646187628119191616486267627659600327363445200820147704335745140033995776986873635873688814059964913374770919027331273658126437336486737921299652503580775220459936578645751274591763280021413964238555813477470327273649055223958757224267461951388473707686074416290434158922186108450488997177604813909293669807778075170021554829657892190281724329986)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [516831405249024,442483380261475680100225537,442485446314837330269508098,442485446314837329195766275,35422054577399292957188,37488107939049462239749,37488107939048388497926,551988661916168,4521756979304829450,4630248007552471564,37930991539330003735054,30831580176065035129032397991350800,2476144861367694263810941391378,37783417923231691837972,2416726161171008417753243193877,424462765625879,37783417958417406104089,3763642387625762865457791898138,252568005337581484426898824344882745888,424462765494818,20771653708129330985201923576828453,1393964742534506615845595618660833308709414,305885979562548438345847338,39994558975562005877293,110875611694,101211935279,3426771580326703399563829252657,4558164018255499828,1377609913728114161294613526773420278813247,4268572015819476077876124324417,19798008903380192885403207074452036,137392037979602913309452565247773716846504810680906,28072112786036354249226904232858188,376077810602573,305890849557049109738230351,297428516934245598341304912,4233794912984699473,34683824423110789927506,2476109802223597320017995993689,302266581756268718383764058,2436547708761781862111352918620,2476177510334501907366596383325,111413072478,696978715322273232442685178464663237694049,170159358411083247937815052924868104802,302259497341747723753034339,29370137468563741377268976310456932,389271950135909,382673269658215,170160413096382637824875289554914742890,297430878387738208871060076,3367337155829752786761340818029,164844231745512195350458477219698381427,225989287270827243716491022666669101689,3367343204000643734258934485626,33060546916242468639355,37044485240394988851837,2436499347006054157383373591172,2535604669322342036312996516494,3675370549691191951,295012141214655439283819152,305886717522460369516892818,28042366043830084113044,30019174585553181907322048366580373,115706860182,113023029911,11285505692343544169766191274552645283064910492,240600571909508486167482597028780216990,4558164019866112672,110875742881,2476109802223687286435412808357,2297893583935381533662893150890,3733767409819642805337719968427,110339330733,101211411118,3387157498479257399412772246192,4070501609533815233887969481394,3545613823508074340164679439028,3585227905355520340315736445621,4161768112786182838,114096837303,4143687735260189369,3525936137647005066100466651834,285334240503047360043422395,3724005351684450394136693707457,3525793483219680904740856795843,284125610047548079492993733,105504936646,128152926073697919178838729,3723878398533872699523302986443,2436545287220325404174139560652,3723878398533872666546276143821,3723986006509288627506620666578,459429742229273095254676184,305893654381038786748617433,4090301396164705704361229619932,110874170077,309521907308831910357996259,37783526084392492176101,25151356629110853625134670737609446,110337495783,97452397289,3723878398533908695334973444842,111410909931,84567364332,19797929666749884663212764908786417,420059349455602,35422054577399292465907,560817235497716,3837530919917458166,2436545287220307378778097259255,20528175640648286839854092550017787,290176585564254291180688124,25963376091141152090979393569035008,110876398337,3179184782133857213496648733443,295011402660312362194178820,20528175640648286785848280416916230,111411237639,86178108171,4215499005671871244,168166814848184719539529059345022718733,111413269262,25151445798270825302425736919585551,4558128864216093456,233349397187904783784350483,106040890132,106578547477,28485069856414278292246,302259497341767517918270231,2416692307115412004494701105944,2416692307115412004495775011609,33263765840792482092897657551000351,664309609712055054976368295504261634265888,10304078169458791172989369095230243,111950074660,102284432165,86177649447,30992779768966032109409979380306728,302259202175828141595956010,3909597298772546348,115708236589,309522645683343304463061807,3333061792832951088,37634654943363300266804,367532487355760606463660853,3763491271455589190032745698103,27009294301716199445304,27009078087144321028929,37044539281387735946051,957878411825794898019998610606665622794129744247919437,1050916911413127788609809083911615433806675,32322497081878637581140,691536856232068149970167837660586129232726,3793203040733890052310565655384,90472026970,2971264038381188314853628318555,5665069926253102254845053983266394977082544988,113023685469,101210690398,3179184781248341435960600040287,3441161381789242208,4197858474404352865,302259940063625286947509090,3724023470665280180544914330467,30507289554499599320766981722608485,290175257182488413186954086,163514516813421121634368493584330199911,1555038873216808186594644956019,124961143136669688989549719189488997255,302259940063625279696409485,1720592608296302764940059279519416838919067,3873533337514742684,10053907142862211699668272773006059621814195820147758306210,2505885651654878441003755377571,2476177510334664072136748503973,10053919126079734516321372569945379576388819310583488156605,3873559716936422335,15254224184576757635580909577704389,413770672080023679832878387439805747701529046975786869880320985400214662177401022831093567310872795168108749028463615]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 27211654018348510249836586873736804497636952924414657568373328623687736186066897299405406489804234925749620645205841056056840494171493125634232641034985051497751657088472651688809171789204347826323719664650369608987916396152476711068279866675646353194663890324611979605991709500885810726182873298298075241649439302622942577394630772653084490302292969570692828840000575517047093501113558750697658178039502161682322433673087009251240457666073382894739663756776126785838303101434955791944851085757624790587123913190281429175673507517973043027996511077139622856430468165379611463277528266444502154523393495995566953211060492342300067049505251756934524176494906782952131793720215140199733937431545319757853897946508884205665577435866061951374259320060804277103094117746079491090979613692376331461009684549805437087423250608436950227138791857430220910496046083874522294868452211803047001232728271870766911379103639888218065294691231145569181302312106713537328063807280809440385494876553881188175787766226052494187000315489855673632044647632273502968495763648297809310108421573413095028209287491801757033403835847453868062601417443413680511335690665341061720823534559858848513532249201471848317318314991110319284977152591838302545316460937781215194735142891936495074743377064721429309851938345036947153378170156661054420075668597752403562872869811682293008067624886414010881306243992719948365958131410958718931101539336237618383919200726111534423535512871004237835869922281283388720376040152533217618230546813936581495536256351046385872526082659261567047214376293253412562382840507202050118754772459049351867234579493302665506212508870871021322056013606142143291274140755792530654507386926594495208254796748684454800215056739195867111859506998877796696809559714901195792322674096538786902450529707844218953655939071285551122575929618196479712554556657397541738909380684468371769352334383131039553389600809800820141632233392429768540859282045820251780643096657157851155989518879012980081687240977937695140495389310272963455734285661128612921200554353562486117514887871176479258098098116079379367790311171066810165483884346247438609719549089468561364739705391726693970189634032983598580364677392892779383231247511141382647688385253660438289201940212394596847020736109837255800355424930971269240942030891319448445145241647189484932276048077295684003911461721458724517861785058865413623121864600522938942944890721147819741089526340737127908977537531326352563961845722581880102463327944848981664124887138421517045200837286526066757073046695124254468268759787458490111725398070559993255341176265970124861621785752017986361238704838958020179556929737109665856706221516724292301964278694598641599054102440736599843511525713979971854706082427209805205593977128914885435101167013265334697404520553202321130062643271260361106404908274331491240947353749140193490128576136414398366465380975911638164919357747442370997838756069435164117570397149691433207408922200451595312959091291157822697198374561175209165711388793665066217850660761197330796849167320548208863131551965383355794260157077402781714912729620151192270207904477241331550822841714154121159493979105260379522055285940547905390228248168324620950047209074543763519403763437261732932626369173881197322149603413355712235412692019859220869975431234133309634714338997455087386052580177938596203088725326902374027275293174788371701673567573556641217063380110960891638)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [27586582918801562721498043783976013,3477168184817030222,2535534551182082530048075535441,301057950742261508165866580,33427916884653243803594852154348686,560802744472720,2525703566859698223368394151058,4486097646648431763,4486097646648497300,3525793483219752962342142481557,303468865883200324841903257,20771623995149945858724748496475290,3525936154175503944325675488412,168165272978962146190887120473010377888,416362875235615233959063360334422817197148066079720533448772981949,37339470982985224524991,303476392154808790916142272,87699956192899653146943590824137390609929313883430,305886717522469167220528424,543216461681961,3525939764424445895595655304491,1377629194999128728952416615867860049990956,116242421041,1862084288149951202783888315702,757356004329376261303120406469013706372300807877072255,1125496938663470444690948135722683090250849705025836419,3525934945249684307706268226949,30507289556917450959996240072021383,18466040716046715894728849703964281827170817417,4732909009540764084163893194186825732251212906626562102673,674682582624798768240001558253367828916925660723081417891665581476,977884204854496555944645419720151900509796540915358871928162890798226844456384452807440373217,1862084288149951202784962057698,20690524005633685933660850036315619,4594162059823224292,2535609513438380739713577194983,2535609513438380739717872162280,102286267881,302259940063625287484380651,301050571450086497807177196,4017560546137806318,2208706288452970494462765798896,302266581756145547311453683,11240882392634166244854624708519747856433518079]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 416848635839923047303888618037118426456983161543102234672734015972964929235880496087923090609812600118956974654920881939877909596576165001701697378864619220779766526643568947126817405164094757617128548478043768745685122556065888955761524451334586175294199758580057667708738025570757593813877106400735565961119852614212237526921652575289238385373305215663622611940764652579648881961416167758238842443131843425043170309740349492224867482469053913867271963171602602153718122627663386780662305919188100729952585874654943849868940109856189859373370222458653366893890653786241524941602924521648183599890070138836364382066700037445066248239323274945920634198471328622158853386465693926370952437191264230385583037378652968853721005592806284274080063625177637824045160602550799852364687203869771822838300366140759052255002680907969360846737688275582315922012238575770662337837108738227268529739024619837033975714203460198714459487016743323456282288939593448239032277597330713019530276906721945268110393309489134769724180661886295469640480399308057297550719275442004681707756835714289887382920227330354942281056270641345150233287888363413789309317408544390719608585334079147439532364628453183613958882280356708937852914635797325333970243748461186655572654396889699802011111994382163890902461661029181532963263164874732444715031096439274269090113400192773438191202984659592571585781824147696278204959614456882212721335244188540400150401480902921939841533966180192721148392259487585069077444088717600082904744495751905894321375850381544360537838567936313722604108395041228197344313594481376718488541035745541526153054733363495332899575435512885872902495982650934887323629142824051730137072979356237826820563591384647809685382761412838053446329002243586197141664895952109235754497814724534492858197841733514031796153861608239243785442375072610440396174683886125759907409701897031371510640943782098997902638444381644706599987047385859903174717573745741261695711848625993573050852949269005528560804130420219314030258293637449292295146888236446246943966481435122619576514801179207378770651574367900054085311681459110214349206183962267856513611296318469044013097301295010862931753275168743785957300409442371716780199720293688240815777419050157659001641130182909337930457898880505490289547352206610383829326104226296703796983043433605299672809858806663020521592015379240140455029604211537491086776583079538484589669421030340873087979199820756266880421110509399429250221166558011964162689148513403053525539418617056275223716145790249029767308368058433723355151128138257473008436974042964032516039696168250877335565249402456621602131234610350232143383373947217539850388468732693469141840759987486618793995209348730853149531764124134597909283187526438179535674891921859380393940626591147210141804054950503469877513008189479374930584066991076665579321584101467396366572978241539184)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [87699956192899653390332506067957435697296329315931,302259202175839138057360989,4269924863460906639,210650096470351515354806177036157575579255237270436568634633655954,37340191532538398611137,4630256836665087734,110336841469,297422760919500493176936195,297422465555380741944841988,37339470982993548121862,4558164054496122631,87699956192899658258110810944358337444636637960068,4610120755095828408959223202182802929683880845603517110192,25962742190879372964783418978080689,25962742190879372928752422935861170,30505982130228837687531035611109299,1829521519083689419445159191251629010622398,81092481654303595578169957947029297089,103895570370,538817878300611,409780054101398350593865513102706999626550682684877711342022825931,4438612973085913019296321498831388850561363778072738404312,19989735782649641954380685874887970087020175116120664063792512844618602478,91874477279533154301633360124921738824388604530266445886242469138174710927797794488885913774256101375]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 314022613733538838230706222519689456742235010333651886859299392721092376207112780945169548754653893168869553222975147087619013766299717141072897521458952582165232226668006508162489014743292128849232041973467766449337713758222532859684377912835905453372221025120112032431798153595798239032374012732407169627367151015752157805010786534512280983990124596829662466119097655534484897809026928881610283727699572906903102497809995154581662540686706548209840486597050597615297517173667798405899628514377232061909036784066880029709002414693872556747055700145555102766419117932165161733315656490578986959548015449292622369749056665754562125439295876167659350686046535946194999446879583455856599477235636455313759026437675624294512545470687397131442252333200828182888782709324438341688770908590792863483758580304962125446884627080019230837198758577426832095150231074368064372584815089482087607664407960414896057933587429558799540553690597573436004308936674700173917633672587923307100110763249522052479598423691850181827879399069639828631336186415125359106030745494658069119570660171167248698752237073931662878368113138598489444688350093057545097657799212607978568449634687151943640182827308185614003410216693969115579144904551353056520174494612827287830235075618894279729600923224275292744591884500670077602431142456966996350193796657343198280217791561933862524362801462112422598464539657760316901952633732312582762294503243716377170214176025298955203020641640344564435227062902020156209752825365253712698107985480786994236870561854979614194919343768153731508148050764759150983811549032011412683175073515958507553860687174545139009963205190462407174719683893438180521820112182072653013860751312328249331312882174265110794963743190543716187730920145488242148584979669669951856036489406861836556648372596771917093757861641941993416588353302034043281457337853657903096966689982593352492034950498622807670474730396126010578759155269512754287743874960071010186977581387044230425222875274168376010549671601960593394788774195706235474627376197834194914239709830855057844960842700539294453980256925011970742422976115647712344960957647270525378943079682305432755327091787151914260763902395504869803954756915180230954571818997335898209799514925612115175290122569185398687896801603339507254372003662524977486641563982014563771714846730595123958967571468346730445422058564510825312390762327826615701747612771495633379560781117066571803066725153437556422952661100361490803824485650953045756108560364885036952271246915329394722912068435463563765394961770737567467599439913892010357689983928841298809620802995373720488388827793704588175047677796357940395975121784872416145733925328809297553294599319615777682166456730301536105687650203613870596084511898294722260160034268935512784945506568508153309152564057915295677624641363519121985914561499365680)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10705561058703570851628315355946467133258635340,1393964740181390511009354124198919350786127,2476175090564401294441648298064,1125518863953649527792207782608148443378821927966349399,115169990744,3369075193469048951,309521907741522755330185429,3098751450800822530,2535534551182082530048075471109,3260977809441560838,37635663859645491681543,3525934928721257509071503890698,301050571450086498612484400,10705561058703570970499573494587677213443922339,3525959125095269033894309140902,525612465723815,170161873994442462489728434451227777451,20284539087824894955594468812691888,33590176161482457166986430164638130,27941504769107958526489732444417680026738375012553854333603316842432698851,525617834432996,4558128831200369126,92449836122179924666347162501152234463676450085360,302259202175839138057460209,302259202175839142083992050,36306561434251078343158,114096773623,116242881016,613539837319674,305885979310346858407795199]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5442362777658676522842337201288154103408776846887662908462206060747364140145141457689769008066603393032426460204155627853874827546550365713584183809024503694756822302847325919955562814358281871004232162016777903194979453580160966664517381864241632226105890704818988492494774431715314714787893494361566032106364700683928208583500123045368145027148479828914355594763809553989584146743495734805921401750358259289440702503432416448788305659117564495373778702110474006411862138164197005972716251130908453085924898953214026661984885333374959320394679733130163776126398731219430667038243016325173134833373819733959443283581759008592116093708278784538035261896595650530926895949704375525049438774859321192735354513044897204502527604433132863818502286916398158859138369685909809609017118016608573851863007602062649432185665053392274399005567508962653461251410061417526751134952185435134959430550361131983906615537739201428973559253770619064242398600602231432599549146886072139220057241527128260239690062662805818505197457828690586799958590795678553839101517713641474700246323881230168186927274065437925427782753803008598708580768913386901425589569460179426927712268287945482596598179466378622893244125780819922936378193152787343948979438815435988593105578282181113445657956154086110109142419947833997780347031801247630991455874757679162594350306395132620896600196951984696302749325240072826891553204055032413789181939669647871027799259905314206116374905434548181261324191663883111202896515487933713208608676375839465742366046753843634884746615289114001654409405247737534674823472511552459861390401554038168541252320916091053830162085518351286428150546955158726212808118704644013800057331797351693852206481554609472214177428082354705981147932222193736741603063319283327544896702101288706583945808824520011132483896880488617813668819716086587734711428762603422918954160411591850869107068916085852284890685858027798331738632357930480140359910406510905987551499183381031113534944366057427424691915269057721221691334870614789832551304532915102578550409685865511244130312284866893986009507385515757991033571576834841739604171449786977214956002345671718881046821674183691820271865817015836519938467134412395974596036899869102245839665159591252076196412511334752359957092239601702510233682240200804641835504308313401591810319759411830271591772847263194570953778045314259768412552182159816302607491158661881473968613436345120092083692068200153707483996390455401100662012628604069397375920459543295899188783748909587888774905184708987110557050807864399576525191214798587336941749776914246985942617066437990494780849111724554104336627296587742894000582150853795940168733641782711610876594331234044246632030807158984298628299030105448173115653521261572559943563232838113567143609327817182164932715998680415719867754725920413445828110533685327141937733415834763087389168576014727519219452745116)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [227304768017727853378050640,3367456857047645353179303516769,1306831183923775738724159553315735152532261,309513495017344054816709418,3477168186423909163,1938447766709179018723724070068776436374318,305893654146834010986519346,1911598259401844481769238436660,4558128864218127157,112484326198,305893654146834010986519351,848835325664056,49588541268142095342393,27586582918801562721491446714211133,103974409429161972156930885,11285467536180466935851447618674058896377781068,6277859094679388824115559706298148351263566564952617130847,279293744178296237845060449,261159709220032413099563874,2505880814770864226801097153380,170161711675737259164473147952440384358,20771693258129254581605861172222825,4558128829587921770,1306831183923775753234811217596633011362673,556420262861682,170161711735163219114633101099119188852,36306507316255201631094,297423793991242611088366455,398071260978053,20528175650319398122802536127306634,718438041132430019050368398547871678877570442989837291,3260986605534583788,11463960659908238549824300717486193088720935923,114094939124,10053553918373566392643548861008622008417358032292610120701,4090417453633288189160163449855]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 126072303479530142884505289642143201463106234133225650965014863827521358572127174757870769648286187722829311494683805518609819739532002981320811567256679381320569443766120039368351243260525135727649813909622898697738548008522244174124401125633917517956316841570568887972346165981541144070541251465049115910834725541618043176460865940977491697293070390577053877801249439775104583704121414570188869514974015148520401953175429517301488520991131059765153810888492010249443374943214441673906975781661521579247754855356567345734838632122474420072212114653025147702415689070961823836325562607148207121892407964378366537617913157398289463274410022122645377632539903552798001710061163293242377867135023873520073489048891574034689647770831484930478473090571407215895131579286565974322260660074378486170573727890694565057546822906864950261400264364855965604815615971140715225322470489877782582187992195243159633648589761802683720321357148152664521094156149812714018047488136846279364513623221095190187549662334643351367864467006701245227282960962920264280189250308931499538549425945185261009661317401528990968656775187148147210258136883234162275544537718445673636062935143803562737027744007391486207196013934605628971664148433619406229341189431224355103642793586168609055577242953203228865428257111746846314906292463314613653697257990895505599891092670666108184770471171642786567944832971494459395330662013197263575802521238058587029457130068618011403345277304594046606144023533986236979907488812299038515791432963390400709098408029171383516375592056507798602527566316881683077394736299854636184380203389424515368006142608570669608059230037534596348305649449276287443447705721889595795756847536544409787949189350109463459772960759901233140917768931913726647789646679229917409350619948480108765695981562139028731321214939688670257445943419024763953065547447178649818503768418747375350595322972205986056270021225812257558461474263745389003755704408762890364114144623477220230517955057521050201761971255241726773387952393124095185063889993630501080917640321194856834792277681057543283526587166658982686813602269848474279880165005863485295508804548189321047915337696584674974886124655210913218067543449340637609363578696276678807207782851649694820023840492362489919051407693796416774028505621523779097337632125117592514796314389328532199009811292761406948313357470873138019300619991767007725145932814757725951832429129106673724938395530178089730932653695553296942614937984769512870748024098338172338696850992147522901181671262774263889673413722880651844041563406996264331873238401655264686976781992518051922182648891331037139114667152474315862341436883323660433612922969110235056270484468078263913625754941029001788051153466969694141119501842881991509079962524878788654930014635707774239555216023901345107157908061103110329009117864033714141278844000888247886836344725716916121022338615354981546835082924225633045548647783388888317907712432413130)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2416735828444918131146063748169,2981114366697530317484437544010,3367502797705268886896246398039,290176290326257328072137816,103974409483205167685377116,348184803742998541158292693,25151356648453666738968737533435094,309521760131561170316041432,110874041561,86177979610,295012731618481804732931293,112484981982,3733781910583041524623105072351,696978715322273208258412699375977610353888,295012731618629172310711521,168167139475680726281934315785010060519,84567039208,276875449492844469414927593,4060590826956706340654743362794,2466195396411344960577848712450,4486097662754626819,308312833230977064569085188,308312833230972658197929221,1393966071681343049359211852261812227251465,308312391139695820265954571,302266581756268709793832235,302266286428096384206183724,1377625206584855772932120388746023237393709,2466234086612419232978899836206,93547211899800231961187214213392388523726851415357,297414348123110247667211674,1306831183923775825770360394474383493733796,282915355792095772847545767,135413860265539705246784936,398071261109673,1306831183923775753234811217596633011363248,1306831183923775753234811217596633011363255,547623098326456,19797493857452179906622339875249595,1020756962322513964130006631608417530066070702363778509,27586543299884012015053774537760209,6302367028422279768519395921646140863073917135065180675543,1851301579864749351523365463300219213585883,57260711428554146192860,420058275716573,420058275814878,18733954554088544032617860844133515706870144479,15879524543437557623730047240195738077207076321,53514882745521115860993735979572908587810085170571469182581716172252591780112382992043322237299941763841888787967]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 8160025425123063893495832579066674852489411687025890330931877162262075197792011054864874647686476043114935170746499178546323064641979854181475407762573293680036363747124271581857682184970969982973440826580975536322671948571189532271019455183212114201370129487443511366927589584524383184534193813439231143123866146618819777930169574456795621200638505947957449756203394872843019931109396791470160531584377296183199687000587323075609585187780333469515964023577932274114830275796286556502120804742483381290168895075955679101712766990767845577165623487687469135010340690655135637280005345170212428086078979021813906878371401247551448931245814651798936758427405432141273535686415734871538456668534772347749934734393883601497912528547446117068174916832364966964470360944849995733666101538801773157247462922700695433461269808212360487283800539902143439860579387981499500178613863915878283452541895437079988475747389265032339242957564111775983227571961136834572019884283523035251536635438077909183888509534454450320885681111182570522362411323169905942502960636806708804343594203645508366662132034290826149568439311774944901362477865817900345456012501676957959823462942006294409093302558698564144000485647447349517417225311701516292716645763604155922641274214002753958876267969050075485173342787551366029738194842376864449442440098574095938858986776277269214309064264835921202301117360299801159468792330431345638406625635962074802411724945447334220154115617901864951110252422037118136711704070153212691991009067147926892521398485411439706390149100086559279459089107906906077534664555376906133209859212544698662124894817566472321848233269336211934128199545108414135915662631514038941631514544451545993395347225648068332639465495432690451323954110108937343532529703198084872877780383343218874888956294019579622946656004004329195199745712021033477632542524906115746540144358035712577894349977020749538421692835702253068298843485695061246292327214275154218391301030361961986838336761236970665156697716564325841995206615393261151749583763893838431916708449499403511853684915181421896612364870998903689884021450183741321807505425982787183396471914943067161755607803520235497334079027178047751793124821623733926190586176826661293959928857725900170579860914623566826900537009395746322124036687260407114525894652962772711114780511140282369567406341500811695644235691933656312920983343470443288134467147429642974585564165610690201393624403776340632490265855733307708806428253775982365127316627718470910059081226534630208560063531637393743393156172860995078258149598381776273647674457883494364170640102452786822947213817112409910639979458026406071438740244159552677139179834350487622760026817400880349168123931651270443834241015366309825821927284959013978240130046077118102224141351718264953458277812110098451263053336967410741229793620577885132700910405642317149647003360088540969165900569001473751744664277223616229756953932735381658372)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1306831183923775820934657116015866794909284,2505880814770864226801635991144,15165884357547654417279522900866844684972596843,305886717450330200465972854,1377622547479797381595505617763293112999546,3367464096582533135179757264507,424462761401981,309517922289964944664272511,20771099040865178006999031496318594,3367337155239348846026281328259,199404727513667443779312955407941639814,168166814848188347497579556944169180815,2297850062753719676750562336401,17039457217298220337597478752614889202824748691,305894539626554149828206230,7601935234679741121917669512485632933618611776726946324127,305885979634685230510120609,162185288936486913341763872886028017316,1393964740181390511009354124198926330109606,168165272622371334133493534835081879210,309513495017344058839834283,7602063950224085729969717507731544006716293672991536062126,305893654146834010986520241,1938418523693341162266463522336540906888887,766340221117121139926126090115822079899309740066021061,1377622547236329224885673963672261242855117,1829526171706252670448050355454209859788499,93547078062648643788535030761087189109388104900314,27941558720267085282575219024633257792037675750771107508069522773154864879,2436534410873004098166425591536,297428516916231213524131569,1350403945161003216425340221478259783311094,164844231587036525147344460966173286135,51428099094997761654884705664509198540599457405894868454809337,19797761285142696344666353101840126,11330156187388071224288918052610798026889043713,2505880814770864226801635991298,11330156187389369328220157331465130394423860995,2535609513881102505116381749003,309522350427380325113798413,96378527502,691532202716999668798188919050690333286161,1897366487534134808040453143959749816857668249097110750755593749293824446448607004,233350430349666098893135664,37488107939049462013745,1383075706306169596243650524668088471035710,130810061572923127296508200649235032119432618909510,130810061572918474917373493479268696228747631599433,168163001349090165161471734623585836879,4988100290660472869983384414405546015294558335248357920153613770039133,48110657940855061651301,1897366486871257042014936129095712781684819487752881947391899683987793682106556344,33798308702757936340921,6277859091391010287130986992428812489096660164661247614912,1949307559434523997053101601578708112711624,127330109525600974341622634656170681095001726891107856654509958501754608973846544561151984,295005647258153567938289649,127330109570085948190452876536366781519985850399631206849662987485973094560768165169143797,57555030535047049519094,2476175090564455337637176745977,2476175090269055219874982469626,748375808188074828470691918231224483155790588982009855]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 730784074613685461549226170171557224782138861184067465083177035190690431692601487885607483725978957421818361631935192894510515330799179818242523793662099405316210914041244084645479384747359161606063719701982709695378072836867366075372817302753289300802575622710208317446143239852823263602116621150307113145518220503232743689047325331431480644431747571635588607433048074906001525591552778143220391252359130216172328487453519678516973947303676650260080284931089893377452243479569770161851402769324006690960630087215314848889975563593302200242388800110272475157626291383980433682955480336700993303868243173926457280231551767290450537503991215023299296120871999476528880562177051122185429050689670087179370842738413768871409733806639487754657292248406421611881672464935594813606085543250873003372728244594294567134641122986558361935096569379282676858008585321239236081982067088387671831737473300067491131722950552524474005382682165610755620513695407983574693175421970144992400421693490119254392254729569658685934923858519856980601143788595406571160292764384142420466568600306416169278346337266041797597109270908520983496043601727600823424365711308832705792225333884178903283076517534503159030097168210301771463085902172485876106214368394057788034866679566877665121472182237353287615244996583832659172533224460900896180498692328747231896166490470287962078321907027823424597675303642509666830126838864731396372568423728286273345738484049763007709519056187260747509700265820152975172907281805816218840728940172560320020965301578297648463543173586861561386601592767706531006690981624805782273480120817896787788888966586961178370464757342639696622264306772773531157627890483368406476336403538445191400955737058860142830441606372833806074596775308815601394069084388225960009808340854673554742737891083967406349325737886181070251250761107313307202732515653975565435610730924635824663811781828719234668471916104898949626754459325447658902026053839615237600356860303176966615426304488399047141695114627653708128554863199017942903633127002986672829546537128360927827709375197981555954516809875854246702152382981470383464090445468004504261333544351009444170715244718781241726982900089316804714791999329694202050133741246853072205267241836225692929349897130119327716427670485023890798599707856645685108891875184704251855259403618442630720732128965137507018270710133328285982740348624556143657245154182476403633476006977772480982993472258633786609836803212297181472886956337232046847115497982584433716446494369994706675524933292529038638959421490572811993583061518265919318093765882448289479875847784353285381570373781674959155894869708491848511589668729255752601525122022248387858627286202126790924442412876935575926504373670834171455767879348872262169679033194730998825398102094096610316264999819245025508456901780294009003664267542169801313438739197852160961112856683526461505683179503822669521435180110452879363626267024529567218143846214996058888094380)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1670497328027040608741207166182309750592703626764770051067735895328521231889809626020257767452,1377625206584826056325810409761509841969184,6789557829291315799174807167910134357934379546673536718705293141906873794644601572737248996545963525587214397,57997752392816078757950,475122753861261047038615615,35421784280022890717249,137392617869762125636128493184473641292146146582601,237952743860952050345676086492501516364,1377625206584826056324924623715217712554065,2872143000029317639703987593299,3664450022650534826020229947477,2014643092482396600075461411792976412287062,559497062475306666801768594696487548192706981134310475413623808099,184028419225844562208991907169397597864169487046598139489126752637556937727237234175910003,116242751604,2535609513438380730917484175478,309522645737406291200909432,674708296723296311497072832613757450326697328135925693737664127131,1071642066658293916642685550452556949141051108794015907,12350133723362563419168344969390076255225308193983877656818770705871143525120651066101967246991539,8337542082531507854649829565981000224036837564273692123317,124239058532278314160638676230079711508781509255357,29045579300823467150449069700456638,1383075706306169592616873372068975608111298,309522350193149154359713988,3080149578991026791500423831750,1393955435828610857809000506719036569821383,168165273246375331515590814227831759062,569559372210393,79795893108940175497634010,653698837713994273445478801628,472846642585821,28883300214535773545715035251450078,290176585600294088685789407,305893654092782019902349536,20528175630975256771300192328229091,50825497310434764443434538802064006004915537014075143179510180,8544979005248378417322711358827146320020902592964020330961459092524359319585094855061708541665720,370924808802143113107733166485240325618731037289830887713806996979841025483259,204415393390688189558209571380498683491922241875463773099335585004490649362948477368902143]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 80250630168285894666587037057975119056281864725042575826707249857376453564158035996658170528958339757468956094227928306694119177927472690355367357493770922374111475945022382181469008366314524157258298148652020766890960620261518864070756055070504599310762844757700032624902848876452368428367747542307887055366765290619421776970904766502766912064535678110779639705342867893477377746515641234844206173584179363459119902258123421119177431862669831379341615812619309871571983802899779612389373924116339278237752588509330706944777414629986029856713958620578410432362691211262085338987011586212234410915268733393330997751412139006625498372129576059434455935243505801874243658034184150234436788937464717401649945613189910176629645575104910635159292010340117187853578103463010884195183855508504992007967985138512234998456360918427002671294856106855361090212629542788988208822329728936568210330306337216786980300833230472365859172759675520512608985797767184613437266160919751840335453315850388325799063766117584436565832333053027075322526509059900563920612996559912256023037718962881279823743777663385868320439116649902639057860510188694197662936624302164982411566121175020185309789327906668984171914597192993662467814280678522970041182656779294290330921891391802592836277048912414089455777875318522017997198200685584970716909012984751947918449607704128036681053692617616359655573993534738961660189938847457632494392518439848920778749893089042244623774383861739998653691427042392964227241618179448083431469643988598616542688903656132748311733567934202701528891830795937453455605039965852396282842923471688786504965665366218968907922300702475918600909447119040177471079062038023956994819881722758160081417952776152434614088835809933149372957069080295645866090959725470922346860919968119527556422612362896564494674216963088026274276297167922621984131169755342077343998098717988858234130548580632004279432664023376238864724642610284882190459706462099029962713181729833461511483836293839908944965575313323775964364404795053650292412661081607478036848964987020603599123091388372706627346390960969886708007801143722008797711303791954157350448090179018071236774961300940396349221116580287600828920523225540645682684412745958616783826948554422098804976373463659042990963241349813458852350181270585791595067643900910164458018671425446194201437279965880112472799404234178837467054509384643099387833592176878798083997883520878443610823688330807387022604204624394987668165336564937987020214211887356299130858789918739177984611833694559606982979199290860700851478279207234734101460396075455710976530833682854260849245299128137515309491790462891800503617812186393135249627930284879204710587939915229505966835323083197178990574366507599058485882646711549505079136190164204237245433325675754063240661065405377994879052593566880602397088062989433260)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6204284339652681206473942724861324021137973949807420809910,305886717522383378470019767,28272963864673034522191298373514347457842164727207073412944003654689792929,55620057634511710350637863155438398336952515578909400931595568357925146384915055132776297582614284499556793197495,370938722776719531594818931746116362592894026065406523143228981084376644494335]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 153070997257785670836501142805175216286105617208727901917648816856133077628554497911840393881756872129499665468431669088152410396445386317006571745318403142534971633952858278207769871979148797427071009747562907114511473058744036209438107685849393860730843112790828224033019040495687922377666158118864690668793957059590332352293774265415263358142506647027874575264689616866569303527617550996848205004428214665012551561330169854381237566908306173531416089265800653041742181687297117393065841957962905479010173747011964197503871941357192348469920141630899892789343898280399347781532163266515395939426963550232254031908163636531541564258110349912830496707093029526519110852196183682354265931518828766640925777082205623121451382929709956061711106715291277741081298956952525184329009993309374996359289542548007242880916251054967875983389900104669462889049467933797801693200351578413580422042232092284902052702045602631803487022764708727436564068974668933958020148602246892417731250149995779757380738817986740576050328790835471338774853899715974489663046535910982917727032176929945970652560661360666525927258971241614349262943566861968408737901233044481414484278118418447458627444999631212701915177589770847666721711760399221960740342202349934634506967610918686365635595827016373955681138583305468231954269915291233608636116563010542777965140155950062580178135994522052491035573618252413101054429571096573591702467029391513049307251098458190233900690093320600905956786197633294527204267306939870304125543370032050395898339805338990334854621181982976992177019815928540188040732926526724432229853122168446057840699368632983202874482394201625210035986096835242762928827582150941700036467783252742056997265300792037435005121233228313245433719333595572605201362513229807111324139794117009055603352534318851315110181957051035415236648843712218525490926571914919384440247539874106394742754318257052462872461631372963852452292153608817825953048059351089373077790479842366277581992206950637752038406609759489235358145169253017328659229557868133359137255170847062354331548087947212971268301677228597616650574163278506473580189978047221153478168909193695591794957454855854697763830872804537480924025813397452083439713596628140428417379560416212543142203456786210008772671195887055234899450487885691067384539753696633081122930217430217221512038110222852705489635226501002995875055589832323648537829283611072765180177399526113878513220480010277041202973229795954453799846657264015370881751286841468302403351281526511939453794512096629342365251975193765295376417597310716305525550378023264160134019767958345824323248018459449263626860908820974555621304943097885458363299983722291119827506524482698604098360641735515706682010704194124154317375216917978580973)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [742390227563107818085986268075645913337274307061261438,19798008897335121065679019956118658,297429992944022664370431108,309522645683363095672464517,24339961233939865276169993921373318,538822172091527,28042438110221288940681,264782796933714012692948106,3367348039703904180576147088524,124236248284467038313280815704069423618997516641427,295012731618618168333968538,45280578788512153570845309770881486317666591032743248160355429364931896503,1017766001898143283822995699518799653700059387113645245,15416493386690197004341560896562367,2327560624582138650465313662147,15416493386690196860138407595451588,76337894539602207522006061961008146861109681804995596512797907,162185288837445663945639202531988317399,1339510921735535924908431893879722900858078,9318512842287101020461481351532830451086587164800569648354,37783526016220892439781,1556484491092595157190445302890544381051011408009498292435694446847118295244297718402839618821,2377115706248036692930345411853,2337507669620128715681066263830,37783526051405264528664,2109677131709927363330956436765,3545602941995106187784695784734,29045609021056702072276827889771808,237952582958634023889197812457198101800,3525793483219752968948070622505,28883349741809341921746410372474154,2535609508272337532592290702637,2416686261453242209024808723758,684581324116350216428493278393072356741075965370737451728519865653,11419370059875660704585999731650038484687955261,51428270641692252307267047215196516467781584259868568518436169,862029465199946,206051353091698075404537793223131604302,139581792142278579776940956694308827275133671318878,2476109802223759511187971024225,3545613823950796195718042428771,3763604910925408868345193047396,3723869935315031414004725884262,138853539361006248273053850432671667397240045806977,49820964732653304000962915703800449233716357459960100364625315,231608585651658887481521034311190473943290488977552594438694593395481114715622,2816387505566913975580447270311784913980624787856752092301989078148142508889384435,72720224367799204963331344921739242023248871081765165439198719]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 450758010185549323014446280203315359819079462268543544450394177368133617560775490210915561123341183200416846776753138364830933199603691977310846417706608493669044784556128008948516187654112758832890327757914368694201759967108634148567322305952723061869431929976158587677543824919508242169574293749929655220758675412830855413131918814518883700867851433668626297908526307639339283026868257436167457469603230203766713951837760253720170659837018838729182848391788274316276137460800229803938515107552815921870427284017286597137218017665907736181714702000887704027857541330142348758121282891824799105954107819341952323495667207123749967293462568623704230210249957197155511627764299712785887387095283174740277646113251210043736499902596627644031336975830020792229630847013406023676108386713132628113412355999822004272189137311091547242170617023388823016669980326708096212070319464672799260541614727523911288491279468141964003925501868048083557092279111988430139191183549254776039968976430093523491599643131994949568198115932857497409236984383625572280226247800028471930111867088241956322179414862660020877336975142039239648158641925161056152381527116062006765995145520572416512745645068343725011308711017380858624013597083354621330520216011303411617949341036194919096292158483815155321764151319342375798622579715952928585898458918251993049621592049126972406325170025178332516646769778177769414213113598810027732724542063143376261533931598501555163887879868852950113196077812432196324867114149226803724840240441723501848080561746225730699677819731696955806475895661854816080735387775413284198125507310453597904867817767715803551912463279084377551943461269917532365001784901606391866556732385937388775174861179926627202670943110719187329788868780231809062317528675244050291086909255509551233537323190231050253257061735539312549744114241162640722404321248723205596110399379772489180407661790058111131976646746746116970333938583694473466139408619593111081845290437416100800331550787447384904953670642573693566705794619470088500452083571768907070444344942027301347340667991083321837440724577262284993259729124170202652076513128715625340619538596183884689304129550366580117757258736067501511928290407894705780051918659623509208985415679254566152800752763189930738597127038827349095782147533670002072955174681294701782236761732971462409227223052635271944731635899110359349476626454941440037376600041724581594422055624261115418755352034806859444757123774139711766659860815838058749787199197179400376772754291007707786471021406676837291485406547134347971734108428722531297600408821670628255178495257370341933205600508726599705388408484053393606757667820912259430651650506980407744889949472481164216596701341954518475278587125647407741950719991663249977441432638571426624100311561281697427067294738110144674580892071675412984094513013154622546311298727609136869114272516616718567219068)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [90623807075574684824949423077973029671589160200031,420060960073568,3424329583777407289089035741402265075386984832971355421666296480409480,29371434983276348355459085185132427,77586737037,116066324244705047319816079,3369068582705440657,345606332655089596603317927880769283679344419673537370039476883990219021625255,170161711636062726303085423134864844721,1399409259918374648535407390089402722690995,84415795478391527476176748752240158645,23192907447607229116773699817430442911872355546468122165562331537035072648505382021059,127826643204442645906649583631454930523415493601808270451107489395157601467682211884181503]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 143232551792211928525327517075800617776506159178309637336424699889822035609610548635848957643871961024395004980036387063718063107248041669599617702613249557340711136131790236072470054013394799899015003481192162502766010591140973908156132552320075858688214318665202377337145539535262805269362155000371321067889435232802791433068517010785645544321633030284069680516230337062965275093008678688572512475286800645686927849072671259365551519046945018507376443847217084029113027524013542008311305472448171118590146630604744877795123839271467173668619304048132487419131563168860489426251612392882648145391906723285762054028434721211682041600248169914579662253149938771743667770602420455801166968659926258743052586528131113421661539492895499054848981088104401087755175153110438264100419756610960346481476685609833777199686217773469760088001974725996270324895030424614849061549227997381105481903369843637112222848194988985353562769177607952453452611290460485218310373566782541115999981055113944149833965684134427435927536325423018830329473542123898270171598145193653510795080290317177146202642161381520086932409122338054644093094478144642609755126214401717526245706809946266302691295318127115917534340484493936590415808258731125354638479953995567022451948929692487791393714988523856186532598039100497563243195457505474689140124971753523532661781553960930743618716945147703016475545909707762629680970156468016499951429809275544955193366962432243722885290775560180952580229979574055371796267411423989066442484566703545604513963894519753569565641363024476057635648174094861450596043427809048530891193863704242512674808853988443600911943378889261947050138527415295195254634237402732309874127825192988811386896544640569546775860774828046327650228008135905661012780260262373954606471206468126847223179136685863994839339729621953638199334835372773586729837188840642449905088511937684679070588459821204836642274326814278953530029732939739131305812992633957058571639866169078908896794183840494239651499915672280337711232429111517382746778205944112633861454224978898327648873319183960340547607540381288809822507597875544942828345956930829766489866819617934000301842240134315730052305011574976635806967679520938178859510664872614325438466850100837804655390646764224883046072623217407774286560199524797989771627430696659281304459046381785928222734951369721714844395520391896808464217513523900417197698306225566256928238283892241773976151893143846897582561183361880091594513129449026525873985503290756172831151137704041724302588272507637137167913746275655330255237501832963407071447174162369467150413827566082975626489161449892357566928636480819119268200916107566428246333080133791597888431143738570820597200896731098738803395521590257016025243762893596039117)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2535570819399428864287337064524,310731276174869182745192525,1393964741722655566853817956724445484689486,101210368080,696978715322273226391857163640258417698899,10053817348201613843975052647580609765153808931116121630811,20771406056040140319321290149996638,3723878398533908723922275444831,37340479683748102023264,6228813249234230794434108704442303990462557040818164213868,93547390327537236478821406337318669886846468368496,149813552919054237663374135606600707119522359060599,45278880359593965469314877804817328800882361412728775358647259624233019526,37487819673484642855047,543216461097096,6228804268306535428186408304646618786126865844497824852386,4558128864216099235,83493169573,20771703199131434919508350338869670,3119739471842978618173023201707,658865096222746400382963514737704817699246,1897367392932773619190758755737974220375234277784759942562858538697343313130039801,110875224570,1393964740424858685848497631381586149386748,28272977366043351518844728073420979726100166809702999750414174791075047935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 856860216064644965865944795557770432560366393782602298676884646786145725615869884347674110500611699310869732841346574966320231537914134950030676882138637864560459850180893383339737316954581762508435665868239058051066146955615223748836074916452291982152887515985786627703594909016537577912613763291351523784488280302127910804715658906984024056280524877181899817321247576013950931579392897406239003345119732666961389605466217403670556283361561415222285139910874493271928129447653126554978191105033674378840921703334669903799201238999406884665534338981713581576789682493843899074968274166141780710407130757970702240492737839996083993762476389430229458331806545219165024603873407656220361735396383593594792414201545386531200895351379449027577787566277319011520395909483072698242316790804755372221870379380949167023469395929980273629395839948345694372407283049283962551554391710554496701336140995923891743401113120140707766608646398734492040954986066556358397558140215654023520064010817394249794269919377313245298049230277851021381136051206750309841390022857910020942366000167617559280678157684868365305386315439907849630737550727159990998935869535981426780401275405610859609826008762857193646421143445818538469915286550859604706101446420958447425385190187085482411632743195458621740829937734982411781343638408263243258757848890371625977933679870093744319082128717930589495061738300487640279824140032152847582661570734488262322012543689145875063673007139105261931390829691538700796510187102932027351513119269708696280659900565169652211672658514672464949746891837296710440517178663486615723520819209988002659859709417096654923112605650974001246106244200196903310287441814114286749422448284272672090461632966122336717438058511763926519057377208047777908318857910374457087367350690147215257831115169050111355725839646996547660364569939925331379251398559935491902217301786446368584805716313528453120163834537405101834805428815920147519371100385934132528656991358257471071928692747178228893549187372864483223702274842630314684765138648836216392954136113218144845840774353599858672740572867738187440616216551563866261038940690258184366902068472454417812666975599888170097140900043695114681302049236320758956286824819770880491307573910854729918945810911796524988514454785097734914933127293693690015677348915862830100366914343637314054944247480491064771488948581529345182919893610976027233480218997200169731900611695093492324130494310341608408703923801732683131669983947990118113710903100303422122073165676153019047921066116240369756591078433992769777887709731456289999846053064306095694441246839938556187227680043374084356040652208252753242422223787625073062367703563363660768631855421337214445164718509212517684892798174669110239552338786413742628796297625824266734430739252278465784660573948235761418746101750309296601084597160)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37045061771524626393601,2416732202847744537838707059260,295012731618618159744035455,309517922289964942516791936,111409932929,389273023883906,2535534551182082501458357332611,4161697735454435972,9087470332275108326302838331419271,9087519874057114649233279112325770,3819318589715688075,3733774664850516185190281849485,90623807075574684824949495614702870280428992572077,112486951604,3733781919438559667073521167030,3763604910925408868345191475917,31731876988162606312165,30588062515057424606344816079842042,14814243677395797247241272659567901394587483388660925079789784641893873524331094747929,914759430151673843012253943252513082387226,4197788104585784091,3327733957856566284409945467676,193611214320889756655511280546963835535134883551130312201745629806564233980730,28272977344646368097496227371155886216234363016943632531334182197455498199,1637937923695046538776681727245643937182497001725842225199982806790878454859705319,422945696934006008398375512138422995667136779235759617930330778619,28383405305946495933082617894083083197396045532081103646277367026088127487]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2704869401451321272865006876084310370411680675228226849031945459231039233582494795494928258552329225053899413889020744742788685976338923992659642416418495327932157214867580960743477652696207713848676176743970359013002167480621286199312874679936520716484115468222214232731966146184921823985102268833726103461714753533820373652125315567607054700830367081332713315768070060748679434867257507461584615039695363223082247279027007252649720877483709425009574916157202548597166899628447097451259193952129024270012381730273639281570874800821492444650921356275843740628232629335050849186342486864319697885740627676266067536513785204296225656475710739012211954797829624010812883120915827376510377242333302690670477569602108684467594667604181683963561060491348460535415304265605582158224705291386830432447437860394664523312160761871107364645296327714480665115824671345155611039245394616722438911868859710955638605856033673238091295746991843640029673157554586784017225643789319069922542645464847385032497476847594709483374698884845782358409761569264637696346796703329138193809452001895103544859776104704601427783466963307361843216918688345421448421569197422245749842214901297207848067555354595891913388480949377378905061905867081581986318743682427609842996731760953866661890168865917663976088816987858082963954520371637671324939731444833976550526991571615231277448660591725613004867687441607663574103655623463638057421541930248651248655411704561779749717387042909299100876977376650021324392747255467019230627888569749730471155522998262977933462877791926295307860620511672992723008102547654846114579633186718845044333015389296324231134215154550550771502083892492820070468422517256525773353284655904328137542710420365336015138786087587831171793568310292473477711784761986276409883015996350224892658101391503044353529378033381058166102105994237011661670445983669539430112831459604494853674329273630305896539785297921432560495312155238463042994564239820997519855198293769435563586532504524183912125839476004957932208692952274270187172671582946138612171490595029525367061335288651107304054073580055272912222160291814412993127582766753825906208584013748205506650501353861612422481612685521747710051735944139749555773351511447249250703215038988207433231279949350098921668135191811761209866655214235338678131126289054573348899078179241810615349593040017333027474394869092227965984128561674822981885681247795234534636110032229613269799814734592438602158593791967887496389122604118807699132912509591148859632553296172077987484526052026187725297464976251675540571458771974551738657547425540201845105829446260398970819531205750437458228220807543704231532843435189083331399059614056264045645559043475759386255947979427621915532685114502709587259054227494420617075188969361568813015491472817101720881893762072928248899882991491510598246086774909292848413995827168946816582)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [92816416446961990418827657461355794627750299151657,9087579295179885899371973786414379,33798272643169490906412,2079965361398698948907810532653,3733781919438559667069225151790,37634835091749662829873,169496042764735428564668747196794547514,2535534551182082523451005775168,51428270641700656164727268836318144844282891996297378343398727,3369068596664085852,433253756874077,3763488852275514107709133073760,45677189774092763588701728783446475291034367700334,742390227563107837360116963272444473081339974309883348,51428270641700290789317936108722523080050045381138243534466554,421300393096742930901131650786890187472147672466023786647272074751]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 377506764276212420431986615104348873788383621137735735870263701979305165381114031743665311478297349105312999309775788409758405178160669544311578495122118423438970840047260772608651026537145741091045206265543726925780835901766640893708353731400946627103294727155213430888257993629807500328832680435185454928724873153004424771760721329515802822700891714712245211655504907116718753011096591149536458537988893043370567414617089302035252382017808454755628807106392523448978011711174219550208750952163201408493270072329062973603552533786991034594383165075567349807267537313662790495357651177886862607844403083794832635180196934960478169873685570943359630042360000234898712821562802114615231608350920614000253816460733645279929863711322375479749349317478881170524340154242507843030713926573478111019745150854103833735901517023450209832805631982969022454276780855643229451270319577084548928328352832705078908268368889635317544734110502092562024716181356424452499904629438159256369051765563938508858068701806904447899018030738065024732249210483375776053522331242159251245543364978456661622919807833357330740964306383608279402360274805698592217352734427334934958220234261396492463190440047868694462321581505823692100772544002244190391552904244515897880900953938852468332113819910598170996344174225534265176971991962624932301616631081642607147580863801971630066891556529708245405148099325148364260515508936027644132170820884744498169417652902398120334609689584815157161889243607941689510931238903944702132414570522602614344083005886279231567666563102899685453392401213698306778087512053602827657966591991115862394722059954653480797421681461061716376545022260031017332920769958402712596405706509619984196473276098311083165767202967506091477539424027691328877902453577482290213376321815758758298131225380719598871453589203738918714182100679813405477489692038924325564298070131829107739821963388485182991402347498090042030639743162933210633624468899312083577358170480868527705932964593793233405348788549910358952625709846961863372764291493827862656815850721894791722577849758448231769085195475051586353126082961836237834047500784987014464081846404997624051175426189103790023667431992840293182217984687202669973247850777349416496491925748637683179775989835176425758545521782424658249181430200873457284867708668830495856188950027287472920339096640842972844857802595987873966321105217953753729619633890713115980966242138094883163907939663888271006756933838242353869530524716872624936832911530322872204101465079061886333112294045171901445898213888063406464171121583279686840265378058565600702054993928739675852621264196773546025772340898075246055350309729827497118022617137079740827606777224613319804706478908879431770282750437790774067073528405408500954889969852880332)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11062476449655112893670583871822879598582673025,308312391085650408263986818,3109852876490368350158043459204,297430878405752606573145733,525614076341894,112486362759,81092482189151728072975993544683892365,31436801094388406169230,102284242575,309522645611279106643570321,276871759855834542973267602,525611391987347,309522645611279106643832470,92083564184,10304662514638166405250534878260895,696982703249669319144240344297030652997282,85080896392779477768539481639159115428,305890849304845327823679141,170161711447899467108842153281550167729,20771713137714435290520467044839092,295005647204097173703241397,15879459168676624240752039384354393350372732600,1109316390876112628080234278585,309513052259448690256654015,1377628529654736246926187455419638176689863,297428516934245611226214108,309522350427276938000346846,11285527457783628394099124138677328188294442847,163514516882745764719829533313758605154,32765291012639431536484,28042438072833595486053,35126762484450406379380,3451291182378142574181456032232943557910562754757144134437144032587653,757356005087781295731359140776286427842567510011293665,2582561437779594309728133950800320217591768763507342514360105938724468522747822557868993379206139356482759560467391066111]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 12625544085803715908461194867069553863602416224819767338673601455495605003321265596953876129547599460672147065228088228302506982352791868524178214492727602789791408059749732697877605894881036796255307609691607049795334561247095399629314427260744845589220148273805102112480320001925754326141750861171090664894283594926242511268212111823563598391257199583246446974001190522602415152550217576391413379545054235883653936294163519216020201340925874884964757870503098307413704420197075263291677407737506417742482323214328407185467763382893355926164706930300799080724866217438605776697234599113745618566650078671771656129938630294734692417166909687779201753506885287987342715641109086901155149854960610767140670714173473480417946271106606066559084378888011670715924586211865351782368887285012412918321297985055891850562479543357198019236741473942308271448963535819735343522260861797414687529197280211794152114278475408002528756551868853749587028940509009526061730349443338224422802581237437474465636604141028340886111938634309741809335458073263578660280304321099064482233320684000066459235286458314441277018009392993015507425191738069181355097437002414813571025498178754186021893864055115077362200235070617427264945325411663141391539243435105976985912192519651545503148646580189458793367730964107700179439719089929003083284071294863245617952591969994243124432595902516960453963722813084311240910405582397514182678961202513488126530271367857176658360748727666897687357364818300999078880283523047334568324339575379241615889244683905708834509399963617155825641705155012460110296592060278768858482157850739303337505037544903468647991479588498049362638634129174405384225336743030130584245959695888726726933699564027315747186971297737020956948850109437315400244068781309625587517231491863515560653311884844090819953710776206336116370965482839323783156926248809088988733082812503531066374478113315247682483836962269324489940409435944825058092009772763012493750797644951865608815324331335984070270510904694754868784311699631070400884051434070704275010512510158449147433594923697136804426644455325784147942918233905362481449375462064697886049229929855807463846275443838184281594709458294911581519570258841201174822683935124651498062696045548387554543039726930862126032868570058841757792356434833218795144037334723957788502068884595362753899449153204590951948329083116239465173090850362969601385006977392125826215127160035747698089412407037437887123748066617974073510040434213758493800548366039213447837624113167540232925963546815844920025677358894642629314989651231231743471374786847303086550480361912990850078068927682240620908380192344612561726527742363369394493678801733321380145550995090048189621707167094001691775999897599385709643642770199014010840334688140133861452205792593399946562708258671246839694210585771450815554626325415826586814272285105378590707283904497608294909)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [113023496246,664309609712055054976368295504257338782006,302266581576071948140884302,26861684331329453535618,393668919439747,309522645683396065987637637,261155133526670056931209606,1377622546586965263920419947453837367718374,305885979580628831980630505,664311608097863135113612259754793737204202,2436546502197433750092363543019,297428516934113639497576941,115170062830,80425920792703791749186790071731007987,4558128864216101364,227305210901715206843019766,168166814768916658192852149961017405943,309522350427276937195008505,1065656853148608214959779551520599134544920795951018495]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1031933448844905323507791031404006204549373299452732924205226254840457646570765640679007001118009696599702791911094094323698462765619452662029493892229426275713151366054737792059375798434493179202388652119445473156312535717869942492045180773721006718236947582782565507010263413038046202445703654992949178776887331196890812206367597557822892090759683788932944719966932119001811252782623237077563164274720783333583737831951528640922404459470559151243709667106218956289656567862534623881706084761806890795741424642623967015489054146013643165977248521439113263755578629222208853888591715692663741150683585223755616904910750695102917544835116776849046213515510863569091659984865805715133885022033442825956742042040263622907043888879685051359545570532315720401650922176312528130598526045218729114704375253884013677374326349472327690218691589570563510864680040722816329156467900430776073716641864739323375131917112444344460872780717490888016358407303581234405934180502352496465393976658674206135982536036689439360332766043284188536622468438878508705947800844134395535413949517853984688554514565089217028044353364225853786154574093914074495830094109076768590621536567825993073046817207075985392986323374483898336320482218678266557171415131649300463679112100542152150069659024998824383031139688939555608806824529552825318676202582181712146868853765072101930785927521625381270872285338751790399001298548986325384075422356160318557643635066313166312508068273989975484279560851317659987057807391632030678586398916596952199100718569069827245771234529086721104579602567489343608241960778363871325254958752188702024064328705668567390822962768577422114610448210699929682364504796096439897864238911562907952794377735967475725018417213630054765283934726174099681694649179273418740305428953325145861005434737937376673703121327164184098675832102652583313403517222643369238231426786974127235073329542237516126586227440513589758577477011856019495485591506178224574146402549885531363289821097680858049263192389699472871978452025312829921244264933611355398930589434319141452496853149978248437914238833844666139816248778906623754309811472211343735197106957020377545493110889816744281048037716707346817557125705281406911220806529080252161443709622707120691012426127704299114120644400567513800837130208766732282265312181662753492597571696915508846472682940833008758881219008460355402616670194747684993901312906417851260730829478654615627315650834294099184686278063050944563582175819682881180771285882673052498937413092519913624286508699426472557128947367568226131462146302165396049671930719833340761558534840073044926915290479129446404744771069752860275627566020782717512565990729653304864269087453152497789937746399085191335347369739790730415291921706610546178717459335711196552037677216826368180468379717942492276981867264761441586085675404909803765030858774943383748)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [295005647204097169408274953,4558128830395036171,421299992220602992512157896974821342213910346339251401593632403989,20771663547568311732479262788137496,32765309057829366870554,2198841458487731985228906574365,1377627863498978075451553239584634519302688,112484790817,222465965343991384744145442,309513494981306463583973924,227301668694507496554770981,1257893373368916797515665027622,4090360634119189770460926128680,261158971188027715060707883,30019174585553181871258062949003821,3367459260879326734260854469166,3724005335744968292979558855215,309522645683396070820262449,297430878405752597983212085,2436553755013400604274502840887,114096976440,168166814768916658192852149961017406009,3119756405364967568840316236364,3332778084201673316,309513495017344050518045343,29045609021056702000208238735569573,5397422868256738511929983410149545717218882266,93547390327537236478821406337318669895646051578587,168167139475686774010968294567011037919,766340952314003715326676479235416849947726372592792294,37487819673485448164117,309513052259431098070610729,4485992062123258668,99599758134,11106778429089888352184338267652246795431064377,27747594231172838625596443376530235,20771376345479197524226893251719998,11285467536179980158020959978836072547340137397,3525793483219680904741930709980,766340221429380568047207548791883332402740296430793695,1377629194836829815067484400088597490709497,4558128864216101882,4485992089235239931,27747505066844438047993996780549117,94229738495]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 330251655440472368872640488004350792787078703326358210195471527759395101476033251544527248012842740543619203985847946932200645211746681688833693106465708916838658883382619412603973886278437290398034072732725735748412372644254572817494966645311349903383506694257478435632535154126940693719852474774301034030354622224757970861958388218934706669137391638643840917025763086573053694382504441708677540316371975986831741748701301468126697300364583845285249119942081141567890703750974058471382676971671658005218699453779367264098785507567097318062818304537799524885483016857189609928136059549001997372735504896963220493808513584272933815637240775244957755217158478172441303067054444416974330341740249889689665854057365033277348150622649254715996321702237753809064704307157279517456913792586208087162777028856531663860844883946551562211898422697753146415683857809611017706645281221269181544199436329139796633912614496947540322423055587509612477128075269636136128930431312348526463575843148888587109706216185416219765106405181249636317336569715617588651733745954615703972957237086205138148712803339045527581334454278488718595300339241591623213524143907614233029384302573317723445846983842836568863324468377601420639130129699859284597140679035855365418849110605465962873822325055218821616939306090491069443460152200884061919413424899322631072113743434544455043207036021692379987297685969922176853142007463224622362045314006158107633377334109245800481260572018324235610878938829268953485991645966616969764119268784117163361546494045441202563594964839796861269671925467909145631001125199632421528178198799436565227769545498248979320102232581023058042330334704903964320308455495096189072068895733697751969248361047237686294273624949032598517212658062544219015352783069715768951415215874671297365542309327678507016828132381181035582214525042977313173043465413061852358942958998015674368693561634495859767148326500041429372741345387247967817710984995317430166302408529040989096599904767299583371858475730008975752734699032791085292398298786272648174400919778933525967144589638328304480948432028375964681450278174008127333301580501989455831252110392459786330932255702219456529763826499367565152732552841880360026143169247134555853649253230102334260533721267707011874313789696020012014481316490113859990391462530902165059607952744192854343195015903354689735762756574685880312614382354098514686107915149124077192284046482401885465812894475899775619671608645403660386421053852012356627099480330960427130715181751215511238076231542445653355288493152793457549571970064822593000453342291677116442252318301781797484070405780913155379948620754114889433203603922821068245687720751929805677627303713707202597518799488386093645701519887978046017919467162387715869120656672564237312225513277681050188958437859399289076749214001390574722425845081924060653055260267369805082634716467732325196444682256368728140695430593345583396668683751762907541439980898811159456379832687527100)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [116070899829985414233404417,112487019546,102820983835,1778766433726698821651879951694985269036520980496964671462607953647141582116009152,2505817939410822077530714191042,696978715322273208257969869420820796486852,272501638120482277302895320938495063240,3783299521305050705862248576202,302259940063625286948041931,25962752021863695313050303571735757,13828062789775710030798570874986193712182932687,696976717179873870962226688604103273821394,30019174585551263409874401182168275,309521907741557939702281428,3109834742898240070094595470549,279289906697023172663096534,1267804147238135603462945846493,110339470560,3350957415630353633,102285620450,2436545286334863663240039085285,102284113126,25152673844469024538194510049129707,551983294264557,301050276248127125393650927,10466981253694809837531898367784178,308312390509119294735070451,3945498561837085940,30992789678531565876365900969358581,3945494161643091190,499230627411191,3945617310974358776,302259202175828147773617402,3783299521305050670673581520123,5442024358654124375833349520759879645194007804,2525703575124776398481727960317,113560761598,102822688000,18418359261338250560414974807029000,2476175090564203125058901193994,30830530399284500837753645079901451,30830530401702795198825279295763725,3783433712218764044866278077710,9087519874057114649288263552546063,2476175091154787176792901367056,268413411801764535808570642,3525799529029460675010841687316,2416743088346128340199023392021,3801394362704344342,16815458862395664036590736605380835039489111329,227304768089785446342243624,82761919567740123993251056446425484006602770675134567023949114,664309609712055054976368295504259218126140,116063667679364654914352446,1227240468551438961889920857065871297018682363394078034,272502124987514565911864448116556019031,696982703005755452037193741849699451647329,14050672798604621410292127275988474769378784651,3723878398533872666537954620812,4558128864216102285,37783490022612003599758,309522645683371896060458383,20690563685004316617144053186540952,696979380179679841139998367530663976449434,3585207351550533532157883102624,15543241093600097266139927424158885402667560877062113736700144789581813066833391924720,1897368297558565171868157519036767257181827700477501570546352293324364259689838079]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2236557373031469560874774058542428245980382574384586292730431169682354497730718133442796246438981371783182035205699391635905415354289461846734606499208991261217031968516003062957848409011458260699147226561360338715118178430085537306623458112146642716339248136850898670665213547603550249590612389416788869067957013427917757257153653212472321713121213398721300472663385008564201995232326013791965227090612575068469683981595299557820373672476886190064562929701672433878947926770145217748200442965880791110789751347881277827929048878978019325544601853687501396577685338188901232552383121874005177839935948840892877475171015024037274726297790421675282077147615547035419912982892072291360697735437333038370994806855860871033334437543435628756496958620396860852134342962822844179919706494570865416163597891999981608252275547474273373166314759752499219650685797023716181728596164523431606397907426936274839713464041531575124605175528877301822197086439618772738989900537608684119779323595768985674004562268451000260302313321275191272782361048978916982167735224169419672464930767585436207847921676091184928854009966321251566030553726338565169435972779497685092104244300473067446185957884444804335345734025392172082931164707436551373329021084297674584000774191798589713630866026941849818958676457685947226861296152223120820337738067208127554757988213739427682415664466134857117828284355490484771471231091155475203537489271605143430631251773957931201338877758032173982968406818916547385719211503018169772535256245949472779328430129563919598168917064903982690875020379367512887945851730615491560355082959978844077019626736635372032734717634037664009122604180590488198043517479021061479063737787143115590090970749641104442186648426930209390693228576404920511295407759936560398399121225375299564871696835005762492078122553781593625833371446385498173060369749694755083796081018526748739324941077326222411504544490874921278417516282297839710938060766357893732605216498344256578570902582074002640859998563322711461128786478146081247581062671280118681408719661908933794053046948627610319477686208101271105132727984364213337345389204720202349177205410620084639129050027113782615269948277207415005668076786891087092365841179866058983183823935158520083557318540046108612811230294686620833183011820836226369198695263413444183386337271908446020032459804442278485714143137692716218703877015748662736415093537607282534230304458500277699692917834170798721953647506318165678152178766726631833041241895591378125583219720977533884857090357620181650718061643759036011564276917346341604569513894455286228434178594192471013799335022721965185803900768354236891059411659087278210233958151543587708363005631455788311010031710890759487059098535374922972426729724361511084145083966257404001441302977028390639442277370995834001260926702567131297165329368488075321852949121163088286673333825921643370326301196536429097154424648539640104010823361731656927451035884582853614245415219182168497802409363247917593254655837689)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4558128849185551910,169497097638207745804929277854705661609,36750238127716932400811,29045668442178144994629058490054316,84415389830200669419930597340799448753,4486062439456847539,309521760131561170314999477,29371434983276348355417291932219064,547623095973561,10385851574174806863568461122811578,170161711725254860292662071622089979589,49820964816461653981269195432993342571128676356997232836097748,2436534410725430145565474993908,1227240468551438961889920857063453297751468316030351206,25151445798269939858710198861117287,4305958076245030760,49820964816470424596768626509281951981833512856093896251160427,1393964741722932869049395286634115973920623,4558128864216102768,2476109802223759500195539105653,110875096950,1393964741722932869049394872302950255835077,3723869935610143290387059750855,1393964741722932869049395340677311502366668,231612120114232500143808642237519303108544309342905065058472002082787052894200,15165884364860031095818084527625590945794930687]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 14034124375018784502571216947023487814892075728714313348357186340147766228062871732155981628909945526421573297712041285295560850058661380709417128182357458434485749170895269337113539050898006059623959165893464257922779755622491138992460546529421113754384992396578808051726246779320127738273005715740706037116904343127102960495076133791604809163261432971466105906216429771165534540307470930359557956561169253882470439238244839295163889686748966257682666316046191525596322601182859960081952448389249207495413271350178991442620033803440204782152334228948760422091087353464032902614788425112178369673408044651736624345671528070348657241246914885435878407167915000776095370352227303692081049451732186610358401027101481328515248689418580846233792918494646479656679504038205027016555856646968272843546740670312387065746692601369530036693514188146311558415368792487769796411666692526381932720935481087930330973304027884388282584749556670370683549108208221455020545581885186248372671725186295757951684052063462910788575112604493123204830280627954657293410185438235096923975481581771602576638351813575517474251442465198629620089082200679596478666657485757392652217661298541558322934572603968610600530524766665960252645456191665350084159140756791457673066509686930591556744182441639797599331289051653447926212845065547906703568470281293406321824697214318227029026288087436136779304033521783968634083505964144287643780037767474111402649495538161320440768014103361832986606785583871600895580783346005935893954439445527654653680241380470558422743283989365464904790387962640257544094701930729853020209364502521616867207568583037054386541329055230232304666589397791002184625010535341677117635054240631881293119503621106021183731734574438475929068149624699872656679065144085617714454343268346715031398436726404938874015112513342367998963368148621501061054770881698954416606825718986055680184156255698368087814845532458436296682554026459149734866373230484738929115138596435279248151182498139199599315901269930535873179711792794919188038709415736339029437090266300259098337446997282514328673795653193078764993919189312355801916971804439356654900033678103679112798860521967921866729926538515928683277258452919625536665847144894842567883567525242275361539467000946915538944324190765500496271418963126881168961511575568775673490349392423721327165040838954992160879133197175017497613660795847230279404532906358671496010176163395849224476335475299404568065623319340519282422326032435977636039254129326915198166387881551480391606965454253599642540748984629559294385554115301532260060670407434340883345107555766520392168163514477986808699594640776552374423713444503053121539422798134416876990977570018897943923058471153832355802134689124890734310773716668090488407420953015216793626344932694682776036788051612275865932403834337710181988176775693142243163700371410258099299636458671019494971580878845)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [170161711636100203741381181384845834278,30587131572048587532328062205769768,92450684122241639463400189974272249551765841524790,757356004686367883487035890265517005476301219073767534,92450684165816392027226064450943273963914305353849,302266581756215933235705986,92450684165816392027226060823427386849151954073744,927968783315719219393980376094155243902332568442124485,280504883805369090887072027,287758586387105641174186269,92450684165816392027245876328308136047413776234782,92450684122241639463400189972058117838766850586947,408133343776468848346488797135170456112021780673067398809418348922,1047162329672200205546126099965694867633932679622777208348558691770768409075953033953615428095]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 136171292017675509723432902528994486452246025611004752606162482306974464551445421356553415920201373936999428939409082890088314918212084043534463572841712904038107149169478020425456915923631403408929003112602688111787154268843405047629365714763582619230618637802608128633320035865054604731563904817679541259558103295589094561158702982868635933721815773999389650783496955048033090533513381963570876860142735943711545512621389727409192049268778805284001234087120184905958037901732825895337969496973335228719920965645919011306934504736585497418539930664026952399869710465308402242816564815362729209105140808951141439655164398718832810086633979631492388873927495451903897322851107038436199915441166073774535307334390190931851018974235030700375474536043691629628780443515500009743650088273292153354850842199143274723842466360277086634661651038612605665042387028970900892908782201072092788896025432017908231488761419595211652321166460266830375182560649121433059101098085827776200928185944477059217718489088775034189255456268290715507016281647668206726144409352545611628422811756280014342686213197222829498238369571036158501825976167773543292856672146709657418501453266106062996480824779659891702438360897360735512871635281320057590670448948648536807326731678111078045325928567194176972766881392121819368181661583680012052145992376121053543752536508600083595626453588439061968834328551185112656795898466719548024823540175062501753676190846822221012080304475934301679264751019020952856345315228853455510425987450382874588815930928973961098277499403483338831253169802485785391583296133150502339907925464161642105067523636029307787293195809136169086565880594102505384558960594593163528826793262674130901550229530429261308041396923092779579871711975952123439973202768374645325038963353744605454896190924496086466374650280116616369541093861020312614486129459281152308118545057244060970042756663559039013008873427080513059454741844940640209006417425086845331632280819312834730355107642489490977336591408123643226885350376377007516796336318883371838885436320908737649784157246719598672385170005034376737533508491672751905639544119945265620498234066362998681529920892433992197636727746457823002790542332277534743538461466802074714677545979270871140085265611743423126071907790457733333439781653200697851245383542599414448878406016284210365332026382971755789119060658898042126332261071891579239738602527830427792132719599037933192428532835869396514941421811998513250565552723080699616742395668514033619809813906194332215659039954229639496862964650449213579457211227989068291969698934311843926663369482834799711188993007063719806107206533753775911938150174819883938862424631618078326202573608386420886777767118941666896146348068005073024860788)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1050916911413107976736281306650273521482255,3603317359603595838,13827638161251022980858019978533073376075561711,2198824531017067825437763910384,168166814768922703412245879533968702361,168166814848188347497579556944164961178,50825301118080825928159353302624356478296706575941818370636712,476331826300078344664857525,295005647258153567937772472,285334240503034159461448633,168166814768922703412624377615737568187,29046688515652914812053868636322749,92816505649951428093779388223425324088949422799807,295009779833255616561429440,168166814768922703412336147239585856454,3525936145911362590516561886153,25135153924862672423796720922688607312521052930203458781180499441739911140326369016831]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2833600474524978882285319593714017947103635052273695582917059346703528259241970296634988458366017296931389221397899036054552525234925738751032168677119900500831783161682690069335387267938549944529625960187486042525952326491685669476413668442766540605124000268743923600246792407146619005959658856390692447294635578318905092267682465152545502176698007125104091152805388886948319579460302196768524566894425471439113134835584865090264058797472832100304996195750382715552469517218618499569560484291672629059217572600396333355904837125067097176714784207153903649167063441298900455882279224134274372937156761803371045917650068554230229426379490841372928755946583484565170369377905007097028828386233837344875157184359956429539309106469666008959541319077555280581866741449461783401635705433099557068700061739537840423704804673301802345011066697201063276506005121854212802815234507514236056189234503114850887547564850985712054424315391086531625567202597372120733909192192329650236101986669300147751633770517482305466648910214711851853578774527968800274631437163770483942620622553646825859575417888292335438835098884456124385159435411285807302477429847756310372367827051301470999828779967039871584479478115123383748354404983584577365029653140840148338962695413734762774545026228525596914945545897329485585739701734609630348727759076324531970134325268405019855045163395581574374366501314153383678468247105364115148054781883662214868538238852472360143159057787524217501532274459873031171631506720491182313787005950660239121832186324310210772404054450292697925389811358359208225262244352832736507743224470926024683938410515742885724193267561054369773051834997640559650705163719021209055673788506051858594624253720914792105028202671355951179293459865547789460161887549727925295003811906157369598254446017665267345554549521042795849601402020650200999183332426078015630400944770176118436693482869410703525293603331534583609372470642297187806865436633912203057172168608264063999330621725380551719772847227838310169049702057479119796427856905501427761639126131568298729378951100945330844486871447936302700819813329215933783039447253543394064659984139111663160053277971496986186235175395143267727378333601649363571968612600890396838824250794607137808828180523382324313651129197069512688294781167304660417139112235298656880531314963374406980880430854654222849105059091593768682169919423236154297058405934589328816884364489206577894746304277102746686331384047634871554215827070096266239907442153214467044184901253891366377102294224917838967047191548351626720335947481942962648100506024551973188423449866098566422846040653411855673415849015468990850539124571887501493384793135319791237566728555090409777215971747050471252392006567107211413314261229010339819662631051934036703896431811355483196246217431510037552755914624657938997910657057516)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [20528175630972009693877668961729898,3070215826380587320551079722348,4485992062660525422,168167382864592341553344915390191254895,20771653705707346338470061759675761,2951400185471178791697150721395,2911781267920472354023900527989,5872883049152298358,303459124867285945358859643,255111979915791469944421758,270832001112411451893136769,3981454773641166212,3981454772028718470,4630221644776750471,3981454773639331210,4053725682059853196,538793986899342,223669134248026608568679827,393640733719956,551988125056405,2234047114514251159,302259497341730101502033305,420030623595930,302259202013680962824387995,2792429696632896925,393664624672158,290177175409486957804699041,3675247393648328098,309521907705524744099872163,2535603467923388525088960560548,309521317409670403855236517,37782823437078512811430,309521317409705596817259943,309521317409637418506403240,37783111678449780800937,309521317409705588227325354,309521316328595364502584749,309521907309106805178383791,24647768764693959982514,22286297134553310739894,23319405004415965117880,23319405004424556035514,230928150518874904297455038,261151591571659518334746047,2436547708023749857408210189761,297428516826132819005357506,297427631382417280946879939,32765309020433084530116,297428516934219210062249413,393664624475590,295005647204031198442175943,464033369701832,2792555049549381065,2864630251073191370,2792555040958463436,538787543924173,2416681425306701300229326781904,499230627216849,499206736461267,499205662719445,499222037347798,499230627282391,499206736526809,499222037478874,4197854075283455451,295005647095979992025808348,295009779743183624014020061,2416726161170954363547295563230,297431763849446150641565151,268413411711419864377474528,302264220104600132871077345,33060546916242464488930,2864630227182435812,4017696893364420069,2864630235772370407,2864630235773353449,2900667821904903659,2864621438606458349,2864621430015540719,2864621438605475313,2900667821905034739,2900667812241227253,4053730089504816630,4017560546137947640,35420937519715296001531,24647768764706844884478,35422054577384259042815]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 535396425515223142346261558545977322909157973239973617849434266599765110347613424848486324782253026215774227002835314494288267520736228809018321768535825972660103507093736256990423046632954502301422941416422838273467496879812142686526900996101726000007003427094821818145331145115917774332667612419142771214602536611727517197195864373178404295766070527527922114066244958826618772382269005861674256012307547774977686861862500341512507092798388493432145071576721247417334022082787596011112614866244208604886490557135753448712997348680627538505615442831378955145857170294657276961276376473928668776505701775480862319482681159925250715441416412703678151861310571014449831363826384543698073608742064138052652562217421534921393249503491230887997063988330311482272627482407230878137999174808346993378876780233833825674473788802180708575017833410774354138583717176480288671773163043345465920900190966438021404775078037488562432928431923243836289572809656723917513373554191187947186935660726158098977606952973487448032508891468154014841373647647917183048556061927038421035561718243015169451305764672839191837325671305105635983598575854011725140559396512215607877834779462514934920822894419949566609783957356981803316807101067405997077628687445357689342760009040767417406435801349687673947421839115862468685797866960475579123199219308554098550544284723475102160690647951189824017424998373952279915376966670318616044371902601996525104540632714705860159846270584658081991884937476842014195433754867882849010162273539120584699547865435714946643616382180315061324556480736041010240035652592996158883470061982361351112484564135234318025510212486283390362310486826857068088150326210057621258506923649192770644374644969479643153709792755094680044550173930107513244587170307990090248519643953751964473216650970570757324556944398016937109798367820082639637120642974993877631474916845458509374339853112775494900536374836679987923893212949188944503052082085138758663655467421293946203603686036411712594915105223110110364115801069059593539325800773063524406441426128327926807807714143546343484987321109507043140815898803321817092679766513661135642442666261932014393152165383682971720294270223081806494374258070474079973635724984646688956835096006918427225918184188774689261504492508355491985592691655026440659611073563595868204573359157746626450843841541379698561446117263120629164025893567104459415375328500085792650679774698885630866889856468711905693726409572461065127063074419781959633383034352411572972102836090850802163562310214279842667640470475366902391686787231999913799482106902885465348014073987647027090412436106737634995589604852053244604563588360663443224910867235906224444700020208035479858771528113990162197025655049506823531627711386506165071476829807757516092623736145856602214976118539058773296753125746975834566177715938267919502275260861964112933660821090529515052435310239716405567882074787184116311560638012888199071347895821146441509022645123614395879292315011376756457252781359658291328473473160398986858152099833935145230972663608605721817541121934814697288889040564246000360468845804974648774494956)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [35422054412444897754625,230928298092827493973868038,35420937519720664710665,35422054412439528914443,35422054412444897623566,25238064575053739507217,25238064575066624867860,25238064575066624409111,4269788524017237528,4305962458183712281,3080695257157221914,3080820601482788380,3080809606366510621,3080809619251412512,3080809619251871266,3080820628326792740,3080829409655307814,3080825021809442343,270831410744534701980827178,3603317335175970348,3585291941550210608,2436495720376169349639012367922,2476109802222318075600459644467,302259497341747719458078260,309521907597407567254339125,4629977527157014071,4629977526081437240,543192570936889,543192569822779,20771663609228988823114350293958205,4053730080645267007,551988664090177,2436418337020992345457514790482,551988663500372,551988662976086,4053730080645135960,37783435950801519591002,309521907741557948292218459,420047266594397,543192570347103,543192568774240,420047266463330,420047266791012,309521317301597208548687461,302267762383909433500450406,199496669594856058086801001,246650385541165439238454890,3675383749735202411,3675383749734678124,3621327334833536622,4269845698623716975,3621327360335429232,3621327343691906673,3549265342749097587,3621327360334904948,295012731510465797989482101,3008628865952398968,3008752011254709883,3008752024140070526,3008752024139611776,3008763034288733826,4197792503169236611,3008767426697641604,261155133526665655663476357,270831410744534701982793352,285334240503047353600982665,285334240394947768404557450,290177175409486957806534285,290177175409486956194086544,290177175409447373775486611,3675383726380793493,229723652944902799149252246,309512757039468324679859863,1881896164924643519514647740059,309513052187373504032685724,309513052259448694551625373,3723985993964836027866144325279,3603317359604121248,4305788717898088098,4305718349153910437,4305953669606751910,4305878894226128551,4305788723266928298,4305788723266797229,4630226043360198318,212689866983696452170703740038838632112,27747218096864454393521,297423793991231611942420146,297422908439403290253016755,295005056800169633320156852,227305210901750399536610997,15741011936716975845384022949904055,2436488465935591700976024436410,37044485240386127347387,297423793991231607647452860,28042366006442390666941,252566706857274159915996392706610052799,227305210901715208722071233,551988126105283,551978998251205,3981632903651868359,3981632894523031241,3981380005238030028,3981632894524866254,464018068881104,4053725672934883026,4053730070981459668,3693398124621807318,2545494895878692849612030164700,4017487968706707167,3603181003517247200,2468262877875453666,3981632903649836772,3981632892912418534,4053725671322435304,4053725672933048042,4053593714894585580,4053593724558393070,295005647204097169408278255,2900458905031950066,3332927624226029301,2535604668584400202544489119479,3332804476238839546,19797929626854150348697509834276606,3188895999033884417,538792911585027,538793985326853,3332927621542067974,227305210361250248761032456,538783247908618,538787542875916,3332804475701968655,3332927621004279570,3332782485469413141,2972595670350053143,3332927621004803864,3332804475702492955,28632319499235529211677,23319477062019667836703,4269685154086534944,4269863279802072866,4269685152475922213,2972595670350184232,229723652836662449083399979,2972734208815284013,4269801718156771118,3188924613448318767,3188895999034015537,4269645570057322292,4269863273359621942,4269775323435253559,3188911412866334520,2972490115086303035,3188689285479153470,551988126629696,4269685154088369987,4269863274972069701,4269863279804104519,551983293218633,4269863274970234699,302266286428166768788062028,287759176592791218691587917,4630177654647832398,2436481203967571516746922409808,2720363305428074323,543190958161748,543181831356246,3332782482248187737,393639659978586,3332804476239757149,3332782485469937504,2720497454437580642,393640733785956,543186126323558,420030623465320,297423793883118828311494505,3441097576556478316,4017688096197525357,3909562122722033518,3909478559836290927,270831410744459934653267826,538793987555188,538792913158006,538792912633719,4053716884894990201,4053716884894924667,4053716884892958589,4053716875766153087,464016995139456,464046254669697,464046254604162,1399404606646546504401513669888231539949463,464018068946841,4017674902057992090,543186127372187,543190959734685,543190959210398,2972734221700448160,2972734208815153058,4017674914942893987,33060582938425235849125,33060582938434899656615,42414358440,3909388382434508715,3909566503318208429,3909566512447045551,3909388382436474800,3909313615106949043,295009779490876475122007988,3621331733416984501,3909566503320174519,310729357425085795874422714,2972668238117486524,2972668238117617598,2540322671742042048,2972668251002781634,3657351735416799172,3693398148513087429,3693384954372833222,3585294140304998343,3621331758382006216,4197796888597249994,4197618762344841165,4197796883765411791,4197717728323452880,290176585041570624938754003,3724005347551064644141987938260,4197618762881712086,4630212847609855959,4197832090420264920,4197796888599216090,4197796888599281628,4197796883767377886,4197761716304756703,4197579179926241250,4197744124118712291,3333057393710481380,2297817413343613631101566402534,297429992853889096216690663,287752387290181798286278632,297430878297604634275168233,3188911411792461802,3621195377330110444,3909388381897637869,3909566502781337583,3332927617783054321,3909566512445014003,3909566512446980085,3693261768534933495,4630107279459368952,4197618762883678202,3332927621541150717,3333000207026634751]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3572710051492585535992936876748959315958646974195105425467094019612273700681580685595428317346066876927535496735779876225706835358193467046776005108040251601909026432672576690312412412814830963879000057052969844988885696670203545861569775819162960666973535193130066186958766708739160299242554433146764875222411182764699534384546334944226525312720281130042884647326249291082642948392958054287385940716744548543596307983550069991581148541821427922140048337577457706230247269798689495335726195976581470581453697359348034186523414793067298022417179290990038291793151165330592189512134203026244913800132362633573210666362450816370000968697869123985311459493709063716347046681914871372846789072393922930766317064726496077406004378727848929267160759845547725082163628045817478798498632764145263101832239588867681393889048493334847489515978001634059191697612273227833692393993140097312567954641904647361003369391549879023529537148867153568604623154973339834615359301302631129516010308680674876392546442361513283963072179985987484822388222574455858750666225305654110781538267521306835823026406847436447997000588088877644673599206361467423947728967337476930367628278862419756638498775730778607053280780032554904653263442648049687923082869458844778558622955875879707722107543436205021714163686367400495677726034201384744975493862675390552236420101958457443490826670584620714096325411048053355554484397222544378877331107966418877115070862478431415734872488288735441207676168194502665546945749710115571548206159533209639974668437553326096231487340588666757698194889425039385110152028663926576265513949045950571839447580804470707158078159825672936937459210888733127882764512646982910174098352286436580514016382708244674993430044843104775594163854407711212784462676638865112508835173040996643730947506936929618883442695510046685718397001180341818790198516154444168556828903854478025567422365221784285778767938942567480965215149694456282755058446656485740375821628814334649894167139287664835398546545752284842498773169852686893850805130368997885052163889322392436102110516263560149793518065608925214655275520112770129451064986802281227116533831233506744434189855130233071993622929381551709459750887803482162226128757195421858666288134535981311083964928632797753788698716923492420069348853670154279032640177323962306024236664951723508700349380271996063448068554896958820394369263948867588622667248551318669155035983342350172924399411786226506275535513303026108127037251407681947927830077853170493377961379796077030633849932944720055506112425888849255359244882869727855790957475642302960559647997521575221858986244306427528894217996914319695883452726632334322221755606605059480585596411758321030362702576066515221821875710544850779568733626521303935512352943538039495502682640940354582482466121126895067034343592344102155924731783193941510701141213793983857180136309792520937981275374481590316187821192883235218162385501520481512322542284419619991915212109435103875184350276881344659098207025086871811658356578658268683302408181104243261304790022323244737441011752036343463852828215023109416886412305373163917432762636822429795205195514387231993411386994341638566330616911147822322282404888106524091373454867991229641250312951160583848936204585171837800606132548797466584108942994873026924678983895176621416105407602083110398572010489304050330372302423907128581874631561208009310828880158904406139257704453533923695922079671253651222414914715062734108733631022107161080798725265536547394279531895879510028519123898587153466542345247212921264955101976494756783714098561049099745678395666096641474811566760913941542532001434154297838305955391741031946034351879240289694217550000550891325097654851821894036310679412102991154410012510686667019334729791037490591565365129907814480)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3332927624225505280,3332927624226422787,4630212839019921412,302259201671161073695080455,309513052259184775252426761,229723062036479717364350988,302259497341694917129945102,30507289400954952147174474691395600,302259202013645754293108753,1485706988234969883054130872341,290176585474138290246664215,295011402660274974500732952,22138362821424872439835,3367464097763629121661301309469,10053817346372060588107542149192943001104655317777549410334,229723652836627264710787104,237952582909043873633280872766581817378,15416493360085563678425631231197220,15416493360085563678317877480800295,31141076592101200379946,19797493857447309551723772366176299,2416686261008466443715965370418,2337458094067632117149362176054,10705561058703571535014742651113530387648462904,297429107121780425292922939,2476177507677305785915333558335,29074987313809031053376,3981454772028719170,2535530924107241705260320702534,309521906732505308943040588,10705561058703571535014742651113530387648462926,22137642267475262980178,22138362843415642259542,309521316436785116633448536,309513051142424025704906844,37782354875775055511647,37782354875779350478946,162185288837445656713812928911064580195,1339510921735535846318659600482084169072743,309521316436767524447404137,1862040758555222777031263141995,227304324917462142935253102,37782318842584285462641,1881896153411857591699128598646,19798008888867769306870518056894585,222464489172058329090506876,2079954476934089608526480425086,433245432234111,2535528497106413758602353983620,199403428320199063127691767111513948294,37045061771507175997575,29371276393953984314038998061629577,3981454772835827852,3801394362704543885,19473302124794957425775106463776911,2377112075781282974149059035282,159525291006363816104401755192882512019,309512757039468324411424916,229723062540843293210853527,309521907741384206396113048,2436488465935465547409900454043,2476175087464789762311795196061,2476175087464483359207459602592,48213560794769497731186462389298832513452694248538808532123810,927965859464836544367657609707529679844707452849012900,287758586296978642708414630,309521906732505310017306793,309521021180690185688596652,35126222004113118544045,2416712857377254680257644806321,20771376339432059092263648508133556,2198824531017067818823512244405,3801394362704412854,280504145485138401050706104,163514516793612871341950770053024268474,2476109802223597368377982468284,1023691663035226816721130058656385518551233,297422908439403283810566339,227304324917506123400233158,309521907741423790693761226,295005647204097169408278731,29371276393953983971758818305949901,302259201869332652513444048,163514516952075234504828303810550350036,295005647204031174551421142,37782931336518767952090,35421658194631855849692,164179130781561905261136150985029075165,20771604154251719831275347082100959,2416744287382799546939723792611,490433462780132,490433462649061,420058275627238,525617834213607,525617834344680,420060959850729,3070244848421623517908958920938,3603242577510580459,3603317360409428204,2416686261895963906239368675565,139584558077202107406703599020824748016689953259761,30830530399284500837751455720816882,303473146031977862053740788,102823280885,5709682307680071592390371585572525759986024695,17710874126709763064062,18012919041980529984925927872381192,102286082313,696981374102803172645335557707953472094477,268413410630630728922677519,2476167837747353129880640700688,10142284407655768475475108298309905,20284766926823070213097807129493781,2416744280889203348413743513880,295012140674153098612195609,10304583310651069029783994349273371,295009779274642124650594588,20284846096954194953845530600292639,420029012853026,1339506269275241865133924959069085042950440,10385851606818608204597589185872171,268413409549692043239637292,215212115278336835681141040,2436495719489068078540102844722,3525939765605271714498201567541,24498825486919315243321,23465807840782350696762,20284766914733813602392319940477243,31878676196247619715388,229723652836768019916865853,15416493375801599333402616362582334,240600147714023214182777151,10304563498779165430738455140188481,302259201653357782492660036,1143476699679149588081710803537599599770305832788377926,2416686261895963906239368544583,116243087688,10102773386195403491975807269573983173366017276139767873888,143572851334538120660470005216385450339,1862077029724300360249434063205,163510459935306366953174599948062441831,15416453761714586006331533580058984,3109852876785534289533557621097,10385851574174659253587074427437418,56638898117989138487064947144862130919049509257586,27746173175982286586234,18596497911470689501564,249907682958236634701662633875260195208,2139353837858769795998779457930,20284766926826317993051065100190091,365208071677332019274279177273912197257085764353409420,3763492480381300652298286809486,957922985127706962544791792934776749784217885394682259,479958603758922232188977556,2436534410725339961403142521237,2436534406887480372791766532504,4100204916478988746560422625689,287758586296901676894470554,287757699772188087848485275,85080490744589824357909921782606414236,2436457025451485512928756679072,5709682305686148449238528173652269298608849318,85080896392779477768539481631105958311,166168915966497547089565319849223995816,36159041533649530732970,297429992853889079034757547,153468823522890191405473844596498964266445067338162,10299121397735415708708992506108155803299046633522301845960,302266581756145547311530441,245926570768699079800233787977258058189,2535603468217977900343582736846,37782823236945384194511,73116221669571376234639780162105459156,35422054482813641802197,37783021606457233392087,3080142324107835400043544265176,4449820340137083354,9318321259522242886452856461210349460367804406523818263030,2079975987602007513932149752085076663714301,1095627130809480780961674594418586096077271868185100799]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1181111302666016487144195476136390872946340573060612745808960611836628485212342686908005226191259110043690538001136161732386875083105482887976943379959844373645515819488826105525131780359171465757695983754941235103346804255887697203302013706454016789146850153660166318072015065697445624615666313778938588190652848573347610343248109035523526206620795087491043636009991759530556819080490803807133190477604320864915968208795516938372352780666378806240430685745607246901763495363373877718583129993123276889238515740934321208621370256792425007285857373305405287640942601427181656331737017595209737691584529811594608082241511608015683335259498255886688542857391070260184224223783287764162362871142421591665190595514507278955498431298254381037123941905181259141305188862851577967753897345866785727186026244734677840538087831618104666115845617311841212298515586676132325191298152747875467523068171245103112790791530000030957092927650360759865774320029902138727990888350958909436876467269176588616056970315418254267009445105651788192741988335751220656481565972892237202702065930107266924497616764641076751245794067419688100674804090485935116034056779449669947285582241505658964067777689626003002171756118069453384512646513521241387550382092253067400059248526029958342329094882679669790087554799072187711276697696755451230908328198423649081725421121200596573343084179254675800704624009715585253848402380056864849750408977922775334876646620276382413591401254275089953905432467004142681340686182753044595939445002674877954794234843855534935679550868882780016058323116366886427507237207489244098524463672041794428933884598088608517401079792025322853004947731781589832355991405411834786834418199704412405747814121563244672211708328286706354987336283353845814881475732953462793967708735598386022410500468653175193490141988336106104690901116903220202332698847858055471484753437682774824374026423786049201245935737918971643087671737973165050307106290332083001139055420730536166949966914217560135899902374462181020361733345450990421453653674101589349485574847376139390058808431021171373384553341432756951470112872968248679654163924733358803694691691626750519378686649367529087043102099786387975335197788073744278776697887561765308958402552707868844452330247552436100104024585905538961366884101813862434324342425676428002168453377494936754321290853082823583381102433939940734469753105614618681556208079698648469605978750234075403169147770125015477860681810801718101043458977050004117717903620968127875983294377061089207412621125460012145043161575853082795447931477907682895394193845388384265258191673139853231731511796192519604097412107008556268737163447179357462301418903136298801384324860281554340372655152633899095226421472833388935701865388859472973929422187767661015956856845181599356746126196710620221962655450599112705190437963249856026785738628609436274070421358341922355137603395001565159654345526208799658303245108832020036036380474483629178976043024519606604286525750270969041025592027725827227248609507892233046565496087492767481225471744846848272861457425532908761231466337207816104815528742950700226757712844413396790456466029154967114426620385006457269605001308890103346716881914688089553063295791210989302397019878873155815578462170120936162753413746466770001349594994680284445464871402813039258232984110651624565128457128732055835921632515388686371955416069789954914202972615466000969414663350824955052380778345223484706605839224653980903411453)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [30992779772592809460152083490488889,37782823377703542735674,2535603459658580587915314545472,3763624253738522702411987829572,30830530399284500837751455721866088,2476109802223597326596541137769,11419321036615513578699994377698223551241929613,111412495246,36159041533645235766166,18733932800610781157870054268271937599707169688,111411970969,2286857031324558212954483037264531220743066,139590356815381587149584289566588283666424175346602,37043332189123848618923,20771663611646841056831953595351981,2535596211563899018412259296175,28188912916191250203568,3070196483567473495281719100339,19960258273060838623463327134335925,297429992853818710291628982,9857620911947094035615682964781393477869913018,642530212652378816235833648890433699759036,3603317360408904637,696978715322273215515362268381656463918015,33507808469384373008935360128828353,229722176736945350964364227,3545662186444177354273383465926,20284291499815708362730145051460552,33205760817673542583242,2416674169685748170642470749131,2416686261009979657590955328460,10385851610446713522673250233795538,927965859464836544367170267373965683632040154187482069,19797553278573622883063954887295958,2535569613867810075644411986904,170161143659311498392143363978646209501,11419321047916954290241949067181881886044308449,3070293205454354057680053289954,2416739445923920648079997682663,2416681425306701300229326783464,37782931477288739357674,93546007354588080982933212703584788934342948996084,3733769819996553682239638684661,80427705803212490794168719457880065015,618778417756079825176496908580098527179023283479194456200749728763,309521907363150000706241535]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 3024838701027411901064965283188062461358080870884362522833317571559567303283735108658527541311919414300365192407750940601478037236967045453361871931990167104981208286817689659627300447177239918193092583374875958657464144228717038333588914390724350025398718317553090249026963324115145501821735805365159749114941744858017061589082945308560310718344792080554438173759306634427637972080639318387221374274414833866016507499848201104535149624220040274290504090629191762597702641983148993046116845424065895978680309689149957488869498503942459762742850991682406535649504826179614589316992477937232652845879223362569481891190542293264010379340487246044730278977801552057924694728967551965551975681869869830641692342762364535569216949766563654517272079820779678417100728102207960646744067244108155747689085685935626317371307936315333281336125380096392535820912223898626730062434281863508731883139736640271597713629030357074737705907290076029463168553853937694774514920571495735755736158173758501132253901746021054904941592520700321781327693313709350898609908489886089393861795099318962212813037411448564358763091586875886682642892936621416454394163490238859452456825577128006473598570536021077265681093853156024956209323291558846903001315307704397167652327964278150545178957301490371155909889633410483443309725412216577096747911077780287971482471830811004084668083149516834939582591844680575351493611600975153723201809157674687612970326663093664568313629372031116095790794799015442974209186792501927415349254406014251349283208360489939859586939862245255364557472361438496098194801058597871968438842780781658367102078861278873322373736717730548942732471751681673587712744740473574887291802173626674509504775708127881988637110163082441325386875463856211447171506105254189980547861457626774775620348356351548420115230200162822644779416676383289290699763878186402494687703095110834602267322343222687404549748105772460071910097084705876250746899502249566183278812137858880846316766730693464167919778736301344067976245348392505595807226586577633475363224177662051645050444695648804150963806661470624046923532025510888818706604264630420311297422829001413218422741686491654926000701408807225776776590930440811459735714606766235959606858098791039811983942705320878698816781247918883295653864236841500150530486745995778695653444998194691381928711823547382309339927788737549658917785944865098853345839039583828329817732849284852915564750462769012445302174197283912598954814931620397476889976094938384695495156521642289735319796287370651015049066144046423283664338369212144959774894124454430001271348529602726793015483997748028272523795115379493230768971762379622599639148978154348325113631510964527591278148281411098652611932650021722242479791625876897613396023768980853694280179635444193100347254621928774787676935880620611405704580521038433748523558875267977361541925893831783443494497730266302063270644438868474749399924117865070649137014723474592338128118073450303596)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [302264663024589889709229059,927960378833849027895314890722496895781154792229618703,49017495806316840499745046083587329395315130099648336396960800,3525804365470518820070296273954,421297380235023529809185499540449957491652786070228406892026020918,297429992853818712708564023,297429992853697764011525176,17039108837282380971061574783131665621480358969,9367540713824520818099693546549743730491072566711944954938,4664580929248864419261624757201914791892065823717128046643322167182400,2198842667265365131312816079942,4864166890426844232,3426765531270368714531502277706,33208120791848879604817,30506398122813768730704140189877332,3585227905355520340315737506902,19960119609253831182273189451285592,302259201815496165171086427,459410555597603895490004060,309512754877480990343316575,30506398122813768730704140727698529,14929051898222723926894603869668454,1822462948467096125061457396841,9220229558764872214079787491191627549186338559130037011574,2228559271362257431487565546615,16949960295012875125350915864517583297324991609,3169280052597579701017019171963,18256357550999610716785215991071921,2476169039884086536597858501810,48213560794769497686606752060077806185541751666775226634257688,5397411970580690550781021666573469459076039994,718439504105949226752473471911647231710063864165844334,2476109802222300069999921743255,4053725681791419803,1306833845057461488522747203520072281540064,249910360206587710707489535200924059108,3675300172622382565,87700134778556922745051982919059537449143138829816,48213658973273953624282877815079775292030022001791118848247295]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2444261436979249770430977593893089067378042002232337770652537186410051871480106610139879971280902587875289490847436557276218371787979229072119499554771919928890066675098787607359800868672251790641785002070447600962050450986382993857859439134268959274188356534680257735692918407130715480765097479156514249453250182892870727703319426105515948948015937788786719225866584944457517823929972743463804542392841686059806728461521944309501929680593494785585075681975849760586572810897041917012378392110275514165716084909416697808977089117927722340569477346473725695794776491810512357816206045392112472417719357481023920507163766438519353144053497964622570376401476829245498950445234420080049704528483500604600847269252341294558675182951049731491964359344985150685663199095717572984948387852446704863587541599878409291907432889414250475201786309287219291776640629154859170215091157055529731922210377840213665391492902346430056001480142635490969499961072370666769302081189009606339820852102544243117472617386573421868209510255821573401047262005788968265665417537273775501469479037866923200338691724939358633427102162231602985389487719979343544588860630116097155948539421029619993399419703047754068831838934302498332567645284099855782986202829702148928711693191833256272328043818765103270181506455587666335660603744471795787065478444516206242457845028824948891215661401503752345249408009412793746903918854194244635043332014017894412506822748482768401177520712272097243607075944014030531525522241787751646852627959738664523414275485306374519808645441230992293309006353307686510846616217909912775611033626535259584251591537951915907135134436836509475488691194167153475700100152551869683594235952573153580766734042806493969828867247674886680880591754637259673844206915059569412140742793652601729969861278665873206312967679037418476789902203046274444005792495366577514897465105544305760099173276510641588378143714001113321127308784371028204080991969729254863885432872934381094040465924268798281533943874809940289751382496668910863867718004330697993822515126029524475484405917292746672834465757479813126971477623257063123692320368028048765171470938270702027699488388467855394135449488271026389099146312078788685409659561029125748223119001518351064642670928523804341031855571133442127059632634181135175978561568256861006443216568029787384193004056996379613977410187264187284157446920565927707293107914038240580045764598325790605686670616693371925302715730556842572035765987534705202613646776630159682320475008186129635575861541596415049824569780507203952515711027174488207193281773422802451697905767970288411616806539478313095263496121680175061499486019546120847423427287202634878752489189868288170581280881978036222173018792919808926334694822348042583442233463513351722717578387557925987637939343912091745213482566289453427735990292010349441168957539462116654707555930519368258894347605006422926168531113794984808263410314705497599813370272)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2436538038238992998271097390628,1225163410994764313327743799729004359861800,159525615851738480604990626365455517237,309521316905196859663468086,159525615851738480604450194410171057733,151278711404868149901330652497647455114883478144747,10973273471522124027268694343348711104606685000,1107593915760681498560791834706872430948584086360082264,9318303287800511981612901702157885473013111637978658785114,89893056278709240031385122300047888334200777787343,2476169040031660489190756141008,1361286333139594510190616366798804776011730,10705582858710561858528057587055301116222556154,10973273471522124027268684750987723191832332283,9367750227025874157105980232262122468664295155203163703292,8778900775279957821040564033842833459050380652434489755647]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 63065535411551332538190713509276932273633769954135274758722529567361566535587225442272409215180921737527198708460120953613056877665132638648558821649046643132821486054710624621208137605442002470903631390966036116540500514870390343385818693099195651388608736443898410147184776638256289168667702025966702816158367988717996004749053785812004560180864096687704129126726671577120387492747898105824451821400955813888349780717100635404556866304031514347912361283291619557889475357562819578030397479367339132134653609529236661069432480376067188776923531897225607637574221964320535654638134627827964092346187831954580197975043336944716202271831436716155065378088505007591289481614797481585197648240798613327984050897102490089298843065415181670581435018751838773558165137150477626670743561855265195323989162802348778049699054049037989332872082815964747877779927637125040107448636824252573570963041114258980899444997449818256471791452104287645038293691596679966860812703988827346164385356303362778301154043606811416310097697406380097374605554149747010425730590265232256664210703247156525790468070363847583757374653397455829492594123048637733404197651532646753350948477388275517523538726714765903274650627720599261841521398941384844358007073233659577187834319087139039857808085323262178154535897467133349429268517819541961810915055240587750154607873324035888764767556270057842538525657935626293877712446458276813239595692173114551014892042330603349121054350412292984981766069628406418585419092823929849180352814618512720179749449411169387174181182655045187867621153674688395504339839693553409289620309985107673285590387479071430033050963166106996786152265591302864348013260470335459323566612908975924275638248950789204135493720884504098248073390852980450782041368517685692687323920698636573450441243131916317805861601796847308284409891976901698465364620818034724096906936609435653526343321529222127009522392930321676242173234452391568882432464476155023574883216672469055340634596150565712818203827434582045257468191805585395225867523998336408074695486693032444306542124617213095951946565871932565196126563895209772748589889640101815844504549145875509424077249988055775417366772420231755721182154618132180625971488746557427500523950816669684657148952769679531286337641994590777867237758779404339736046548138877504095356557139502462311146174935456211528186476437332736964174024653232002360478171705076089863113950065365403029205273198884877685400049953746480319266058672749775254902761955332456363926788419828211649351100511815940593710831786511956974729936524400511059401367062159318085979980943735723100400919635219654668086851850048978955693098115534513367650397459728985831114790228105874081360878002240775736104586223631826083250066507365241937561597503140665662045027987232552)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2337458098200855873907125012569,309521316905056104458373289,19473341778776669995649422563526834,37782354864787722946784,1862084283278010962363303217380,137389539991189183217080676907944286459004844656874,19473341778776669995675817285142809,3773396000105323967916474649008,159525615851738480605603133513406499304,10660616522472395504304174045724193712174221802,10250024650010957941923677463925648631797131491822606698998,105504426487,37782246776193080773112,394966294309135056973956688182904684160670829299251225057989249535]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 34635728358641919659041079142342625394162065128214644924105248205514355469737889493558949386672823990547872997893328474235519593099991163853864510149351887868305885350318471584749079048122213021625308174826536968282047523083846494945280742312741899186181744695129249733495746743191586624058311745196496452099564841635719212354063545018196511340153346327627135656240536160606857134240458602780407274118753359160257718592761737806133253383625654108190461108588999547156385073587077721279920602169622870404351913581598117291010720788674476939129177893557407956608445553975609927738245194717024993468174668786164852049300370707547215358401523393901121501718444286901758020501603705066328158368550383138399023055406634897757068499590457094021150358710537594195903400937276185264896923198618787848929882810591563964134923012540436963577330345724272080763867027162169123446308217499453110178522391575999748032250274096904148107989564203491482626085401326802116412912563429871845539055782411764042691641348812169538472367657310580335645533632330614641961821413987229288200589815547098351442363390657528118867347329087736568840658026804137947275252932959905381258734218118823224816026739010866832319739565835596154677409696595695860482846453296835597392688459232497677007572532454132568506822817237611452002805027452502215849361674623086387045065644191658078803491734987712591631464000450374409150550140814637034827316793839613983711706823917078420560256774712244143772999415492598115708054655657876171209392796819669602246625690438360698368633799523673528441055240908554241587450113265323939198804179775619613835466972270278263999940124838062299633405474997622841352388471398219370141499867353927662917084889765246490323138591160426004570587783450102248742215469737654412403454441112313283619436629386866514211904583872426748233177726944001776170683615262266263832411001992717342875011458139474592708007492774750390878992687603521790292825955333147092856550765907095334187929257432472776111358803750721781463084382840418250623785696115916809687244737569489610722088323416028264295112528426324936606445675417215995752143870801495970402598604620946011903923021575617613713727394659831957103672010096739285123192387517231738158947916550109850437257771511823514451155373546935640692820633875629694110615972363796419646997976207142864390557739230537164312423526823155688273565840503624937753859735723618576870426858210157932374444457424176497805976596313095229094437021707704107946068547498931518069829910639345639130151754677286898565356945554688921172459360962667340301178551511386990342878619237334675188254328924931589041761127433686607070123344231305980449935313248678754051882127779716401653112877398208620085741641661120521205389314583565881904129518407425551212018939808931088101247148153867319970271076120)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3070244840600149985260215159315,2377116916354573974078298671682,37782354875779351005852,3235557294331918134591962543363862882070955000512753674995402296478424,1306831183924142285046391789115263245241142,19798008888863045823490538482322237,295005647204031174551423813,87699956192899658502183112616063917515991640066922,85080734143412217483360249268320095086,5885444432955260915364459660819794362413807159617723878289,37782354875778276871086,1393958755977844154705978353675677773613999,31141076592100663511985,5068864938914351140890656278251080189137179560912045835571523211807700,170161143708827887200401932223318313942,87699956192899658015038851876795354779887468432346,2535528505666423584742891473889,3235557294332384073100589143284568384867947467750310707677711899085807,394965490030859486314327843148197111796818986368181952630619950068,4697622764714932378450133155367150948577421299654363259835636515611940685358178004050742875878211168353602559]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 47018808014532475432901160536139440472891740022281402133573527937866746999068958701071975506937651450102044608013357042147092994443287475615328990534801206650493919720745799967151928894479306014130834763172071430367928637252303001681306802687863629549499387583389270597146544817600733401337783152234480417849890090546997326712534676720600815056178056887124842366976204074823610836495948719657088210433764323991322721874422932103284074190123442052390736860039628936376032552267079047540949677246482757645935834945139028190400245852354898094631702982223718003560369757084232696588239064643484618342390804616273815379343324885436974834493258115370458176917788962814412813755832033322484333317673231694227270086064568775016013987269345612694584569989058824422560764716802534505062061454042932880422548883797138421044687583455397515541698281109435253438387655767957298524188587255210737027620831892664257437297936278837032780392963073698824219783869228216032536114504670850481449763866648778283630048201474014239838940226374669937129292831376080450573103514957741328631203332329313559788294680865335422706076166193281987660221741827347063880088325019013845301325089905417679839232147145095742388877126813675190443234196709581197597036767431104215440406325924344715612611552303184198174529020412576028590654244672480756455981235483718866878087316169769087513205086688907656872610485308129620366736589603665436946765147237232533397824605061643172473286220281068001201592116643587230853153565897800542855648327208929845703556381356026507336404039336821532888691362958659880657393271795006137542330272846361926400426896666710895456453792310380284171135188971955916661499934649877265877544785180028451107812338262490892501357747903841524531357450753968543386403892272009127291399053237994365811864431722483432949630455149584047706980425938083304212641240005554779791784004139738372583047606705629384721901192319074373225472276534382770552948755601758857844990354336684674021567426178516205879273040223269771796900304874009458714425210416546449534955261921386511724951538151630988202764462496023164970987524956958298518507025590183464059576763422812732317753967481803245882651081227421640346205552547057265086958446007807522470454070031979544007259123078987804915544301607456007230544912606537077933661281213837888237618364394972261727894262194210283441855398213047689702749123182244249857331813440049565641071483446356520492398125964802917612397431352461451142848631331197721089579012258050281057132729396519274448150077153631166764111532566860142595442388765525734522368258367321752456184761832791246527022818514096524909687218212949702066421915424683722461736980039522673546608794029876621109227799216478699447650376918432130155292107978878221304674266160111456120603666898934260636511032959873021353319421444839906935066402661836423956337327604)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2535530924109403459466516253726,12692512962977993608308,159525291006320291528160453237259783333,85080734143412213646149181190763695271,19959772941321579456357981559213324,1881891320659878027793502326031,10705561058703571574683229702199067395643821347,24647570445781389561130,2535603468218860605868668308779,2535530924109403459470811352366,2535530923518062862379751591220,15416493383046151068912369560997173,1306831183923775822145354399586101165346128,229723062540966451398528338,227305210361072125729852758,227305210361142497158778199,28883785507585421141353158126357883,766337663489201339744688212204196496700797203929517445,1306831183923775822148305950713087360126349,45677368190949369993752153367073519962155180805571,1306831183923775822145354399592704677662177,1306831183923775829407321104646680435641847,3464757979019248981151740029385495984069773935374598437425804011654655]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 5681607085448596305400803962460470586061226101645656374332538233138935384415349696070934924520364078285675856411001029923528272377167112909066454460303502578912333748093809093496151264082761265700758557548056505166257489778824464732685555600154043934457785856042784438450173936400377306698670293127755703645606559158374211514545636100034324576494397810583587218827151454562517059687183313944275831359179967629098503214875867443314534387168749460364590128183937956298666346218514889457667761336231587827459983235858751399488306060078551411118153050209966172202056133610412001910485032004903226818508540178096762315894719892430163867685972010766218000294693982516497115436680589170319314482812930796947548994607175474279479701789958452192863193334046962543389147681458579997260770550380720865729577970347054434762121332099723693663051526744391578707613370736314896886176122345907802103985695788928928658966116586883663716029690192746211313122547646987979677296196346483849339385253345557462362564010880411506411047903190050792838377290310297993538183669071863401872082806682636487236145867247551893318793745355145149878353890002327750956590085173025250165267160971845095762331490608673513728272797992680541950352253675743441006861230532397278479730136284548139762214438992600420427270431381204003366476660995590131096615609632267345869743246593642728000827922315913039568261132191623262270947483138646578623355701359517153302110577054999811125365077173409091562577269004933330569103796566869979580796638538282673814600548830841022404482962321284666049668341632823455893688692512569890043877774934250821159696810556258020796959414091605694629245861008240803389281611557582327551378915194260816845385674773065587333280353073921794042413843270871260932294025520570006321871135135827992620136282073768229603336542622226273840371628680504065800970329351821915004563138626466448137507415908315277852738266785803483719812684049184226883910480268692250328459947422129310995077271713201116499431502630836072096356114325188465543736928300524995245842744129897962456419124766397812939848798729218014329832625051604122623517907312653217107534015165705852982563876673393371173491890242969554787676871896770559717544409423181230817809096231541526950130340303849630119258832394718041455472253422919837231126336729619434307348598067924443586428779314099305400531031927219228721663349006695569249865865251127535090535973304741908181281286527968370805218167978364365048619871923159240035091543812601010453394376771501024825989229888406824619970386997156021456635182196082981263669973147503425240934174829925445234323768700713131959743918337484679145969485587828742072332888892949938195696272459312486031362140558597342451160406290763443547313403180049905645206295872099200169701801323458771142874413939106988646847606555973486096233691379186729346975719533508359619774457765720849971737572141977572780)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [159525291006320290789227831980725259791,2436534409839626010100528533008,730417606819295110353116867801515372157989698443038238,51628770116261423281322208443877279124003387985694396693499435,2535530924107241705261394316847,114094820912,3733752895034952956850417585714,130084351283509066212597411744434395498688489082423,85080409565415667355714291141016505917,49419230305407139510949262921729410972338481241408219781058115,730417606819295120988888103867581015310933065752006213,437658513034822,37782354875778008731208,288951867457962206586654281,2535562356475411121396685491787,3585227905798224174878352133709,229723651539520202210168399,33502259934694850842192,229723651251289826058456657,227305210901715197984656978,227299896545883783735955028,9220211611890319709346062605787819749363032025176684154456,20771623987892996181564493293899353,309513052187263525489167967,85080734143406171230948717427214667363,20771663611639756390074187405741675,766335470389148244462602036408768945473000871025200750,11151712090245868227358754838207489259605380720,85080896392779480130010953450133966451,696978715322273232443127900230069263683196,1862055269059943681848064757434,1001897638625817272491177152393459691966212,159525291006320291675698377029917232938,7047732464774637142325760099853637229181816621,2476109802221435370073226104709,401551325669867483835423838723845455814322366173850796180831621007,6032632866454288759363153383137040836064719168100910288790,89162305438262395804602014415545079343029500661660,159525291006320290789227827582678749091,93546810350236491229264330558556372513357973737429,401551325547169054745698085693102409125115478295997480235745103853,121361441360874968001794014393649836283340987445473969373081889127919175972915762351001599]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 80091805299338377380255159561479388697901976688986605203675190497005085620855418542607211707373663579767090851232292598061483490815739691234377072175194046398481497101557845477776800145619518206750988888744247462515896633732461608501463636943468929007249804633032954876051137469462313422733500923116020807703601965948234257250172654652265297882614502910703956371835846170406165874943335173277639906548573433393988805548207951363692167484166757656299447275652220977289967022966401998403220814395258867122111181846965001244082857527359007385684691690703592182522221915592996940043060463824657275410760906814349387379271783462672802545081081284458658682005871219259395980875038953819034712855174124817309171958563269777450725019801114435570745119290423561131259506563076903903921483023637417288440376743603016307171135972445635255328798751500855635678322620134120978042179374277893600995172656974219711931533605094385596728850190466471332004681086327184123484779127678884475243256192639432635617968939783036414274540603701315954242603210230494552188939748075825622829324048361106320655813078720470852100618699950122970485242329166980459666663367209595769099335811549142496103897834073188408926683698420299163549702528728539728614060592843396699367769707544183443683830978984750746758527702397508413418826835693976393308743373063663527779995039593359178586938324130478732583300356697033976352916117307050961767130658322594272509464309139890444797352466665948733729240371202481099867268031261126953606720352809125353697949428340609032807467385940262038386759793977558401355149770607063465064096707710166505289737705427503762632145454709572674640315981080120915077917690253607928603633989748989722368358805422692863485452490629839392969808860636728196615309478285668038432457153947185776359634177757345833406913321075972993521508926281832941931116183738431375165814007544189806153519859323424015917367911733134333817550409505838965247518408663074898553122269236262081415784575408908752230999579576155916945451437961350293587678503011143362558817548487756215235536964921591571101057957611242966570233921914706246289347317390058325655008909773736432649942848384905753189045324542027641104087825848654780482158066929390395529802150552424806821297581376789957064501638469085453366469500877422239103027722019745920952120725436624118712340373937069239995646721115297993042585580206318835718154463545928978859362801450666714712749522596420959684164942723216096403740330370019902388204334611049374261735523608634751797967083700323197250087596600854604383811532034171321232786190686361975961899296451254428413822758900383117537846495086998559091291310217059182201076202926320783544694697670156649700924600100140147171103374462771621664217882788820133928667247706107733096294157347945963154895545614798486950041914874541558237702988633576620731437026001472657323538246078093638798076426941414345222592146428070700290919109292486592018646581900)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1306831183923775822148305950695488731533558,10705561058704545417593448254787316860870086905,227299896185569422582501692,1306831183924072960404191807802270265692563,15416493339524821706909703440454045,4587548275905876741175681153684235007018217214120801397662177437507375821093371456507622002926034872844374527]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 21903961147558120005783563792451225997140511368505087310239997924369758031394070046259855550388618453381986168773682537192819063857134903424841578492217325169445374474481560628791947468736277011437142404558389464057009962782350967261977247879143366858135703129046149564073072347403270173648365300889453285152289259015457686342715256537512808281423992553339213443923837638050188673990624783678477305444658319447445737232709528430236416882272199500625024329023369290824293809849530097584254198250059160807357472015765612403843406084586315656366561517834148314686182092697970547660626295190334446597440754141242139899379386813825419376663940942824211277823467586771645423261876259319142612114970859425809503632413964164468608310239195715446095386986956910918177046102895831339372380624682196309536684295654363775792124896009202813572810365826151640823957236205441612829142378456544940355897755716633819090208906207674428724522511602310214577299190680281789899884795554362073564986642284764809793990629345800194731335910020304762192110877962322050584185516881294908714586701007760549408940877655389142441573346343702392718501328923302046587608842086418096679154517112812833298213451863441450183010246766295400727981820372681980601077883340676628721084030200454707238215604971099248987721554773265198820938251025305435869610706442095879696594270966210320564884652396398097411140795506648251155397315718188644214170150421432529125098966812021905521462702916893846203182691813559964761394048181015693956677893201984242907459029871349513649959845823177023711366127285744411647453927444120453553598416991483365091177172862729655515543123261043823503813756557684577895684216117908677796096484885892586753485582970632261370966079578033592877726479687998125123317573662372310067933761069387190271438196283809194800227121674191140214433835929096117015830319410334929090017984109633911808523632043323792470049406089641118342330067271109499039109182768134733296916388526438340234852618304343553025160615096173304671029721619802827971571435016103257747394730922331159992603991746876782625012868966696061969919268699505209018908410708381151182863192222889621666823562104429199731531395844205732672271326537809196566506806564912308971004438587686764235108345302229091105325375911712370521195861194863138009325059763442061296842048005732227364075417312558630531249776452412045122288834939631180505720535339583454400805014580988963186296546170131841616822993746237824385183390991189463177061007583982041161856187260809967099412067737561833029167891593887708317082872715012145652740250857677693246751911934093538636185795553166854330020555338676616011895261344505674896619441464740154740221791197172085923619923401010499194203164613237288253733796904)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [19473302124794957371731910935335450,2476177510334213595597859148417,309521021180690181393109635,3464754698054404448522529286901193931343484946198274996471587425538697,166173459780838647189238670690522649269,1897363773656989365510117052835837348611742219821299029416155763308984042091500241,3235557294331918131598806253315558442726336085057823430881665811796699,232515972680985419767800549901602331406821614464782993623215128782421162349302,10385831797360127242582434807993083,20284747107692889311801239791915774,1386501389537128546901907198887990373468144193730193318619716445670872862816040646912499925280056729752345748512253239081360251736857,5136281264445210597752152038677470094347512983411148902673912128000806,10705561060036044983807454784208746714655150956,1399400618069905282053072156196253863924613,1306841820425535233221128123422730303198088,159525291095500334635705087984613086089,10705561077981596878731002774415917614959055754,19473302144145445538250058992866187,1306839161969583277470639015526285949424525,159525453592461652425743946157445239695,1306832515829445860298471865851447102821264,1306831183924132381526520876431584015569812,1306832515829445860298471217324304668447637,1339510921491820114904468215002143784850326,89162305438249101739554418716175545795652063482775,3525804363552057436403429168024,87699956192899658501816682363697503109886333735871,3525804364732721121328054293452,2254115479218439790570475933496335611876310,113277840815678636904573218660162038014069621707738,28272788593749888316792619759279690645955974619387054737998739957007307770,1143476698876241067240516199437336597563135930419008511]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 40184262775655238180512127446476204233316100980043802831507986910760331323761760571535931163384577545515141837661335265700251486116300599820201200931678894658401010719824071594118919019821340990267673956380298928994032710227281569201483718330595723060611217998299828239528038616800948698261097675488522071990312213460819035172246477375636229329021399131761332507240710379863443507960005811117143431560780953274402200413368621231412860865297250509709962206370451380226740225137102354349114858731524083395819090297621988622254762073598394609938040128554478180323929591509927717327712444569770308863038662538234156617651553738182348378867486767661081350334511875801529995137619761887921583583947551939597266235222128366808441065039436480878964942614485259553048190119734279976642715217633760915175986526136624732625123035486284654480312893603573465623282520852995270624105349251803260892356169407856952204806787540634152113200739451223978586200889804115677024217130367268506917464537649090954733783365174003573229995268936580561970770770271363808409209953368310102909002709566343128705098542592263877355942791569414962347951298640193869750796841137219105644658130263193737078666009689872215991273849869743567415668987060445936802836369238222258317166254160089603229025597149248651324197854860266909039096858673392540385093519510204592860786795321114166310060499889258536160763620748513064641404183299102825290004601128137726298869581254982112907368633672030116608241839278319869148554791491385021837636707708515385335437637678322157068278999047501821939933581209143775937765512659136729215282393724325492565234894035606989402079975639467987989647287259824275716408618712755671275964496348236278342394751497498224327520460627421710174216796801758963933456819012794335589330162661396204882916238416975202153348092901709571694498866194317260322040306093203020022850259244301472907886885224363722073577956499396030835185586971973266089679450413901928110034678561510588201943053592521472879282879016723386130730425276329857320205880742174172989957324511574902110004014136886457693883140864354024382223693253810985777499936421814484122260214428923858688959039477351004392324810005718105476214999679625918670191708904556109465239637601464458637788828168433520882057861832710949897103333964520612721486090578331707907104935738870312706027919067666429267784422069427670308180915659874611367339360267107502108924984267800159638910974968137791627182800566625151262207218746893301778114845527788965802120331761613248112267756401510082196873893325636547409864467480078733967977419383827580439818724908822683988890993657293260648464583231863591479891723337993498226229241529514989180847961024020407834471354029743590694406799399273468277734593354603771970464578656136580900857651725046483418724924767697573577084326794610437221077305052201105095187776068)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [766335470389148244461222654292345825168308125834302637,19473302124794956344884801173247154,159525291006320290789101713596020053171,159525291006320290789101720196042609844,159525291006320290789101713592530293941,159525291006320291970918465147633554614,159525291006320291970954493944652518583,159525291006320291970846389961409582264,159525291006320291970846354777037493433,170825270760486484625601011149507024058,159525291006320291528124409047078032571,159525291006365025029050275582823912636,170825270760486484625583122095323108547,170825270760486484625619150892342072520,3386981830708843721,227299897212533076282201291,28041753415712228660428,27156814204506832852173,22138362966560944575694,23319386932842583446735,3981454773641172178,10705561058706573599100040208122523820439164115,37782246789375407641812,37782246776188785284309,162185288787884531450609359355957368022,27745812740659015996631,37782823236932497724632,454574999821000794426856665,10705561064023729129643923728944687965342160094,137391859470163577882750782577808772649788038337759,13916971835067032616071523751652320113849029857,253896560878414829542331618,137391859470163577882750782577808502440410418664675,137391859470163577882681454306617453005683374839012,430395450176852902573921509,461828554846783757162075366,459410703171490512589706471,295012730393408147817813224,374779844185476006260036841,152339707363964456038323434,297419070489683290152424683,10705642755720571594755806967744951538288579821,33502674305455872431343,302267466461288337593029872,93546810350236493257802429180346961633827923711217,374785747035486605189797106,437649890538265012311774451,430396040454651061793346805,1257819624170995367112986547446,2476177502069603612317981758711,3783298312083885018863823181048,2357323171399789150555843482873,2139313937846648460768730404090,1267804149599607110458292786427,3545613821884706816270802408700,3585360887933835934052590146813,24341238808618049698204561414706430,19473312068218974782501638541890815,30830896833163349490908916144690432,10385802092843223898330745412343041,20284846084862131555655709886141698,718438041132234003114742009929281834896175051037103365,48213560794769497731186462391814088988793782115945994158757126,84414659633743162039783881108589171975,85080896363007257033593075514093851912,85080409565404791746280773473163498761,154873074428072942082504217645362664714,15879459168676624240752039236726390954944550156,1361269052039596652557357858184139780707597,18466639575789568931152323799840187464849380622,5575850609245694561698136528190170769770599695,159525291006322712625363763561709196602,268413410630692301842306368,870825558234433,60212190480347674465602,4139818997736120915357194605891,4199240119621819168552352568644,4278468282136083506145896518981,111410468166,4110093921418069976928071406920,4149729768505872310988493051210,116242306379,104433440076,855432395445581,105503970638,881820674512208,890616767534418,899412860556628,4611958729795687774,229723652404356467274700127,227305209496394193561867616,302259199851698025460028769,18595290918178687571298,418307077136165380696135011,137391859470163577882721072017160801221191215764837,461828554846748568495019366,459410555597559907776648552,413466503827186209398773098,4630221644776756587,274453317326148218807145837,942931636231104990250063342392126713972773929989592431,718438041132234002449884484400960200642223247167739249,5885444432955260953513972297550189258361351263911473468787,5885444432955260953513972459859038097596414324130874021236,1125514112779580053943220987206192186503984887026832758,769328625742516268511447386734322562387685420060005752,1007320221800286976379781236754343463114106,26505685355167073333985581810170461421308393796032310830353084398227477884,10142353739550932664294767337067903,430396040382586855653430657,84416119996945185902975598298391827843,27748485555254974164980728077276550,19473302124794956344898001755329930,295006827435302360934667659,33588878675795875973998756677375372,3525804364732721114722126157197,25237938252158797239694,19960268175372817058301346541950353,6032620890910095537296961143915564758252259580047866615187,87699956192910294029931287477717958898773564216731,295012140457883555179681181,1306831186195920761821110403517836396746147,2476165418419596213107202807212,10884070496044913795215747199318820020504384942,1992930153414579487374048997461026210469302,1306831183923775829402156016288446622356990,162182935661928166971648746858265335295]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 42840451553737373325084852502936879589346119384600944165822171767908101588922459393125007208896931220661770632491918388059492560280275280523546687273744892428340847492602296144561088837724505916575166739307252828347937606974972987952269188996186559901452294830216106730203874238412262323250526935435924670674858588544586119484701545149842575466848149290821949907558169917703876441527136349186489140950022800060444817362775347811197777200790511599094632500534107023383069814302305509213745273290938025890992900881024515891818744419049095755946181577836035595797692438746303707478412615602262567284747698516339272412869463398419006584372540517872332112411783461762892335815119027422672428031166626691112390349136215293047107986121353801542675332036756248465670664024912204616050127476173999067498824565248815417893301367514118633925445144092317912282079692041633546297586373522693526673171932021362484376130364034488715987626027137046785658775574768813380256294124175892763567152477481992950668843082598296743323086799966934581153871143884118974663420493628651825332983288722740658300854094285182752778363913927399915185305732462523232770923448819481095230597074149363171774470197572650271489212873886911037584316018550251061715693138389275963834816522856109974613676175658554331596983401059138211822804049286156503828853611591531165684291497174347776546593546790923495985198951900390632546438582051431975437400778569374927512427435604503874677900728687888353530515463999588963648802990499929762143098545523993964250219370423737451107769295043090605281563697247556186242871172663294508950100482177037654265931141216011147889804121603665990757271458087804207649361540907435647021151694118337377563328580935383233444105962918693782018013062935381984627031352643371183208547944717133026218697590757180953828440266490872740514362617842150289369588363508473129607045892138772958990618195560853437339174826060735664810879823001155802075717336281575400963425243914370830371015903506984769548230772896719021156590747399898616389367047656435762402208539427666610845019354557141865435703957270151308450539255651537631110311748369110297731215376610705900150061814233034568294687290059233529611471907639169311326401307419924319099027114421580105417484982651917818957144514142756070524249861176982784600174518761333481780686495106828083218331686396005437804302270405040558087281072168973350434550610182884216077646610900459224767049503471718343422905290279181972318971516026783826295183239947265869558877514029165923259196428359310931257093609442539409142880624000214731577375404765146113789165391897831499381404141141664726796408105120740124477260619435030245872157517447687132597591930078491037286387321550816149758407313079479808013861933858990096294757439927063840560834389132162523690516656498343339963749189905311616208987927876249982577190646896876656703969247481321696224351336418682288057925182542593532514994092085810105965447381486503121459121152467049493312175527772976660737098173859377611971421279510007026418634838687516535990960190858792847303763623266439458883981427724588747772390075869339900278958131252599851633083294933323987569102024711221342843412436732085528973114089729685876973359292650347740178843522604103383256427914403282920217699411749145393722453857137434090860974332)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [166173297293813483037523524167744804369,10385851593519833838892952197584526,9087519874057114703353447971772111,1109316390876112628083455907536,10385831804613682916967308915267297,33507749037381269220240975587792610,2377112075780634319443945477978,513827860319205930141112156,2535581698992746489152565303137,190000304446793110120162786462776050223941745714178674323814559991774236212077854012102509,309512756012533250499172206,4089547767405500272,309521022117588447667246961,48213560881585620534348718136125603926284550241896895485990784,139583755141444721993204817654631894151166434203524,10705561058706492469465261972071305569930991501,718440234856756976579574379216674249763236767368894355,9244731540544173827620664252565318610300505385694976169885,87699956192899658502183156136655481804507323455469,189996296862115630354502423109428505239752496669416195328024766725116170889957766648354815]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2400031460143807880233066245832534958579449681051554059511583661763106803859003178652983819605757284735434142728977981432468908632183059779191344723959293678476938362898887778126527497104550648106994856145864740276722008363067491874012350259564946461164825921214620650932780859539679514787321442512494619152521279185887581091553990271403336424700646744573855957218044929136172223398974841514798682949057415827569383662394084317266810720478044218928186130598867707583030073503052090002508794021532882509340764664220139779689264540025124185700198154991000568181233173104242589524669172935712998649140808221500504609254252690583288403990327286290871951911556649333237662389704433859256702973325829808980305842525836716188335553133839998395045627206063236033017110317873909139570500489047253159172490778393147221643553203381944714067239510654889019852197480175955901051229009818594874721037100695051886353421484869063033792661964682177420553163886608254552738591116992545009473040284757184167906637626870324426370901724659143048420151314374884013211946218717000331681924921738691669415084664185844375267501236037209981217479628228147406484927521942471456246030955713593306183010743688596959639023702291672283241328198041657905442075869445457920776338675042153767014112211780881912806355556075696593581164916147092006735937968664804468150604833198278012158830514506639043538878730518607914957378795879848502999835747910733792155768285497532084839590988442328919233943095962959129783128778836034228804708660715018500308236246848581629740866073395258433344836296708011528475965071912672988772904682929501149357075502540693100653612203597478406281148420469677300595120828282797558664027832919054806743942592042201428385262277248773104244192627277630068592067158223521216492600058975950206735361763060691639935961891786742409334772807478289801685101401656080037883765597594464051415388157092433575091543825608028387246116564555726131361399943421044200489145216652497471612873632101956212891572298087997051578692458568840367537982161867836338632295296810604712890603607488175227494800021003270619641600792124293251141858428356846092357272136313809460859531720647255108618365299000845246631720733892813749961921274604817499859886771646976365088142274380590728376888935180499963556433411315827539979974526269188028050214990059463776537616653858413431557099106732216027925302229869028808137529424455362767776833219306263486911686357309121972453809462574634612811796629823536355836101535992116536929482349468156729032516950653190536460519133912972287820316052685847823129955865682165798089106125331968272835919196550557888176871047519173081509565764433257185591669462882648272122164702433755722675906901085433357242852848540574505470041272147345744758388743741678250473028782148927161420004811347698538367097512771303649329120454956497599985660695523011886474011366827577390997639647188285216)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [5885444432955260948069454588955638655962213530792723634205,5567633829101538762036377370271906440979313304686291638935860655577308,1306831183923775829404221889495115506801125,14936045885374098846264159651328143327476907603545596472078851075225181631526973888999,287759176592580082392259048,287759174430843465161398761,1778766433726698823299192902884077087210873235967063565111961823348744859570559487]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 6817194982578800702663550027325302628724377166102296781337943405443654853657149312580750257561497154024597501821891341181103986832184291378266175357571556314621138130583674133488756176120752479957326325503291025110932992736951189823459111635251969278416573456728122054292549173707944439328660355760159940278155694105044449095715673714639886104416237835971121669864426339840734751463680059261717325943978103290388085502665057376783053082699683458035724129159784543458777067206372920969414809933493307368061974398913089445829284415492478707125040616322111304894196535028162869654463838632700311931442483608866643070140520709764243741335552657077072224770932547217108627959895027904925216936455723733009496513807667545290313826591195226630464039736921214583461092051921470690077591050578313227473499243574510068892266547056906378937789069915960658502335625505479118318755241272822821944827027770979594904871368386481420915178548100803916291411257684818804013235068185540027370203109346748843385770609674679742445545563055384376459781595477584701139594025710382168015194667691031204287375319744125412289146325656378556836503383068899251469854188097973482940694832229357721758979636695646201844459561088051249148690184922380621976015442690416108785919248782163630127985687572536134005676022161035828601114781032455713297858978625661508910780370800356439867268490597979823773140027809941367502824842500433038937396249028588814085563536780935819883742723118484373093183646536022339187048960003573548867735088655059682049720699335469126353658544168772930662463970146433703317657496982655796333984618649082740914730212346874170731529575879175619650911982736201526369185583733265075228085635550663110897200181911346849433985150608050605757769541819649093665314648458045816271807555112077612926791961606643979263985698953634370898571724650540333937837987038547232779728935193988909801971548575355208021445416705274631075869887644249069258849413012700697854918156630508794212841276483360597004853379752264030068509163474385941133710404124777289153621339960375785890260192534477710348964967386435214949835888567427407003015784753784468611348214004464421155606884284289298366592556784346672217958289786553427262666644263075582423923791625517107317974236311629525219591134642131283505311599303925313037267179529363229164314325627678141441178578912790481501063901122912431683122443848314614117660327600693400797076510217455444734919177777852323935307448464073269830358622113212510193489861292271861757709459182514346772700399651007548720540160786510833083557977030340483439715319051632656257925133990675372668675354487926847747263071760592232516580480117330892515061952464823131166513084920155402282785163546348058977521375799829994186757948929394677307839014763569554897795251822569560367712392060)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [87699956192899658502222795612290855713019270158944,10883907134586168014017104812346427728420821666,23193433597813030757986691374822758822819056557976035384842912475925009328923323489055,10705561058703571594509608864234360760477571896,2337458098494958820814740675388,9367753225661858550762114848996160905424212589966009457543,2416686261009979831313793178504,87699956192899658502222772635764253215756584377254,3525804363404447340667524602792,2476111011148984580268325755817,6032620892736749396822230811212270351282039247391563865002,718443888610850303836788738991770221990127432398429183]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 35920764284996564902762185853257573415150410360448879985967236429769128363730236412504040631551700948643683205407110038018375049747316594672633008557670919541971404185875145813204840765930684386389928087369630307067899598687139861685366486611340612213007574840115581773916587718069353930047587477072766214160925127471619440255808725366075065559485913118733697126646476025377956924902544964807714672116427767623007043321639187938116400099826815556242559995038583815219235991414041789631991630636069438998578970222820600956184600605087919385435024419769320802198243517425165913309681793896350130826087048512825344143508747764960356961417633948505272131743331225406457547724750785045257824291360731402298585220179433373511035185239749716665612234321293036965961806007159409677387916276769002546658623913830024171192998356500712593460720028082435470832170166690104048089059341347078531465775591617780447224342332785699700604027518544352263600891502507280827855880685037072684322717317067425288233057491436466651725561747563230011290762930283468654321535030737954608783247486324512417243227228145410975803287952442128183284271172700551460798107660404521584347921794115192588077867318526459085714697254768950848661818378692651004001407688510921121821640203484898609261748492999201830833676560069683860462820348363687101258690557793916552222623979619198428230765083863909323574529397373644609507650759477978137546729731858047452496092022820100401066108510379184036243844345623881050200110868059605693538413663299176025191672625111134618482032697803335616653150192450007771632351766940981145172771496590237491043332124720924943387959955145857870919669640638395601167380069916232223155553568738455372944793169714418360696019540355558425408854855397609186842986806486576893445738125600220997908185449314715564728629158064941282987254836932826913142461329343762331930142652880285720364700354112669911859205130603073242141348474863004666962911747967053966079447765583216360853318927043506169696213852959414074669172539041571154051089802657128165074536389300697839817805748877730291935510968589642267315126480563741894379726460170581952960921076362845460212030199388682623760410570469346442972587190558718692766643268733629447645561815825529906542560452052544698518868515375383614565506177654227442794428589732957574468673526996225926073117225588028023058651271010538136779440238985273790174842926112480756248989436401766146692236695727980700737899976125963146809255007753201201672750721103656654221296535045483997358826512705499340746125836439280650348636953548034988436252615456506167960726273911234055515508455316943544938659805470840973122651450663346306826565558598110306252764634455479503769182412520280148349416322029697665524652031855480323253893686594096230282553759717542750960074450837)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [33502782352260217527342,158197279955145441726375766886829677617,1306831183923775829407911238309857417125033,1306841820425535233221128123317175039450288,9367361123772128643433522340476779379585230664491308375218,2436561009454392650077930544311,2436561009454392509322188577976,718438041132234003114985101701434951303508630770081007,10705561058703571594481804013159140647179804010,1236316769308436282066324239708411671928020486096412015,394965490349630531435934976109951298713381492541938666416284425631,33588878675793662202545141379063201,25232525919089173987878873849224610,5442024348684184131765652776895278862872403363,588079048767788022122385842673391271828900,10705648192925010678720303045927457092856077806,509825538853130639081771512685837230425521904727793508674896746266933725039265768395409208580225125338815971971554815]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 74670724811157107211128457137370498869355318132558737927559239710072426528025313625719928707269503994988847036547800566104588494258217305084349379610925123899147330386944316233449217600392213752122749910539596661135141418841176257518941059365700490482900448347194828736840904787381113365610376765751469781300744133050428423919857796904089204708220629987799375494231415864983175652782462492591636507540292379050593140900652848680666750122726599828650715861723609124595763369118269284611783227334163089842913460676744210306955389187621877851000763398334541875014600733776888145165346890980448515948536649580383409053844359584161998397476241627375016082227969218330778358985564548363228124538045694308553726744429731992073256426936770818110316247481514940049083883278915020864083641729817776256609825528247052005027963180000539519854206291672218675537735327460538647865384888250533718823147079201368773060753794653414400355358972631727934067461562661601274755741014821627469053775089144629798406564743194551549638674505302629658041688112080501811336313251717855086645615936565250661066830167657747880652126509565736719016187363989376266293822381986473931912684709733904998207416529074639459516836136433978193509544273401655974046152055806192058587220710973520014501689851686126087301555849683488345320501893699902328978335273760623708757374606124097735976982061757075008095339546972042596043259684793653901009729447602159567643293816044494184179442460519171153439623281677305080390051668281346097981536160883363582717093642689545665086962458493174840125041964429426389844417967095609414166072331365291502044346713456248512846550181247653679432314791901591794969677438267275640051525495184582155618965207523151052051618006422168595344712822281458746908627807866943743053376153541444233638105147976404208019348889835799117990123141104452534052122513183217774184533937412497994205229684438415333875148754243317383469840933588971097615333445508513905023876895752081997996108702709964936153178241751427273844131366967082138178776848542997205477011964809658893782977229751085381726498382893177713790468244609091026486291964796103301184801004879330366035254057386825742256334661351536039004304597245487414060478731400317242821745903906239801464048730265493182511182848566496035709938738379846216914676749946388617987063541762526053139224933265008846952970426809282911513047129245128280844435444880522596171018984039505912066406448321230328024573874003925156205077391624813330618923443836724992425707425450510798080427985450387937314856135094888900330319929981377336293721584099014831610410353173074452450400210939625669999687579082626174105182749278747006280095203176278993892174760173879976538240739187671661214070532379737547692667298923068393007663238631877498687109899541739187659482511822121727964318872121012705627995286105769)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [5885444432955260839165800350720775003353041689033155960420,2535598632219443346883050495589,309512755958450453491375824,159525291006320291674509400337059569377,1306831183923775745981699454158379299004136,696981374102832885623539588053488385711849,394965490030751725414057927656725437503623192164305131916237889269,285324204141051810653036372,10705561058703571604413129178517400760647311322,19472757356220286149391830022938590,163514516238900872653389720038103375839,15178923971921636668982119137389512878881491134459366885303994588814465493348700282871,231611347037761819598967256036303317998379954922474969724780756787450238033919]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 20480011603202180516146455278935429527650467428073540582981044218947415030613489136734034477822261276907023573285705605811340983782001745049289050677397359658916098103463129924751810669004805688083746751443186741490747920292767894112250863913888234258581058573069588690759085719624423419880142954353254697352222903623596100107468382661736100422732489421607611467209505884393982411315110238089189260711308305701585245040364498091732422970153478036798342454351262473159768579848621010655118911570156172911193264520905664113387494814847392842696387712619101589057370808766774992079316392358336583680935005272053713028957287559488772177712976709365957740116876146746122513260629808361548736247254724877793441786739292851658484411671447077953440002018403395248563052815160446764907171416875389900633413084080746193096964744372718318751654096767859116426859503348254237142481921460020476841803677809582834032868029000806802967297989034497425650426365558173233610409474507034117140173689801641159118415080320540138057984334610270531210910542044137681955044869543892813502559459562466503527881232136716111546375175894832946756710538604708376815292935964679418659732693330011102141451045738210468344414929244344727497573316906226688806770716122848925616319120413170722478121845132082778386565335152371698630068421498842030750005733514446850582173325079845388336021738575921729324771032581583285671017324331923527612706833765414138244166905746228225296768180800519884953295133823338223863623927452823438495277572671519911171016248531198917203092337362829845117449713444527962223778815158992210552056895400303362015910378375924672702383114476832453059044758249759322151611088336985595503108931140111333352041140840776750742813293345068163646761089170964468018238793350121061946110709536309154260528525578002600227532608039762337565515123569638978368789561642702365059379244189867447180551921713029181408153402575500973955906253420266113564207679738491999969274952137396317955673396830063681491300298246031866445639360402040410210432110822921554405370264346350315399139098399814274177544979811584007369731916067641832398707506097682250702645068151299888215098468520643807825598910223984861409420427571238513629644388121741958332707246196624166009547587040433660860906132209317413529898319599258415079036335325452459081589966666365219539288819242247303847375937757032175935661576244102636732868555440324310266360505753457411798988638770546938427678761770051604035496693056745294068804945767112559444904916587288104871478988004356641823488176840481595570408380958266543590638875875480528501782185165514132060734049416462132677363702346824454453038026538616563453536880194204538102047457955624535346297896255910414653402556468431122897467416407635007145777228002379303085)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [4305931671859748946,6032620893102348004193650268592522446396046681212162302064,93547256501287973568426744698444502541432857190575,20771663611648464424212892707152140,159525291006320281049130753092643348939,11419288372831602824265462633889081710791778772,83086161834400034854338091946545177045,766339124990838669315132818551968942197163072078897663]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 32496792531334651411282777443260664767628593303895825000314476774398483155450166417096580550725708175996640326636009205355735355563743494070879771922590674264398942094269651772281339736187703524168532917044027621066548564969391736576072371398389947577849923649079524043613931897048099053057837545972296237222708411183019796703412758335899960151448368987291136439467902302505035048945960657684621865319911851614453597324634405729842928864409276744294043957283245610975744428521822413626520825547968598659082878336412769452810400901556470681051976550355288977369546661233512134001805688233877586051381765264153432039023589635291073311832878177948946379803008240544647568490192593251331555695713369270047086104749071001565084179017273481171666479899977483356700388915824194905534527173551472735111181348154121489417660981716966974408900431256346145660026238799934594530520934464745083504792264062920184380552010887069530264336821046304602273761658602914304114441561334118525247073021534838247766728600282903264536164750602990325524833594469390381929034701457898550461060514164938960263439145027382027833509402602327660203707569000707634836014192234015583082352513249227359270154141192431133320443046645506713100028125763055793566089312056447023910221197596928071968088785274277145050925572644402162020311933044827017172310215960152834318218804767930720377472600052629062208939444253009968699789716950009560293910572344227407572992914563763359973141608941960923790126363240109168098741568727818736654917188303213845943502694355071036854559366246945288737295982730432057901751171731046067799076088443104142767596084814846534100310423879067833123557406440202796207536844072714135844315536901223042527546420110196689807059218795218660371735692992516656045616811993520262251586163998255031707015304559836576757550364137085149255038955367054133720130908601264877211709080761760270996227769263473786818980352473792466292174958288877117892429863497303511286620096651231589673639909251604994571948499172056006932800213867283442752952015959659303627493378818779145466099383920204438502371831259214001654132743168216499587425627017527528405130716810670380957579114070762792808856581588395661853788860288167570311650660172459244897911332577480853090370593140752805378962045829844403391976874344108635395804026490822757096881352066017905652698927151407173163449710716432768522431072213785098349339065139186611376954073686162565189328191556836713765800891530835724195838390080745935166074663762443027037739277098273864651440671946525146246171958797104062014575619620279461203292729519206856163097316003306144786422842286827312342583464026383549953637745534905851067203533424459784250667583325906981383235834732652366411754635649580168571122783391584360377423985513755508592)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [35422054438827807990454,2436561009454086264556117320375,2436561009452933263878083338936,159525291006320291379361495157706744651,2535603468217941781359764333390,159525291006320281491906671649387078639,4246586565566256519382910993747109962247719835020068578636450564563967]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 682632381582700881057983491683226489196311267062817255324445144283405802682371249077886924677390090197039029776010503044087061168895656598584310595862394585825502542256120283733350263628991779700168372213498021877209853947292607046572532322340923714923596737576021615487613835725081738567697065022408736475239917410568643729379616888469414369767055286267328453662556078454364218672228597443006471752156644940593189687404435887549950538267667139798665547083995781893694019688608332063534002016322218430692857627998253998882740732571892436869609166247205517062879219333636419596857350420196582386993071076599317513827511694153375615031480021820082496032264984474741949363396423667811961928512147065592631227748100374662039515520271143474788235628518540645337488437775717627928961325602295750302301335229565219505302616033029171554185629753502538642676007289894361076433414871231836666284987269204782444191510672145193643145929246847971088938671408249213612452512243670758340995827910484242691200794961803864542181969338083956768919438145315248425163181344742576138157672319031362290256871269060691589457774207937842833358538616184566251868962498653416659993239641137285647423041021181867064217742852147369596334385198550146805570979157506953191023684384935994660255027861241427739886371959066233469973878191105719602717244829217642514639419458880155673108119318298306929138146020595074085556830113756341667841398296007860380172674270343315701834317743045428355514860643007300000763534894789442805622634193415447290195910020444548300708540124841722086761938321505734278227883676580800529288123423776458020750323986553845716644834927656888259691148579617970042121326365632171893504245577923025486137086469749193570177927541579445572165617404128049376318732040555871489683640936909607014520178863186063362370065672376193990263791723364243671729339982176572279634460975350727428626429836691498819952566810126753151674246849153730408772543183988279810030896522509879057399349785992757683669170292082367871863432378426006951404924643140319605461591890383882090473804337032947759298696188797244370494839606356336514250298142260574156054587001788188449658030174508248984749696351667165240844757605557963372903715483615044390414734051436879231587698002198953172477029801381107690000928661458189905097812133381203717970370521551304836951364793617957365553788728480943777554419696709776873388875524686878694938241141131324415593782785428799812623799865625620867867679349411481104672184518449856827286381343567052737471293647493648544495252914341446619686249825972979378181104341606486924136477530568240409103543568235333184084378350399877256028166739213102991982437510659876798058603165282475713015659990197031600601883700547555558725093748063233097527816500192906857469918027588046677826815026679746050518882920465925974)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1393960089424006703988212820843334628336726,19473302124794956182755218077672590,309521316022363785593578642,33507709420880832193175630598726803,18421618854857437338250743477317683848527144086,296214868243410661265007768,290176583618433142689686684,3545749223199817133236352672925,1125514112779580030015251021964581136030045849690891422,19960129472884021357195053181330686,231610684160008957514926345914993633548853657768701232504056880870771548644687,2535598623954257175536199165264,766335471103000782498738999451876418876244405668177326,30830530399284500837751446056658351,5885489346365334004979554800655440308332252576337877689824,6277820177448414567475997401893161234959306884884661691894,178057261809089212907874872269504248268337835413686049952174160912725619577034866053506559]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 256950744530783021761206209520805432685034007909889695547608958074159578956603002921930300013631897541878308696034427673552350142122509157660830876524109167968601045464729085179776337852680057086678640200138881402320839830700842648540746035752370336192484754693666143238518871807968862098606129521515629786892821629999174541744345558723648840714140200155004234857762132645148376047755676505534551273263859220873270604616643424010113359258241246391493159325481458712621411436705112246838097076221473948060314218715637344855074132769285184368459698901908865981212050087470306345500221339917899258330115808509514198269090252676377736458199567847200778487603440262601679056932612606078113957633872657496815526969281225958023445829114939549875948308549245505563231174896554875670397965709779096859633828012823588903925006945905368207714128849268376091317749788869785152199663381988701139914876858423373592541630765421909268622551641302957706788409197452426018644822780612484114428483992509448364066855010150075838904763456638189292173382522559610131052587549821025911891375985897911681738214308130323854061991927753884839003260202894515884792688239449610743888662952198213463936085227857243325547236935566857032080402383571199522629811518098812616180696047633014266910249955217570361903219908017053078413039221485305286075305749614408526069787786479791619563394837430734332713878475728634877711453455899130668731238501644311307014945403401903196317858515415560737568694620154829804743466309691384700428175801464755329336370783223991124444988906897903737031667743233943476871211714893296427839704609610028696803840406502514046433636034264583673390329162792102908623971677644352886344550388973356801170483309761438150430598080874533610659701069418358439309385422123028834977544501251285068685876725644592735559071232826721419485163228767379721245516257646254151997162867045725806095229666417398238566828107785376725322685480114915880088608545688190620883221645748937415027419328976016045798061739948539413327281869769166913657699247136584968737369026272424153810934625713591555308027597063203751800050835689282518683579992381461678262736284017282182888238114565391973048964077768923303186943240107223482438324623737193113042058424445399437624875568286960533701403269750987568039756629264887467208752135278554526390643201777303188643291626722176045887253073559593911842753010875988162855174097473957206470443175077131211084563451850331508203904268785875838648655228302845347633350116599135558416347154491723243485550885735933565480245286464127994398897688676201055116117642116430082559497857663035934735538995222802429753263874029799564010712700955224199430587730869665453828998189962995201462839043725339470537600173259032030779144337961211291266134126809817707322886674132930328966910862987902111081807593132885)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1393956100199170266637509309473867978008088,227304325205798085088405069,138853361107494480800954472246228406185555781379665,718438041132234001785513875476945313660455501521905289,10705620970335657003635973159721585657659680432,7356697040044877370423902275423915774055560855253425219251,295012139304887271432152808,27586265888879650125062696856086250,2307781378915409260107904345852,19473302124794957425898251766097665,2476169039884086272687149573891,1140479889545848475897819053471175146479075179832960773,2535598632218290350599304931078,297431763290788651957249802,3763604910925408868345191491339,170825270760486484625619159688435099405,159525291006320281344332719056220907278,159525291006320281344278651671436650255,159525291006320291970954502740745545488,159525291006320291379469581549837379345,159525291006320280606354854327108921106,159525291006320280606066593161141872403,159525291006320280606354858726229174036,159525291006320291674653530921251006229,159525291006320282229848492189122717462,159525291006320282229848498791829628695,159525291006320291674653522125157984024,159525291006320291379469596944879216409,159525291006320281934700587013527987994,159525291006320287247236737666307122971,116930836547530937027899123584892465089729434380060,116930836547530937027899121166450457983722248365853,116930836547530937027899123584892465089733729347358,116930836547530937027899123584302097212980597778207,1328621885750350125177118796972683477018400,16949873182067197363396553799279726934472156961,5885444432955260953517960143370965835049370370804494001954,957897412997373447432610831028214788366578743063242531,35341120482266584971585848815942379541390633856258523826942901801433261860,13827768854272910123533186467614837902003726117,113277082454203679732380000728494614985673821349670,3842701296540315992504983021352,1306831183923775829407173945014261361043348,227299897194388935400515477,138853361107494480800954466197023650891000141735835,87700446988989702173775964423394999151304838506459,138853361107494480800954466197023650891000141735903,89893234766338596337395507581948372990943933786082,159525291006320290641545782004875683812,8010900753389266542028090087290558184720908317107731730636248218712535091718362347218875758569471]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 313489024194337840377546202047809932865155561665851146011551733499070629992291491798805114001129709951686787990549050802761210968306567521812819555820268949111170561838786988228850014351075269914131260112394277059295883532885880850895519831086213978423714487773372577061565986194668283579115550455528875510761319420776273079322134200706512707394140835438826380712354124961746672996263039538590075540853501874134608469151366259306733260565886835371315587683476909286340499120596332973288691729231424215562357098033552837591368978646102493411840650319136151345431511130224851808487172985790774146488097132748061259878645939169548658952611510768527438175044695705355397797599175393955810483945954140017932406498954402936783177796777768708310249592713470370796269012158965245722018890566011942805196402719020396445147111820205418936317411529012197967548540120957319337743969715347671253691407567575651676520796889789585656049649432173571944544456579352382545629064415785072763284842237515386455269729002419045008708047891522863324547120601032723934287473436062547626774542804280688868373232628233373268058727618958065227085023184170589903399625455130654820301736293998458551076780995992018985921591493883679191917100156508996153129472130873258704135756543636239973560657022001775680744825899563074157502688297292595998650645165100163628474241305620088483322125821578501223118270957990726905458155295770547157169936038162109901521041025818463362221931415703426690040464657481832461306001226838487101187209042991537110839568858151574129462207443536596658013813493130289791138543917608082196689115290446332359838730028816637858139574171524679334521122407962957526526943857417150473838275719050260045360112637957871450325680119667041111457437694706579549819626252411916186484869540631306618692880890149894542302591008537044113678577933733602966420535014707995257406982258530015303271234798056697055252564201409450700509653541963031218739199741383551424346078095447281774762840526807074071989754265605957775922073043267414097481198444594222337077315657455469591609808643790616996867523666450926004700541426654086784414505545268871122179195171575636269465252669558155013859305797966481884180163874302418936289189933327471449073263554951858992058469156396547901506148206764657108731204043204699050461544950755376904973860883293102004656169836885302806552691308476567615747878368980693990191937271314742293496805478989194926517323147117041618721232939677510188759886686801161339665463127236661387427999404110779793062358569991395097923431706325504112844619466261527579882003836925466365926368579975497787193876970292495362399220979079936991978178225160018260361952589089533067014317275856198196078488194997781957880934833320268705871446882576391524562465516764819473813598727779761539517882005557220992019250737673145616177602195404577655664202413006485902292565464985780540637998605260121909166758708260816157638929804658858530206680417877419864714099490198639386077494786429460474476019125337199872523407059527384358178026891357972884079964629501)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2377112075780634442589247793501,289514901646123463250462132369802936193739666474382177152820661842728136239462,33507709420880832283247623146137959,82964454355043800877272406722671876970210558271544995055823213,10705561060036044983806254861030818776806746483,159525291006320291970936341007677942135,1235983990520648123642977720278399594195324,11419288372831602824294486594071282447203330435,50222699327526401371639832681028722457789302943979692589083024,18595867383332258736531,469079748112831542053759380,89162305438243782880301471763465666252545169713558,309521906696472113339328920,5885492339520910445816394046488282857511157442543533058457,83365796523304843863159868630898459451926233036440965238122922,48213560794769497731170091615274425292571406158858711502580140,560002904702478058251173192300330486769532459817224277886055499484672410150922568121672079646448390334936,27610220944456989783310542956001075144365781065895379831681241196513880575]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1582147273888898054151780281135393624709372713130644604513197103424597182044324571134819952653677252266883462939032382892692600478581293730973958146584194704442806502194804530843082495827776423753617877658709165146070632806245694775740942461059963841564459666652078724781369015968088581804294202467154483259561543233916701291102066102658333013950077049236330592902711967830640453403571566806109432070613982766300585850820227453981136948646401033785488218789558831711855380100751573491547331091864809776551292754485995082055813603089833054304680242990554025005008655772850857052470683708705200610335257092547638650793234737870841550554415265753121719318171496404050689927086528260377294101440450884776381456716041308331926936350132264175003643562159373932366713758293829614340306505595863877202164390736413584227499354587315276331101141652509518054878855318982282379433841602897759744176772941852450570604949571501030479849509289487214788344053872356990449661205548994386796025496386784191428214027559781623464406761627561823611679824673951536967051566236492800947605544053014244347280161586940916843171880855011926014181577244758199285651383720036785696992296223807983581058839378443721468401231489159402568647890305833142012506836167737959120175377682041245064432824664095994917078146432814865906551575174598369725513514135506955976055290044324546596322047920808142691624310595274087443359716747967844653829245143324091610528743414214984349297938163918246521889416578511629645245975763485636550006682429346500719669078130098558591903811294461529984926325946017615887831695372002990166438163502299812600882738511462834950665612785200618242986448288636052530681861127796253943070852123219809201768516300737458916064877834790546797035175408121037420344340585887027155004589314919362535678525868131471255925363285289328377257138256895352026795431041744980174233367364630410686933948541607842293873072049964619319300095529339366325573238717877765207438965340599632301454786499383105973805903824378567443962176289887590958362718209005913324169164447941150739906412346256298398575085237838555937446576185694775507885794923616326497723476639401465456909288959757780755998015491906058178400012797910888345444788084325323661065234821326038988204207979634489208640906171825683752708277941639175295406250190775272658388274807833434631067870908257460360228768812845663780216679027567628404852592620420113983858961058434785154375353771591899204301468896831251575524989879369428692555205371106221328407896403304695077241759823384716858739257263862143036635643163214002524454827751712491419754107138904694152838246842743614400504537612717899914888322757358362210075850520169928041847184507608390283485479265643758607899266951556838443115643578218052471909298340610356803323233392515822659511218434617003201114828887162869064868510962982869179300227065385549481149944784516662160327449)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [9220229577766043972320888660548704133815025886679761054378,159525291006320291232327981123337349973,295005645690614989957917527,3801486740740238192,4314078584306630238904698015895044254449001216973954406877239762938740,10705561058703571584604886265590162379263339448,5885444432955260942626930560461905547618703916044762639308,10705561058703571584604884346606292986974071759,41634569521135012683935052647671835996584106579738958382039832137999215615]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 16038187810029952976447267968962374216671380381535804739711963997975482441632973430911643044252233514788744286548795783049031342344435533762275742850408521718879256288539255657127000006151746057611047287643215010060290128172802711529698663611153022706609792891152354917254741682331262063727387377225960503837718222362863420883572824120697068199434792638910234411748170864527976006525982960834096361158898117669445875742811077999303058162918458983657885348361359392102284352368070798924594572985175523880538455577618135488202361569648396576932355119285768280142909753442446530686520016632285933403688940009187171155555626975682519368881180398508179515666988291100384064717665973739701829278954885138944723028159205825697022900949155981486863380828101201360188569293792707462666865080182371754264790163419359553121543871743882118034810823929602595796084292765910632089044800453112729547083227130560631374180911202409898620084377750974915494980591862476382784524645787080811539299555258042726429108146989719090409547394265312858646326531318429046766017129982931306338464796844685190068023922596775564338388454215458389092337598169926771826347911034850250320980547415322988950987852699284619350305344862689130073044483902475494360724842671805318915869379898987940185939916657744594448912970252905089476642604263395839456703074600259918930302473839862061028968232678542163135679564893984916622414566315450336537051448194694468590688622873261726558232865494443522424859452404212342522220616225924823121603119696522781096824425823418753223069882792638726603042602223986514327724531739054738163558747665315785562584171680394505281748503864873836724566320498151754431168516078184184303948119413524930750910108099997320134294911445739187862565967650245579796750999025394693348230025044226562286676107665044763276026925776934236785624758233804809272384456315977070743979739471405966749805229493841053814700056289298691003258023590482228000441611098403349539647554183468984629705859656140859066817734303104226077309818599671488982956619427482366127918697244927312614567590903601492623151786598383784515864687345767894217669308422019301043522291425105563997853766863204869971574192024870100288255617167136766453809096026174362786194448559696349492072707230838276844750259073840389876271009566736396375054175941820048547065393870391235274230373967032187354873432172330453109791634900480198587968758691126271001954303767026221710391992869049392014240916879267274434176438669717213316330486926761097714539225944942620522606006085762165965190260548739884576265739873470693156381809180869621659713265830506114438772040849508105499599433768861633535215144290100668924333467306089240823781892177775982710062412537800319314820473015057993939436941383898211112275364560204633858752899511909)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [19473302124794957425821285952155044,91354557894240135959314908140254228328115344403879,48213560794769497731219132157656492434000611883059755908754858,2069076316170312178148845089078050485595574,1306831183923775782253901405314325117038012,227302258882020331127336381,159525291006320285772091735305310072311,1236264515719108021053177470373228687170984251673701887]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 72601458289469632023055489964960942692394264998075719480826367854675462510127775973887881440398560409492489464648861375509708721927798511266169350375860034129034339898829700657627526095838297125793626975843737365392831514385661608163499835761312705054581490407942611709189454781447419899304497686428657113967311620325603938848917017887985797109029408432041969345460362915728025652414205575232598416654695459437779205265565301863016452043196430755005813368575980573644426656394605909918853505814936659106907344612596778452860352723085143275368172082182665175755243858315211794402877399608825822947433076699663050703128661402201819153231864807367672605569671139920645077531049558890736433542773285663525176892766341396909142278558681585904877068453494797644999138238585058763490549458163554649583202169931123865228904020290765403406905643309659656775219624961614417483777441190421017246950067548117310891884266614807268312972724512808579028183754704451974014681360743324188661152715180565907044066910669184751568910992236259480453240268438599763940519849463828939593779667452362882246581745174306258566354657661569901926673792601443067385040735872531931855778192603083612258842413099729280055339150250560066557553675700179534732620149506947123978657052184887951547299457766184443954795797449207440176594461244988277495759655241976990941181190711997952194979607183021882207064911984082490855669059054024781181954379012552948240397293033626093206543319379999078759557105063379837124426154381357986356812065658873148721610487908837473162602122560623536545524210507287402550964962132002321130922209536729793695809918201206155139026047028817682719870590922474394297896571948055428676579703771354081952255775560896811931091546176589458912199450238432291265709036951139166882715328737121570578842526078369903240911129651813063911203677736932970872212818138859832904505009421825872187194127472909498066307760309876921146745992509637898607951980759078020291766636573680355165725810606946902012031642767402019397297283718263416686979769572039403401453002261907521227841224587011226949871150364892030495865128556158026515275767510814910604972071970129243441468639930708474739959602935531704167259177572027276116523093103666864306309603114125489041482139321616248738340656474076771058019674664617589338057478790183929537713476346025678759968497120642437500718229130882100752691930049050244338418152202519616115696483505330653111569241808208047590419929133901763764441396369226092598361657064000858244850625257576311911003572737451588367411386685863061753595944496106459440504493202993883253351743892787902995805034148810670858139970633272123270653739721544904297872079072295267529860006733005971663362797455447522992364441866782739369455219786973171354434734279261101915544489135769953457041)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2377112075780634365623433850674,718438041132234002449965168382169590406628104056237877,2377112075780634451385340817206,18595867383332259262266,2377112075780634435992178028348,2377112075780634462380457094974,2069076316170312178146041472213620831973186,2047298244687372116481433207620662582898501,10705561058703571584583125895966921665241050951,19473302124799385365113455088922454,19473302124797319041348911374430041,626985449900174271558774428663910557065703420335827247926474501996,19473302124794956993403150735929241,19473302124794956236798413337685996,112436890220520767390248941,10705561058706005691637189526424495959044812798,89162305438262395804602034967284012791725470674943]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 952244660262948997931160132960114518956543298664677152763187809334247226763694818141461237348337816917734217997398931224131380467279771462877979462866505413409999686071855409347443636929580874118954557516042369462130548745466280140185099076699425402019063671434925807284776532714648845685241768386116792178790665071208014117165225283273725600867833191604309381548012689118679383846009822083315277789617482658856219072690482815832574178224862104631350993199496402565521854640081409303354880336293356687619236705966605381847845768321379342445235272927525439049286416701923863034462639003829934325329817944538718254632902243679923599871950493053068865636179553386394566492465422102448987037657125103821129376006376999876262816851504088754107561404490298375740290452939889684775704622934435924634566315076667633818664814952574103063510111611274671543428402461135043289045036229930027958883765938511949223661917512347433357109565805845225006142919293588160814906845353485221844791286140301708730057509770178395063061829951243375314720652359342865721345506512589451588637320150234189123525131714889873018079097814925353837328626528003482732532399966535495450337456943637001520637860994365302236760182424075960342219811389361311465801408434061564335160962400599906146844372985890184370031477264618641807890015866439599927177899781789166227253919735994167114180555260616218228255814843305640817472565675211114979894026285520458579126564524702155851111332780910097949551689783353538784938776453715528910284622660832281241376102645186797126682750072945383160176259319631468380157781369055840513910171482571427817023712911672898282477306712109958140311870863930980259812847820594186245839077356750324508215922798834291708334263427844182006267570298606246663870452181458273798220092755370124562280816505712186290544972882731819561192733436178936402484634177880520031040246483214954002945317666725558004748643842032379845781298906223364724035982106772505642686541696790316273397717951400120545928641770503415367596457753051682900633191657406140274385025320914599412673209046450558385341576202154759388002995029623532084145660688987688172560820999819757072596761091425966824585919509514103686075081523231970152990120096204665810029580576765653113710118527923293125396473595630481057503332905940942118910693843664941680018611551340194044663781855459016822631435812299411034554851851956788907363812581344894730074733020382955841907290888088655088292690972144762640228123012461872162791861331340778976699286893756169832130456103290705702088220899737001096816254017533419534393661503838383760574790754699263125484695302115924832317254630690476939314917393426054457551087335581077050549780558404576365582602298565181415328332888885844559553366379744427375165715981024364789762538487487884566654039956530633449553112241086178540583376729239635255493501)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [290174813938065709600764206]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 303 s48 28672 (Replay.Compact.unpack 303 28672 7729099958897756117676364460176403890217634680535275178915722848008547082025334792147621630258829116748981339299650437478179060286043320302532991674478421736502766167361560162288229838206834021753873891224296325739387269248249014101261397827437293555818971625952750706693808490757290879763996736665363779185161488493797884472357515818198404394425697925926570926382834210017581206401813176225080792442282921729957393146894008610889527268018582087534922711822577007400368683375834971158221734038882003810336391117004812000548123840269687718904120792919819229288973776292294339933193654439126391839368961625220261180567366973104056701103023907463165827687665676883630791152040901589510282081461241435969807180396547293147036380814968877933593938275891961764315314937729579533710703664543407885831060330740704259839120013605266477749286654317067154910464508312466092722970521775607030951877638060848901722602054499729654433816844467652997819340833812552786225530542187114049202000896447531297100746665933603811313336607290368610919275285914454182493756098936899797419380243000498224274483623613704009175407077958484990125042545560180026276871851375800362146276409336780350084002595104980742605797679652960133977036753932545227990463140099266153116563290974083014172430174527283677237365727278328638480334462518938006574451564415194243480920317959222832974274589295202225946682194609356426375868352236263177572475260033576870255788606434119069693170460946857755257355676380771568207932646697092825234321984493525090846108826971052258176104278950081048176851054888890275538209554606927241713496814617185575140400104906193483974002184183959129223931696473972001318584631156273327445881416630301947672)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1766850434771718115732130296144164056194647022262394274457259002237550592 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 28974
  rw [show get s49 28974 = 1766850434771718115732130296144164056194647022262394274457259002237550592 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have bit5 : assign z 110 = true := by
    have eq : assign z 110 = true ↔ Seen z 45 1 := cell (x:=45) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (1766850434771718115732130296144164056194647022262394274457259002237550592 : Nat).testBit i → i=28 ∨ i=52 ∨ i=148 ∨ i=188 ∨ i=221 ∨ i=240 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1766850434771718115732130296144164056194647022262394274457259002237550592 : Nat) < 2^k := lt_of_lt_of_le (show (1766850434771718115732130296144164056194647022262394274457259002237550592 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1766850434771718115732130296144164056194647022262394274457259002237550592 : Nat).testBit i.val → i.val=28 ∨ i.val=52 ∨ i.val=148 ∨ i.val=188 ∨ i.val=221 ∨ i.val=240 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
