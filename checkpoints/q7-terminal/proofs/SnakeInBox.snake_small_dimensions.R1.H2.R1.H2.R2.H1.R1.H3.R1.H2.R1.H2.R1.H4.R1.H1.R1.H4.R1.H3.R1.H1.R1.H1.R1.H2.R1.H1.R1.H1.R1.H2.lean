import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,52349276164,43759800325,52349734918,52350259207,28589718409225,46181904453642,81366276542475,151735020720140,151736094461965,81369497767950,151738241945615,310099059052560,327691245096977,327692318838802,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,46981419033,249064399554955874580762650,59379802542107,182526178594844,332092513292317,340888606314526,393665164447775,464033908625440,340889143185441,393665701318690,354085430464547,354085430333476,420056665133093,490425409310758,349686310080551,420056128131112,490424872308777,420056128000042,490424872177707,490433462374444,85771840229421,94567933251630,94568470122543,367281180872752,376077273894961,393669459939378,499222576205875,376077810765876,393669996810293,499223113076790,389274098044983,389274097913912,420060960624697,525614076891194,384874977660987,420060423622716,525613539889213,420060423491646,525613539758143,525617834987584,182537454456897,217721826545730,437658516033603,446454609055812,446455145926725,464047331971142,464048405712967,499232777801800,60404568137,494840100851786,494839563849803,494839562014796,565209381769293,565209379934286,31947657295,33021399120,31410196561,31409672274,31408623699,33021464660,31947067477,31946543190,31945494615,33020809304,33020285017,33019236442,26577834075,26576785500,22281818205,3664450022650534889795930886238,66311589983,67385331808,65774129249,65773604962,65772556387,67385397348,66311000165,66310475878,66309427303,67384741992,67384217705,67383169130,60941766763,60940718188,56645750893,302267762492004626020765806,274910391472239,266113224183920,266113223659633,266113222611058,274909317206131,274909316681844,274909315633269,257312835670134,257312834621559,257308539654264,556419732115577,547622564827258,547622564302971,547622563254396,556418657849469,556418657325182,556418656276607,538822176313472,538822175264897,538817880297602,279308438048899,266113761120388,266113760596101,266113759547526,279307900653703,279307900129416,279307899080841,261711419117706,261711418069131,261707123101836,560817778692237,547623101763726,547623101239439,547623100190864,560817241297041,560817240772754,560817239724179,543220759761044,543220758712469,543216463745174,279309511921815,274910926442648,279308972953753,560818852565146,556420268658843,556420268134556,556420267085981,560818315169950,560818314645663,560818313597088,552017926656161,552017925607586,552013630640291,3723878398533908730531425292452,3723878398533908728332402036901,19797899945310675616858589046214825,1125520325589091331218215216968954785251485132386996409,295012731618624758158037180,2416744297419810179582448144575,372375571151522777557373124,24989077518643758166367118157287621,2416735833167915194939288621254,3367464101452977980398979584200,33798524809561835737295,2525695103050705262469591109847,2436495720376259463441191571672,37635789718500081963243,33797930334414243959023,295011993694757048844161266,20528215258356764188438848204869878,560802207338748,3723878398533872701722058199294,110876004607,3535704258564855341206421967105,135204780247999487831008955497707008274907452805379,19797553283410212199752756032049417,162181556497696458340464649410822934797,191337842970894,51629088932200219604326379960649817512059407296628563962990947,3367464101453068113964715118950,305890850151293329282339176,2476144861367694263810946142576,560802207469942,37339525026180752970112,309521760167618547120083331,302259497341767517918794117,309522645683402679970107782,309521760167585557207355784,38075268793209763008906,3495149591802810764,38960820573146229903758,38960820608334628688272,3675280381415920018,593748628017558,46712951194,336089347386791491111817627,26861305980577678692764,31583672463447323906461,31584104822205691007390,340930363831959589640278431,27451601799733551108512,32173968282603196322209,32174472685761461817762,32174472690159508328867,33059466045735098388900,33060024498686499099045,355432160788891122726408614,355439244338615427194229159,26861594246142497984936,33945143970446965805481,33945288098829181194666,360275537912893099765469611,27451890065298370400684,34535439789602838221229,34535655966782998516142,367529978328344006715773359,367529978598566581964640688,35420937552734740287921,35421207775309989286322,35421207775309989155251,120960507810228,129756600832437,129757137703350,129756063437239,129756062912952,402469848453561,411265941475770,398071264547259,398071264022972,411266478346685,402469311058366,402469310534079,411265404080576,411265403556289,442057099481538,477242008506819,512426380595652,442057097515461,477242008441286,512426380530119,442056560644552,512430675628489,477242006475210,512426378564043,48701314078767449182669,3927587530309964239,4215817906461675985,4215848693055984083,204529834562004,239718501880277,239714204815830,191337842971095,186939259064792,191337305575897,481643276636634,468448599708123,468448598135260,472846646219229,472846644646366,481642739241439,481642737668576,33060583070399651058145,37487819673483569205730,226526510551523,222127926120932,222127925072357,226525972632038,508035851194855,516831944217064,503637266764265,503637265715690,516832481087979,508035313275372,508035312226797,516831406297582,516831405249007,442483380261475680100225520,442485446314837330269508081,37488107939049464074738,35422054577399292957171,37488107939049462239732,37488107939048388497909,110337102326,551988661916152,4630248007552471546,2476144861367694263810943947263]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 33185230219526008889226515756805454219947443260685781778531664056552885511212350108672038818400589963588642981076572897955186508820216015688659977527547577090695451201025793129591800713686936458332965686772385366698452156870694420456885374545273853416757987115534448739932150182968996765126305371270628749242185400656644760744570765230161431191520793243035807044027767758212571621507690873323448712947122175990063111366441163028228958631133796577779057239124989204293248414695981673022147524664132963971330728472931541401047363893159574237945305653966378481639654688194712045953756257172123508347939020916045728315998405451283605662050147045492638322454199817081116703822411387232131663495300030373020571369574589762211219232727885618096723429138039645712534042468299133027299422855005961039490558360426009726627220591496650076438800241986944629601804724572654612936103545602511871995934279435123794751894514261181203731951602121328410022314891889917513223760657729565243881793586638776545327311299736707628982827192042829572885923922587694846291701743749700898670197011890886967064147513450426516390142805984735108538757879909891393538981269028718847474609735215330356525309492623927075132563029145783869967274597253082352897643828479241035530033292536467845080013312996664840583628976118250053250545991340366605679762869701003907385134019080894533762838415244020169242852519700327062260996098834155646230394516747305705510543551526649218552312030105921408597849500482607832578530935962465064066784449694656618292662771207397002696912950012428155091358616531124103066198915563604327133658276545270627512513789528463544868572185240362436688065484573543476245565124736917962332708274793202397839283485550192986598596394943752630024139184182431830371473924290215729802293862002034585830436934485979086382541706216477517439893083501889775669734476936400110656220010598819896582741771392090804245801736055055728796298510290538764230939935600684955349514925211573317010065766556307954765739865136726036413778067062210472831452863786535736692488537958830833341237684827035996821473384528489574552940068863762844437348956090835063763227877527973134154595040163641115787404422350461560319968759291090562672041283210461718243994157861559929342016595420915164848839848253399349635911110086598120390553046482817321890697224041926716073868315520770314353836995593477973194311806294129569558315979304162048869229601528273273887957485925409892573333704856500616764162965387326556084765894979018800479643129206966508949758150726574834012428607997654366149285169886100991643530780198919300649150262802593651934008705720138538717155120979764196495267788155151218358122616684757063046719603244545981870190933785375268678128477090248859191728666233232795537102728975382320285942270520319190656988035377258927651759174365911543005724044840043995443114756498551493952825801707024329397607657051997316254439020751749604484736295999144069560852513332704049417073926637631719035841062751864603735191099128164994441086131866729546175584945454896367647470467006171639782009665602345323726011565277495900803979773341778832171835733182623488416009318322209777028400475831076240086101863676886247774155621798097388027294470111536857691106032861834242203644368208795427128426813352706095198715556492713091572347676931561714266395193495752970311455493090996074381716838842414088520490085799049503952029170905768841768722493005610013350835028258252772086144367583165710366128890395791916122119596823585883689678118161504317032043884109994963334667549398458029159889988127371873290577081245848111433015201463479062003941822690553195050717275393213903363647171150007356976389414621053238186879986340016032130945719622767410334184889183700437307589193147537784148029273546070638241843190314844971799851812532682292677701055916940517090030965124777040478685867286493408522019147819132862805573920095199591975455822879556998737533605729950162940427661235760346170937512884880087478068680077901989675010)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [102284038657,10385831804612796554405292660101639,37783417923231691837961,424462765625867,37783417958417406104077,459429742229202728121930258,252568005337581484426898824344882745880,424462765494810,2535602258997208576270645039647,305894981898014571919807010,6277859095045790350848329217296435861810161489108626215466,114634297899,19959802656719111316161719268184635,11285538359447847526582843707624543459730559606,290177174923205966566691447,110875611768,422945496777912224470104618401754693256006867216122288998404362966,3367337155829698741366789116631,3367453216250228667713392874200,4558164018255500031,204721639496670498505683745761158370052,6130550931679190519998742130196315040893330976712008962822,111948763911,101211345672,696978715322273213097510593123601095463690,115708039948,4268572015819476077876124324621,3060342537476944929574579081998,232516745811405616544986914013964313158277846433157421397236907779699394908996,2416744297419269468320873190215,16771489008520699773934527769388038770777690957,24989741192331213057467363187364702,20528215263192024294679633137406819,33059466041336783442788,232516745811405616545477336534111279080538987164462176564513639666767847396234,376077810602906,305890849557049109738230703,4233794912984699824,166168915966490290139852170406266737590,305890847827435921559163831,2139403411345411222045949891512,27585275527173273435013798521607097,232516745811405616545477336534111279080538989273832775344287363757281981142014,33589482864279521317220997732635647]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3698484401380735060495221809978672758742330146044378549686825911374898265136438492897410291009337772472173104212504932638645418459594766809155105592742439286071861935572973873493312670200268597572099726982348224557821344179375664145598172448933652274830999560603798992780003081754832278794028118764040556845214209291154473546288458521264859202891623218833923641666482173880799980495013310381647410553296847636261557542059199630323033255564546263430308144695059614986277670080989786961428081497358306789795515059644319214820581058171027006921889879656978681481889129619198290603588300269358086724590277327625914265550459639035846525922700603176064986147893721183659549429780447338527199146356544646569401613581192916802350732150151989355663912246266642430338599253375098842409812869928616697628915878208374744503283583009027831712517169903121542103545161765110429928559616424547913808772532889989336182933653190096627889122552097255062896703012640271100223193494762737783217119324382572807844194947812368439359200256432330183191988433261142336276688067651834285865999623936057363945386801037019233432920150031426417572427223672111478375207523081191925279782590579048128948985550428547069235316403905493554109816651855271914792403976727745006810391112408978445426804268575043409665209231664996025610569999944582796720189029607189279930374948470141175181164481927413683379425589584933563284042657077887242534057250047213625181646995059883605671548744985325173684221111335325667448483487545327701807643499050484173648563434645004119655372042176262254113611553271653272771201648744997681075760609170188141121779765159592911510530931320776404844315225113607008557394763177651750988014340850466627125592247596000500029662831012907615893589142087925652200889457627468090845689545540038870882245983348224537143761258670672571086163379947149202443398666194202087273699500372378536017686885228445775929031728879245218041046388906644012400730799696217566672104898764325930312205562390350885182956361078510530686109020579862552708183566580972039808346530449196567819101480792276168702743434766394379868810956613678538931031627050993183636698948434586504576516405844984161466416798946408646290796639191215820708765325187918632358504540311467111233335549229833991599861730136063764854736735281017982352754494072001711862108206114486121769641117494452274759097734053381403123205930404867342454087173719568382493912947319208643897962668430757969681735567299454143431500483090997771007774574965015465069983987353271843294104182943797232478872901475133852680977336859741102791169729684868071361113284443161542595491836279326445931139807674825517764826822539584665958753806220818234620581036609946096933649572256194945997666709560645271142518873196355018026020574712995210195401620556831615470370768181237607757387953664507436676436645659849810664999631523696734597455678558)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111413072988,101211870301,696978715322273232442242402471338898134113,170159358411083247937815052924868105314,302259497341747723753034851,95841588325,658863766345693713197981289656494737462377,389271950136427,382673269658743,170160413096382637824875289554914743418,297430878387738208871060604,91546621054,297430878387738208871060722,305890849106689129548911862,3367343204000643734258934486263,3367453216988530785022095529208,257530865491579326502671609,416362875799729251693460290954844481173568945671243195014531945738,33060546916242468640011,112483800332,82955900173,631625222361400860412625312357990850499855,37044485240394988852497,4110107227867452187326191244563,275159607235239617199951386381386388759,309521168916921917546140971,3367337155829698736959615800620,275159607076763946997125635692680582447,2535604669322342036312996517231,37340479534194119316849,295012141214655439283819890,93547390273066135310207827205463595834354300786123,3297006606999295436,2297839182273679111706720343501,9220600771409246614411905397070417508953457531567163446734,3410796953896581938614875757504158143707380644180604598370091357836773,28042366043830084113895,116242683368,3377240671420984715371491235306,30019174585553181907322048366581227,38032133948577653145158388891220517242454999718615985531750285138806196000232479052141357087838660787748970763775]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 11223093437911342013311872266675167922498929597797407662059773263865194111346320571251679474991858984995399056513531139900937428651577927015937538652030301436159658373973930850800725086246851039627603850056705247133950748921386130466434447967810758150263158898546697595587369077383538757541168598812546617404949973236791250669637368300025873533403365797314533103714884630935037605054514856118995210598594613756441987700374691092783292584732573784000550758729957695787102378427391199283358497296362752702777461716298687063643118639872826544501505721160958109379135423438470473736456565910576046175754927699858036020173695444238874937709538330321717030708277086818221174902203169173996942548289389810048215501500762351312508753712359618892817865246540460743691016581651951675538684301260437206969456537421106558783214873480444543140169225955236403295647488935867376670539185673283963079001584989978660833132577786024124232272277404497840525494021002117333593702655443991585498918203752679195918300940637769286540992939392684471299622158771650949735382262847846863229521964425064914403705256578702492330562758016956489805137561834895884792255688503379261579151449220408670719902187637238976793861046346760777652438244729763266796714417673699591409457393799308937710559063460096532073976391047295794181774792290473930449277238625458300931487766549916583312972357691714649647977387293721725382864654587349971168675761751692172798073462942768498867690389705972317995343028954255187928499933295060722738070768254519730711807453837870098966484186347483963715671340725921281291066921958455841889569654241900934386209036005489191985117202407519160302722410478162097258257598249060441377425551156007481733397398459585669442575531472522984287370835038911404573998118874086834230751741414398627623503528430905916607741858447990392631862246038488830092360813545550109053110321846212664165995023615802514783841143834357353507451448211138769885904204470432697087982871993708774723936302127290969401584585965565605789222363010697254211116935278823545535929720527829265176365082345013661113746302374095454492003238043146289309767042085639091550340191683762377083275905349216329068474679475984898333461761280378146335747974416057341400538796437044482537625346127703424537148377285995712829957569622823443567765806490399741855384705794716838829412338245604578089004024739386552061449670394962115037679564668439729835364754787116755011440925466033516285613758781020990370008167261055726216533011000360074461945230058843586294413900390639102337189104280451684601168464520344161582725608539729873716290417010390335285895542678569308088845318878837560360464575978933573438961183997928604212742746087668444042211105003906438059979426061120163202892322425559576816818349524385363905924011637335706446312405282492036727822084265969110998375851240397586220257869388194646764)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [113023030925,249905248999749882156587609855086532254,19797929666754312025852861617870511,4558164019866113713,11285467506272755901037916843954420189208647354,3723878398533908693135144032014,37044485240394989377304,295010370147111172987033391,295010370147111142921770800,4120019211105230444888230467393,1911609144309572045046792853338,4060590835221856577763650639794,6204272367030376189134545900243027434913473208103839111158,3370306017027130066834922420554979140106786007297030430161118959409151]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 202700949194143056153049173535986508437105032267744734686057774619391108841228003390139219055534457888380077892942224253320534059331036684889618243268065281257052428505777917200189726153564166001883013661039759688445850915756988147029064954710179743664060109917759386757276272225298217913208708879393742795464837400214429211724155009199651487362713459611026430394223622005395703992532344941605665495102859532771383881355934640485506090393155519339204482905898876853674117818219826060116696077268776222014288064330585478320725845125258663438926501853250675146224019963315006979530836574213674062342813192762300416063990387975810643973787982920189542081213631517612217161216520242451409371515700823753086098698912205289730703722118885235852450910936001917856075148032195705927627515528935461749292982985856734865600480308130011030712276722284590781768173737841094357405135105354379912579983705681119643281121332245508139694958817646734149475558845005612510366312064766392517191952013643379971765064355827970294742630869500918345929163758371805545500166574862415704230648760362856538578547126090142844803782170486220267727926152113898825041008206533464759078696159485760484940993007616701329465083276591590415551951224088081118636178103484051942834053453878180102596760550820690529444884049262200502721260745920685765812263731001894989742597926184342535078051543541217265205941608739709510027352768723428102928472252669868192764138567743121449465349649411212377200176892252918053237547336678594918373029012025151206796480675034125771430620926724554887742311804102521125844691472979248580417534287504875517500235135649171899017185668931733273516375792186918985782717904184251460583039990071160827820398310275785236149890681668549799963390206517464382099746756318829682063884159514717844156422430877010128775814506118634074267558662173571722144379609017963649973019033717502975744979132615688437265645968835474916858449571498683221043380453071016375037233974617175697398990406306803582954614433451681662385948426455343297094358440767629033558120267031076701998543533045936947916682518446165699512479302795639787956512165125261491932774412750126539099392931324905920361348524454038811707259596536858872590188667415366572993765406177250031136764432392769317033306640825345991402865475853300461403852748313754890251651823091742472848358875178079883827768761603788176200202252241283929511523450075764615981117927880885874531777970547739592638643539434066305673081107491236392095048106794956354520862595424453871639741292858764645240006461520889156733852375488805261063789254155009102107001583960815538900037851214847324064533616587258072549976434873231082012659020221059513568881027845920864554263787773471614703301539655806151723690235433896246223325544880407569336670423301482050240644)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [101211412514,302264220284781508074215552,36159041524856930900098,4558164037853321392,114096838838,4143687735260190964,34535655966782998681891,285334240503047360043424036,92450684013351282049006892003185265660871708678474,372367600248352166950607181,264782796933714012697696590,3724005351684450394136693709140,3773381483992360453135567821141,3525793483219680904740856797527,284125610047548079492995417,105504938330,128152926073697919178840413,3723878398533872699523302988127,2436545287220325404174139562336,34093060229596624230755,3723878398533872666546276145508,30506893365324092436534244784478567,33798524879930579917163,556420264434028,101210298734,2505856634630960262158622693745,309521759861241826231228786,309522350427382521453517172,4090301396164705704361229621621,110874171766,37783526084392492177784,25151356629110853625134670737611129,1029092311432568960873129787233581675452800,302264220284744117965887873,111410911618,6204260380158742260332020852749520131164700640294954899848,18337378265199348238056383733438857,420059349457290,560817235499403,3837530919917459853,305892030635153148662323604,4125668937894861205,2436545287220307378778097260950,22717170371062339221214503979587991,22717497187232710561607077348383128,19797929666753426852461062468540826,2505867516881636036898039404956,11151646761348331598317585911633837668342340001,110876400034,3179184782133857213496648735140,170161711527151810058284479078405413295,33798524879938096110003,111411239348,111413270965,102822943158,309522350157115935939172794,103894129083,37634726994360536996285,2243192542888888084482413510040523872016838,1713513347334207395030744603080,106040891849,79197346250,28485069856414278293965,309522350535468912777796046,302259497341767517918271951,27599103485792448584152,305894539031988820267145694,2416692307115412004495775013344,2486010904538577139145221511656,86177913321,7058734151157772961433577119193580,10304078169458791172989369095231984,111950076401,102284433906,302259940045597693493189108,302259054493789160862652917,115708238326,696982703330798930958641621352487905663480,3333061792832952825,20527789348948021463822173332347390,234558618083362594858605055]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10694925395488276486255630131054101022619864652659699518053261299870102499096094884211178165273051087210809606668005233920986932440228222499377048072087038578408310177076793049613075074698291476985236526882889798330798621231296579035753397945636616946492722962285614562301103598041156387675123071914597887100264920840641564247255933794681953901221032027979203631388279358153539951331886117305178345235256120148105549944541440982820315838967471107405410457840143701357183313774620548086418792618354507634696931731548600726895019407773659498372873219691344594002498436014946575488122183348494034116419230650592247376064536805455215535073913833902162853871563209637668055440659407279774651019872196502692912430162053818547257193119145344749268036137639332519373683091563396058452709810042876302807529915545495004703257156185749398289414193309581825099942712471110745431524598160078221031324071049677765186616202531200772639202778243137932235792552720731828168093635333831391306811148293940868197389219539752338951958373586584837799491417917412657913560121862562647121817004657518879663521037517158066270577126875576829428860345849050627073236064078909048145079325481471532067976199673849764185231246531760566721255640708295275852461139041457270852516358255661884804634117430008655675584880702382859788540902620570328565835000593187158316996120603523160426549618660481427689357013528580277230259276537655704968018125501939791983568748628378980482468576140813638563642677122251602082819266085572800095106203653526277754343113235030509445405405594195845707863024764322730096317418617282809759558103410386752474189597376727442545376605615300757830471692871838772905537048927837526735893382516137016846952641568605399956216388111602191457029121466570323983743868715968129562818774087102661768740052345725660696150331132714390183890871388904109261286937060711189755168222109675719711948737239636324833187645734927242771775046053954232786353460053666420409385909345205597084488946677365138623653678216983964882067265347445943958004770230114206877155672389415989026799818058580445458638272382903428250613939326820503156526657759092450947528425516580588340081266951838947020824453239688732315308339846901566655252197808272036705395328221145822839179414143097766738732653863781317804370241843374504563010623141393915276136279233957137285375496940612475136717581125672880158482003302263285638880223164127201368165201366640182434726996271250029559959850861791435816879544137338353666262965575265808178918082209854668984504850256845903470219769766103352215687351729586249316701845939003070225007353091097930198599236177029664163555723769476864925061423417901402709360514696951092223705772196705001194769495054184708163566324451500783160975660476154127876848214666446415239820394501375070715071970612910472098353501061951910566272586876012358602970369907198801727597300906083387872331390859136780254873010568720757868030398471638417134196551997599399400593127344530299112822234616778934510425428058070202578367209497566541874828763944112375802024707980)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37634654943363300268555,111087505494115557029106749599025416766066998516268,92450684013351281643338892889523291097528296970801,3763491271455589190032745699891,27009294301716199447099,27009078087144321030724,48213070411175353381164875910373229983473898253275512060156502,32322497081878637582935,20284737199339529108391023922518618,691536856232068149970167837660586129234524,3060342538362460707106332809822,113023687265,101210692194,3179184781248341435960600042083,81881700979,3441161381789244020,26505415691518492355910005772543618980667834553822717837802481203506486271]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 375048243445925347956405695937612395908002918992885966320594194382463506030355188602275007079138480341413497754004077035320001715937372854951235447949326747784142975097539213378167910970679460607255246593379584339106029055757821653592961634002568835037720785762699142494385718869063092181503928492415083096823913352796226108234193032460740260111654897798690714782173585804684336856169084722129795963592685755652189213159298977739744980548217718050938177987940171968022181230873870989723320380957029621449744047409860062303127075709678045192882668631763917417327307238141657457721058732905682682685638850491074933973357002697134915736176380446874407416484848186292964760103875295105284856287486529785116347464570941372375601578192652643438420990411997213462250070186748360769512835469167860172576760664468536783439044926826731301252304982477998488505039607839536094688914801024452134763606400997599671631622698269365497016710046931322798111222389023014571943744611786904725550345497518800188881855467472772214371488103293827894428181603096716866508272905469189514276922680360162321466204563466823709828416747436066791514292317570317558190900949096293607342426542342857858688153608704211555289898314412272748467796592274717494875862869306279303402660666886864360669158323329369134109283605905855553063904211399911045312234092007270139549252590137612042317007927297972826621164376100380237494271919802995063683121015955954359094478112439317296181764311588241207077257876908138831679176637962801791556255955912585562059086731672278863141065755869211426954719760694223762908653593714574421041363516351194671019908323201131317633095742020811544131368146383059726494165597071084765045113096712038938073540905627348347001400956077398150053053379742324895406553318429758511159311987543532649900608334525821078086527164358900127531039707569379536027680821765130083839431858431641605209689953449996179649615653921406731458056068494911392787142781076388598508568924838511685598591937622090228902008678863042205129321997818832144158070981085518391800218344378763077115808110432962533501704441183628425283674495511284595620918017891291792665231183025566336756974518623912279864072714208235217095989481720230179453772375575617093921916195228767597200278813326268831904468857195510301296618199369116844515143344903433347684210368043324494747936219923413852452480492178001392068306877116889672417871486172998079146972162019515467566613821219154475723747609095022615262587240320763261056265879593628138099389898732072326120479994788926918938250730053576084189584641444049249539079511380311413399988809074320540598639754724973006653977935641753388751189235930055970838112916815364668224401067175399023323450644989589652720696947757951720019703515787875397419912608116404292865246253210767228456637200246886435915049)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [115168156672,3367303305168825683815955045378,36896965337597373914115,309522350535433726526888964,30507289554499599320766981722610695,3050435380791761079496077876233,3873559716936424459,560802744474637,4486097646648433678,4486097646648499215,99600735248,3377247933536326666019334069265,664309614093431898200200762558128249773074,309521317409637418506394643,2505892906980521346705449622549,37339470982985224526871,4120019211105230444883934452760,3525793483219680904748104555550,3525939764424445895595655306271,3367337156862716405091914095648,3525928884092087371734522666017,3525934945249684307706268228642,30507289556917450959996240072023076,2535609513438380739717872163877,102286269478,302266581756288516842921000,302266581756145547311455274,302259202175839138057362476,4269924863460908077,30507289556926305397151620656798767,4630256836665089072,556420263910449,25962742190879372964783418978081842,30505982130228837687531035611110451,538817878301748,116241898549,115169991752,3369075193469049929,1862074615858022669599455452234,309521907741522755330186327,2535534551182082530048075471981,3260977809441561710,301050571450086498612485243,4558164037853322413,525612465724590,14929646220678252659882457786391731,4120175154270810457555168402613,525617834433718,4558128831200369848,372358007887384040822152394,36306561434251078343886,114096774351,116242881787,613539837320445,91547016503,36749283292020107582776,36749283289817326230841,3235524376406065961414795626531203488851054022683437200026674370092406,309513495017344054816710011,1399409255779554689429230941960204286827905,3477168186423909790,170156843362579415745483772752447839651,3098610698277526948,24341397401552581287024190825045437,2535534551182082530048612277697,15361078819719833464250454520776121422890539639448452679390032170195047384336627539455]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1275322980295734920703419584699698909905536734557673626987835082134843471525147389538388209882577787517419079918646010012295576969272436328218241518581831047337914939220085206299260358053206254271566205373818252356471918769429429195405476105368629716667258413793916908365528473614348703177981999364363711160206135554041503536558403703799222194464847889293754658715923593189810689030169807610253953474781817141987067207497088778543046543655640596480882015806768690335306760379194918336109747974258093383789162895822850069615407507437622112488319013693120314278007439069518903499066371825928761519933762761293097376316905628553380545039071099603364061526060984939895430962246129711933207786336534052473272067518548037424766487172263065383200633782697007840538349328392340317115791842579757899965377025085711228791108321436253763508167123678702426424002569114063663747981476429467554709981724157714231273138803186152047221209987107953298363227039844322554948287429211360460092269836299563643791129414195910542396560093767005535997054268854363746687748559348694959573116356288119900334972014119200794659316346704797897832982411648922352865308493030174189142017702489223080042316391341112984969550516619488308143905897682109209217615395444577428735946168911188792877835433615781713623956621226842315902887520723787478362289495887990447130261740885835093724499047610017075451308866913704621407961045669285382398694879833908786397092094093741105595068778000504876382451622548887650476798873407634182056904333684154924273598600605459674664123228267492374853465442322838779815856848729342546582490112789886290012200656917339300051569655403185496092835520350499065881928216728974510792619981711308382612030331780616370703541513223405828654004214617117844462600508702651843063817511371772918364652228411130124575610832632397837970048673334609054183575969329418283259082777833811008285282712672725761153844009427693298055431389556871150650068476614553141548208923593331620509304354274439731975425622752189081840939879208139122600141342022486909858597091608126655795530374271539903634421868030641527441658249582603397865470800158321846261361439942874504335122664453580344427947830753417582451891030348471406109453355892636872779385988163405906309152871687893428594700160096383540276456236775133042584646644796932849768848131066376494083509608469692309702549901479673341360068994391616934649991713101514122803183971286297523581425355863294142895808165442320676257471429066106912358897831482271820820511618617795012112470480368599680226125784259598576066018658012522903999082157436795357086409355239464328517264139114111580883913433020722498878428429069698044582692881616690995696649952026944256098259309443986817107193427273628453838659821324011847197360664716102322653124016401520834663204865369440301004847134218724808597898498096047616492472868001802790689297296684589768976914520025187532195567110304483637135621712823707387417210912836136085438154144756966110500989677124590197395113478702987950376770593491579704094)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [225988962712649822295285877308207537667,4583658308138109691210860256113065213288438414362816505769462877003274,302264220284761710151933451,20642961848524468951934603436072309469499499765606785209925891245456580447818289126937,2535602256783815497629397982747,23124452805992144227799110521593384,4060585991253355815747913457193,556420263910954,112484326955,231612119494076378844029899738313065382221001641874000817550266650501189082689,249904681062567996982391918669844487746,2545510607488138138802122825286,3260942620773981772,170161711735095510561006684581408710225,15361071409026122275999131041632383291257108503459440137761284350573418383917032283778,848835325664899,15603934663329183162757429036914768519285943195677877649346594650802853775349693849269,103778035609664949464435867131539497991435289239226,70000467994684998452945269558537427160873221407517813578887183863758484097057353904741828228486045466,206039913258080851337445453150632058651,84765979181736356003033513675093529035649197818857651390691390179699459537675588985671422777412067113,1241427178514370065958946716100742913597230,6277859094677916953152386086543173542620649591947741765436,18580678037877940945609069802299198,3477185772706832194,2297839181240643429174569279299,20771693258129254581605861172223814,309522349868650262688505671,309522347941096425349848904,5841868804310112801934568667258700,870825558220621,309516889416123898327113555,1030859573987992180623183357571778303048916873160764141285186358553466177454847227916219228150,4642578792463143974606254439156490481251404692978146396189241858514205834249388345621772288959552910138712063]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 761133465919356555448635633130241868486035315049098106134562568071215396648877405840506425963528124156749801434125941394082551439468560692482836769155577163477390394399691225464844052505511920505529102161638691238612849568450995809921633928508157115458661677809880551484379042948227290456274586630914881036040501510855726359305968399579600604898102303089461764824566872666911647339350742098633268719572624616865836113549626635273511628842886438082150686987370701737888501264568266700942652926882045666324854981425523719857483947792861309431426683118955040838974926063688803283201202706669071653718200933687813704196879113250292127888719047835109949618286778287216107298384986479487553155620940997245663724048656091052040627107896444460664114154840723668656010861263391455144380156373928598847221400435842274158132137745275139646878411388675459738594083437441031488399225494360983142645980626895492028918532478737088546791916237468748680466169861595936310901652894844841117956453711291196218584136339754776687760055707769960994137173614716274072366792835437607539976714824117392156887488558599117529232797458346914530441413279073773805186157407475006376821418552023691621925809777066880296342277308085354862124782171528649316751604581182547768808396497110516733527657568918200533510267202412229474981622805056031236203103083252422248440507866651008733107404413273799172743029827253746470054312319495217120617391839882791669363163922245183504130832727365936740590628702523398965329944628099434441514811100283019120558269422772574743134538688376909844985850122417693585552973216169438466025402408780840762288461043564873131066158796437236191809304698541887306936605085258084504415423252022151211820144855874190437906051545779479755478377251379888511797278256696113431148982579841118049512777402931339454892496466674268680433705746272607722952317541075404224515727122402466121385232469103166760988780182509220074412941243749726524230489832527715521918498184156398380204064975091008685347060557620044670005967913220876587366192552390971778434963257433359171382628805261922147947123968845085048629689257595225953437639745238314822100442859500512246780883559324919439131487088007637881146644207890479921424730113246989631985609210192928025992083607207656884167357348003483033352283334379937846161964571533355821276975234968191738940867471199721482951556557791173251248975023350949773169908033847166833843313548551254255296335484905477287597373294258301779722533800938529419696057193642965522398151010292904996566413636965588976696299020837073640470359771844414162052666374393799565364625335599377014487412282403239049678097902531032755436296529303365564926589926030859610405756184056291443506594919898867221916770499480990217940901887586294939607576980400836436031232135028941677282472882175453575891786910110039316557246741502010682949765398966955751239173143020148)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1778751056525423705762727348876709579195685594653558652990807752846879826364244263,556420262863144,3050362845242548135563302150441,36749229174024230871339,170811071498944606255964545090828509489,309522350535433719812596028,20771713134087214172995318522618177,36306507316255201632580,302264220284781501361004869,297423793991242611088367951,133602343222582960454150847144895619412,398071260979542,170811071498944606255964545090828509532,769333376871172919099932834256643205613259185871102309,3819318589717717350,8010782595355142341115915937669079067615596190713388904412312393038549989662978476357611797258742,51428221703621958130432828994087358645744739809488237606085119]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21135676840710810285493171587197998294010091152225722933283017600854813445709320046753974079731623130523074920599201863802097045788946310013576912746944486850538287433269852236574034023015506961388399851500105260016118827186055340245791803588607308273034908680554913681294834785334029508088562266067432662812712604544034360353116507645570071789491796447687120297366306517482155274153739336417936036116621077035369301859585079804108646948046338775724686485646980340782426699495452853385991666015889263018318602265196786121122261707688361880262593406717613808409262280800798118007701361145543010921980695165332329190584555789273305844305535769788074092010410451497441007276318791576983429861059352977021073729145317210286439463773563862282304998159375010697512025098572572103315292373784022259319499422125630562443449808334758501354638862020575225689225644928481063116075145284317723555976916846335677255681035427158431784930192703536823852856204390960499377453156684665982519560406117848191388551615163160363466493183011937108036868151425020258208837119936192262606439097421799369554201627445975332108425378054315184414509737556335116498903098108416713106844972010413406397539086850921605167115340404814157698320658962786113216301914292666701183962256600751788722375858558090740403994870997831684222919440028833749714842180132599944225719462325644444318546780629707551765439685868163130956559122661775131704767329925695311006065778596267362232527828610409247619898639432980500407771944051867231420768329818497289936602773967225114275666190348970054262652056493436861528362907613292268243916852903919254569153080387284200213458713323425503003934706611922513492920216627682691818934447009944474482965264310575100824713213626148820686585273366124864918020102970320885771511796554399594253892497297725255099280094972767630624849413146160211507726897007486659282426931200004490039480047096149547596301408882052706709825246254041423099623254210545321986148554134692082601129625663660046761966551112752538374417581427421605021055197784273906115508131389396140545550025292558946370777357849348970623121133250539693289995103062665353346035807284336089120839035163617799627743234966596029027310346863632605726351826519715557158243700170329394735210068309249828620678610319223624448520592728035490150698561996012354107629342732653784721485144695702365761512834971647731896154394681041123280892930472658107091734620320089739430650923456705561299733350163117411042917924814484950624741329511523709498052532916260720745042974034986102828322763265102674459132897439611501140775917303185231108733515439829830466734874222015770645589089788170066796198593421900172714801652531141336005561784681101358965793789514881039589594589962304480894723691057770921653867239208259550909785394852415645372917468439835877616076667842313259261387313340448960138943986538238722088)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [114094940771,159526508356994045400683799321101345403,3367343199720872966578720350853,15879981803174877145328848730622668100157973128,119369962742256255175456698849843427408651328707516445258635002173424977916258935241876176,27586543299884011492598830340907729,4558058453864948515,25151356648453666738968737533436708,309521760131561170316043057,119369962742249018169879366587629454222088285713275615884593399638172511817258440671273827,19473411068359431344913098601669478,110874043239,86177981288,6277847120230875733421294409352132201900920048498158609265,15361071373744394789393425780364554981695931255324314138791986326616959772511105852374,1047155861798668069313993571624644689007043212408135815624049207647699163308989085775428756466,51428221706592089926064855982044543121717099071123863000982522,295012731618481804732933117,112484983806,3733781910583041524623105074175]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 584982495321104511082710468429976596139149307374753825571902532329418432542603252355787743091042371678263648719616925149795728319417108345550292431192036851558172824549233679757008000424149231614535433387256766638315471912733557116915867888288874771229614196238656286200502907581903100900491066925400444865262241159676472695536215055877397304183839869286680870600510041855703944856371894713544966818949251899663138857293152894498924862523194818959952409465990030932008816391439218837710009741995203900548393279341563893663444834365471965115080933232431696439884599686259766645291308460514356486229420043548858504882694057473141838729382059221263097465981915653261188244346964441838699297067118601637253647108602807976337476723608299346358643817151677486563014838358475533987715299708009570773735063589955410019590024344566433340129500853124625507446639415699820916877397910637552239014770544974744387816570596645327679617997849232782026166564083087796642884349102677043098483017057786013610761234316747522549064105668950195141280645821368266217737005856832434566179935593061661636954712568020250198822786790482437534492418236770063441268568650703515380071286202806154996419808621923684564596232528456534817683745721400470817061105371444053365125226348694924999083158346908129881483303167538996284216429345141741995860926639291319167638531179217171835752965356609864619585809506083600394437440969062493130863406586990865489856632810703298774841506015224751791116755047170593360188242201803125193800223214217950085153764159729186061085605309709149373530548300091298193257644912890174440591683938345672545243120802811810630974745170120640808926625782348923938939893241863768791439685237190831498075514202152422623395764268256717858978761547344605328750006036075105595411920472471050893729340992372194905641905773037951051505901875822670285536996876678976680318481603605433385204551738531244856549483615020770840601607034084082471868318005548355274096595060976121874948726620077232573280616944738666211995769932925933447998693052661858262364809195627801515679436317479217998388881003415475467375796317267582370676026580642798513440039855921100707185381053295084513000964329979989799506499820517763892886492730740362813659315982852896114500120739099989720341189234735720332971727445984865351515094556380786933771500901887378878176060941190740093095462777655900199709028579864396442877042717597654859880406200007842858410041995150223822535750420865831933318515711472158613388153361331635704151074058346751760895490971029730283341465800955606415629739999934886485630342207645065775829306774013182815657367702435258135612061869864964693038946176155430883953812571135876572443589003478569935563235654490431756228074668543481443808592586279858672629828532865653656914137055584076845241536036416140952180805846100897082197498403191814619760641608258973313535997)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [696978715322273208258412699375977610355712,295012731618629172310713345,276875449492844469414929442,4060590826956706340654743364643,279289906678977981116523649,4486097662754628738,308312833230977064569087107,308312833230972658197931140,2525698729828128015974826484869,302266581756268709793834171,302266286428096384206185660,93547211899800231961187169478857418157346771313877,36305462417371856414084,217132697329763635957364178329676462304160839028690483928168429413092080919970,3525954288801622707424866739620,508510929087963616202719597086617501341818918928500273802388055490,3356844145246991619072887922996282645206370007754511569034393963341256,2416681425749801515345052083663,2069045076066631457016824010853710035854808,3773381488715285452732582471132,2069087616879955783038728306013241714058720,103778035282952666284568485669813515413290190513636,398071261111781,123848421911896915714346559167434160147809643976060583379777090342856647933650553022883320,3828733726124862403022176317833241213164025862455341135884221807994367]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5795626901251421422831823092321149465356913714448418204409782694801149966179739964489687792326666848459172997283223731739996305485982488013186933085423826591299952079083141777810895975828568235153385613913277294670063161978559431202973036941634716114545074513099334661012532786826068186358231539746503011546067074064759112010326458287335182537561300109873475153998437735308667589696247881276826021471478565834159242599593842751645330730548797453392141291834936842860627859308241776311923207940745813380762666611235604905170910104793317127604419095540622942601961289213902367749134892102231720597604782932100342211347190719893128813102792532330520714324679764492337813149208074973559249977049954203737506337055204728784852783509123369605201713966601965969971459851317178837631406356354588221299337202300295780602667913107848950140915893877898217326877148647340465353577089181130123829002041539984846812594493115578785650745532974129002123965732659601389942616484590339906546003868627815282621421839644941717302156614359385401937253786999355177964826058541558752169908827592867846402395983255164100661789577812340880279532347665639586491847117289602397740232220482154174636142225686899736260031165590613335753942836882851678010623545179162085573237993416408355757018737305217759561337015878740582665302828602479965650593774497963563228220940442712120654555389410655173779427180465408688045387454994004755885260189773969707426725269431967253492984535162039855698784210668693951909417524929330125725920877178478345296466272763959810007789033421153979012628363790924807481420114396915454790912178258766941209623333247037945298471432276317921375285078923074568455692216388377966503044885002133584356928524241874446840572255861040894000062227957973815885493213395169738653760697710140629299658454688584580090022929583434567299340896219885483704726547147961289760842534535386403977585250381217262899216019233733566854556325184187293151109014134494754156285608702165585512284992288777286461817579215772561293617708960154602907380432783914084718845300557113893843100297078367529631830659205906957748328737499032121666883876277403262624656781092769488780676595421139737219249869268587278509725738490440307447665897031756599184043421298291797148293466675417533376821771161102578859619786291254600288776628522889394789264393167880324782602110339692476037933206108749495316076313573244772255003692786633615463781775263618811853883397980190903416142207265049885863567451523992377734249562086855610236421087784659082241743615228078909715501112651688708410129191979616505136897699656586120424087338968279405320661937222846100647424662097348165096103276500642591352709373023989877918447461771024004811836123805375233400535355947263501083755876190065479676945099491297733356156584045876026796711702802271019049558855811547482973446897514154596561829910409373398807098428493)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [547623098328607,420058275718705,217132697329763635153895156200181324533179792858109182667066932521695663269643,10385792149421420763507960182351632,3098698659208013585,4107661106390148882,309522350427347328756426516,424462761404181,20771099040865178006999031496320792,4558164052885710621,162184964378319173952458463128876820256,2505867513192053008590448142119,305894539626554149828208426,19797969280833650696543419292231491,2337458098938941842639884265284,297428516916231213524133702,2535609513881102505116381751118,309522350427380325113800528,112547045106935424120458296917049198315962108618579,3060334074553449714211733907284,80427868042682279378929997840485328728,2193794235318894378289658209362915521500140265449455637842088622459687026226538335,57997752392816078759777,3621327334833530723,3664450022650534826020229949285,25477212286176588612781986572216169,116242753386,309522350427345136446744428,29045579300823467150449069700458349,1393955435828610857809000506719036569823086,79795893108940175497635698,5355100884597965496199666123024243,28883300214535773545715035251451764,3410841386737841977349093512789231379579690187138956372620262951397341,416360866072676304383963608614924901900465211185054094233596504063]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 533505800528198715200444189077492410555231483301104525561329835925063623299225303706910019933442192701663420680868911992727647476001263781424205934655320137985880211720550785666536338444809515160754900874639067336530277658925752321364216280153777099855827175298326552870517210212792699002861272440559514654672649240503433458112113346939793476223207301874397806829735704507541195835807507456235962854631027898622228326237388984674913438780831498589552529436090311730965129362483021734865821471047168249029925658379878914789608225753865551589569154662162806223059209971683691737590658436747185033286611874452665082799618693808710929307446007319476605379699159552927493316694236236356006649610463931308957495937298761025116265983181170936704656421736741473974015809787857822764330552531933303329452807839676247727424574819104228746941199448433326372153057780658394817178060614764833267246093655189362203754389403752217160404777955498584679573709594046292726428033280023097910525675177456270233375383275865775161920408879217726740280334738102280539697007067643482179071701053414781672850053873497733394465929794661139562443550735387987931777243450360425911985472819354348559758935342879282622078315952729686030237015568267458691494648717668747417639508237961621534044289160020384348349110383421455089642544329293783102904168898548632215769085069833256721708121962931909683805551528595629803477621018116897178325907829201630505967269254097121264169967003729609471614838499816530407464999910952651484802708704388008393766959501169086461583740134971308764610768058031225539370644865741043217788058492709812726574050600882928603108412439349788137776431034726887921798840015797062302911302506473597756865592217332498601996048481008636104706535064359772542719431476957349917313306144742028446155421629332596690150902745137531464538861479938650999411941191052993762987768433148577499106790923443918093478869968729407870749144992057937572855807766049433590150802467970143776151445101986081414037455975025531827567750785285416796218611797752419383099951542063755600078721683963300997527435872123340359234234137960181809765971824803445220960826567342911446691755382745412110913763711686522910171768190161250037885632655856557184402742043024511603523026777905957679296034560487397663403771780151927697371102933956450275869202847389101097125434632875642302968146383414377216156505095098740028617613234261061068077165493814980465281235285865134352143521243653114791160346223019971956278495665324824343044639339796020489782502171970713124892380986595061888559578163446124326891750722786273664313433645520520700628108457673387648601515897563172169145191541869656913526437540069086794078458571118876131791398431057102858280703603625661464681024448979072342762243515052363210757074575238244899060698123683906026150610793110938932317306967805527068274430235505978258344116840084812059161434739501423601391080)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [295011993694757048844167179,538822172092428,8113419456593764877274853830436879,28042438110221288941585,264782796933714012695504914,295012731618618168333969431,58588048203174784411673,229723652998956975299307547,37783526016220892440606,2535609512847130060672430942243,862029465200676,227293698547961409457301629,24989840239634091834669517110913153,2535609505025602478228135159963,3723869935315031414004725885085,49820964756585393267426267577504951230495787525290528619145545,282916241343917505790716234,3733767402735228284338795325771,420060960074060,4558164052885711181,264782796933714012693473614,3369068582705441104,10054110690214818373734791190787273183625717249017768388955,1393964741722655566853817956724445484689756,101210368350,696978715322273226391857163640258417699169,20771406056040140319321290149996900,3723878398533908723922275445093,1393964742534417457558871813326037928651114,83493169516,20771406056040140319319091126741360,670714441967985,658865096222746400382963514737704817699187,2416732202847744537838707059061,4090355797825615492788354886007,295012731618618159744035193,111409932666,389273023883643,2535534551182082501458357332348,4161697735454435709,2505892904766785827310379280770,309522350535418326652201348,49820964756585393267524279533245635753464402197159778643061146,112486951323,914759430151673843012253943252513082386844,3424321360071417309219048433347497900841094908962017516176783019059650,2416744297419774144177620953539,33798272643169490905540,3733781919438559667069225150917,696981374102832885620882680437318565538249,577748047204006975670691635935068039438903818466896367,9318494858147334511624454126117834329485202790452313074170,204716771243065565530794877637966473725,1677036463707542722014663664163308791572991]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 51976579797368564155165749582728770247583115974001585204406249456047443174278374506510513666019619910791029812623834263632622324269286230423687418503973147581562332322811179495895380432378186286976935152429976452073872099579634896137525623403538085056288171038022114828296959473758138211888527872437875040148976687812402078276570816487838296884253212094351280514376955904249433100913295376904977615778105120303494798849753982488900152413203983044948954507889168054127628170821167391753694249503351736671359005602300121291069191487490698447238745517016964086449936536343840661649183905451041748636369527736963099465519446402680494964005753208768806692977967742514994369100382103840058101271141276241522729503222971806361294331297623141820507786924809410710781512294443368559583416481125121079229114950657496978723677374099035587850451770937700100355836635685301826885248522413493663151437842505037916342758823749407358189295286901003437711599219659873114350090442728277164729855866937216076223178840975640446918645952075199167913873377485542182851328554380382683869564437288396571609905953167462270496280527275420147787859930290945878819678810592045092935110124718475545393982399667461073027129115259693463844616175740469269987855098152098205444971414895690713938687813166991137497888325498760038548405246532820504285244243280410552712250435602836782391923599087712291085059386823978714102114977986993333051692639859097891536525571478266303123463340945327927704391093129793476859613209934762833537700580492748787952882669057556633710627725529419545980257335999877962066741389426125204028933959950619188470247646684178391098701190970574215316673435117990680210330767410189434442315044728495447034019305808150183504885478029411559881827181012994567772282818518667664198228688584159628085552930037745433578413484897053084860197608065592779596069182709986696644591485795452815528007087838561850007741435075451579490573981747208596395385795699041653951841819303045987456916088144850861652375210846906372986801937410283955948956618121587177130156211325898205164321694181643891329038424672746608904432787483318586605852587420908492040807903422591120808272133218637127442785244289416839302088678959668532251809933885175566078608292914368642165607509471698262359442484903990798867433471125284459146269911149559809344267922675362528957798362712057327502302229119874085835720896223839887526526263170027651958394119548479984501597072354656425984493076034304291575413626038984874492438946643332677194702288513745244532113376596238006846267039549834582479254938534205962846732607956533580791886017529447813300132123636241573909033584169769628982030990318332216358663570926995908347396715730598677029524898985190932009639934661444455491757647330702422172015557859562284598935387818015321303423739878818793879001970915750285621248772862595866087072476336026501883418908810363981002722509105228257578613868511313435465189801492288915882228062717)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37634835091749662829099,115708176940,3369068596664085038,2525699947904505646831986747958,9220199642193337467432902521703137416487958346230148147774,297430878405752606573144639,658865096222726593342039800743729032374850,49820964756598546916200841797461583151558508223199558356413035,31436801094388406168172,28485069869609223137901,3477185776999672430,3733767402735228284338795850351,309522645611279106643569265,6081660736887865389090120553894647367003880313145816492697,83086567294393786450803829394547681951,525611391986336,309522645611279106643831459,92083563173,309522645737445869861218983,295005647204097173703240360,2535607095438122463237994523313,309513052259448690256653109,757359291949905724411261166219727191286534548196633406,280497946928769688545798975,309522350427276938000345940,2327600523414226899289187134294,15543226267688442003033174813711837603021890150877227718243404736503489878215642491807,4558137662458637216,228897690748194154417301165251925821463240193273371366553613082319935744420821,92449836182091555291432708168131555773008491260894,32765291012639431535584,28042438072833595485153,27451980106500565478376,35126762484450406378474,231612119979401495993649544810004812328077256904657179470400450090087377447929,2505880816688532882362392194043,4697651888780220829641849206577314401379223884383233414433902543234950700273631767597906866169182466475994111]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5085147880676945830769796519915976156532710486863930737277236196114431584665423640990217398208777611806478847827490752626424074837072444732617855102750509763595178981737868397623657239636289711759274104162611243208606790861380860440576516530786945694542755256106663549414280846805117853267190825579513291150585750366793863738766817207325900471613427211659433718611305769679597716187048372472352102708144492775956116282692535397709354852959839442795932025507391939747416916665057930940957117214885456051497528794437376182844793922176077919516632400350160246964021338210054977779697863219320307583609239840606071011105835485321161703305103046338262596445378112084037282741246882327585836678351719918015663041025700440706924034729881290839596217714856668803834788227284091848060942214277935078035165120991388288347218037889417696803611562855251810535526403650383048763777878069121340520106395547744866478941858574311791105943439607383634063336632396215196976734606756052858656064296292572675713173317353692542224034627110489172821624052066129864030961058243791867251163911222562548802332853383504870145779766278043353321349359471350822409769205680125021978399113831857702490298607031591784214256859442346756927101150876301625785039384847423173790995803687426774290847615419031887314772361528248825839754336123962432604323050544285834275608864255351259346783305152919450155765799317175015963396839051692717158609665158283696835828532912888870380551450902552473046748053578658107710418521663767578891251644553870311189941587378243502176288215003163599183916030157456174851081654497988029129229740157791387054606605616308766889041568698312169739025151620793467605297818981743000899484494915085809071661878142304026161625229180706043057834702274643885401528442307791035624964007881427471338508166316202722988253201398164862454128799083392461934517651362161637391238163125322873616041323439322652957290611760562363048513909976131953949611767806562354905224855138901025776455960379587751385975581949990501647671895334622177855922745690570549818419148163246304330047559434542853843192843635803877377157567859740186457312929113805294572554782698985249851548940248439530917145894449456808699133410201858196059554755037139186112543255610551234214972987397635073733297361726336487120931052922418479328471891217606958561683919361978415804264585629323748403059327527342130046073087709630658268791603633789948468177648902348314498979600362167160983813502577632411381704368228816938609355772769878522841519756361768424050242280738268505254266169524384415689073487394651330696678217953408808611854643375837208462087554991135910945740521169368204126796814386154145447213484669112804636837656005172704487352961603702032768602915319854688323313816277214685881673323227248116817557626009250680672851446289690166254936025519522442246618477148064708189528588870272606825825509638957850782747595868)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [280497946928769681029606485,280497946748621297888275626,393668919438534,309522645683396065987636424,416360866146260036684523290709130558627580335265022507634014465410,4558137662458637720,80425920792703791749186790071731006881,2756530658900356516,28162535933001229053679423684937169370152430097617504453195028864544189942,2535607094700252676099551636983,8729860940993398496981751268535737323027477662097225100799]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 17358044232318689052398338131655243120665602191108061502842733678680205657789767754350415752703740562958840055801835571259016107687618682770713099571326787360677670790594958816036832188747245350961001777676631115404895603499838825684308184615006587352814393870250943588502356477432254659522188255549895252122260569906337808661702243420807783084255360723023552583374090693503429525642103672004595457114558571915803421157343345465168081996218655049950072574547369672114688278718503328589928422886745096106679079979457288304019932624033872265539575535414207749355075987740365853606329877301953484888180895596984103404838389860570073809137471501553242871054309826273520085232228327147085105224894932332681066528521954942214099589734644046135455986090864856401445546522681719063179794701228444834289529204638140098273641226385137821806571450306988983242408362474956320170327572599995694224249726038819718323088670932779349129591270181037829237591664488812464367038023354272312369677242517990758411001180410969829867293761295224044687358617934626758634599812037346599561667551459532288155688056789995597336213364574214815641824880918772649166418932227536979228083085764227105532201393002602347675215724146420552363923170918207066166815454536552154722629012218709662267488193007778528051170095978240915748965574339548535095438752080166962031396495451814145740018294111064549273205228514821612429681937860807777769391015516402783228083603816859957111261068453108480415666714068345873163620259041952126329514882630005228476005933701757915301950178238241044029610458939364361489060072488854684057813640540101544033816680404601386342328928589384718741878056999727250396074793564452210039560850640692730287877646064781743955748825443599751058626429574251391237827935770640010179163265216028487695353373490308499516019851696041575549038320301891644916046252334772121914360776802448098042869771068900178895858121333905575959297415966389406264833386048591679882644306766518244254836932637391404393071801923876967885346675250627047835451700225869587073748131060438704018555095741031816500678858052983149292577678696750522785179098057512705657076999157384366915421921643131340980726951259511496057227642611226819647527880553402336167295884870894424062583987633911916683903655335993305045367693925828684988096890279042193356602741167725366805837739184695167028712070437454192092795240933740494333392500705969891368862152494617621335161121545380668343812106293291475832805558319744492763728447855381439283519267279413503314386280350365659678264984263848968675121199168932587980621343606007723341104311399140667250865564040901860275453296595891331178134040664742430845687712524580499089886557503008312987899887825591187530484188044295397367933049404377550880674741031718507416702874757640475890191504832715557165)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1065656853148608214963592684147428872439877643762118145,6277865082452622803103947752397358249668640118053339377177,37340191385194177605146,11419370059877689411143608228974113613646114334,421299992220602992512157717303072664634399343217544642624266776101,20771663547568311732479262788136504,112484789831,309513494981306463583973010,83492646547,642511599809138600658772494793726065520277,327633950487478956175994518,123317222723173012349070999,4090360634119189770460926127769,416360866146260036684523181818773143927272026985148129468186799813,30019174585553181871258062949003071,93547390294838889475476933378521460007289694826316,3367459260879326734260854468429,20771693258129254581605860367642549,3724005335744968292979558854587,1875122641627953672349476545489725065895464084425012270268938781761774728074145769,309522645683396070820261867,2535609513881102498511256367087,297430878405752597983211504,2436553755013400604274502840306,243023460274142208930820084,20771713134087214100917932466581496,11151712112846639051862987868007972550900789244,11419359166852965740874763844236731972932317183]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 425681406740140937551804213590668657896394683522620379132825122157367573390999998132312487890005645831723561391833376537469996750117376313972262348288930189521874511525317974374064197588969783728675138993366618877611069735455030806618109308425646825665306515576633402938464189661740345303881637930344523483684549495993876307047134240791080154732478233916437505818272953469499738834623857162178191447139475678977566461342387868248433997689727234710540315939897637081777985390274483881996715481076845958733689799724965255771840712153584814447912430738098131103194976263740502300901807842328831229711389830484497675841465373863545643079289211229665115222713165937824836935889191596604442908167044029689757101941709146037885909576714464726151691657867317079984153703088691923041592505898211274503348487089763441319081479253687246984349881006561451438789647027601200310898251937681411849783151829903173033581526603109672672766512967470889226646602340958725146052642206668717508029370375568552743203736833495952598188484174052990484803166131292497388463100807011537367772965845534115738015759913468282930981231372373880968733456558783507041476931663294595479836701593477301664154750423842287214539426944380332417153308054023186625213523110568645123685707761378047685809538086707093349437741747426558002362576528269322658373710271742106150631847559004165481169867706262719244845759463790309952607814473192297316050490174539735763641810451703826026963867292700826537236104414426472433615118486238876041626979451511679008341028247377926898053645587342562803126884399940161528297472640923503571746858946369512093699822937990173607991120675651276606978617979214797212178294453739360876053605210053137871291858058769822319537372691172978001416858371385462505766483911869492138415092213138010472374131901980647224986537113934808455343735561583021178957734266232005908856124752155473402395619838877960611954508135139323478925185033140539992791984636905504986953201242447344628334502444723374688996873061377596105917147357480653183993996652218986675897869264528136557580601575110164915198084751014855255309454762613684611253861462374040061509318530369784274810511836355539184745669168023341698111736805011641948851285582529098264341675075492668501533485445191398615360047830020993590125566917123056738179051541547695483834292104054344337771532361110015947622117376541504627282092078232496837402099240500252318267564998577691742335929240162694609892496790646275758133523810757397545551817389145823014151740010499716932122910928360130780669801947697824824303531522207631388002930322862786719171644111405862879509563825116996566215476765122768448071843731798801140804172175115565527277648490591775617371654258803672441365680007466587571319196877261936047637671559749008231913978413955411319145270734701028860870571085492660911884760514714921380404693679963597482182511731149108)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [228896806839349812514788748975121234908490968431125010490230617495651734171762,3332778084201672843,309513495017344050518044813,29045609021056702000208238735569038,5397422868256738511929983410149545717218881683,766340952314003715326676479235416849947726372592791707,3050387024349290319090062864540,309513052259431098070610077,642510937061181814068339217625901857288354,83493564579,642530209001119204771914347996292895092901,4485992062123258046,24339961183164980600140794237694143,170159115022168004117679893565305270549,4152248147607271204684199030585967465582270191989934201681154067575068,3525793483219680904741930709277,1875131692633852561332322838138938847998359146692182852266450708934302887603777906,4485992089235239283,27747505066844438047993996780548469,112487018872,537593697770495467540685774599229619901021776146564678317621938742594176321698410802553075459118441738646,11285538359447847526541731522840334109850775959,11285538359447847526541736097686973556850995608,696978715322273208257969869420820796486042,24892772370160714314392602354401696679606598692672327184412616351337536204614128087512,504897883372835806413627853888835736612098267262380354882225457580161721162709044860518411180208147521597734551892479]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 155959972755505721944743922472589872454563366640930000326729815270378565536282987803636631811941579560685261670720715406335233619892662275588379420796342054862023830002449541648132981369944329256135833753483829775548426283800578530085434804675702689038461428647854416544815571414521710774636495468522051672126277215262335312044391360632407890544161847494602088827808321120011768296191220124002087235171826503179849421483128999574898776581709396540928160411194086242792014953376762181200056403335779352490795612877079180292705006601101809262874710842057020995463647615944581535942031484826230249944942899516503746832968656345269886345273962832218006505466415044128291095488210126427117636828869948743100479368107842076444502358111251461260411290973604400647897131044809217746853134472099772855839705731045732262883843105349591490967168894175308041329536261981784343157858813870640549258292759546352938163473415200491770692044251451606679342433568797258115904921316094151727326093964067391887560453731333519075669099902265278779527747410704223735555533850597362580672438729568871249821503910440394153961455678421174259200026760423161700517588660212688926110649761216025691348156984944738981155106876030816870436522049783542649248105803792592711331395115899734018008576121050962829514021826783894505294162998341474902950170741602980314609470933659283039794551678589770868262935099833896218080417269220301018049529976654026080248068154158167077462838777760383973269737381743941060631313626497171563324987535375068517737266741327313905088124125771930429647444366586869541469519159289626079180214551416848884974471942449260757945822258856574158990093930962605430561654579283596456675661949948111489408277614857957463129758361886938541150453197773531035300922404578010815573126416108255005077518592448096670225327612727910174989271814273943954867220331311652761235932033518192082318445678113843695382765942405166298140196400835540780747803259247093692941041112673622125120822110335628258266289933932463566230686058770311720383802754887186992285199219006774376304012933422403987950925663892897605699521032311673603735580331433400961803723202237930355966403902788783797881258447731061561623616484409607773600458044665350467784953357746355437290668548771193865185668254976236329967103802784216625133146931227600122383281474682064321700226915443927054536478882866660184594478040920577983115706657388119857719256335486654847735172318757110644657108570094269621236169272905452633428231030596198123921926375114227449975686978753043581928609953089931484676637921060258099152326256589910838595393136931261775072956764318896311602788090239510668947906184752382188360408113476597375482400249574698941012694281354171880424871828501741130034492804288358488678891323291162652309471528044497809922721476005046707857821307552565489412452816865935236940944276665144900)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [5527208694936770469071560785223541972266471511662215012645899076383256,112651423108920466879474833340005316994762160369964492616727485157281786005006445509231452236517487175,3763492480381408776064148615753,36896965337597374444107,25962752021863695313050303571735117,30019174585550968207919423057211983,696976717179873870962226688604103273820753,30019174585551263409874401182167634,309521907741557939702280787,279289906697023172663095892,19960188889175517412317796097077847,114634502744,110339469970,102285619863,2436545286334863663240039084756,166173459780891847896168860593630819030,93181881091957907836548401858182792016517165888225,551983294264035,25151356629111296455087628258947814,745383382024293598995964759519422483211782113612182252,27585552836625947547624596363457263,308312390509119294735069937,30830500685095894941917244101145330,552013627994867,3945494161643090690,409778847843355559062101669877409330260431459559810936851162641174,1388518229604536188026694657193358848570139,499230627410778,3945617310974358378,374189000220257238988817590865463966226997893257114566,1845479866783200706572978645172664861491304310158929342455618013826613810725565391,409780254870481368112849531701853302562528443012928589680100684766,20203577804419337457391968167670758,5122812812054507685769149660572036104607242076925205957832228679889899,123848421911896915714872401555352598878379280835135325540211616203315218477530633363960827,27610301862147613423269196701165174883328626549747133431839304420772951039]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 599482786049657642007131563581713622969508890387045584505098984742317388349608144523950228158674953254614819175371482614395851214333238316221395476158733021244613716835489758055458494979541709823886993788188624034327701779613488123602067614659159109670250296476481111364869730094699709910793581245865329863371943822425613193276456049665762148869193986291804421141599081069561438062942816976000144909218826342480784873293605282768797328276515763857749497826298224037028702333468140888406344569914983987592534517841357725576867989796373348431168399964534648592320144507413595847925815761292480091203008332820761623990075855631181787687755471937854470451003473047987650913069015656927973561802842941743195449145471993685909298485372650350350324710795556775480880883277580149932270741799893267838488812336885455309511627651486085109052894955822787148767445447058943328826889654189915599868111231450958914299466889201583890566873119635045908132786889411667021362957150792913357696898291087379446839521476829310839998508604333554715973116582908249720421769165879009377842473562696923679311238138641562844871051419898831503366419657817601627078449009721525258644041611557516431251244704707810442744722276953898756352055667608401338395104715905789199933172020985723745784670495145661406402790054739734845442007306497167290409163640350732774827661863529206227240471632186900321465069744310474781140455991822063372639740673743893627746382427634412689722722258143683592169546015164634190581573095801863358062485392770816077187122434025777307394721941996529035179717218875829072315177707251535491975411133010948698459056216209910573857762629992269281601914000534148643768830783071392921856934901369323025349457538135827852614306495255641140273619064442835084962528236938106380808262642302473482373224979787835153143450971582307533823590576115656377958398050597619946622609290832950765666571900917707153196185555931498437940387519457359345871796984819059044018900744411695743954565426219190643371892367013622899960491731478777181836118726024783649969351552033863080356085224897620584615897236524884555465114246141511816197512556206031785934961901342113360259231411748609377475331256548439459005784036650995448183086500442169718930378878849190848520436668144725821364913085347424346061555412878508803862734857937158608842231731869159725064454466368158205267821798145117912893390037187021702563906769042954989944972937070252775428996395659087628608861508687489598034390245356049821664636898825084191659060393000864950036812074240311270051411957866777041133754716430892381315697867259013707461067469204505276719469338107688655076205399199598286115605406683933808147892275220570961544226704629291651328858583823546986691754290726045850052162726039795193742107760404244266341214599838963325856272741922415926655567407922134071823610748594831902286718781685243832901074440417295076788807136282204713894725119836218247885602118305773)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [19473460629487497931126910947308745,302259202175828147773617355,123848482620299797768811493163250418097867401834136657618679448552778036342209709203174702,20609404308220521720150790431388977,37635916100801136440639,499230627411264,15118171068687980188245841061205382785485436024516734723996544656930267606724020975010,628633566075210165462821740235907424727980269933561887413787112876,1778751056525895598630594904905676695859974401499458212242965832920064229869794737,2476175090564203125058901194163,30830530401702795198825279295763894,35340352123782553833303917266071673527973545229579071310195840069571229111,3783433712218764044866278077880,102809228866431670077740346560246163696671457133814677706286409864650105685425368450690798229004400064,3525799529029460675010841687490,27585315147302701476153288563504612,3801394362704344549,76333995742231794385653807439813904450780805424988089579124205,102808794847396915162845454350862416407646207697338127782880893170330606228507677450328783164936205812,285004036997509913295841568186255561149555532342070353672621529644883614433648088032910179218338106444703674817626108317402052095]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 26883593897998009652729596408198290413056483272571653804383827547095320380324367511567617757411372811111857589349123772120341992204770757876122483625667800239077318355081626991492765219312381296209671799808035833982592473548569859458368487240643932532625284809144493731721947568912361268357643517688271629465821447884734019130841540319235351685012366325752172063923229211722032916469091847866381995748091765380945826181724090595586165912298348178170886212424003509707727553034675402209494796000654704453735339678139689348099683732110655336899881024413324448681206222716592654188679423372650511302484756887135795626978370095958153817315254366359397717119060568249455886665255881387813057502973508084083106926642114809116634096277533648795552524080306538787971049903965737647093123782306794829542032013913896231915363562377417230765027478096570653626033611721636803276587556294551274196733703371781476700292790954298205939220095784047835259303487567511417932564886706655380092915858044262015323104752391155769347854728195783253059650418359456535702440300002868536928730965791342532098660581678488964577231473594630782974559271619170813801571928856970332358915281926398093627287935347038497086447793397681529034912337756852839294786410691181084395234277399283810262701505677917087383286143467397028151666632546956417594105939889744564281445234000117824453450167322907174714057856556717863050582558228026083339828448991136212397754332850714212996572561481943076240110420018480027507978475822981872858491286763152100680047447536388313354875366391034214832898654289607006734655553983471018572035982727735716607443234405084794926426479245564930849719098911208796019515645011904874705524806824358365978526498403366470693943481067981871806974924227020718265651301886625347945248479928102136109895317002914375598805846705322753963421734382844393716132870987108276344910870592227286070445549284128067903798023017139803841411536554269931783585342651770271279796394272530019572448101564415946988487764709372061330640416776219587868681762170247233733932162135607057888876507731976521541359159632322716408706369775815689037206797488245373556913605915376949334589778247741695452320392962824914759525651701627408483827751897952972769188329683846748389315782515179624697441339751558329393271011557963459948312331598857029387538753471564085309571970633641596174874067807409397354740609565050469037595478774685707593219769515731411538140583605915176452401997888161239921178073113287602403826421169876247879015082446001410785613619561726070269900272047847837453896007483488602912287123143850414813275623269391730241040380727969675121079710903400151101111373919508251577122139248488364470186053447018733901768276644777438063912170278922899261662208008618464433436629577613637915633490684877182218614808542501069754111102026976)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8144428453183254222759596737401187862141054268517306518250079995509863920778977050124731661858332,6228810254617955777239687126364391347258586794694396753438,125837593440739344763857737583055201483335692001651567420207608740375540606077084376151621,228897248982504774273482031663794653156580093153363587212935421177681587123801,36679244980498760763566184775767536136220994027688481392864993537523920154929013731665326735507168300951032215186,25962752021863695295038100595455635,149815069396956313493182174110342238733750488348314,82358713699314794297810004694618966880592073414617785839859369,25513108699250720223544486085843763792708134692389927038957234,5068680623520766106996329408978395984978188990044387797953737021929145,3723878398533872666537954621114,170161711636103830518822083472770479803,19148615211296058764698471191426750,37783490022612003600063,309522645683371896060458688,2535534551182082391479542331090,20771693282295668162101327223240422,1017766367496549187474143863100638575840092488301721530,2535607095585696356448942536640,28162535923120970414969276518526160847225640578678110394377953026283321285,170160656782407118145964350968360613832,82763587138432677687232532763730452709783101332159423075760082,2535607095438122586383296837591,309522349418314490816673754,37783490009406855526363,20771663547568311732479262788466653,421299992196071075524097624322847684995094033102021343549087201273,927971706720532547266772612682442659058376656996087807]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 10420313574199328043881258505530025537427684159117546265510195826409004490813189419597927114948165434235571000196657561149573237599999003637791818222392052873318454918803959375776972646056133340797894529267870256004950838794100745394382675584287259871637697464917857577437686319640153201187234461567906187369258029901252678895986710589385287764432331408767754761390271336741412522094068617985574980234073136703583358272103625916422198670084284057126160957289133564665039091267991958038364863874840257853726460532959090189131476368877394990432773286789266275515486193666060543166280377575936655961131312683536693642582985779543771403335877281982333921826580655488052760729883101081121088933612151600600872507686141532742714187698780595882307613124286459825769843343079902962938943887134444094314278123598576910407591588977947868659365789627844609599283587195930656184583888888809657555500689163770680909871784745340249039550441392444807355364395950405685618228760004386831731860206406838065293973742897837790053928345114451478376795053502802694342035056250325415392413420625757574987264562527840606173308320941253893219371888581124644769579686023292615186150205772021854470465591481792215834079334135490744420824835228436720892699304132076449021517039858241147846726116065802132446109290725144490625803003648862939668060468941872676120228959733335538302886621797672285197375027940680261165433339663029351615907353556720873960719778142343409930018884067134262308785508205076809087821193479366215218935387961560670632065514860255648915735374336274069440265889370916656554089514741640758005029407093622245193223478707673540081185891803083888308466581897289437914069080744206127847975767451890475579663146497061199168534058265017647415475257467412029316864737665177071929822738381683520592319177372924672948366396811290313003492428152703987402629303256085281581520140616637023525339660941308702970337628776679225177927860449174997701317980444282507770122649348542841035292453081165019320660048291559519889270414939543605309708002540177994586379295021277144373348470824214888060331575680474558727918447306540525525705999693512400650166067593567718368194492476936101968916536058225739520072692134161943787029929516540793977467895893625013022991621734043706804139983875818032432204248879557335788359654014892583286568617166246536662114576428155335308352974231550653857639781957080568672730175485226501690757725881000418916776819623251324117583113757195716573884082565509789042912108835448896285262255191172327566488340317144154837636912053538002355718154337986089423990177863709499348427801993486854109276885442962384477929894351115691711554268567820946798305292715537163959174153967933672920406711103407627931428314279619599729470006111294379018433372622044092139572090627508253138156716008705442265747683372734903261985874883098134638145182589)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4486062439456847952,36749823435862002284734,309521760131561170315000046,25151445780136495340391726604138737,547623095974131,231612120100752521185214461792372718828533455189098407891858635805870160525650,27389365028441966683572343020231842173838929797658351917463337682349242713,10385792154261699374935314304481727,370924477154327919152535599135873159076432002055764595608511177684379471133127,127330109599728723034868790316951222027314868863066021149086133495796756564397207013210618,75533665121296877195857389327761026576461877082713461458156031]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 20979061639103496230151068442970501597928642996046799066085190747728174632130075146891181118704258489047377995791726128458278382236101102515608726613428381868646923467455980484132344397235282372527959288130857012177115946757855410656173862097134315706490196382022218149506943087494259076815780714969118041124000450093187916514708549331682582107181915900516941016125770292976337984851540541281188718780228021257912094519722698858435127515351536474616602631047896328768280347421257300905006497909147744862376849483765296771765719915445852242734990684965122104110685427094599369567393988129265081278507089762507457374120210400083638300137597853422684657891068789500900946604988417254384551334368303040516782756128809910948046294224948021438310072644001113586649758965337683103676208913855538070047921576642907576233357039326903348133494979301384662507093296235513288320018883405750471810072323146995139669274576199275130569968344118753686223569089917942750905540560607054781680446007192250358943904002602730620124848624652768290812998272354252022370243604172378470918649419098325685403396807017132851405017660085153014676894589169140016992661494250889752710212381325311310572430376291198469377199140596051677590832510318116349055041680383879097396411609451699843442209852895575263332225304044494693930947989907797718419058664523397136688254721693021552817635472215026293017051021414508666657394834756911091556466619242880093689814683462313239377423759568875750124242656331930347906466781493946791959168086635646232634287963648211465338831423984417811985306538628512843384142550358634410966629538577497839201014117962324615066526372288161921574702104544899510211337778352047329898553995216161362414108355690334932572357109575352827008107627071264717287823545814314990097180157983496489912073239901699297630716539286247232290290199140055549289614698162667172420399076302960651691965986091819316226802708918855049973926569762241798729889084718826778405979906484827685050789412950111099156567370310578627518820172176724768126240837627701416886915054039136433719815018012072188700799778581682331344544050578764062243097251786653477148986301364885609961277889396392525344795098723022370768331097981959209520439762919867405185695168188853614948862652131380049041142036360566485278955835155764650465334753871418224720253932452437073313324932580373079431583914934000082836017074891062856503518531124049153184806246539733458247744693037599577835693303432051085286020741796130404421350899396271764152185236884025070091530585916925260157623414966633761371613628619818975899557731557919181070742658467269209886993970363947446819892000855881855183856118734541563817615728156696946813948569382093103059114807613901926489343214033848136509565608018471912493432363236032013579373790632311002341329686234900383867305105670688037557051413931901905290960)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4414102041803297996813337564137645816622232955103757679114,125837836274371679371026432769858809781751806443979441911195706546014936058185561490242091,1377620544631314404354297864162666549131824,1328608593064991703392811674775628544555571,112547045433564620571069147237368486332961070693009,279289906678977982727240338,2416744297272200191594118560624,4305958076245031849,15543226269498135136092381630487197734720006948786449892955359551503283948665560808395,127330109599725100556633775349437948544683110155559495904146407647983817042982244155571151,15543226269497693168206693696473723861008177892471001622428268632628314976630940285918,918364524441780837361910673283428632615965144307400928593438581479705981490388718180102446927575058922474,231612120114242371965213315685925251542601171807103170480468421633675261295615]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 534009693109708792999885694651802631597607351972467704335646903999382742325271019936603782566496964168961089022734984562792179495131842066224762101183026451341138916697507934518806745762093944023540213780166586156720558796352031269800393969406984275967982091225313251447405557876974593900906844791205876896140362080426609481436108491863523594907493431264381693103560215454202458865778504830011195791721815766607944777750944366494124750183466160981637066728926957732806131669197080686701114739677061085791132340092598750310830866349998636717163219066857300852745707773914781928589697864507172598310391568938819107598195483362014980970978106517740388456717073023817464513299499841575812837231510079531759922909014347682337905115168013928396693839123712862763162735679614708590544631183296482112989825059195790628428433072254161635562922165723759762364559952915612743197431345130267963908140704246714017635362301963120239615134525855142360903603759158017178145707291995265022358920428011462545973613616732898297767440695815458448155810178406585062288416504599761518016700142253582109523236550466966645338040643111226159756246417946432859323306225109242843222320285437268055861887127139055563596786583622284776774511640089646791332395227786428398275004649640014217493388240064762209158223118924376636887546598267466756854683574122124163201441896063250992985367303627623270089738549255499380260743476046112744007266599183141180430745163733079065253265964345650104973381193865437984372734730723531327874593639634986564092708162382610356070994534622879815975866783913269823322827217940647967197144234571209532004196306875401778217135663265409868788179433485970792033589619005627922021376786092985874643214933407581434344229808051072189650654449022724293868177332395640136473664107746369093286452762505396843668600274685774005335644948123790433364701190300990594055586346131717563715631437288669320612025352618242626530139627451471615057248069833262455017333209833007854401061598589551702783796286796120481750975765936486501887972836998661389820847416218996817856113185929043783803577120208017005159582743587400010610631388937749448127515187273955126079541377965850976349892900955577485716067051558903362106580122907538649370779736103196687134796376959405600568589254795533304982705240090801170960554855311059827661066524374680610152089403321033499916677246857294186426970466962878970121483862370949781197490216171310704313940079973277993253747507908114726213680759322964994715515980879288079241277922541226589034314931926654439322511473166294911782491048872176992901693952846362573141869318858030392422270306470622278832018639187516087704353794064176977045464906092133931784370783995328073425176597318488581425140476857002040303562652692540509062045276005174775071113596)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3477185772704250968,2476109802223759500195539107030,110875098384,3723869935610143290387059752257,28272963864669619435568232612322593254464858322232836579260553413864111468,3733769820882015423174544145774,125837350340331081596001529306313619806903888394671737436828110604336480303117081875758460,92966600645666741281218427759557567222136826795626615546645634576449455648611152875809394782991465915,228896806839349813518364908844336171336478827264274029213383744946326391930302,302266581756215933235707327,228896806839349813518266733346922305588771284096856768957233192510340715167172,228896806839349813519051466844816944802304405171446924153569963112093855956430,34236005308429395750663986019519636021705314484289617481931667849406758356,125837957691170206473516032973813930558053919187301469945327037028892119335486623407062517,13884962895815101801747064666661692140835441292213344606068343559060027130619594634774935841259007]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 98228516726265496899157435387794871815810603529378940955646687453042758196648593374435198064788951587062491254381047534232544962848860684979511943740674533166601969605801903145512087386075267746774450825005666697449936243779866276378519216975688898982336921420031550417169523094511793635685001723022748120158319766355838269068803083897569630182592786472577844425524231040112928556619619330739920161748797021753197478096385437435569955766189058404827992326271178121866691460422216930515864057541004274106296947263040299264723703860745621208725442321992561475110877757820134369645632781146203240830379739111004700279639165521593051273339974604196520230681859675805976838305139216524083679526737338051078680852708748109365572793600935900263200489477666224602977946549166778871250433927880714987564573851796672527324459426644505206329993161613102438323587092146756700678086908097201495498763464514556065359439492457172286457585254265417803790895353438556393091185102622031298491946763735833066582619832485983909106889673939457470205257690356289047788691577315814641201120737510529046171616598884172515321479343452106707253066976918224190656035340408842243711210104717967584382969394032362050147078161398497830434610378408354908528342671171259946313921518674600093570152242794702373570398242640548047598789169773547657902227823526401785174503059792949920647758058850775192282668621008850131881737350510850523139326959447129447399929417249452775178204195394310757167629696766857003889690635015675434337564328283781987114890787934519173891777759514352303892204258058688576299268691508537855195534433173408914313951407587683269338881794163555968390016266063599484238414152077883696401288434210203077845987256120915984959100371321567604958501152173644886119952142013836333495581023927648427163888922712956620307514756517563218433620756195199636945959832006405757702720099143322523432481870397586263348620888995260185022589794682859271790356691588724911247803142328101787323738637999218721326216472457608913513422316857436989255957645504477490383451683704028740995527657427306894449644970273221281546678262237867089391543032701401429797609196425171633402406291011979207475120357058813857623534854382111963046061623801183562146939321417348278852585375526614772014242621085931595515957953212875869260904277038713431566957065986858683242022389047085707800265572868262844208818985391386646550098352159139130064179958425957893438941578104404594955092363211825349924537929693814686224142787856110922675541386195851691839787223760355754224193527365517451741650299579968500615362533663522032804453449605652106612405284740006546615017563567273714774876338518153041563488644491881257976656754417382397492423538135346795565236199041456809563516522566803511752197514963802090273177836067493448502945490901942001998333)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [13684946333299425963775490862557047289637131756999035371760351124709487399016182008712686602206785,85859938165803009345898644731799239479644297484734098216971266701622494614132003798930813479109279331,228896807176354084979338711299117624500364355613801639528381811559731116818030,1875122644388692664150743679350338021258104203551838375765152832344563099410284216,24989077562165530448401335712136890,15361004680216196483886905432899599818021058835596991290364657956932433676808827616969,345607878888910797693863985713505558142417020720801545017990354578184994537175,125837350340331081596028548493355182978617761806831289051902899898068545840966546895060745,125837350340331081596028548493355182978617761806831289051902899898068988562824315924299650,4715999875519689033488931832781173778395807956801886869402708329908967603205184598056920851485658560414531583]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 592131680305590491874067183326790986926623277298616302379008202332881198290380884984859800899352803959688727817178717840575076284727586528039442234453805468855994153005708829603440350750040880050374598845862667551822656252666469883657725266682561228941037575856135349867090189839527690748169673122728817843593141699659664723194607332026367849413913738274437623676431250135017073935942945921920261223450375294483295764044396788400728548105313669140560989893291289169733293940382482446658795440208673445806890683428265974948299655019114288003042481519532884874502463293875791129183441315895137650516211685107737735081224428805777214399605080391785924766354565026483038074846669307582737173076682894845477301859579283385822936832381207013821534991176641970549480007618343870790854587493673087877540021531461761785701108204514284790858532356571906793393394447879712939321370013262571770258321025198265639486902202049983243632165579731986648145392188551342115433966527284181931205531567431729660294315479107242634796273040199587581934259631591439202955648159918708689491581370438875377013317188197764498368022355125464291006690512756898639845439261132986071629436080791422489226294877469946733540316799749333337640728371974582582164499091924494731328078484505298221168971743920993572675284165359466969013284974986936644600131686671364743588257897978353145722359195816689007635663035115754580570400012354641060831628092648672016827956263240314259332536554848968616079772666004930372705744833723527715634363871854737460071680308732538068934764409204483031605961710914936059622369547634069494160308551238331336886795638351633591960190472849258748760773975622826123457495915629418174823616681340593256431045544449429811874713881414127590356641769169968387278233517721792788924068848546488668646660649046982661787929354736548327003608512305141855667320920913835121834384510170783953474060167407119482805718100703028064401830293096046119554639459162812724808708907648098803959026038420179828077518142304599048502581587135703968666548251600162497623040829694258311603205417026599844967801918496129200857221982119394277661380235503804563702581400945425138629923128336855462781820174851494048405780972813116803577750889914726656703687442577340549278891516778152438590449675598533786112975279507109053554851713485732725390851645013155260365729294116181493120188977434358932523540837489768606624004019999131073175373069288679935199633594879282465135144944464688545571236170155515445878981334836549817801510305005419859793227821536944215027837173473481324756553634823706846340857536769359773761998530389291169855909985558933906292134270560708787988016027580711355906111646613954866275016152141109993288875163761413979433688898372259143545357659212918168227837)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1670495337944804191879261754428766473504826722029961714160144373007966156438922510900059193487,8207545457616699517648825474011902729291710630,15361004680216196483886911861142286177826936030788192789994135827108684729100119490779,1875122641627953672349475957011431161744487761819398901353386836285951863910482284,15361004702832170304722892222096277321972323878859771627071447176698165165102845575613,15361004702832170304722892222022717536010761213658570969768232336179613592417385497079,15361004702832170304722892221311639605048988783380297949170488874980518639724194087423]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 622659337574017301657212520706301285838065652430937229594697904076993821618744832295950039069560236329830646202180208523855924242207553244845660798625795346404486519972079939440100649214895108442697028817937746771595876446288305332750405482056589060215316683507775308131599951997066583345897179674920804554067599535308974489024777560817469994380840808418349635849745041110980071945593789730297722499185813138915002506710345347629254438843927436441052374833269733370796869825266745790026046491259137688363795175333841881688584646118493996001629173821337840380129455045492620798906230183699043851189949550251587921517657339366000463954781753111832226812029508113602249910493402811288034152748107530857811347132333150501393385236310707279562617109675038180390410563278066336489111475592057237734273135408629601401599267422726249633174845937480338217158572618913154302711731976288962353501660524911136005667293101724549832625487457990351599718927217716308169775345731690592309206679043574288021247782828648999377661008681781787830926438696471904274289687873663363470240930325374859422094488941421688816983254388715061414264954845588847217708366587142611591267154245391469549453651936798992746799504796468522289614502481125893516459475644288851325128730084663743904369794051561499943748618819585464980413561217582023356829051230945330302123482394440683177885296672574912420866190410142736433337140137402778978725566449889134555217720799574727682509753942777514761453828631805388813653002686647232917643033079345139700470227575434532406579064847183977591075586636626330906162414791017085657497278584729970940688144786484934697236463685968427377800793562476874554856204997333543421079360609723625803896627581211955637466562225437449122532597482584246038968598319042292631240255790484368884010874815595803547420990280766321811903868571236959165304886839052568443776156564689921421998681249001349906183333819705321319757824053303723465714331516404821164170159238187258392696996118167946127728903302234648155655798513369299247641453970018670858461915082324644863253744554239530328008400945408105043506344367243378944099433204870510359030496661070212375468401724343302332753647676740144645869110373739000204528906856652389953061399459728505386673258303563671016112499513931375075207993912716791533068598097694160747870171891705648069159394520602505125043031919007264736407840547115655822055158698066122577095267231208569656163294153313659833248802719410379501203511270981934785894456542773883804490040207079089596689274296730090008430666583039069717660357244365082930629491556653465805216724679664265634725521764670579476412710954504331062880082656505263481940366650256304896179973325591876410565132425270089666436741756818305609678506667864789960402161418375677)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [149815069396950325314560877586387542300908100076183,255111390304730586752533227,19797810805165366242174784928138090,1159815909864149206027977333562477043434358,27941504741131569032991542770868234036150044450269180305999140191655085014,18760771613196324294738399697047601330556516674716769792033967521750231800168099791845,125837350340331081595947637387160203912059969541613799477881231191506199911337668780147699,3675280381416096756,316485394417132283725269181961391127984679121586877991784312033955336006686122099852567901646487677263080357970625535]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 8481016762934580562325670478634434763085498670947134999211762375154057668858406931804034183979181611312331270772636565024791602613447709350419829697328685408454463020074814806383275654390279243507911255298798296887693131030664981069279110774952430274673490284521809195507260501805380693401822200640878615176630619935021611102584332043507235660466152408430651681634772729510102599168290864811766436891732456041087396270086783723738911637977094263759721391451670381704961932244544589372557141030395358413439530421409564054182159129207305558376126339020865052558465283006689481314609446638681270728536685302250802252315628863297417291723737265631478608653570951576195748153350272035095349037812589620985764241788947332742035624305636199353285742138810402844894107896997576489584695289242354716945181208503427885711293488795119263536770831340783211301686191999817151599673472125340388859409579733600796573627045340852252560169115767068882605562505146561516879642810566470982656158946045395000683900000957276998128689988647824950758910172894389074109337511914871442483690593958122549251472382944144821792714287606182075191314096253447209626719440659508451979141254390937557864137300723931129045641068658443356889122558377223895271451912337656728495373259912200450047423465881537633474891198313404525014784970676818320193769171538594741010589549295194914371446460411277391614578672525956415572815541432282249810204063444977007258432203405936472791796644897479228882699154903650477248860059222648653183281522265649716235610542878948801683989826277734570112874615287764652411184154355901229804014886615651634752347734611181158635162399904582131983021124880424524048898291822279034027737186143935346995093538588897493410212197062745773938809131444288245044086759341176271785724387557773619921944875417666115123851892771589056477093591780470233194589020334023027265620671951354668241505395990787488389448849910961138663474141202833472803494444384449167433547890151416954076084470279401797613000772973852691017876620299246505384468407874558633143639476942194972346395905052999361172111197153849593637722572416436292724325149769378995958075920852586025325134046737254366476736331120605701563164689108449516177998028035233700190689676118647802339867900657597763874202261920561263006884466162816140217727711633716922737851956277848107548279071489867024269733458395655106698681462760799334306930619319350421403559890657490364872234665431007024776029644938716139889124237417887652657214014039159828214387346052276429943944601745373644087736327714687311131466834954212036960351688918709787340742701584513864593885475042793682847483757022271314344722231879169639394432554623128459891382109453729217881869417849673198746126378059388177582202887628848318297468304190383071050)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [15361004680216196483886912464062871722247472413993266568137602803810254399306042623487]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 65867213919895159500900818659198813999221484898132891463475436629139071280722645223112262111132159367910528304836135863889960299095926199935562188164228832418800051877674409003649719394715277150715235880527768170686417808839184045741750438096339008353093569434084375589850633822372381245763730072013609920516841263244636154703677882830797186582622678805489599711888374114302947722843813972720822973973157862642417858664676481137348731548368153838897043028063942917792941313606320068398214682493135065509482537769978624716517616982791192124268555713794800849955763752212830023248897714877422863122978134372250232809131107841975319042893539580969894793457399745274043599049943053965754520956630120496265224579338216354705924372403573179450101776040209016316212132442138052204842023720329386554846744914976916616205714558571534129273533524295039029097791759576750245486683783264995943619396002235382903175891755855789588175589302325314500719406379320098702131903550729012270641664967158218187294774160302362790551594241246135300420325827158221408580980083400803331879152583527001497540127423329129443263478081294156324625751698749346300908816987559274867189095679402607018324657555016582404703636449184521718764023386890674350636514998436983224724816300131876139644630812727499691541791675011120749149522919709940204687092015983431124271585566264570063751202345631704858981468145438965371912331575536056994068269417355682766640739574301043837707206521138897089555998493303565336223022405683305645461142032437527014556012053304337433820804446855018855211689962375320744058886933301856133419244900710904768275408354568543602466840508435934220862735343377241319440300696594677617535128849104185646233939778917331959597801744562825975619722185269141099901265475833826532001306892537543886186671352731160225353884825375712038525777589060317806580525218970500111202006315352232544320987540320066487363831524289243125975975145439735924453385625178566801411037991835333704788662169279399381876193843930688150373578964291704112153670424811156262240204659608741684696971509808464890599912840501116185591452117957397489747607277399396743371584391309856834288593832167347038615720958631721105798355409950042274579470493570557664327940167256574128401170508387794567849401391281355178581657514012840227240697987646679441456719662776594835242273124812530430295624867095438478667312623502129801040124590463618790224789965789274503443567147889609983351804887507353945544418250385230108152148161859339712733318923731128155547425429176349201802479831010154575784862563642305799509265271849811974993907934664294876082057320833172856544210367255590745181921222228876371164586236166323783961729976052508680882724936486702800931049963377958264492203913404873678708516742369021)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [302259497341767508789905085,3410828215470162235472600435897001225115972222933249314854193182197482,24989077512599129068293972283934443,3070215826380587320551079724781,4485992062660527855,228897580320224632191688823225385161051866001396440290273183465298677937915632,36750111991717219190514,20771653705707346338470061759678196,24989166711986083212767897655887606,149809359850769553449064513888152433492411775141628,24177870319380635522144524471191293,102285100798,696981374102832883203326639481998398867201,139213740610850934896288347365232899535729847387916,85080734143412212908225375046047024910,270832001112411450280691473,3981615318176515858,3981454773641168661,4269898481625089814,4630221644776752919,3981659298641626904,3981646104502093593,538793986901787,223669134248026608568682272,228505427822291087000520485,228505427822304283287537450,223669134248026611790432047,228496573277049315358852916,551988126631733,3404994012746762040,393640733722425,3404862071351428924,551988125058877,302259497341730101502035775,420030623598400,3404994012746499905,302259202013680962824390466,393664624674627,4630186451814729540,4630221636186818373,4630252422512396102,228505427714204695943628619,309521907705524744099874636,309521907705489559727785805,309521168826841096689239887,309521317409670403855238992,309521317409705596817262417,309521317409637418506405714,37783111678449780803411,309521317409705588227327828,309521316328595364502587223,309521907309106805178386265,24647768764693959984988,223660869926533203548227425,261155133526670053709989730,393664624478051,2684468656881682277,2684468656880764775,2684468648290830185,464033369704298,2792555049549383531,538793986377581,538787543926638,309503310901212357092591473,309521022117447701052934004,309521907705524752689809269,302267467199971058545215350,33501971603150743553913,499230627219322,499206736463740,4089714909279242109,499205662721919,499222037284736,499222037350273,499230627284866,499206736529284,4197854075820394373,499222037481350,33501971603159333488521,2416724952245134740109142935435,297431763849446150641567628,302264220284761723036845965,302264220104600132871079822,33060546916242464491407,4017696893364422544,2864630235773355922,2900667821904906132,2864621430015543190,4017560546137950104,35420937519715296003995,24647768764706844886942,35420937519720664713121,35422054412444897626020,25238064575053739509671,24647768764706845345706,4305962458183714731,3080695257157224364,3080820601482790830,3080809606366513071,3080809619251414962,3080809619251873716,3080829409655310262,3080820614368151480,3080820614367692730,3080820628328368060,4305887691393025981,3585291941550213057,2436495720376169349639012370371,302259497341747719458080708,302259497161586142177216453,309521907597407567254341574,4629977527157016520,4629977526081439689,543192570939338,551988664092620,551988663502798,551988662978512,37783435950801519593426,309521907741557948292220883,420047266596821,543192570349527,543192568776664,420047266465754,420047266793436,302267762383909433500452829,4450046865303357406,199496669594856060234287073,199496669594856058086803428,3675247393647806437,3621327334833539047,3549265342749100009,3621327360334907370,3909557724138588139,295012731618479604097107949,295012731510465797989484526,295012731618552189046376431,3008628865952401394,3008752011254712309,3008763006370990071,3008752024140072954,3008752024139614204,3008763034288736254,4161693336330782719]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 125718304935913534802894454555164829493025950458308054662186996582043146739496735360851290169926602624791248594570475622202031814531602494038342783504769900651043592298588987425206415928362833156369802954743012543377415514946725847800523127830250980047959921550320204174765602546172802734763677529870296368898041782135728849419397077155150090062464747063595326421301427528240774395882837611808851666986532383488137105562054512016467242417954378969579747443760995475578095684743691635595090212621072634983479198661855855133522169479773756185596548284346680658829721607966943426036378639596894885701890022603759986919109947639887989077641135933029372043399638376083058919353486658504189931604256050137295257516300462561375192990843427931439903533783326935867969874032401090292885800024569210504763214123655317479675584832143710022505224211755855095290840617907760223456511789655200246638218370529531524341392615082442483295829972245328559932908069204827672783255680727426409597053936338770753584843249293622358910405195664059111520861481216575123654341180232448916456145971635433123367666830213969440855398339285579249888832170343168232359214486268071491327498744137296137053944568132230452942376162758259490424370716575152281191535874225716869571728956357971589240267222529875877959046009714767326143817462655293217886935528097670539119213530771102949837936594514291399174636509806157352148516588237058615284732208902150301461896456894789099424354892103939515481017371187159102707470026958122005309187737907672377719571786862044010545400925370577750982292236428464497826920802389317207421097375124629764037297626994736366153362680901000983985312059724632942578225760377253608492191464751295425722604672292154458970276918537119643010658329352841864197836702935378809645058280611174244861437276961561656125577920744583737675042444100763497665913074064146578448156891291735267680039314358286792991996562358702195239019104285886897822130370710848065058434221392084361292733974431700311706256672568634334165568802279077933879641314770635239561686772220213178301841033167872547808010193340571905662209542718241224892321699807539131198412587066124412432988243971926641926817277741167838861963173637937034676417823651207678249618833320856609074380906357892770134182616266071914753916002459924317947607929451323713783172620351701824894086868564873448689530709362390558046125049128919364925249363728442561965100970766765495987214760498587449376345731563633465524368132125869451841230310475762100688591111497736727785569219016683515677853996552447195097419016428516421127717852330253020097572507326785579521200717619124845768598698155694979328283670223661170270985229202275178731079874332330399422546331071655579254037354624499696254710290834968547781839406516637190901187384152970990466296453182262009926449312541363635200963663114361060219512861649302488475133508073313153454737419686833549202779863566672367908590539145396337951369710665588125462282952256578283805684941409222707242468121632461957767367536323468124915502683137214085912400064818681378616465912205517489560882800991849362155423171594200276097400381972206409554331209969012673210620415010712213367805029768281328544370966391111692719525887030582337485541285962116242605587090736778550578003246076427859602398383207265008654137506515131589928)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3008763019256350720,4197744124655585281,3188915817355167746,285334240503047353600985091,290177175409486956194088966,229723652944902799149254663,309512757039468324679862280,309513052187373504032688137,309513052259448694551627786,280497946928765282983102475,30506893262559936794384230951700493,4305788717898090511,4305718349153912850,4305788723266930709,4305788723266799640,4630226043360200729,297423793991231611942422554,297422908439403290253019163,162181556497696453617683797966828357661,37044485240390422317086,2436488465935591700976024438817,297423793991231607647455266,28042366006442390669347,222468326815498380091082788,551988126107686,551978998253608,229723652836627264711313450,267190906926366589356525611,464018068883501,2179028373230283921283397470256,4630116079847360561,3332804472480745523,2535604668584400202544489121845,3332804476238841912,19959753134280950566036403993200699,3188895999033886782,3404862071351167041,538792911587395,538793985329221,3332927621542070342,538783247910984,2684330109825730635,538787542878285,3332804475701971024,3332927621004281939,3332782485469415510,2972595670350055512,3332927621004806233,3332804475702495324,3404994011135887455,3404862069740554338,3404848875601021029,3405084197127866470,28632319499235529214056,2684437870556104810,23319477062011076921452,3188895993665177711,4269685154086537328,4269685152475924595,2972595670350186614,229723652836662449083402361,2972734208815286395,2972734206667671677,4269801718156773502,3188924613448321151,3188895999034017921,2972668251002521731,4269645570057324678,2972734221700188296,2972595668202571914,2972490115086305421,3188689285479155856,285332469507516692287604881,551988126632083,4269685154088372374,551983293221016,4630177654647834777,4630243633935435930,3332927621541677213,543190958164126,3332927624226490529,3332782482248190116,393639659980965,3332804476239759528,3332782485469939883,26270001170362353862831,393664624543920,2720497445846665394,393640733788340,543186126325942,3332804476239366328,420030623467706,297423793883118828311496891,3441097576556480702,2900650252535875775,2720501866173319360,23319405004424555055298,3909478559836293315,180151495297745367801317574,538793987557576,538792913160394,4630239227298990283,36159041524852363839692,538792912636109,34977260665727725258958,3909588510464166095,2684437861965252817,3224940212033046738,393668919511251,393668919642324,3405114987748411605,464046254606550,4017674903131867351,464046254803160,4630243625345501401,543190959737051,2972734221700450525,2972734221700057311,4017657310945822944,33060582938434899527906,33059466045701002938596,310729357425085795874425063,2684437870555187433,2972668251002390763,2972668238117619949,2972668251002783983,3657351735416801521,4197796888597252339,4197618762344843510,4197796883228543224,4197796883765414138,4197618762881714428,4630212847609858301,4197832090420267262,4197796888599218432,4197796888599283970,4197796883767380228,297429992853889096216692997,287752387290181798286280966,297430878297604634275170567,297430878405691025332062472,3909478556078197001,3188915809838975242,3621195377330112780,3909388381897640205,3909478559299422478,3909566502781339920,3909531335857555729,3332927617783056659,3909566512445016341,3909566512446982423,4197618762883680537,3332927621541153052,3332927624225507615,3332927624226425122,4630212839019923747,551988126107940,19797929655872503819723293088958758,3332925425202252072,24499978430414692043051,16308879769778776291333970215586095,309513052259184775252429105,229723062036479717364353332,302259497341694917129947446,30507289400954952147174474691397944,302257725841576379597605178,14929616436357486114359244732942652,4197796883228543294,33501971603159334406465,22138362821424872442180,22138254743830445443400,4269685154086537546,309521907561374354469701964,302259201671372181002209614,36896262505542622792017,26271226347392419580243,229723652836662457673795925,2535482557924872072731292911962,24989800474418070210788005243406684,309521021757150937992022367,2416686261008466443715965372771,2416744297419719823870529915238,204716446090554823892958607479141091688,2535530919975171037148501789038,5885384555597350555713420025361862682734237450964977830256,19473411058685072660197194968877427,20771406049994920781076272794880374,229723651539590572028873080,297429107121780425292925307,27586226269958409709451942761744765,29074987313809031055742,48213070396196785709869001287460393159179926842402959444920704,22138362843415642261892,309521316436785116633450886,9220199638904512703145681056144708488726045123383648897416,19797969246970149214267110134696330,309521316436767524447406476,229718043657255400617298320,37782318842584285464979,295007565881622818643397013,222464489172058329090509208,9318494853762294049629396436273416801824271162985375484313,162184964378315537728825239904514787741,2069001871613449264028400771695840141953439,23319386809697280739747,2535598623363961233236098173351,4269685154088372649,20771406049994920456817099624204717,3801394362704546222,20284628258196744309849920029575601,20284608451149031329361088131975603,170159114992455022814199949761973111222,35340176819951927387896349422736479791068374459439495493251276797211625912,3235529323365742503961386953736490939619553673134866863603397637884346,29665679396960923830717,217132697329827822688042343522937182818471053431261599858477508064630090418622,20771663541523092176202256616802753,229723062540843293210855876,26418584129381019339206,170160656782403490482611189653387397578,309521907741384206396115403,229719371822828707705014735,2436488465935465547409900456402,309521906732505310017309141,309521021180690185688599000,35126222004113118546393,287749434874240527056587232,112547044731221815246252158648963296593791482251745,32025709556336937322978,19960188889174779182181084745189861,297422908439403283810568679,14571528655059473960652966421583545451438409203319162173053406902423465933923316320746,302259202013696357060921836,309521907741423790693763566,1361263734154008329477326439827453052275187,8144428453183254222756881424476786130707778042443836451296854270616906234505227379422805655210485,32616077505669112646134,19148615211295320786583016111524345,36896550735918774503932,5526996424848876033492122794198992074051328738735548280843527105825277,297430878297611231344937470,255111390304699796128745983]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1278941417062740177104652572049150985137790189519706565701390879691800768921102413675277173298557373504078647187181394698635585699975292081322712020368494489336129350754571315750294446323279800503231250641285470572214215786923515790041287877833346323990389253106678041892758100900011637415588701870213473086027937486458912545552715121663300669536314885850215911857669719759091473308299578322048025504701809124276394516145970375130542473516199504044127362896610069246295562490945655898634080518312273925264508308061286293738003451946551199980973405899709890193136867247256133093920659309979305150430904070858143336466906159376807731543355705934221859449449382553310029569428574263454673534508720174065492157849172709272089882436929265361854038149817183048777086755259274983394033820845606511082476755174924343690009499538489231043931475488997959396798995871706797054144820863782314860933741224325649971563766481083033968390278707344148140817605250815510676356743640670254414301738183929014763023743720390046785794451666785366423216231100510618791816815632756050883550062547791440359699453331582473821478368006001047187393375114021478258963329315888813769209357013664992849730866362374506383485448653814933192012512531797339035160771648666297960574511183086228324358328798425492408312968697004168700423484689972425502096751449495225989757219140383000079553963991876577602708588190848690030222808163227141512936572349611827399946329999097938242292634647258783871525662911907663678831551894507151958471024076692871750560382658383623789980665100467686961058826228983652465976811216050442752019936487993428960076872002452823153610562935347883729678129673977326988552869991886225856335977353808481965442166163921405500065470864032653499625227648232677132156226024495885487589986081232187052148846179177808614934657149012208224158333197987257215665473248046436890767316984757322236340713260087588305111160485125568510650660331123651505572111946036562814836582614959419090346916687526860647275012955857976720373350077970234177316354359481828994378238201021260272894518438728365389216149717981751350115029222118279043179557506710220024497076778226130239814126157632116043587026307789578366242970894079695084005725651301432995605189830407022664382623620617361420904489780921654321517993959022488135070445323140511020545718566572048061411773938466768193870364217744683730927270258482183830641679638351523011968299531344477746135922321056846008506654563200518499576914927141959802091466865034308331257625480157468130679386376104506070325401200725515970787365923966837967653172466001160582863958885811679700515753620296788841244220438962030456239400517477184351797295592359739948076230066140604082191311579639878231385361890548172448948202680987394284645126134445351260707562199626043292071527388981906556277646060899402508078393824553002844760541745212046526114541256628494074948274074358444964402981062844994758520115627139375804122053092505859374327822142315851205861843500952698475795459804579710197952369674427213968065540725001881363770372430953691696449730955473188143673681846185828237502008224890158280028069737974589621813774422556989874549553096634949843842990639420575301492464938272645529810417999529551469488827833131110029660136889067769550627311640213880597640129974316675302228420964365349285726357022927365488972573832955263860358321487586057989352008945934016027187451567527693457700572561132606515435969478030176884966438648830411513166627388429798357224024301815526773325812402589320999303274694448039095969869508046314968016731634653521638253283836546435321618465448556039766667794743535014179113878572366856624945179230049433787259733596842866293207114931270396561853165193026382063066687360701564925)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [255111390304446878120167937,19797810801536521937337894925257219,1094479033064837486977874296579478338849284,12583276512206395524761266232162893194891577106346535837131967838249257547730360476206978955004437,27156453775780901243421,37782931336518767954465,3909566512446982691,223469052656350615853450601685020149346741105294033581808206710455291113032228,124345380720032760964309247694167257618995789140022273557189163415997561678538248188512841,20771604154251719831275347082103371,2416744287382799546939723795023,1361287664152759255295745901274572127029846,2436495720376169354037059406427,154208622293269348842152407516241119846,297429992403498334805445226,490433462782571,490433462651500,420058275629677,525617834347119,30587745598771291688005364313901683,3070233959825105641224507443828,268414002007379775994022517,22876683146655525816951,2436561002960453925088301566588,2436561008569111050928561932925,2436561006207351190410150890110,2436561001483687657650998889087,3733733552221550857218802993794,2436561001483687662049045400196,2416681425305836516741895047814,2476177507677305794711426583176,2476148492572768019728827239049,6130640734375816887232296913329419763787886619539616483982,17710874126709763066517,102286084758,3773381488715303467134850058903,696981374102783336587683127520878750485144,3763492480381408725489834445467,2476167837747353129880640703132,170824945994332724951062966655589436064,2416744280889203348413743516323,295009779274642124650597028,420029012855463,3367337155829680722554127010473,3773381488715285452721039755946,85080734143377154059456550792464059052,2238449494673260472846085081773,215212115278336835681143473,3525939765605271714498201569972,26505456217012162298194574396758829517384701146823661330538497459585206965,85080409565402373894641550811883784893,229722176664830570510568126,2416686261895963906239368547007,116243090112,25962752021863695295038100595460801,3109852876785534289533557623490,25963356212765635972201868583291588,696981374102832845722641212280020828736199,25237938357724262517448,1862014162187443454571139713741,2270080311458843343,3733781919438559598892255464146,2198847496917679060544667863764,255107700018984580598352597,2436534406887480372791229106903,4100204916478988746560422628056,3367348040441701879324831828698,295012141214655422101899996,78433863403456934176259075675624458982,115168037607,31141526850896518728424,5709682305686148162003793782183370702419806966,302263924560206647998696184,2436457025451485512928756681468,30830530399284500837703066202327805,31141527145600532695807,5709682307679990185418325197441509926351194903,2436495720376169358435105393433,166168915966497547089565319849223998234,268414001088504703246748445,36159041533649530735391,10385792185695836269889766020139813,252563705030938630862823896467777964838,523473735339212687660436263,455773889440793453876890408,3060342538067312797528396548907,2436561007091750057628170210092,302266581756268692611910445,302266286427966640489876270,1257216602299516447993641734934526008560662935718415156,921981742036880834194885165482206610022229408094964536,37782823236945384196921,59861433933177877938503104520613256460077342090579264932891455,3060328028448395935792596405056,35422054482813641804609,1361288994354340428671622123066641222126402,664309614093431903036346816948395831872324,37782823377703542737734,2535603459658580587915314547532,37783453952021460962126,111412497231,19797969284462345914264404980550480,10142066510860137600106537113406294,111411972951,3535696996449567440354935982936,25962128096456232308585561372674906,631625224633337783837866845523132459666269,154925819843454485548718666899851522926246138301283,994192926413971466358042658566401363269029935926072954034373526794862116540466268069465869156,977878734784533625859402521293061721449824315206512781198376011143494655523943137448855260006,642530211029607760399231307950915949742952,25152634223129637695820853473495914,3070196483567473495281719102317,24015403058947364315243420790770543,24989077512599129068293972283935600,16771499890906812670781910516977536929015548789,2436553755899925141927996181366,3114393151764003933538145274150850071909219225046820211575,696978715322273215515362268381656463919993,2416739460830457217862635637626,10385792183275918631361845849279360,510154625839853326563792850929626420923752334169104977837379341187,24989077562165678022353925388422020,2416744297419719823872677399429,19797929541008758921864254892297096,37782931477288739359626,80427705803212490794168719457880066957,10201218300473376920909326763647431034658673347777375390608,1238086332150018865164924668821,3060342538067312797524101581718,3525804365470518820070296275864,231610683890383154936140389509986178433831561937879569248387281570301763046317,297429992853818712708565934,17039108837282380971061574783131665621480360880,9367540713824520818099693546549743730491072566711944956849,680645826567474810608463695609443868527540,3050435390384140055417203772344,309521316905196859664518073,91351301642396645926135422827269756965287271123904,23319477068608146688961,459410555597603895490005954,2535603459068176440475290061763,135406923749274460909161415,2535528505667360333466458344392,30506398122813768730704140727700426,309516889110017669915691979,2436554958774456262798872366028,1830658479360824180891968583148523160539164810978639239462600135478695768640900051,163505185884777625321891858855469140956,19960258221071419885235932112899037,25962742190879372964781219954838494,5397422868256738620907394854782036657358719969,3050435385071477768792365124578,1239275203828679883992106739692511242123570400292064232,2476169040031660489190756142057,3060328026086924428792954506218,309521316905056104458374123,380174945283691886418230624285992440418605862432492525,3773396000105323967916474649583,105504426992,152735128668303742343692215488030915351983187250167,37782246776193080773624,3070244840157428127491185921017,691536856150918682757514427736453093837823]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 133506725979066407945612818736194906866417706752109281441053573606775375958884187331334212084648602734003504667846519927823681227226034436464187142118487121443113892850722903012675690717942935727116445298258703791431468257710088417575884791113847116511053421446815708258328799140829035442615667787080761478076062022818276834304483314313085058864330564396405839536506620441247704528818287898088930883669937266202137390795596380829984191936540798530339901576112323722619014421091613756705047604433575540208243712915315552695094089944356905194172981782975503204464710424692407605338963631665896196083994880215904684736684401323036888859845226381610852672230833125156201260116100003672423197312664172842101584519320759738430726707429502493086068360184289745740610106925242515557337576844165228816171253675841309659255420369912140107972524825439030172000231013019940102241912533848178523650506682414286816486176257505372604716603851002289253600519547776539855389404654132332836253881501750712827303116623674576508015240024329205240181165388772144158513596435471146112635471180749596866058079404274532056110116994603272691419870111127996618051603177019987461518772020036091429466343793953403432361961796185750336538574737839439412801212161480368376760046461206701875222167530412547168070106592467487542034636493882646869807871854136423765968958400794534330858241090446594609998294679986571156609300056224082842885002645904248176542636070287300097629459853374112860504780028696322140445005053293055473671235996343238207758638262815205454997677036219815423418145516875484916540599134123421432467705040321595508101774282333121367895743533956792758837463224851082950562678076039730115172378355872137118163957640667385656453681110169974420153483376659181541981351800194441057022865573729575168511715469079269157143684562765001612127608044029015861897226035663536111757056404743080129877368773526533721280406533608248854517131288589590346283575285173522276024193515739004690238424514802135857308021896221470269173242897458141137779570307405100363028931567444148761637883466807234686827272992887057934444490137591672986485505021710556472510321348544868738792670798740426900106458940722766518751197161031184277165859575971326309328822132775028656479176866517308923679539511044457201850002715399099606832078594111887327623448769375070306963681810839672108356018386672629567557571069386788176677604081521265697120702760424110265668859751531118450816978092446540983275234977803740802591936761988939514550906629441172485431670864407292659200757662828006935152506818314307240046282306997511448220101024900437818009235477266214475353806022054299463734160111179784657681091424796259925217419539707569051065872531909356629667688130579901141060333375007870089414733018763765129015703805290980884413766679389667452448763717613805239841895901713794850980526063430562056648952414065933411070385942585774040706104538388823100796548543555862823266415482202694323030118290751606001704915571363649574761094757743554359280197447032938417090901165347347265159766454579572279352221037226070098259868919399410014750393230804837814517673252524716182673083298352062843488297728634224419412168932461183939445415782556215908980076262690382263219819625981266644896965472597737645822907268224409756705912106957629730051259094050868217187094421683220438000316623652245917880713998130063060561246683645)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [37782354875779351006244,1990753878692167527460882271289,119369962742220971681123061278900594120872212569067582348473409505155458493470100159253584,18644517419144028249815057044126975326549593178,65624331021147831963762625847092765238584493897223471518469114429161280205730667747874343235074280556,4659163627484135618354418036256620144371101229330077633675,8965591106665461183856938516129087990931573922,295007565305025726360734896,2476167837745191388865363332274,309503606049121927511756012,156864319995978945950816905224011533554,73446166947294522046476676377814185596773341646108,237941385572923511346893051401599700253,1778766435494260420462435473242738239115094341109407417377858148803918729380285762,83086567334034467470168429595183435076,253892933046530587659153431943856246085,85080734143412217483360249268320095583,37782354875778276871542,170161143728586561350351380676416425339,102808794847396915344755715784887199826204115596757985911428786723475119729935934504758582125987286398,29665265120745282653568,2535523661403207357678619348394,4715970748995312197577999634713725264438460386700210183230155727826201723553876358455881443079810016086904252,309512165698576534438825407,119370994807349091361613049467171097204939427796063637485481508820108421039184040403324354,119370994807349091361693944117919160876213632647156954944153142572675552569562048133778894,38482999123059415950587193490773753250799621398010522246099849566338364369249707080523754094927045508351478517218,19797969246967935514871079479037413,217132697329763636359368426574394687559100795523006702164464219529815228599784,85080734143412213646149181190763695594,295012730969963458391592427,977887189461803756434334101235065628302863792505353318281064520274142480074349194105687166456,15178909129722080303688946644255582817457272251239538879962677894925331912665909710335]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 68950375139814778601277379763330073189752054597693766850146873370710049842088200665346203286879701952976014349312549051182091958801516057610665977045204875201978885718349685818071962524172018300090181731164782701764778052948958833422499072902567860703824934197413284348163945449745452634956883822233745344087854067317157035147921035621663747161113235155760556686880181386298152966213962633744397215012006193454829620577416886981912038815067975902372823213164116286593751654527389214411746890858493382648076351437693932027722794393558178089609343698199870116265436055928735664005415238495909529149791684842550289960509437599719927961117653386933607726193463588095883980858223252196001155998246967823603144778469569357503455790477913705155789759221593317329095717265251438375706846265032031401392895597200476110895248154199287604539230927687617466283664992044484700794762603346147020397603604771001706241711737767235818389245832314205572213989881155746789941927555146847912957403577445368152682963637046658919587213039220884037663035519718159467222325833846398088089617524992184076714314660355517754951197316217505043690388898235432003586384771864330434733130434577598203837715389562273081895696474446852002821459583291367410940052008529690900333124492102828497752118714023930555769658162274461519871995263869658850961632987994624552734477360626379559307940371731803547235384379138192061998590232835488404875862463154242163916548457019852460862079048814371183984928510071507954078251561156692749020927089229002036786337284340106526037858203753023243240394483011178162369515947460291132828807982405588041655137949197034129447598378895924840488089456695696796841512841655460697852253167621238744215191612244502162981930072115681213987624720683433215822757366534160779532576720165432110440352024448836970943668632677951503226791924745488850655755866166323013925117556709446718455292839596883276964290707907178836657304760032721549802930829022687937594274537117896253728389027597861128995798693282653499165646899735441254039820852374672025155145682226190294418965003514587234512581129248635895461158316527141617158409433738113829485526783686173489406504285509922361747612933664978934105421441408458431830536177281736898814563511076526637086283316440214294996538272797035235977544521673406621604469935484364245106892728529649373055444379482134481890454854183950576716641484086026293476086526496091001042757109528348387963136020090161482503601097507429279719184832358473437466110451179476260818431950160872505823783037753862698834892443625535324212156104512687894578885174887899097423525936036736922095252287344476388594694656803892175296676263272867274018772596194471665080911390235412924564433445928402655680804370116667365987041234526135894289367908389073042375684383586283091611725771629973809392271021991535159885566745990369838433355118860110611398741949277647665570899123601082437040346382780)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [19959772941321579456357981559213635,1881891328335020603547405012549,1881891320659878027793502326342,16308295393163787091421410987626057,295012731510395413407616586,14571654639568980879103155452535534326774832494636674497739441994642141220343024373326,280500455469658972357283445,14571654639568980879113030287831928817897171953998651726581194161703450546098697850541,2535603468218860605868668309167,5397411960608316209544642996008855171534311130,5709671415985549354707040990286425612628938462,11463263677204340705106874959490401371073171168,4060585991253355815747913469716,2535530923518062800807100436287,135204869450980281953560946389981287866777151819585,14571654639568980879103155452535534326774832494636674497739441993756607432812418486134,119370994807349091361613049467171097204939427796063637485481508823735198335893943027027831,3525804365470518820072444055426,295006827435278172752596867,280500454478867054335774596,8544926030873102133336521158779443524039120974173031139751748901608927666359074081656387872411632,5122811153893719129407730853267215838772204434714446289499953243639804,6991121380705471190170589485557547711235600871144179380378207590454964798222353274272956650420456226340753407]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 45958147177176029861699267670789163345595990189845167244142319369476429306420676264564839437231001223588428129384024356694054584560352703192054392209542720299244557628733027489643386718371703969019781957474061871568766437657111309798713109722604770166900460954432498861325905324533732818639472051924004730953187019890290014573184650490841210818824181099937403848323819557469924261882143268166150087781148995209559059205962489070344390378827543703367749088826838196871701285550744705563056211127496863912361183934906092994062905692509831318398273492653149503120103117180393072354325269840360169693111484201168302470103121454909948402682925488964451699109571661750524468362816640897041337971945582860933523378639776278121580419993567239913426700197068113378601794559344729742165843086811220087728030624968535927457032159930787415873554234007001389381976477168428000050975384676187403648058175777406288562361970537955024568704173075859016754864179197204385792948541530219948945585172297838120930593970217107053216437168128270980648532726465860899464036634006434716986040402872364705724783758944915029837390646022164859296895000504004155098740579358058148143412170472113184680510633129304506477578311558007334086573480387630568337554593710888407873818333779343615636503333914438125917042879226192987611753696133679592226657784059346841347642115278316386070003231668249522794713156985810011771308395304670459340144116220739222808198653646737466150734720156049829518425710989049459987417830087855370883486880102741327651031298298157008216850669676880723908993417284372199602592262092309232553177264021021722466033611935681262789130658226401085527116680650735278617276639557724348916280523349467237915358316295275585123956453670823275159849011572801509417358482423025268421215864784201618283005646141794968283886926853705144321404317892395436900517938217633444292064566071941344778893931503199715035337253585962552475809769433060735920192959634965131545211367811009072839658194362154450691441631593612940224711829703877568727020050573421175187299082146622975113995158022637765772069952732067451311034125526420401598702837619456874283312987875545158758761675352330452928180847183148737901142081445435812802314885852417225750458244418818094723731718857758218402031187958768254083255917382942684146255785940788867696961590451234779405826221765882527835612269784451745660426330978751318708090737667715203197922677175520818970115407369862301919967164284288274078413510020244974466217464644505554543483724074964578310126104193950322065622407311826196127871599545339776833523887645796537192340523221591058387445344709414096800418319126486364013808848992474388224311514785399582633117856538194765403183834037280116862826126682938102260413514009875050491996545969002442735305692599716936877469522361256960980487070835287238746427431790326260136)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1881891328040485209912439623763,1393930177250841719617660561489968872870004,20770663211000237664692967649857656,309521317013296446472278221,229723062540966451398529291,2426592200061886076538619449614,194659046629931421514092816,162184152774844888305595464306929193258,45677368190949369993752153367073519962155180806489,166168915926854448217300275784241008988,217134574645295454250323108621471141677719838837335623767069427705290582577503,2519852994501330176052259396200782160880808381841288793560754972393218806310162786,1393922861709602211814303167871899021365603,30911660032862813945169569738183014,2367171069615529478855508906343,170156112561909234543367636710230610286,137392037870695274064825369497192414034984898449778,3763624253738522702411986784628,2416739460830547430605557748150,14571528655056270957168342441272045183328384677211045380160295960178794113503333372367,119369962742220972343812040207038189199158352725524203786497070912552479610875278665765332,119369962742220971681123061278900594120872212569067582348635668780775746037247048994836980,119369962742220972454239981755687209798114446521956611025714814467278664493475666246554106,5608343615062511351682099502263425056314886165099208107591610051285503]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 7859404787540938674024461201828065407433513564353373914644283164520389778689528822766257218179327958550572527774000171995326722091561577489737952760139818375256567274374994620940163724826090840558374785855009602443450173128808531755205086297227058906880944582961180392116043549590703273628355038416673537227448011572680539274171889858727655174567505468642142944965645016116074783628413958625109884631036852858612180506190218479818888211900126199572873641554374088782427748029788250607470276499195224738845569922195223353048040992583966441343124261672849405085764436820413818523689178140289194793529226366280575522198031071538394794549830130710372288976074639240523452030092432969687424408811007466442091888475524072277882882120661890321035334645931943078170262684766161628991242895592764955452384494107835872116340973683059465465415673978926371479429742758424293297285045699173917599180428821068488676216890579622759583230287432256752291211465772591703329002774840911748741571702723968020549609949073093600294473684881688727396463668340383294275298472676159389584525544441818794900610938504150690687429998426649685575285276397988851755380680630144680532850810270954492566102752824114489749075717584115718894264230106389149771093437471699544951895547415994796592569388987537071417026349896769838889724888568558025453701272866940583009729889410660478936157382480807387418041654119748392575663664190711823332381839922877709467305099013513883971926091591239831128742630062313472667826994228398405035053433203008906760347214638781293615428344203599015730542473708803926705018779566994844854776106511576820519500060945093711826128978232879361709725838138927059630338304763947994849709617657755365445380613506879855565615451185149573771554518604722859038782756830675594066641478670675095048348442747644841669139835272197496972175872731906948387157586959304151376101081842733746764804424927877196090697681869722577363954838224038973721757349162461666892525460525462433113314491802794478572437291773138147884643779755947670843290647958905068187155879900323220490681533115304890957639512679608732309199715731166647362227366595781795448966929808106407519471815449675367162968377834959239767030809949995176746789452850089202380732978222799720077340230450653517587371974269198990839469176506016149480946926225645149897256903537583474009941939470628713111562318772393273603579636100863009033840817346234425798163632364274611233733586952680514798323246349443515779049396416457168108961076596267685213153749455646051277685858435155423260628238987981766550740554623993618390714485658855191164147447681189596535362003286971853686611693100994512212221649098074409267152553085679773798210749435032341851263026586181235820006347846634741606268943334453468625417720812929845163818731132256212557323144437279378999293323165123023618555006279518102617744036341934789536161752265792022316286524436664949923404232034746244085184019932)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [84416120135575130884025257987127824939,2416681425305836529936034583136,2535530924109403459470811222638,309513050025372972871340656,114094822001,381782168697245878993182965440528141681068449965795550505236451974,1778751056525423700826213676913091452730778046981507276719693096693089040428094133,2416744292843810414092145152750,1778751056525423710701048973307582575070237408958736118473068936248076835599864605,137392305316247615877633214547828922823373548704551,15879459189946867707707193136065737963343074142,265987146843692323823244169,6277850093651942406001594549551224968597737705475480540056,2535598631481681683525235725255,14571528655056270957168342441272045183328384677211045380160299587398974815159886730235,26505415691521103998078748021779084283776059794012853683825709436480836607]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 10356583735793292840462882850772619022816156869973276005079044021352041398209274630308774498588150104148666708683337563081961233634577502414783459061090617344070459775115170120009051015960978877909376083266567319846955399607471468536408258911297657198238201677706632823592057181354194973689910045859970373196039069297525360083252349665032094686649701761419093518652317600573199402582405185714363613987667133321077819858238006887441063635001742302695729851708308170664906972741105408596436916402836787438476106864675433067845485564209449460111713690462788666663340838727360047782115734658897366249491104655002991971862645585050702710207711573692937674988763291605224615285249331122326228889682399780136857872169537350715982930295301701646604255534488165199970570327548294525755764315950877349354983602677395094404449917096963013351162407913627241221083827265280355991303313468006250785085207612440441538417294317499979684442179630404241503129859054513198124987474114759832598557370409525991115662796143105310119759816057570852475673414444900992690960315098660578267987834495272512758407841029086215998758575092708149727741987874274550299135328642879113839537091060802529389301871254226879789532517486784244789568095784283924933273992459737867641026061999732645312960442224546946693366399667911888703700893207023988081180082800546199719820058873116025283965265644956773292583678135086062610580923598836330564828445262919597508649932230020642900203793026349158618774661462280103136383087774188893908293335532671088409626656547571330047148597838529084715199251998269066211532520616270583687006136303357780929258492688819659543414401560252129150083481517567370677823866527199974788408813853150566575403099969844421782966660580679325125621093576057126040776054610833000069999067410441886172259060505357278145957299127069408279298225310629336980662798312470545878635866538075616911398896594846195074417022088150743538259268176256670944849922940478551639138696187584036076424987972519487522716486489046709378167321077440743436928335301196238624709932269887697133124363499566037536993848796144526087226055729465136449809785907468237257629749504498072636349811314550028376896311029861733766666238977556545198555118168256506564051395367126787169289996799651966392592624101205597680346946131259527949621990535794370641655677835893945861113170086424595246509597730630742909841298928840535664153978761018549512876608478036543023894541223158613041463672900345516374553840399512346156131982331380169567973715593038858238511231415177501263540290330948452962568101668584594644695852591084040040518865369434304404910357070383340151783772315670019381204842737078535645787768950716048901538692388790860636346435870063443810157251205157055806576393988960188925750620600011246336747887979263456350165502214927026370770458285898072145999860493381659925742632828)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [309513051142384443018302505,568753963763868382827240657091032364999460759868724282,50221473052707606506709027520201256724088148553600535186166910,6646319050536147369676808988569894228966823055,49017005099412220117898102602114214356354035881981236835832977,163513380423963068159845985589371524242,696981373615856914605422396938591485219989,217132697329763635354762411732555108975925054563172274990196803100240176403608,295012141214585055775708313,696978715322273223973710376501420252353777,811318243149102535327345917434779437159755,285340733216375397418685836,229723651539590572028941709,296214868171344270060180878,303468423089032045108417937,1778751056525423710701048973307582575070275523907550309960042587992269761499026836,1531970424166275757846325397665608064320502346483306017089402845921413713210795926661121234328,2476177510334213595597859083673,309513052187263525489169860,2178966710633524863049213498842,14571528655056270957168342441517253450429425121274773393258009417140609931294628697589,309503605760807985791784442,2047308875995705558895848320939808458069501,1034583357800764263070422930136754197681663]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 74692129060195035451779992412700474602013643603753787590797290805325130278626629869037613379106135321969818144997683998060870843098592508612816769248850489581617454908443407491505349202486932623630190994654956870875999061694014795383267331882740595884863878183757770016449585383998229133108395818954056761072895172906536754091677017481903917394736502776065430102806355876968166045708376700601059734236487828771526010786767603841512177934047128884881610218162565696187860726572316017381705139031837988732564423590381301206448154113012981540235338583411030633452930561609017753396407663376329830020911243872507627007137700885655709130603484324887719025848135231624460523140295304937448645282767882580183815832050662809546458183137046658452658131052986030764605266252342543123210091187360892102472507856674486435689935722100341052113495551010148903073018867827621221148875137040369717520150025213720365987334334397053312295945644426092791335606044111259887298698069303698848260273047475064141535168666606554581204379097180120682567887177668798536870461272958121930758163919133705538660038279910001497504842112113921662248446489313587379379853047654794527522599998211820654812496064854914316698867581296062095251631400523889883408413435231765089394447268758470633809855810339729210623734579599955865215404883648445505887981364501166852177632546796488612738732084627294416969974938440261681621674440761534568626513203602998114410187286777280056978432768672561335245738925357451566369038409308090994920414340001640878312836711808820983950592429003023567296403764277873474937307180045889482753505475174305868213007150882808943620447269273095076187002724293410094914281574755440815720769537285377016787565077946665564825942347945163835995453039745641912216452830932230629912119844477354397403349406805569959977527300032610237164635940229809123380062895358188084562562025158405362684324755835853037649078973599977962684122304566141022596615884985587774532445737312515898639841031974253855087441627424391201024985799537124859290663236753507960226984245844351614703861089605514279477627168404502275213162100269633759010106390924483780948795370446789391138040040088588820753230315597349441650278566967002905581456727194703796303089225794485968325411069721324234521990166572125621771550521341704804143567357392282683874768684023824361769243777484048948914683240335373884714941192487627465998569138430008015326301153945729187090536208836297680899144521073759318036151768016933963100795966242746711999493786220850897023776027298890748692564686986894971363489402673124527678484842923191089503516839226483568556554954143818328174338520441968472711542214211321624462529128183843132894388973559687892972170112893568373839945860677388349510836676009986222562559975186603393133279424956029770530589808079960775386697262090680897708013233842872627361791728016268678727282793455864059080191719228858919592578195794347239145)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [5395012939919215651070867133436331013632231070091063350882,20771069325467645534804701317191455,85080734083956028188793194526219589415,234555518670024045330323300,3235529323365742494981920893975423410176114060926023990837348093843311,2337511298315580491887725401968,19797969284457771121734125011752817,302266581576001563022153586,25151445760793682226557656587097973,103904789967077463486328742878734022352235246825935231312470762753527634928008682434544301473761515403,1393956098576577541857555434470402654263183,267202714842330342729111440,310729357010754630154508180,29665265136148109252503,32912612669078014515096,20771178269027692271105691356026777,2238438614045159419119593084829,20284588632025048371899715589756831,3525804363552057436403429169056,994192926413971462738877127011326431971152337007378268369084591317749116053118031861398820769,15178879471570034262119080137071654707096625166524570498182873991845124311532037789607,1043081789845999134235859231775443347738312010647826831322571680812353405040094166452051826603,1043081789845999134237073790816570717375315124083595287177972659877540879908979281077337905084,1361292982524630194153811987910175198173120,26505456217012162518891895963446668576162726367292903275437532025222780865,26505456217012162518891895963446668576162726367292904603693177324857907138,26505456217012162518891895963446668576162726367292904308545272145505081283,26505456217012162518891895963446668576162726367292903275275398040322365380,26505456217012162715090241695485216639427434460606417490603318666079426501,26505456217012162715096228006191724017780396753681223385851829365775456198,28383216507326164036441663803343372529771541940312570276940413705596622791,26505456217012162641518479823863156630326334035414804587944953588726290376,26505456217019394426649063727604815950117729782155852707606704890594482121,26505456217019394426649063727604815950117729782155853593302626406100817866,26505456217019394426649063727604815950117729782155853888450531585453643723,28383216507326164036438673936636498891789579329599909038269031962165303248,28383216507326164036444660247343006270142541622674714933517542661861332949,28041753415712228661206,27156814204506832852951,22138362966560944576472,23319386932842583447513,37782318842579989977053,37783183533708445112286,1778751056525909025942157945890419508751125778572410368074465269384659680529012703,1778751056525909025942157945890419508751125778572410368082928488153859018034436064,37782246789375407642593,37782823236932497725410,36159041238945516771299,37044484954483575248868,454574999821000794426857445,265995560072443506052454374,243023017191882102515324905,22828138234708842007016023958805073621059762218482815795012288577502981619938510165994,454574999821002981101983723,18942800450257383865150769058594470541012391626546774945331036017949315756261691381740,22828138234708842007004504422469449842251512753146238805309464260589042050773021546477,22828138234708842007016023958805073621059182388218618257340577819328160970022407034862,411052636774753270959331311,22828138234708842007004504824203960906268330819971310431498272474781648986643264100336,430395450176852902573922289,14996754262923871905586071878964371180504570419084004602889497199254492412262468212725,295012730393408147817814006,295005055845179983930513401,222468621837166408423987194,285340734207171717782722555,2436534406887480370592205854716,309508622806799680625989629,295004169302566346658437118,222468620774220138804566015]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 311115971682872932892382884088614823016187550793342360948939907136267826246584394775720658877083683848261802240402348899233919609943006741238143442449459935939329339425818981051664769022495616734164301166438466534353558616656750540937316666435341793411657964874870093113609783145551259092850837652765883310732143030065614703070218642042895551497296907074153420949000677314344162390820281128868977443824373989917597851346451503895005552319537187654416166678243476699848049673256301085440606975712775737043200536725376693996594644350490255544349138647454076523267180775346828043943577795842529529270986132007868852150164933301363718210790466110435995084300580389656583356917984339076442791618660129434036726611163640659662076327832937919841954689171650501483895296052038823815863913518434777973855602591001667589654451626868485772092659962387639698144972935985985742643377542944079941996382736025987346009289756603005363985718031255885626493901120805450871481978269139476955183759113973659978784968286972928937199314400714439167766375324113224293790186718182978966797487270477837435545460656496949303821801671537888576615816682626327423091323512211310841304586628102035711199677156781055773639784194595658873634183853791065409913114785672935755516978781905215752641110118415830981843256336162662541076824533981711438125185800733012218487633748646592883767813522919841456244308689999474244006209800180052456403690885208266891130461745014739600453360181695336836183251925398614257998425823425105749321668985957185808465539411223475909650613767121761056765316759496551980841426023498609119127656024397819962696864146339345240359613101806062859532816380989081891696646092880129923283177609116936182384053489734181675724542984926215684296631732952252559515863457614948971437797379081747380067056695778450363901232917146629804223713959364787671742758130315139689826470056393370260485898982030919975998933130944715447764493317520861317901000772078718421448112886605906022014130371807094807821254081615788369903767105484663404322698726274974433619669989599914364083659291352098307691945775602601991457076640418119774979623076722097857091552328984031082680710331042828798945839301076557389730900079040306498885825423997502265912219463510746779911556488722828227380191492376704366802570339136975797179950865912391617065334981041154796327195906824122001033741630508761504976989833200149668800377992302763554070848043463423678801331039401977677100598639091124404422418344915197874685077889891843911265910106706186135625765286477916069571189244210356072053476509135213776605335560892190870314804667943721777896640161811771965816395366798519225558069240915036797522391119284918398338248705556268896237952437362109754443662059053957055401416142049895447948827436615646109965335774773707621911084438921888054721096309813561531961724921205982589612455766207247704590867833538350623800168458083004322374238920992913969504665175762230850441102988395100939817917550189515153902406901234895334990186303821168951928679913674466612286041395427991372105704031887401280446988157388539293366950146075350081048)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2535523669077701467862737901568,3070244840157482172887079802882,309521316022434159706068996,2416695930350087028163940374533,18699966838729167731305583580525246186012361511470166735997411416023760317467100600326,2297882708473485950775833810951,2075211371830035985625746813767419863839574050262679751243670332916465205395478536,3367377055251668440787756963849,309521317409637418506409994,3050435385071423718998961739787,1267796895158452968055236777996,14936045860041818182206950823823121588011234834682827511489318310319693496617158858765,2198847497360905413836845963278,3050406367162404153156858861583,14936045860041818128239333237412649778857668371208387518728038202247598857205253593104,84416120105892372283584253660419348497,977878734784274206345134011438889089236824263843576226981595053898944468739757177264824834066,24989077512598686292373216516954131,85080409585209414523171599816181045268,158196469005401442247471547499281209365,1536044496118944766206209256855821923204538220989567362931148417755024231748200725843205216278,85080409565404791746280773473163499543,1303822394816813351466980751210620036098022503731276350254956651338211377183627055885993170968,151278711404868149090034268351580638156993426708505,5575850609245694561698136528190170769770600474,748369230270485459867223744302907686009261301921929243,112546599326177628046681643148717228979767884732444,7307303946921127678039929751021711137560342171572425938974,1143498622293032326428185247381558152072130437067790367,3235529323365742468041329748596037914330617966177547859751989528156193,3235529323365742468041329748596037914330617966176514824069463283783715,26505456217012162298194573300498742594196422378926472067322489793409898533,17039108837282381347396556389648739557519087654,243012685898154169305159723,285336157973496149828753454,119369962742220972454239991629920198674139433059015525941981473747818527888951046057154618,870825558235195,4139818997736120915357194606652,4199240119621819168552352569405,4278468282136083506145896519742,111410468927,116242307136,855432395446337,106578040898,890616767535172,899412860557382,31878135707108065433672,28041825482103433353289,27155408843908717107274,26270433493932590258251,1778751056525814666127014966213815954893483965051129673095775292216797223459936333,18595290918178687572046,280504144097781209816553554,22828138234708842007011087445182149860240425924138413310694439505754633834931912890452,1778751056525423707410039858665170490804954982743522731513220391356872248395749462,372364058473490014717532248,459410555597559907776649306,413466503827186209398773852,380174945283691886418230624284782629029144118770161757,223469052656350608019039106744531310741123337788313561596395477371148749953118,285340734099217268121163872,1823247785649635944384860040107967134436555531960038243364073669258362633484654690,1267801729533547841065360971876,57828314479712863985725609096101288040,119369962742220972454239988338911034982886555717511046153934651048880932081375231549036650,977878734784274203631367388324050417858086349922584369955083788804243340407371947481678796908,10385831779219156290539107523156078,15334650573902816555840999462164592,153191099944103148141848793889010708246158082305625375374355174486629747370973798794713202,188997401364373980290096798908623003785325419722467140436827988610308024519465147202197619,12549926177107001650588699225034132951698957081505777581532315776999398850546445246092564015011957,119369962742220971128983353536057299226875833484851713787377045830496078410511437687052406,12549901714770131008276193032033424499712403459133772357866361873945497728631299925980196373452919,14571528655056271038062993189335716454975384854190630896529278020417245673385939097721,3733781919437893022165328910458,8010770347274772294705838988149270931920481737749545954487804701960966692637722531665807309330556,302264220284728711918213245,2476177510334213595613159970969,430396040382586855653431453,163514841411177550557688542918784342378,1778751056525423710699241020840327705660593142325610286805439998917838005494274448,121361441212643000822441570807546283591783803161445426085723152018919818750587930600724882,217132697329763633546809944477685699331658421437310896800316479615226100898250,1778751056525423686015467065161201248924945788414207418249410371826966702051875293,70273440316249610844757606309208552007438614962874346248039012068738164539651189475970780715033451007]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1349913913960953054509565909852587751439334274631728582980098874716245125504495626736335519562826753964445284099877730814162589514300145322014769535343958864767213333153635112704792498750837754062336907594054738264770574302578666895900800821719107780068418886637100941184263215429085677443060798722765660695001495191403460243782641035874067061743238650921392933016687012465125362400409459161242220570065421249868094906314176232251670373128363052683866474157551661886744293672222422823097697889131081410141466186295538885996692823754753925896341295632770775123676241220973080655099188860411935189124186359725001574093935722445572310863784553084430054142366896853462470864653427541006680640985761198265501913020677861170848844551062312956484319469843156797953585429921884016549256676384327078623110085777700430454695263547356649195541310581622839232156558461154954757919245813382374329879226651193487387012784693205048367528954898269914044708128805292963132776698991280437158028763498307629774052448338473492615551628966839293818185271446296214407245883371466052696368790133529475757436615464046938813777102145950876240959716994122419626031824227571838664143983366364864371150447317829443016438840250817308300849170508862336814947580280109746062358260657779921378235965353915506008039146286393698964358938658946279028809176582081174479551986019321441914922604427510545502392651666879514022265850728861648718239428189856859702904189148591123031930756715063998358249831258066873215393808992544227489375030006962432928487710925289556479964811339510313859464506325701125050550662528901762208703331529299527483466414571711482102619621404791366046258702030059433538661406117548810594818184900374800742888315693797278304294838194153130513815847252952777012055691898466728804065569273878296801853046045088832214218875181728668982361335714462221979986052457808136781204943713557426028976381485371294044882369324081369439146632926056711304811442868963895740660141186147426708766077292349947412910322397149568637007601696460066427699712812537325699022101834669882768134375208225968892720039983559141609093395668991179404302876741242986618710528594560684686706506541442138950114681626851871962831418459521275849734033715375974640380498247903624037438544126743527833886015138146234328284679566128826572608954963120750314431792094095243115750701970334166300344260538027460579039534609715766286505088277905904567343774240997218665449208460220982360926524047278941523427507169489172946460246272691652640720844941971487666828191905152682879576684449591432490319031668180630481734397678224741062692137971136610497467501108256683359597658569887561404483137429208066810306326822264568152380111550660938576187706513084095526245915460371785162421990497787060435424258055312980990880882133161581270144032273873581631283585851448503649353541984125792337627941058464723813382868663957929317850813445093267374849394378722195844827826352575417685984364034812024527036818428155121239745488914221843889738386333825267021342580053219360847822741246697089846948528470348946762021232976193261251577502817646646026496673815625020246580995762480320120107180882223980943170198825836583652252798)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [297431763182829821968079376,119369962742220970687190684463994154313998777186346299841886306309908369885923074139380280,2416744297419720045986912557631,2282710795743306607823781682625326725790420136475794415384266493396200944997030466,153190128342869342054747500904994214196634597441615527378596285368548916218629811164076612,127329563149959658101610020950953668217820358240669265579167909459001284975817794178177658,18699966838729167731285836320241530677682090760772233755139197899194583163222939556566,1140481351538145740030682645361366135895017697120508754,139213472980127156596399954022987095874661098609519,3235529323365742468041329748596037914330637774426068975576911906134946,163510459935291870470231136093296450468,26505456217012162298194573300498780709145398839602257875042385888921181093,6130610800633287808589010862452756550461955786911572220838,231610683930849403009440164590676314449134165915929240946024696742479313951679,295009779274642124652567496,217134022505587711004999416522724296391858249741999520556968300828235886681036,65625265576596578950442622972124691624958125780699842769180742543819984133560220408412093500896500697,121361441212642996956951329895509063409692884129244872283445755028900463999921259228879871]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 422609429776275725197196395779497094760498539807084400251739356305000230915949958383690145924746972282048728240257790676002553268113254908356802787858479882374681661092334744138624409536138183572439319407563570452212971671033201136235567767913920124419650632153956190203244666408141375235880319368216315955270796312721707653147054643891285403894846192619475038192446769863137954188198327474223498035635473653915496999314549588698299811033933158548733086950383400175826130926439593486995058486070780001360090629189036604050024054033375521545216905697401423305036555377690854677448796199584231868421743587530585860234046072744283699793013616069936552414045715319106159994672143466004958457078536590884162716376008691250128210884083783485642209241297359989794054841244333785062628451266468568358889440923730346809963578345635151038110114283762542517587975079775859846763961527069085788870125776044725919584665237475150371063127701612873669686269815896878234749740353125148440257073916854891619464800334621530880856584622311000206341491222241141272140177610439676230161189367956916296323233674855552592762449442562346434423304431196984718189575260498952246212840446198945998433809629327843910307400856667438052251704898957590316096755873830299564760494359831077730367348823920968789086624527532686598602203242648126328353451171014167578988582732355857168953621975002847537579352951803543123928910801335287700872226634767973854041743222758300020490942203900082140811890603787711613415481144018212881449549052510254505082012473153102417704805680337467934745340076848843797016363461891296967758808122437069728745840614917211075129348522127456966304705349495168673079216739308749578419326805959827796216555893861274651127505803787827272100271108761246948357396125875508094759252374116689921601066788812905114300370277737551158201617026727161066793364071026863097814430880239764971557628197747531132803648630281684705696898963523311922973617648576219051611879712125667135906793754535322005010798248419031368052730054832132965508392709821763448780113884099545699645191523341516935115097332134341748470015219263770335226711016120941118906977005766067176665985188840665800838342959134024696062940630043459849793650856078221510125287568778869980497451149580745394309905388825020820161283234563310522398141133454824288442466772202238923668440419838411925342779520239372924128941350619670116249956462510986930520523146526679225834135285044000771450263140414549634876991324892675244518846800418095612507737744983816751528788154243652440591183701177240599674432003545565372386496721783165300795965822017229092190565544813927971522331407609375319418678599590158768916473746169809036306576768216886997232318506056303357318123659775864198125771242373460830071909162804958942229589838519582114225237854419588456619783366614240251989469560261757534005697272424524983373101920059090485862540)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [231610683930849403009440164590676314449134165915929240945139216998144236510213,298632719882710292117216283,217132697329763633546809944477685699331658421437340609779996663892597535595652,217135789352652489389328999819493842460464454996420329565016424098838487161994,217132697329763636559965944930451703584643574724688821395776991818046426242189,811314255221706436533286180672138687110419,696981374102783336583550480317240320875828,696981374102783328121069743014836098227510,119370751973737563145411784667764867665589429957491206891357229769522057666517782250839359,33507749037381269220240975587794240,217132697329763636559965944926797815632396623819044209955264170282047369043331,1778751056525423710701852442329712070208008390004906699768284080391249786508860927]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1543858567881876685480875314502522329938323971603961867357501335720306937683690362453241722158285404437080150399153602985134138010941535091088287657229667394380196716146813271075129613961321786960181863134048895599415813485481614374763165550966022309136046223230646945805726579619861472407028131776056926473663379694987610608750277686086661012840851539076557854495802627850028918445445336995196390418123507076132407990289625048915672593147799554000002149033041342583376151569288190073846499453872040072736850639906687893857416874774995567868513757854192110665790899544874971482828148013225534343639959987891860270833530002065178676705888431341762143761513036128376486322741727673548005825475281027248227079423330259884851050616366507765898272849692775174437005375524592927460384398969259413917519937053331639070630525546962253578951785223258332266641438919925922506236971989994904881796323206720743219848634567371702530644130986555204780774448229486998552569556540531134326214208347119705070097193127632424777932916916666183621468934074406739375658544161267877755359303067102551491412033353214512879722736144021836686294362105652609451025863016402934402741874389223765549748230903622134147555912783562415963484734944107267761067976660521276105920902128664301343007826569497622717471678125718012256099222180768645499001969233773052278823073228513631629086236780270924843305447007345282644876573662113323800885593994780237505122814344433095798404034373954720787315013626985834042039008647456950884992217146860216991997208042914623767275697205251299843836078507817085985916386866100479887544849196666424437127452311256727965936581427360705521323693604429675294384555605545537853748499110584759326427211200132868256497932815424356208786887476907010406467085775566421095003565271470923909647729403762037667084557346246077963532189370198466755509927097205910899763939657389129815682183431265594235756504780165101103142421456107716104394550288528744230410115819510616753987410283760476009504649269426444387907870369289622314314812616788450837982082628510530842019697838722052699606984640173628761208331090572505880170859089540276375425709023452330161033031055781186523724997251583902377138542922828065709029894180767274113816811843619011250786199261029052734043754753559885205753419542504991201091626425265907000774425764396787994594513181529204027455044447832510382771174832542420550550591470558403451053039930590522725270021002451637074192272125691958481827114244445887921465364970543316149374676573294144363281352618330008934484590538607539284316092689657227900177938719414764602204919416630144886118807521996917357409116675240644906350206903248025135553787910093444333756213735319939931170749823858834765267779677715393442035783623029513230964092523709558568648518809193993485772722180919132097158874733031124217963304)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3109912123005168592740819754598,730414678998536768080819000676699746796266520883158731,1897354722761518309453333828326820367967307087183292282401458580094663976532500280,127329320049560436662613694234194686010654107935748698757542731817196470805194627227770749,2436495720376169118737812447135,3235529323365742512940853013497558469062993285343709736369447181934559,14571624996794136126142316271751620212466616225262033037354823542162925425083982733290,26505456217012162298194573300498742594196584648109240184495930175854141425,309521316328595360207101938,3235529323365742468041329748596042567034350444287384886394832076857336,217134022505587719241464190577003151524615283716448500089323401961856723509247]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 44684334355926772223241547582641293771901797710718881113185108959850594985600624690231140828477996084133112920118382797134200147844447147422276662802498647190081309598294703028463735892913842703934418814799329551192550150286419384958414885044806031933026903221685714251682079808391830450174620541221701719014731552452580134859838374132026759620937828494847930185773797719807777853807731117138693516958496212467205954930493057259450297685321492440237653772699279421312404137427675381117937951299055651838266337614364114037546453658938624929318784695243954112107925381853177022532081743070731142696230622867912352439230964934215769003903574755495021569787958417190155918075102347725742015510692938745871062826910283057046108875403952699172803502551130429014042818651400797435332111729082701764015805560577066058220959244970711007118786344174001154200783914113047268367737105453937865370160097985014628742581524295233124383057809066325751591509900658707167732173312527852609736307416781285021588681148127066697721934889354255649275893339157346590245277460887586353537050353583520065661416727181986846848182725305970603778282369458709756889639237323417407921053310335153208754778808749726795775683109808810191398773028758859574495022422855998171196957498831348683149758549167687054889946912367033688468803081480470226500784290792192587486935651392630386904914027180328634387513663101039224631301079100509382552738735939371861952214714631374526109129825316676194785825792186191846235018437856040217371186185554182716126682118538226379655583739662918764304018082677294273002532780613187323086273708879380783848773034428479826179345656703249291583384269370954365932666524098200584993276784257256933044214802804979086362875657453113696864558216210042374354633546203602383861413416000375990862058070373956923738043045900757261124666304466596741973635633998341222547755017246104401444059813717864847175653736753908596916417412898182087297467041396191841436042778957687754826826074842612679638487680575843235208056060828212733711468053228906275772993856195510940282260846110996198339954673432697946345310604864705294449344443135500021937177885306095036190331965083612664008250177464010569107750512735289241671444424469789137475302040086751852005005477793198188663848019555099154841908012900320204457497933105576531393097608646452122149909051403850506500641244727578697348627161058827849614258214317525729600291420422863753548906479543064502037410534677513948646139088506702270298892396237080827724033416755074030383635508411410769608015891815778063801227238296776585418536384062642507416389439458279363965664484065045406255641924647048043565935818612151875020554145699313264372449052714121202579116166747235917035321326487443605887369739760691963144629337979348437579936639341802008792454568569661015160503015865415706345)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [394962075606169734868326385326664784464189181448494747995228528757,14571528655056271038069575207565001279144004730918865969728172619493272490751162114190,4248750463800889492696113766562,977878734784274205440508314265773088665030083104349498177175498805264957395847242923616526548,546563342490525198851265942771645645107276171384966375350708894622261749935310186639248373224305851293946,14571528655060246740528030920078273784592257000183678512527492558281831916906767901012,2535528496811896414553760326026,14571617586100425423245737059292842072596934404691692719675652232374122809169831453141,8010835559783285963631679588549356926109498558361817628706531903713122593695691063992173330358783]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 61675061737575568164204064668378381567674620703526663376640861298061827837747260827312399979049375755509490478180578605528170195962314244523894309919212681841696655919766046941457572127061073168349515267055633416805562632817100204189432638849499275255537688734342567704577056797553249932711900762254555973695617320470491496044313482864195694109447426044021662117849461806287731969080514467122588444950762953333230433174789088799723027492142510099633273351980401717530126451445828123487513838309751406928848932126914314221374007946406469376699463352183497580368217963368011279477089563394729186819733149195419829930111798975064102882502981367046864182947345825998206026778000995139370624887018085757668838521359185661320040528859998024727074264506683883818246963459644883439416150847781823810356179813528713369989704935236248236339945112712198405253792042660085234309774385504093232450421333445334674199886939914560565621362149987271278577739195731393723759474076227555355726009791493395472166536928141494249136490488742547775028533352091799665116366073816550466778253707630590173021598321794196246083403743404778786484532381411491626938416367316755797614988065498293648035033198068562720500627070920878110138584309150626937073898274992139859727443271478825760558604459518488440119369785636896349148282452753739090484559352613096015648438301160644539549695962553099820820645569858348384514684188124524131455771497880787626591527965097555999946604517901452135760278247948531742058288027909715371335938513654837703857888073817359421821274667297401353063096324094518124871068955959729504491158416142762003911289578621784483048438382333682725377238815595049623684485716004420205623150932977358623055686099054437274046772219981644747653424226330422464765068174715558414894065951926503131217670494377569382403909682877672199861701398763560734461732903212599235446970315190972836023659567015294185362459545517591390031011565293512993240648693194169299724425975737449143230541723198427678320489273357577194951041510306832582242569667962130430037427943472397485649185950444515213611152875018911781801674638471752795403617895329763072232314782221507925149184559392526126704465590892801093956366394766032244891987435120283232421862119343484616758584504512958311365457713065182949197496363435696493708685836937182455728990118806330912372778887122224620204243830884234064505605663075049291815808961554309307773042385050538998213619118669546953999942984974261068489652599256827161423923459885718875027874064242615981634810835576722258515073701399857170663027834255898646345291227204344146498642149596024692369144726776932921099600988615871442236984683429238117137023563622378480477587812938526886176185354449853031047859728302558871465324979373528132578850835675125390503549163551394586586120106166758661771277028276939568257003691005967728386109939568)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [119369962742252636672708482513572463169556583960438170275474035443688890256591953983365681,253892933046530587659153431943856251442,217132697329763636559965944930451703584643574724669005892667688431243817313112,10618087030104005717689111415827050538953965968881645577055,49419034160911528705139482704686942792175619705298478001611617,287759176592580082392261474,287759174430843465161401187,493258264685290105437905778,119369962742220972343865960100774617353572976840351277724010483537038517201554993367147389,2823691436660047872844915183173810021274580619611150014564840528113240400144032661,33502782352260217529269,1778751056525423710701852442329712070208008390004744371163185889587718926623499232,2371639120277565445911494606178387524435044427837518112461890594255831408814515170,156865455840656334165593243044281246692,2436561009454392650077930546149,2436561009454392509322188579814,1862077026182183209119203615723,850146013246500172800537790813092479008672686220862450,119369962742220972343690710573205198370716603090035647363588953054424351780223286661538805,559521772335726012771141266512501739232925247022786221248439313400,60266209271621386000926865237964273131213889003922544233964543]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 55575364180605542623336681695498751972033298322415076828656479567056911600164854217589979120239937091251059450261312365797034727262135523729669361074510705786064499634171139407049624809363396712071274086507922306792968768043626333521176010023750849239295554723114155745144628073936416805854460061074233421474067792915415877154554809982438226567260704629335851518767027956424460856175361170386813602906916044333137858370877918096250976932684548270309365422210403587458541376583448147015512737309581110844190724683427489074977020529946758141170639191155899226580359992805237097833383077160791168450532749084461177343968406174496948893020325453816346087292373962306780825499833063798031428276065524138992894518257057931282513766446036196888781197592520192136799518679664868002462740340044083373904229625096315626683590804240269630327871196544136497000494490371341712592522765166743415800146685525297915828615102106950207247298713053598944050142013520056660572161767427092571199049242371740287953622539548620488985514689257684459209632950639897567927741547521180339568992086720732627656381141967482704440045686237297404066119099021630673304558989787578644162585041078343123563759301709909063808537493950672163994575579983530985764999678972417409356034269742930621948572451865922789077339235395216895214350632279329774665354800991781490341469988076716749326786108143145966754725913974617913978607329107637629388468576763774769476356328473173129698787510183349838125230910133928011811317531673910423672270999102105670263460309351161918959429709060024552839212129059189936027839668449776528164935649865742350950488748676538360113174109574568614662637083738142852136979602220365209258539178267304209760471405625075452380355865217318814333150293077944543733552717886781804538557638065808970782201501667808650850932300021351659966292988693099801694256574082530483493096101687192902773655514094961061509593422939033022567614467254606897232576812937155424179167535836181602331674757626116445687145735367309945869793048589324930287205431691978621248710572252861477745721080715672480132068462371706994229654337206764605926908386694630700428767503178479423351498566815425682983613607715774790823740141796596726036569988582294419171913302457710258969336272983692509247623837466198442518035173777137451403619115799942301369765049029935222686673732137636393268870473708379997896619389565726875153229139191534040147733913390783037391321562412168380659645122245637809099214385127157296215859509714971653625619650203909526500108374696652031259752066052725136281878669973795571959171905768918260176036677977843662148698246945339587976521305708837639318791354995855252464146147140069583753231335184492627269681657397581545719285508301155801657893398469009767381346531639209415123425390522562928507278023444779675569698106856804704460515270081439526118635898810832971149316046161066952533)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [33588878675793662202545141379064906,37781165881482762675404,1043084776214042763290975511452621766166051276321364174951641169412279122697592439357546882304,26505456217012162666011467886571998978564040973720167051197258496499180886,8010782595352774298382956766275211611801136793908660614941428015002545738988404719750722454742374,285324204141051810653037965,119369962742220972454293916459768122868506100522530998202034450251405341394236755512583566,1778751056525423712344745578161533747815562323553164829105982009129908534476989923,4305931671859750372,309521315283623898626024940,19960248361078190906855340584953326,309514674455893717126702580,14571528655056271011088235775867572897070851501119486192757327139747823778411907573240,1693328144447291176953618599457556868785663]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 320368889436264984535363954330595306736153051313231367243244228699522073842043681746500329165478335056007199634793909928514041760093535276345882546833101033026234990041364311044528788725718003755496285518157499536849079663818867830161243791515161938194210085883126725266641348877307276768703929671244941876790050297748662436144143692428376919924554864608447130028578365601273119027544553518355487507087383702389723054589408437385540394160278571712674906891177956506526760198199890060019104956853878358810084932693669337831751240642825331052086826775471139155962279365021331125067913124999035984765881332799962423155330472482225649837753128790551223733686155046648678058341551147738373847667859148041638550785632628092991565066398823526495943333281778919845678383733626200290283511763045399445663435770778543053880536623125172508570745346966461091180063244868653853083051235164107302483862318117521915794115171974859269404163443540827789210797083561869318394884162103067554843485872531344993892177361629934714923651660522836437112376382001426004380342855065981301969714978785208076670448267453521664886230290138744878627042043480857472443310517356974237974180976062859084112282344514663803322407216914716525326268058390949073762618339795693386545115080377391471463606198401811249908943096471977650453886500068325399527475342959650190627942085806209686629062921659396909754964302674271663399648282095287170033169339774203968606289041360072258246519546623526672439645175033274724746225698206452971102332919568489648319375027039969929895931413052298949895216971611896175546688647724865110443521846614122578206690299828132713941405480925006804642412666477842896182500977650503963820197610882430915446506307161320900638683031108812509338394117134403623551430138735053258061476795350578730845385806372698879917898262045167458545920062003184763534454189533552203550313492719813262272833767192385596068144544483240808240244097717612191414187780627673387949164820095400914422841092015268247262967704539800391958394529665754900604710853462789149660482638328639880395362840437210075569503005191296701005753616899963069999281039814084774253187908881942038212894295378115575028707120242017198125879780324504260662896709162422167002300456357238733198406051636988867250150284825394559647452675905784527932867889672843458746723926303101911305041995259969942605434405474581071540405499094215328916651933920413702449079622824573054495897801461367822484251032696508244006779965351048290537334642566312824810680040027672401989358627702647388017014138493954499559380746374999988161399309976775708058441484259438114190849202178346624019932056379204169355226864755584629776890937725654416389876750708443264247740287316003694452907041737899160185455962439115878983272810485228263240934959197451537730286464775458756694210104637977613581743321850732)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [20771663611648464424212892707153454,2535598632220308216141518104211,2436561009454086264556117321400,158196469005401442246895086746977789625,4110115682525761090597178861242,2535603468217941781359764334326,2535598625872718559214879074165,2436509010442680892453385627523,243012686294616089767929738,26505456217012162298194573300498742594196422319504141255732564375039305630,14571691693037536820292274821432489190328013832941032395278342743428273469720789706694,1778751056525423707410039858665174144648251290794940733286608023620911017917081547,1778751056525423707408231906233838236049921424333817732779477127356928246959499239,2282710795743306607825589487925118089850404843829678233215624876595265122283218923,295009779743183609250080748,15543129914192209496548774244839854340196099183978950293627338779675565698118453225456,166173459780896679909233674677873633266,49017397747556134972057827759748589072557514452946596442466295,119371966141795204226202429091459129041970353276252167416294059229286202551567676299208703]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 75284457784230965856684378814093687163754356435923873344542288526024367637926614046929173489582112364897114400940516340094806495631030687948345218170633203245760613968173173500359545459615584481658593775056113598187382939814537137577297288235291454039247226478511264767692215340947319719279862335218912488600563282969726756441003523606333881959527418233308841557958793558281599424396564518665688230517381750723009660209728116067275253325398430937936415856315755906295969470654887388927905752954263927493713764305618737605319183615493375524706993817079469711975193689239464418062706603266195644153809845916630945409616422250943778457610140043706131984919831526124847461291962498910982433942705932949957685238798870110969939414385349629153327299598719255433611224395003550828776907933190041536577633208137639192485077453642392756357353361031948571228545658815608410000997567816666139146259440325334178597743041625567851849706355323452494596632002690015871274672337510322818731235471638991932426798154413848283413977928281953637920295994128209574985662282835574350280131139054375729671269112020348172766973239614946337822684161094568274699566372358151155729246276779899569979667171772573281335129444418058024889632489202873311597116538755738331241403265276806830226778706873894265561049888179723170040738694067171140896381354101824142999830942198634114677557645679783094547145234475072318757587248014623375214526713455741962784979396372211594225416725559212253433653485890019796431517878045327639033095121524570958575152099978194241482520248249551638518099447690447644640745016342839902042983511084391335747238511465703044422099020770766683989384213796938807321964288502498144346509196654789005014961697018881675698288288432553816251742560603606568873932055652101554200311187566956591304991933732629227722000459266319768704202577351651261192520977336588190468201186507513379823969532451727891026700578170173510298451586507167861958211154276007833574817249615909307114935785895383648360730641138592175917338015577191855183124270601050606687184297563940924316223848651802335716201339368972117617995694469861512095779950617346290702244489848820916914744910011139481083750369155711155709305791292883896080523151148887947316104012385677648301564366525048520193706614898343256172870150089584752357329742997483820304736944417984776875580260408608441830774075054765596685296224986130263014164425870678668130134348640937277410135354982156990153605756069351391140163086483023474048687817543298708445562205744963777149773897810364298818379480804617241003355686031358486154966330322444164961398878143071630886365602406054828807054595909721534567712266399797211218109522790508755599511781138779519057566051225617465710673175034540816599176944825333122485269262270560736198376478414453231213423723890745492856030282011670626217070456734682298851328250184540688186578967124)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [14006229272341383121496802403646021176999372840,3235529323365742468041329748596037914330617958922959834324094197623010,3545749223199817133236352674019,22828138234708842007011087445182149860240425918687248894233264979768972760136003938532,2089885798704472254186555861224,309521315283769035771767018,309503605760785995021445356,22828264249068789289849639655500181789061774099740602488155930811549084021321133648116,2816280742948859636338007507418720115455047160527067393060789182209363348089137397,18300791544543574386936,1018640344254928505708991948468570849961712835446898288596292572015147118512999508203828865280,1851290281426547458974125163243141908424971,217132697329763635957560355723686002039653242550787058467733845780118056659275,159526183719609022944334748776437934412,84490570141414698154878702096459487160489400253170034550495614731053143256358430003427384258577852786,8010912981075619537356729311110184963358561120650123901850732460356897433972329419092082205583835,18421112516689625494037260256168221386678561249,8010912981075619537356729311110184963358561120650123901850732460519156710801542782483660215871999]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 82456858783468726624569394251676857246059691620723851566795646511973236806682744835785345515632521703328599612391655204066867153691336014254338366451115388144850012661712756234021867495439818012084392468026500143598814347701294245381338649356294571298243761938050682305990131651965554277748215424834876269959833832040412120982185037368247971568840933175042065601864816489625658779964208077195653897912865908589500806970569720219128559714326155373107773516454590928993625929115981551070066472642675204266484232041646213462847498640729405658372178541597809891946766709433499680079467288032770214880428562473544574028748224972048454583678370293457994669229645363201650527772222328425464777109199742960448656724524685690619102726997139242059533263189952522175586125287133366812303713850651683432547943846045879260939488363289884449046015930004350245355084501120578029647263025007819553004767037154199300536722422870212115989431800408547476791495782144510543015184882371880463220581586554598109518564315978401632611208607750623455468923293345109552966367142963785820749816683106446233513519693970013789572167687116567461661078147297363315195450266534041496417076460273174119131864553986576249911254747586973977041114258173627628947184509405298183008344646831942021896746310726481350212407881563328565382491978379484399958125108294274392708525476799548604562489497713549938365448005349310428273957163687853031177005875064362418889996557678589256523998265579920581941186140525701326145536407675927859521286925928790511110953096925143055651373243292975893995823733941296759137033879955128554859692885950600335926504693564332778717194154770769653226912281741754270963479583987944702843354892403775163463919492580848151622919242769154346287206013898044381372730653601361071951291737644868012213267781184721397961671946584872587722426754966813460033187243763266993178993783131978490071501776098115457724773816744881980060668865026929390407505998777488973578058683731622163761790721761114286707901679865212193148130231436357677746999104858872119779356643665147455001454012859076146566505516158433351501005284120861131425228780080050996753788908324826934447623665876477467485150690462313920999087817497540779003036940963486738465536508292381993585958054151940716704547398199364029397736885083755507588333672737952277797782633835043144893153342007817318091853010304650816558351949334778372762970293668674431899614725335004257470195233115750180372429816683104313396439250299030432399439350033278798344943742196571775890766605400288931609276478837565334023045561876752621611755796678241342390807012276235952760232755160030231771462415522703495653576930842951494937799389238476736011153126394483869291904432636008910687264901815079869360312247503712821775137510443653062520101803997003415936464691795742747225189943545591559089686902368831781288610380722458400098111944103761256349)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [1236219934611221810150358181034235354762361511324445208,1236264515272755527728561633639090366117269122737334818,121361441212643001264328576654072553678189012766145862209202340754841703284123116220902084,26505456217012162592475629360801459473682748020067506141099481451505576823,65625265527706222516662878546505703165725191590832664492658319655414052185968184998539219940699728802,159158007179786786178174615280413941026880318511015745372395738576916262409405199731846055,14571765799974648702655700201438318007788461786450463832269089029665124928465696386046,19489176076195870166346867719888585233505568539137165435647746690651013029087555513343]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 14164000172552358378363486087065234178621122520812969610662549655560539624371622662219860717124831952015641954844495277693747382976901104596697204481794977598876668862153184482319635839649814985107380269961795525049857866761733724396755369158745535666991481118769857477080049403538910281572516711066480241816571427813467305671388567635033890518300241130842445759295147985796184989208879643784046408664911192436662371383528641173783429429429440978600402131643162906785711589916696642300405281254288893796215185598625071270274399957645823027907386601288143279906433509790506071142379091507160240815764448733665914035504702255554569536426236030450315733077215205923944922805237638999603905103975147539172342031598997011848769797582302612992187225352150874518212294025606509732415386943658669999628591166642466451047281388104801779621624370468610934068101201022551888902153390603130739345401191441472160001938640212600516346373171752381047308657841023822744188431175921886086217485604942990171733356865949739071270293906483151797565319543655080908213861747734153130287936419556552532199311898381118293696687029805524709662985886353976725285643226298198587920725278633703789746462395570689266180219700624692067768178889184564654968981147531772447995191504362919300841366123307461745075511890350341240284207551555423431737758896047657340812803288591410725502924852253116918094207420309262390681196998085017929209188681975911979425320057990376173957268055419854997437245810988116850694106146324918329015897147227979254598505835503062166465079696692024208898463624455869386999481244037642171849839588513588932841847121593174389237361441429591635311619624369275200850388827589799411518140568774519912414916837797715663909131709844435513651438194652047435396798687876782572792199969225830725911405732416792590152878983530751240886922486772609031916344273407917493458189098043823740979202914344526681560411725439057810216177897766922421642434862148672653728748854844113662618170664720796291015783233668058614451266601703684493447235030951735873631516414444115091437157888895487065855287326166198409913910554345090737246475530834318480129249417028018382240356615368869315972297630882930791756191630215389729776888022840316127248657832934828605083524316002359622563063820582189912980126885713687703222202932507563894363066194427192884353956925192640664104941126238134808010850265138044097322735610822050993759395200880611293161357391183767642884411265916621853026810028204341435592392665961736256977875629992086876217384145572114058250431468213334447517722838228468299430641721071895426608227089544254227411462300061523932200538379962984404788973731652496385773213007826723221777943865637464689690225564011445831356356179832816555182185723320830725016156103084170084229481193463021866262193699142852955495619868884540963246229292776)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [119369962742257159801207795148981819263797296041785683536002835293989809311904245683481603,217132697329763635957560355723685556008409071780393024816767927063337122065424,119369962742257159801153855508387234268699631740860947670740439294877379512218863109041176,149211542451591048917450516444467116911417445585185978806211313912106730519439617152707609,127329320294142283228871401581132345886775801909860722806415963206461623916115070785874988,2476109802223597346412715404334,217132697329763635957560355723685556008414389098123396593024503366569956404366,1450488987116510801464603659434511809812858727372933697845787186738990187801670121067943750849,217132697329763635957560355723685556008414389098123396592286633603621574339838,19960307724162634261576700943756682,14571765799974648702660637518775481149419158125673265276473793641893084819389690834393,1778780909505415091568881722484421891078243627606914275340822970960424735037386207,36679245020814166122746288216259280040251662683015088982123147009569955708311082631931749204017484831433704500735]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 34961303872173817664401469597490348975739823620353372200132471462461441498014138555527704172550219448197523761610388436526495550473886105375377545840458674758192374210537225944387382698404703987616827994335931707061709300006965666393971924008555152592787230452382718619091656113099687433162375135300649615213698408206117421889381569702483739553040755035245940450628422539571405984758984833708230701798214453670677062892351456400092733781217545547798535887406849218210286063826810323210377082259341371775630954324442458058521474556752508958379588746995936880428123888077144403728823600312203258662236108680901203875808175507033661361710447084442946877807831101154414144905422703491145586922739555998112910477637239385230594455077273363626222849069696237957019462020160889357229968760681962271195881586267292605724889374579840722427004100743365503436968834229980874256335969231885585347162158361144128595459431700591190126469769717381170300985159885022281509263572567832289651452970899527912791958003466509976908439189943819839050433720593147808823866146339518445016124801986139689978617303028429872158664013146988905871182644143697571669411497119258285676797633905758377355577738706756131915496356251278479566710298673135596518245924965192472316588980266887743717787088878208421335840493994197211348443715955845504335854969723709715671445005013987257826260706439245765597460822815269562314340269156888060387165999750979506821034360798117871428645266241509182236721146556253329815391723807891497322307171013661589657501576684758592674568845188858731807783909019489051932697821475997884640648726720808086714352781809818810636771170782998884232092401941975271169169405172353326187528254030088899645453713763759812684182486715888952348450196197196010562338075114450283114624728348494301562121008707797079713974642176425164978668964438095678718494017274425424468145127663492292266033675624561251072027185651991762914640726138525495129382909651122037974522741356837123737373526678181246367203304319555934627412850791652107406317554137414092219659285561731602158829218462162731789735950833761245486633101049083190419129093656527609255872485442337863176796487304534240001489269449621842114391949623572970073746143408953779917094733167683648846188519993176020097267076433011006022633328961832746835817573375210669273528661591744577417097269359546805135848597136129805715180070158856613561623792648477036536689229878930386369001120837859044701548655508708573095133550391387649606742458405800596182449359420959067935789155362083268993658762776878936159899709509001191264869763258799414499826890924310568657269483343241263470491395439378539680982559180388757054895479361814782862498611975155912169035495642542411063287756962752416994757884170979957748552251284602428046538415071550440240121525248370965713785695901)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2436561009452933263878620212831,1328619227213506236057356130780558743203547,3235529323365742503964310224707209408408538576668396745722090071453567,2282710795743306607823781682625326725790420136475794415384266493396200944996872066,1682711086415027728230079937196255102198370019265109678970643020902859085918231424198253670307,2535598632219749591649122283428,217132697329763636560162122320806909336644856408328997135964164840586587598765,1043081789845999097141787991025835323072231081134028257356883287040398604463207932408781270990,8544926022418424863179709652513024939948190035552784899382080675927785762238385611281382671052764,15543129888862357991054875963707743138550142758942226021138722706038599902025332223991,127329563149988606455661475634129169659865472994711982862234914533478089316113131947094010,10304702121462621920710391271190527]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 15177501866534984264597482147173021219751399965558710383709021360952588225373016164126273166862217090023214269083903016773978516983689406291751961166398624795229846337997235653878836559478827638403454089120939842777307463872174045944404388300533868775623288363989896590320282338900580094266636185238663053300601969773827320621256749187681843841665663155405418023543155258776982422256523060708486745671271365156276251155892648437100194211636928600083214123702105707415869356548171968531214711707195903808981269932431491261322729114487693457988434135163455863945422866890409157233156655383878776532934532333108615807499108321927891707441540164998574748794656540958860282085700229759205440642724362875823813971133366272713111237181469505364548407095863669315947080924215100264340590091766680217580240391250240802091592801504729798017835870690565264644609044787785791248125743122096216375114150139014813566071937969469433460342977675542600355025370860521336684494527546235385303936326970782668209904360177569341195676704670665479061785614047839792316082115253344864566057027503832138298349231304446876914962329989892913309607025666837339085154584780464386963983762725556469084320425227529941112853813601323389950304811850652040020906117052957078247020554111134925096608053410665027548499804594149657384155722984004187261735509827077631579984547626062779729271636892604085361126986520779030637537507197319799733803304153493576250490009106647928952167598212941297535990851466364623713312456015440592382936869221220414405451726413591601317203583440955938978246563741842669411111330921120340573909847676990980032822913675469194145042652068338179615908150276609698460883595970947296683527236693707972684016727053503107342178025296999615660611521966656990724910003220255911118480661282039586790525952592265615239273249335149939773862744863127104805100885224785389124279187978849801688033249074652342813218397434831805617323588350672547222307492450481373641506198251176770901212737314909811333218752792127614384728430424799361043769929211383461051133781400152884003454106927292385197249160385666837435463498405050517545754660673436858773980111690931732119468702204501302578993801921819771985030391218384665799401804027443644803267267827895711049136173721839368246263075476461641966725310616376595174128656025282601745383950848848017251708847133275129474064344132366265393960792143663291744063492703834249338055732861874746776252464011245430586903244709184481712378094534124110054299493513806860931839648774315454126735244478347307936012986029153256978446320378920506798165719657715009892036250049725384112348205608058368100073288903409584268018986577336922625898161095704060299854696887565068547517043782743909854627349187469247619675429991338060240008397684860709733225398505912243836027398181680402258389370476551815642615764926692225431420)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [121858764449052783599106712143655884219860690175235196852293146782950506067428510509494295,135406923749274460909170812,2290121489454494844333100084253776141886712530271878295471019981004776698763210897,2290121489454494844333100084253776141886712530271878295471019981004776698763210901,14875337457159763622937831072223618679182213156156640240768344289569720905717232103577,20771623922597570891108249540292916,2416739460830547430605557756221,28272788565777515015824748777427417987473437317531007226507478653490622832,82967494856094449565397930636747843243666048261524813457748349,163514354573912641961539791053739880831,11463944325025804908398554343401751285510009221,297431763290788651957252491,6973033208457190630966413119488442565828326163626000665459692038273846282052926584193735862444184997775470998,217132697329763635153895156200181324533179792858208245678898121254292677390760,33507749034961499083568468100477369,28383216507326164036444661708844643601045459826359547649800562317793882559,26505456217012162298194573300498742594196422339314809694865232781231714752,26505456217012162298194573300498742594196422339314808661595358676048998849,26505456217012162298194573300498742594196422339312390810118263402600001986,26505456217012162298194573300498742594196422339312390809956129417699586499,26505456217012162715096229467693361348683314957366056102134849021708005828,26505456217012162616971610578863555511096936104917527763423034481954451909,3235529323365742506954542306990180116100700208119815274676899460084166,26505456217012162298194573300498742594196422260075765667542670815156695495,26505456217012162298194573300498742594196422378933726655275860094702514632,26505456217012162616971610578863555511096936104917528648866750020012929481,3235529323365742468041329748596037914330617966178433303467527586640330,26505456217012162298194573300498742594196422378933725622240177568458142155,289506728549507500721617993918260195853887259257509541258737984775269445988812,2371639120277565445911494606178387524435044427837518161991581866679118458103198157,2371639120277565445911494606178387524435044427837518161991581866679118458103198158,3235529323365742468041329748596037914330617966177547859751989528162767,14571736157199804421574564450434107123353524187521307717177013912502394658144035729872,1531970424166275757846214969730642639125049250382540571026614622927751165144754001645023457745,2816280742948859636337806640133253995662604075160380658781828129175394468460687826,1778751056525423710701048973307582575070237408958573839387989873351081050676064723,119369962742220972454199541835686483838422445999315191214410374378821874377496719597990356,289506728549507500721617993918260195853887259257509540049812165160640271282645,217132697329829461161338414880707272140094671615151697398567491126263634915798,217132697329829461161657191917985636953011572128897493077040518526092216037847,217132697329829461161657191917985636953011572128897485822452565155790923428312,2816280742948859636338007507418720115455047160527067393060789182209363348089139673,1778751056525423710701048973307582575070237408958573829477214970880476971251954138,289506728549507500721617993918260195853887259257509540049812165160640271282651,280460471577842172953759173891216525574732440534457362882351497712239045833180,1778751056525423710701048973307582575070237408958573839387989873351081050676064733,14571528655056271051549550549960043963720706405001372374733750623322397403759122379232,14814629054277709589463370364848777683138863140082940975399991792441087600892488643056,1361291649807544923572278372726900675801599]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 6689178096858053592268093567994434084677093177731635759131508940356463160881605233385550650318424261066820370673344726668484811540137199327779715599554151830121611509231733475167869516499796601888620738293216000298324517202711910450363177136204398143926258424891828545809619274724669203434950343518907507701676976780775104906422658333971401018335199686738545086382693023129212366530609225875258245370641197206054234667308698559378351794269079615133424569945645115460920771852120574098782375837856430846225046742882733574488416131798103835620204866576170927390985563221187357271329726158877581681310911610049115539097958986741430298664124735908966295466635623074027683017402722237955583813015160680925069247273717919701418535518106682552608376383671921421814381703444552443263991243413886156169119687415490571495074174626846671759561120189390496372190142634835942460608090617262052965022537218778116846109818148137042825972560021160951670053758425914842512104637134259828475828178116030664240897741776817294174441978023308888457450812084726821087690394494105534185724484600700199262572040498329336566862196344578788614096893286880824684793967194124027656277483605381242515915259242199153702389881848593633476450122371893864890885637862223183071014857309752851545625560646710672281299418069453494840622312897355795217262961448844513618637062319091468042604883938975745931307738775606614595185505416178489622028806386976599876463479241975924265996749296326212388225054958146678306469092148251717269919794095663311087218022437773465523868008215625568056103619659248030183698623944509224604646299128454797588988899441384634975904361222987077559459183088504273626116095655013507598458637562657755972670733094876499826484005722542765669307686455944427183649523184876180936771502870322510799868253507033154025242331752459576159055966630954531267325158854813468751830822170328307311184978005268329020082809417124532839751414757647970403868660259554093434097338301151156221001257660687392752924115601970013452091969727728825215159539394750081196441854385494317473755770161446391403193973265635532324358278835112938075369913487866681135075113002541718041013277058410155362093584163705517665706204374557130398673823029515673199213985824833310397198291631617807034521454263667925198300547215863192716529627619202339440515581559374295018537082096959167597552121991397093110133549543999609028976716308015949366813602216818097780402622273719895320063393838970789704265186238483223044703050522411186603555319649442192361355360550067478337382841214452303945601774424787751217068723412146612384924989356122391749495424375835624831991346400582092484058116494784045790359208679121134037661134656382096125504257856268126059857979388629780950473104124360749861392374046397741823154211559847539794147563704400137747335293685725505676852935026451507519018793251221619102563464687028130788447445873245677636260142390071814856335637939437013570947383679482208543722629637015078460621333517726717570636744718573508500996190216563606221665452840930940891580112)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [31141076592100663128677,297422906277429148981686971,2436561006207351234392226952100,394962075606169737791597356045133573449092714978376866687662093232,307865153267729365665828161735079999290413238501639324647809170389348172464550109716930290860167264844290363614720965,3235529323365742468041329748596043231648348334326141533495796779906038,217132697329763636962043752957477603552537780808226081074772197133312269939707,977878734784274204535882617099240311918384759533662466140843232299579472516375422214775698431]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 84266368245642177235010107779150549806667933475047514849610262169965904469069752136425134792016068832584365922321518216792277121580445877014099139193634895716699586749438463837506738820451463046233864272441113881220859786551163273757649562503189258529041792854526793652781708207556338874210467002992396543495595639465967386660613191381223914237496677355812014545957053903961508469950964115525626636454900678860542710743390351158402590873508814283619980613899603193079650467879134674436784252677592449165692948849599032910926950591312453934814656359587422383652337596001656481453667136726103864838696717757669542007211838985786497184498712080511333951908062780367076569557368207647553173189022404418920373342874246332671861159792488307097165318149981376386715191555349054997140243190772595152116711870212048768284224714629517017143230798058666126731451005311297317299871127140789065841513131719634478836641030110926216715780853044344625002179411133392749362438591136186941807729191934335904181814138907910296969242427249793256335206100618260085789835173960135011682229136075349007580727197759223787123357502251601678092891053048321746984527693974632695656596848514045533375683030659529873621496177234842329756843019646679206957064842623414418362006948229734337510293824442921294152098769665813465673168630777990973634005179139349219406768980564270042004266413353853991866507192560034360950196003141555904589239404584093199651579510106988417198928588647796043152428021113817766889682791533078001858794062743018444945468460480669165749556213418274979163204185270617022521273549773672490345953761864205015030186605363547808393040031042637245661402829236832190977837902145709858219100355784153883625670035604431780515589200912854870397488648886215029314688319394743111580077113430455866891879495070798048816305209692650568218182133901813124365477433115706453035798231122706123097112331163293306527812456715193005377213947431969785651302998545578030823209828103869600066191657919600031349777267950133086340607656733776168073596881071781243943031584646291537336211213264581704157845556215126599304248947522351725483462100668289844688297187526964782968989184285966759282402344673944725861055025641748927972181856645169917613457732652565081866685514715445600710293043570619572461185133760581856074489739787697128110633496523050109949277242974085940264104197798721573004835938088584510160900215984256620652551981693949679238056778082535000010159997990899947838355808771040718866302643498980629029532333759671118572154385750228349462641876450671484729256723732164627993497918003673409078105613371579235472595732795133072841427842636452366622929082591296563194057853402529083720123720872268957378168748488751800049902533476374520286907685146264801789971269038858689528826848924540870675276903465451054297263448151880758734716185914351008467385446887521328069331502752)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1778751056525423686015467065164198058255343812976824182140577203591881343040648210,2436447354487362119921257051523,394962075606169734868326385326665433550823771279920442336632305032,341070393287999868995784611356701602341678448132838979122646305443325953242511,295005645690614989957920145,137757681030514551113789514374402315880849424479637,65624331021149323933457036534136648893851582756230888717927492852264261990158637888562923446947739045,25074349141344841245265006484781604003802507204100192523789286155586128761011850638759,309503606373389903754655168,217132697329763636962043788877534808692990806097161789239836428978632143074756,1897354722761518309456146411328845730809756263290930422514081496775570273254438341,217132697329763636760833200459171600075141885199360942261901922891522787571169,1778751056525423709056147017752973654268596462185851250569323501995626819555882481,127826643285970228495381117903278588804500728307805593969031933986865965927861607159592447]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 59831393620893928943586873544047253581564560136987344603988822282113717733305313619028691491554505489696904864664521527796743001122356488385600958955385307878465070309687172391438557624123614513953468845144126628496124841255872712641456354710145806433857950353133401428126859370748993762465156509004020018752465851153552782812776773453701702945758061486804751652987946202468941209185520471970673215320788446398138626006701637016706566863177119344759044616334945429257902221921325809121641257710119327582972481377279566716882564826089237695997243509835286754612989204478766145225434302623311757758661965994123757592592165369964401743369322099954025671357588822906371789555114025198048657873301851881004368355415664544704162630291448925522707724763408674243007507123348329257623488959913766661193337244421851823947396426152418052546808931507882002517084757085005282614895866184403649132261706305591061985386170282055631194533088697275227952483347773295981412300060712958058662846203299443777803349418884858980601611997669104393324347807375506739717176622987951092814779940838528116513261651490074219344258583327422251066410049483109128998102353043593318091156487893625284990095251856862762212491074124006072263030387565439154750416647019508920080832674465977333532284085437080159223681113300719214519138409221898400792187955952406596636206956148989062955572262935978401360266655045084546583300361815718633162896983925324942707783191234971678255648045897936269239760607647145277782396320292562079719505521944972595205590739569244882992819878707350948628981989593222397922786494630242553867220848434146214759826164345644651161004866781969406778471356400411410891104739465195614590138917823785976167780456887039293209622549322079792077503915555003245765951849115493541039368620279290698629616811398334273711282314780964623885935761233372918525425986121051888681702926661726357562408799025234178268391495871187661551734811003968063997860514009331981139594089305347110996512369583738960633381418545312026093374214640932772805179202342887016019843785673992493778144642582860077652490755307208348827627246857891135453814727769022694819372763670044550721491880411097807221213199948800792650669635684189390154256769073991783262856773964291018596089018302873696593870122970281654543110355981347329845987871444650298531591500310207521692966890491595183281059862850677806125995606290316457659560626004790645102228420766452827771534152643057742424197696070103248377162884660394459813124006140157755344143331784300349512838097428199593638395629089222233473230905151867785346984565607657600241230254118542681502333080462091691637866881488326203905063843979435712134505860176768786407076405262244475940159864625282649258113828636378292648815128214757017294765193580143383263722554478851460210504536453072944042394982622793216150259410866645869071656635094236066437434109137096571407196868568)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [18760675241611221764778398783342765976013556601920775822594830660302621268868980471324,279555845880675640177404862394076078772746869950306055286154376791820382172855,1778751056525423686015467433002039982233237909657903791432493163879950280634955495,2416744296533825889122256582499,394962075606169739253098993376036491652777547694659886343594637269,394962075606169736695471128046956384796329090441164601945712687063,394962075606169741079976040039665139407383588590013660913510315993,1778765530868563194684062206741448992944763571269450587580388101879954257335842785,1778765530868563194686874495456436735059766789342317080992142527994836837362235370,19834080000358996531685208661514908849891311300854038229045861673380105831961910903299895655576079924835667315769796222449663]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 52627444384369651294067920430407793413151256093412629475055661918163201642020740489146800699961036929241163329807569550348358117962230110239208977161113723314977535265147863782587650057937939298135771930279342991669161047881500707246348610596727085662545384685241812731657058459531933521969168554946197582190640485601277524471699153393645104305097567699810671194551841440141444404933690788292042514553663741128958951503775266483953437487902409906515487251482746960247169847166910990139194608941608148100631702037611602038851866917102388652511440457474501527812035240269252097899627861857566340772850321683114498806141889036826441721612260413522852805930107492102447476230632018901339742659050490176176311412993847145856989175547082993100282959757757624456545799893001756297325138415032623236017081772637051557297018507997072478153491206839876403204316466558250273584057215377122516752954439631453861224759614725972225575957102348555430744916469130573149745291774709523567396235934017785746878901928761737704708270247032403927835816855379454173516838334221051679671533530063596495594584334865917202168685897389550230201366637503933899224139387439810870090877714531262293447122458171559372436922678294103899018773903296080206578017967581001903945848650258213304017440127852605315771542873178229834130759537024792196551548426053883415570140712367939866699355377287594136709922430471225331947754896908862475953959487615983102301107885673888308237031451173507088912615035031011934623134614528302266614088943574499503002081052040400309892596292795054379025114814355881384129637801449690575624465352659111569246212171318376445823844221430837219430139526355886371836511896739215812844733750401190148133106401593673999524652197296460611316848253764502609016349526100214344179955508959591685415908868639737696788590447800022841021166029131038508847286827123476797142159943565775207093144441400374804689971958195455042181830107770153477397859797276389875821311416290555269577545688894895786943386509877526073414916458633070042585937153644930424991852345419641745076787732902053309530259398410692807383963099605240979484944243511075731484991532334016020363244930006351464156233032467594685949768822633661267429319492419202844955562124202330877234194041889892300635067219348046982950647643237110806742608786923006752454852577245081904442464037802697568938359744037309228050042557985998097951267001250454883491289437725878694632728160542114821135345762328226742589117512438009316171075931901430549207759671598766616760410540394204579226935071900404588844387026220704561020568407397191975219538045048524755462157660552258520340774212724783210235990411446417520986906569328038465392870821388912480966615750653740530118350398856128113311020355445833262332937550893451911573698169001972376541312064952799420284679285753901827818287447466065466725279737439896994950638771596)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [119369962742247208918511983594510441505168427072222192590797890894138841371849587961034778,41524141551615397487675532597207181159860202194537177401349550468848482356,217132697329763633546809944477685699331657091965936103787715272606885522241605,14571528655056270835838706197849630421881630737637218634318797744317193484425629464684,1531972415644864753689826964064722676623004675919365595459743732475963790694020451401242278050,217134464217353905601425109308646616353981267381744275852546958195970204956965,220755175564851009688823681712044042122540738757416638002477659703969106033131,119369962742220972233438033362470081631681797077335755060971646730998588215169083297790463]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 2657369017649369392649613534174521198445527827501366607974293696287142549871700642029126611475508478075392073717079852004806396520104253610517779446468585670809246015385526099030431187566396844413967835038441522866613711620061786817234082316522547254467970521124134898974017955450445306069376003574334128164530420316626648613995904484416989345103988189701630682392098351024012258948203665119971324936167789952871397080703862348373591821331754484024448466309723394381506792103286675684844913861007152466047465324132875283908234357290518474963467472950923743167540686170268038185655294021588387522779088498029156438241287951944778521896587432002077162613794165928320191262375205261674982543695221591400292039899985105808763041452333761837823087230842757731701748261944982517459951222036352136760606129265888302850087845581324064312715399818157453013965029003072589118017677251690687951183321139101551566960709044614838454539413285650807131502686386656624214529928806426515915349971969448852701271580264324442199403391800329244144291821701872758464964420168770630940621966889871450522532656851812586396883237454316542251782504417682013413217670026135181394017869008024899624062297551255613743898140954812554539950452088723825520750864202803065300629143449579199079733925271714022095273528889175521221984276204019699446698619741844170960262857306389341265937574487370567584950796459264300443419054025481942803948478721386276977793106970367408990483707228586418428709142539392935552142365782409181093032813810331156105640285632407497371032639734367220884880602534600343142865600827148278800182491027909454178955817661734163506398921558944046797569356983087184414547586557026710906503770600560385473980875082808063983078378544777093065322337237857896454479084787632152480025893826733951653439935787950620374543681867952194397217314354011043678038403799647177543366303838842183332415776783313608308319186339050912885150448459605391779098796565720976651662095908198999309942118134056336668256413990803168491207090201436594681690290987917144413815603429450457541245602228760065788220283067505014407782426009014484901156034496302952706372839836164160154025987804759110761546417933466915468860118966588073562375977302014962198478238802327463975302997355788762524913673760185453731531414635166444526810169810040078157241077258164760955146785042962354226760845851747431244923686674146663981638650051467551072135720293633634015810082766959113868744901023404578916344741924104716438978039003223357999977090820004314031439783663562405210970775979092204639570977992616702839299546872171938053168367847174906257491419913968656702655514315862584443782209115056351096660145074350287782513765456865157610409641787583520567237514411097185514488479828546605680706836007132125695632922792222299528863179138196595927207306887396792514311453111680160482322774435270722546376788)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [14814629054277709791707400397597037436550039468563534510548482999869438618834886916865,394962075606169734868326385326664784464186761235564190910999624554,394962075606169734868326385326664784464186762563837850609144232811,394962075606169734868326385326664784464186762858985755788497058669,394962075606169739983849812041487950754619964052801396171560909798,394962075606169737426221946712407843898171506799306111773678959592,394962075606169738887723584043310762101856339515589131429611502570,187008108463201715608232238400200449915085697432647864928358273206804353050765931112758271]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 2754307934559889772140947745632101298570878408604335870415606111420871623724705004043068549561358622811297114573868136810834938460093636857730419916071360453606127859326975009811284535131639783312332733720164674727035499320686417672165573428304104870935010874544159858127735399093493500625125130460449799388431601189944261733015593812333730860558031091831448748338853177554691032596053089003977654000613669943058882129185285802254961962240628611826845471853051326700055111434449872108380290239488327452843249401298643969134778458258100186382863518262657757120681425753839642412238144543119506447027369743492029035222878171458293104419161289592885620682237239272665296904891847385577707587703219654740729047283996797297697798107216458252849598722404169772703092734248630893946731167640730248215993468981287185315429347259913773216983112400503491646732990820154580156195699598516174633847348659206489284072691241965866622902822626823217041403467742502075995496650878547834601307825550857193557957664458692645347821633036196902896869687672423408217202278424857655450427877214180448692319005864243102299969951826135271988759359966799089418849465953533518104067207983390782298979556303041135078560820231291715921546583954052056094123453802872084290054190921723527734856544760639312683662210265943426279295096069635248825517380453291687116450735471214070274842009015935578928955111166924679785931115601465988635125172511357936590790226715040340065552076584327782099905787420847240920541594651932693885071752980620843124403178476645665825100033712846764968310350256242492918539632678040259566381580189779317136965118291616505476581119723041987040940778363965007891156898283399786641646494231351374294107655690836373456559596869647934459384697036880775050666811429015224347716211083356595844258074142259103660424920283726658491819207475183478023306111263060864659667408184989630896472934330139128062534739028139244182281985972393854917828361281954657813545261565249664871081822931088272165758840035280369822509226116536036743515369056422546151802409920512056956698227089951957493487917824072054124852281974546779778613880948875396235534170036517058606346932426209447414713440038736046123912313637768043639263098564472007354315626151052836961949155083527141848158089284936904795723170957236814013544716145146766646634723014764470591918216551614890617716572252644012373151724528736441458361059848879703303480735342091112439997448620471359458426232835952679204586309908607968505232497930792738100206656548330878896051008109865658310894695605617985937992985616145715652170452366055769550263360259920947111121957152674433576382010547871042551124806752650568216304066678268408440108559214344798857069219742642806105533729229280961395316844968896077125255425284789076146288539750534169408463635750327763638067387604696950129595314956367975464426747489865324223744631338426197)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [48213143994893766463418748208821384822288423002370614175399053]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 142 s54 31744 (Replay.Compact.unpack 142 31744 293805900318396083381708667144353957127993515723847467525821891195187674676042209330010474856797286404059818280609790426578657727370887522638225036367254604938982420745133692447975096129037979355731401360142166545644135800491311486992728218152722326932695467758433151079299365185027364023907514651507860462937210909025894945540981083584849114666274805210062676851862791113130680622743553632155167422733337292437302400844724334657826643646327202605153169212314390973632346037393186314522988230603111893030431940878567545637299258696365338345195814808604029809038657270983067953594135860835790846303304488656423482208162532598741675305750290944398803949567040582499601764982943639172409715237520904013148054590642702437266708047134682048439016446331648127481115718200986275263845044372485362355883946648379838295468)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1766847064807309214379959326416297679847878192139949417946414226484494336 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 31885
  rw [show get s55 31885 = 1766847064807309214379959326416297679847878192139949417946414226484494336 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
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
  have bit7 : assign z 45 = false := by
    have eq : assign z 45 = true ↔ Seen z 44 0 := cell (x:=44) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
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
  have bit10 : assign z 36 = false := by
    have eq : assign z 36 = true ↔ Seen z 35 0 := cell (x:=35) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 48 = false := by
    have eq : assign z 48 = true ↔ Seen z 47 0 := cell (x:=47) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have bit14 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h14.mp (eq.mp u))
  have bit15 : assign z 38 = true := by
    have eq : assign z 38 = true ↔ Seen z 37 0 := cell (x:=37) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h15.mpr trivial)
  have choices : ∀ i : Nat, (1766847064807309214379959326416297679847878192139949417946414226484494336 : Nat).testBit i → i=29 ∨ i=30 ∨ i=32 ∨ i=46 ∨ i=62 ∨ i=72 ∨ i=77 ∨ i=87 ∨ i=90 ∨ i=106 ∨ i=112 ∨ i=149 ∨ i=201 ∨ i=204 ∨ i=240 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1766847064807309214379959326416297679847878192139949417946414226484494336 : Nat) < 2^k := lt_of_lt_of_le (show (1766847064807309214379959326416297679847878192139949417946414226484494336 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1766847064807309214379959326416297679847878192139949417946414226484494336 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=32 ∨ i.val=46 ∨ i.val=62 ∨ i.val=72 ∨ i.val=77 ∨ i.val=87 ∨ i.val=90 ∨ i.val=106 ∨ i.val=112 ∨ i.val=149 ∨ i.val=201 ∨ i.val=204 ∨ i.val=240 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
