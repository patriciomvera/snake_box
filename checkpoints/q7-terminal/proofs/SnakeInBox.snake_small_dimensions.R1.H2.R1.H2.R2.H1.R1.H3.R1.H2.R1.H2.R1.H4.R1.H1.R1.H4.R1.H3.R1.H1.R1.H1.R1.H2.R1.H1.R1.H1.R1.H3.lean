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
def a0 : List Nat := [5100441600,9395408897,52349276163,43759800324,52349734917,52350259206,28589718409224,46181904453641,81366276542474,151735020720139,151736094461964,81369497767949,310099059052558,327692318838799,362876690927632,362878838411281,433247582588946,433251877556243,46981419029,249064399554955874580762646,59379802542103,182526178594840,332092513292313,340888606314522,393665164447771,464033908625436,340889143185437,354085430464542,354085430333471,420056665133088,490425409310753,349686310080546,420056128131107,490424872308772,420056128000037,490424872177702,490433462374439,85771840229416,94567933251625,94568470122538,367281180872747,376077273894956,393669459939373,499222576205870,376077810765871,499223113076784,389274098044977,389274097913906,420060960624691,525614076891188,384874977660981,420060423622710,525613539889207,420060423491640,525613539758137,525617834987578,217721826545723,437658516033596,446454609055805,446455145926718,464048405712959,499232777801792,60404568129,494840100851778,494839563849795,494839562014788,565209381769285,565209379934278,248519427788871,248519427657800,248519425822793,283704336748618,248518888951883,283704336617548,248517815210061,283704334782542,31947657295,33021399120,31410196561,31409672274,31408623699,33021464660,31947067477,31946543190,31945494615,33020809304,33020285017,33019236442,26577834075,26576785500,22281818205,3664450022650534889795930886238,66311589983,67385331808,65774129249,65773604962,65772556387,67385397348,66311000165,66310475878,66309427303,67384741992,67384217705,67383169130,60941766763,60940718188,56645750893,302267762492004626020765806,274910391472239,266113224183920,266113223659633,266113222611058,274909317206131,274909316681844,274909315633269,257312835670134,257312834621559,257308539654264,556419732115577,547622564827258,547622564302971,547622563254396,556418657849469,556418657325182,556418656276607,538822176313472,538822175264897,538817880297602,279308438048899,266113761120388,266113760596101,266113759547526,279307900653703,279307900129416,279307899080841,261711419117706,261711418069131,261707123101836,560817778692237,547623101763726,547623101239439,547623100190864,560817241297041,560817240772754,560817239724179,543220759761044,543220758712469,543216463745174,279309511921815,274910926442648,279308972953753,560818852565146,556420268658843,556420268134556,556420267085981,560818315169950,560818314645663,560818313597088,552017926656161,552017925607586,552013630640291,3723878398533908730531425292452,3723878398533908728332402036901,19797899945310675616858589046214825,1125520325589091331218215216968954785251485132386996409,295012731618624758158037180,2416744297419810179582448144575,372375571151522777557373124,24989077518643758166367118157287621,2416735833167915194939288621254,3367464101452977980398979584200,33798524809561835737295,2525695103050705262469591109847,2436495720376259463441191571672,37635789718500081963243,33797930334414243959023,295011993694757048844161266,20528215258356764188438848204869878,560802207338748,3723878398533872701722058199294,110876004607,3535704258564855341206421967105,135204780247999487831008955497707008274907452805379,19797553283410212199752756032049417,162181556497696458340464649410822934797,191337842970894,51629088932200219604326379960649817512059407296628563962990947,3367464101453068113964715118950,305890850151293329282339176,2476144861367694263810946142576,560802207469942,37339525026180752970112,309521760167618547120083331,302259497341767517918794117,309522645683402679970107782,309521760167585557207355784,38075268793209763008906,3495149591802810764,38960820573146229903758,38960820608330601992592,38960820608334628688274,3675280381415920020,593748628017560,46712951196,336089347386791491111817629,26861305980577678692766,31583672463447323906463,31584104822205691007392,340930363831959589640278433,27451601799733551108514,32173968282603196322211,32174472685761461817764,32174472690159508328869,33059466045735098388902,33060024498686499099047,355432160788891122726408616,355439244338615427194229161,26861594246142497984938,33945143970446965805483,33945288098829181194668,360275537912893099765469613,27451890065298370400686,34535439789602838221231,34535655966782998516144,367522894778619702247952817,35420937552734740287922,35421207775309989286323,35421207775309989155252,120960507810229,129756600832438,129757137703351,402469848453560,411265941475769,398071264547258,398071264022971,411266478346684,402469311058365,402469310534078,411265404080575,411265403556288,442057099481537,477242008506818,512426380595651,477242008441284,512426380530117,442056560644550,512430675628487,477242006475208,512426378564041,3927587530309964235,4215817906461675981,191337842971086,186939259064783,191337305575888,481643276636625,468448599708114,468448598135251,472846646219220,472846644646357,481642739241430,481642737668567,33060583070399651058136,37487819673483569205721,226526510551514,222127926120923,222127925072348,226525972632029,508035851194846,516831944217055,503637266764256,503637265715681,516832481087970,508035313275363,508035312226788,516831406297573,516831405248998,37488107939049464074727,35422054577399292957160,37488107939048388497897,110337102314,551988661916140,4630248007552471534,2476144861367694263810943947251,102284038645,10385831804612796554405292660101627,37783417923231691837949,424462765625855]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4830691255132222244015436788825936336168587091585862997546884478849342062593406146546978965928738455400215788948393012903593740895187500959898783729688655459422788274224923587129520033355179517088855745288736692682383372429457697499126160361943638506222314452472223077221383273983774090006981566977322178894835915964546691548833410663942967626726676110837946375351028140602204789717308132561443270122544421441232147062485181711572080856799630404404810627981697951449545067290657182607905033747603388563019141491606276259653821391086514976430384450056714454515440410088562080820337278850461351625474009344258336303483082497310874854341323190310786737463983837813888957466079834916507252227563139057598608238004335288448388508635520589790309817893585896016811916365521243825161747119125105076333436628616148356924750624395806943693299929337428246262207332653418484305500066668182668192950406062200503489197573911347993097421133203322273430246421135428575195279226334445498091807978754977113300486374813703977817802131075153727224386036376494687321706653378028598253674477553409378270816314796858569337613090536713646388336235426358721090425629853423900788781287938167221330633477713042094519364823716425794859063601865826016338772871119466449005116333188617664141881254093131631514667620838417488475831903779311985517844026481842962629628540883162320132232436029645661052474518921151762238748627516220906375897688097070834655174426645692322065565669615299940663672022470598907127923355992743247106997487603962773146847436310341820591809953129515184960325783961819436193159523553753652474423772936452955176269550644601965947770398819263261170654001693512067642243463519229891447724263729876478788324473513825830009730226648195351618296458743227654039761448708585564247892365129902876024758971710927332761749856228359149092892410355307989632762225514077436252942363916368922417911851472332673683694640113114256929169984349785651389535673337380113179968628589933826516046068957014787229693504806230872061235137952730143500571693096525568340410092950492983124017154892799457489534341132060056951788013368022180597724615456049017995540623795000047513500750499369215642742293916762842210470044892497032564508158006579150056742393179301567077471391150339240602702104105348563869017290435914182763402425896259949819616013877200426511002980345319301781001099864956747305357597207564244203376135237261637072583318377074420462262190449487705425316145992768575113383738402839467761700391233583275836827427780456949430019461332993975091337330158659133873342024614056117459016357078741667464595435244379676386362137391440892684482002802936926940264954406578480206209377701561951996347583744750331144100308788111587584896391943905013934135686921663792550716308537295186662948158745553796101596572780569722366040163958348826000270021188295230480870553847369468782667640769248242535946341182755764308053589684355226766586700677107296453961262925207337336244085687183179548731405373505317883896299207216236529228906604407583199256735284206936608895463514764682115801926125493866568019502130846502504442520864268336298175675071628304327986018410397368572942195274530657403248414923398380518719464916619579221450808000782852303249339187229926648887308545237328953750491012151122615319309466590880684132902141837040374670919019714308231692075710581420272169736021054302684907208453123751304662497430507383401090988988335376818456479236221438235674261550055393571150066430931345704998892583748128195732825932275848299936811798078652582409292094656053213999345398191432182680173136663477675450213700923394427905187960649764225290248165111624285299055818510858173715560520267918788748376558548468263181251888349495178843834307455952492545821986558065857865801972761652545611743312349762462362685606537494318298002787353672588433971967613355701245163251067367121733710998193034439308212675756187327133349656830646983233132425956899155490286151520992886786)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37783417958417406104065,459429742229202728121930246,252568005337581484426898824344882745868,424462765494798,2535602258997208576270645039635,305894981898014571919806998,6277859095045790350848329217296435861810161489108626215454,114634297887,19959802656719111316161719268184623,11285538359447847526582843707624543459730559594,290177174923205966566691435,110875611756,422945496777912224470104618401754693256006867216122288998404362954,3367337155829698741366789116619,3367453216250228667713392874188,4558164018255500019,204721639496670498505683745761158370040,6130550931679190519998742130196315040893330976712008962810,111948763899,101211345660,696978715322273213097510593123601095463678,115708039936,4268572015819476077876124324609,3060342537476944929574579081986,232516745811405616544986914013964313158277846433157421397236907779699394908984,2416744297419269468320873190203,16771489008520699773934527769388038770777690945,24989741192331213057467363187364690,20528215263192024294679633137406807,33059466041336783442776,232516745811405616545477336534111279080538987164462176564513639666767847396222,376077810602894,305890849557049109738230691,4233794912984699812,166168915966490290139852170406266737578,305890847827435921559163819,27585275527173273435013798521607084,232516745811405616545477336534111279080538989273832775344287363757281981142001,228897248982516298028250784806225956024459163960575547379817838134274741408767]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 412294400177182016221553622106296537455242088656156008162243269107767999663343902865692142374298038614720213658729847609091239908790716864399541893682271189909760500676554671459428781724426654787042075985136767038409013563586578519447577664432551205341727122541396414754951146630633833389605773985075564632268080020291146149852903589570119166464726826216718011949695035025427498366246657031683876311802949738269409693501568160538407073892043080420206672670562530069168726017087757463465045364686309553215720041868237760589461678626137670356769747538974198571396407713145878947968337212812693939350260967982872782882492944131264071349325806773178743433213892196352038657835753047956128977031009459812409356041636482733884556926935197013774270808180823375734681535787602400087974321408828079455337399307436693177349416522300175286138435059226788040972485003645939214053079516947800911042584629843725601460817555972313221170050583290754537166763165985825431559591317471662489546035692283584911563875270735015352486933424540900661465637857928253196212189427356200438574364551089294764642618622146111149780242969717219029107130428667423088233132675773016817612046178777685341702571219790665148373602123636040288313488354783061684710123619435546366693048360729981286848589609764121568275936078995101617653675129233813770440703089556790810484800039758970072680223482336029870865606296087213315717632004308535886788059786867964150073573987826793449494227615237685060971663718085439872405218413871432932331686490353117466279741752777161204263155714105332014602507793785477605208358935499560710562203291324695018614135530965401519565497553787200244412407059775138368962933172605416084870781545730864576842966544380875879381962194568438988525247382210576754802107007053764828395029802064583939728159916538616757541207703810276596862507539782389725493187680115387498503814993679324276202901235834861328006177973721324848421617996313768508046530952195600255714676059274965908408452741956942437693572126388153358252763369773211769872628667844203415161662064856832510980990790033712395839494083396787775653935814056193830447450023346912801097273264624802487456725915198949425133846786693766943008653549675175784723019369228687593881960158553285862333665149183020142259420856534816803464597328856561235431692929811152301098504406658550101965969290216225198603547033419052311330228613480041495629013108980023043108740224479964917666125617391278997691918892299589360849218895570022473009530068330140644087878052962155195880385835209698978904748310028894571583465854034916764633718423541166945636340586100517933208603287650512709087828168758092618955116189517609247407336592503877370104760603540161878771686932648205208665916088004645242900130781861620258821731531826606101703987543524478167276551648490341303073142396131963693467843521213662212280333381801806)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111413072975,101211870288,696978715322273232442242402471338898134100,170159358411083247937815052924868105301,302259497341747723753034838,95841588312,389271950136414,382673269658730,170160413096382637824875289554914743405,297430878387738208871060591,91546621041,297430878387738208871060709,305890849106689129548911849,3367343204000643734258934486250,3367453216988530785022095529195,257530865491579326502671596,416362875799729251693460290954844481173568945671243195014531945725,33060546916242468639998,112483800319,82955900160,631625222361400860412625312357990850499842,37044485240394988852484,4110107227867452187326191244550,275159607235239617199951386381386388746,309521168916921917546140958,3367337155829698736959615800607,275159607076763946997125635692680582434,2535604669322342036312996517218,37340479534194119316836,295012141214655439283819877,93547390273066135310207827205463595834354300786110,3297006606999295423,2297839182273679111706720343488,9220600771409246614411905397070417508953457531567163446721,3410796953896581938614875757504158143707380644180604598370091357836760,28042366043830084113882,116242683355,3377240671420984715371491235293,30019174585553181907322048366581214,1904777181686724707173575820113677482963334118674854229739386362941620679259100671]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 156811101772892623513092188983232859037304626683225349457719767937493113322992657920444859074963945502523342679024754185731503406048724559948486960059915579658370394945308044955710556834641982386550782193296504239616234295842370319279622030068964655877536097416877753798443505175164184601434006471627352988435347511884835485672710181706756184932738222179244208618693147661658666628399298588732700725124361332409618768259245589923253427359439387939623370790688468245609106432609440443944376967856937159496976968773768571680600768760115195474887760466605865624291327383591193576318955149617137516425171764588633044996010294491980749353159474929336301554820885250553645756027755546547991213243836823107932269790907639068292939597633165031625795935197513760595382458592526796990246667876932810737125609567130434789411751605733311887452462731879263750633258817062016162500388432148378715521202754961305106039803711490444891404381135487057434808400159546349944284861074730088659990873025359475284912883166013195858825607040764837678748432486783890909379459321052070401982471832700317982181056578456840921835364775294524007100226680035600803447115001049994323405131405342730369217737089056222483500184944244517933029319570540748359414850804279664394591281442133697439858819116940214527034878691692350366999643722807210991027279532174017958477491671151122590800733109717905122109624536761485917592511126281433344494453748892435546341067099247075499616486523929414115265650768739500962960264729575121598272659254470722203406196732072502621791576966162628578914679263198692168310535249090849749247186936339260110814956620939178388487995832292013169183959834607747036562121938360881023115452566688489477702161331416331517452587318493684555663477707750016102470579644193970386611088182217114483409971456838601504857750622527781494134451339275513145843529527973161192118869284073850681394395387000780521657883076991447808234859864763470294735738900574443407720160186534495618115450426991485458012153651632589565345519794939896228335338222818442602357611270463435433408502722974538225567545664000704250130445773458839458159061225334475187345919730152278980360310093404665396441987664825142633481042383219152513856245392086319416004128740669232512237393210596740991458412018229502956350685405158344899050413661117748606051505463717050076269336702820113711061925444052826911739470639330360036887966976597577816211835709374548557291304511503505531489039490890925389865863771040916170633196342377364659127515083089392931375962562025647930916406084694908048441090619862123411188673433049397073642002215044126765550661008204332600295182036005691893480012793052144663734523060619522117357880393602118592811430792199458435039839741036239261966716626754181624778508979034706322448515437107307165967212639653169043080041661286008327725483309858855528359481049630456)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [113023030912,249905248999749882156587609855086532241,19797929666754312025852861617870498,4558164019866113700,11285467506272755901037916843954420189208647341,3723878398533908693135144032001,37044485240394989377291,295010370147111172987033378,295010370147111142921770787,4120019211105230444888230467380,1911609144309572045046792853325,4060590835221856577763650639781,6204272367030376189134545900243027434913473208103839111145,27941639609984935211310694498060360705669572786001851488566210306761267199]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 207014892464649592781385841092218438076916418037495255936473269694543556051328650657366353281784823897044178012813901175139950385106462623497832134861506654328039396897390006650872520027457503904479394401283832054596980340548831911793676817978768268212034953381196677808913620014863942996402781653100495068454284933350987258661189360086820742276915976099583663616879336183143860512559750856996140507120725803313244890131963020010189030901122128727397500245910412197294584771327779940878077817688664737327863137829865143965116831605764578083914020034680081699400615121222180338391808659729049481954262503997566194263496899004460290945381664392776786975333371147006295551484910932902083359272396616962653243612756044184278131732608160061509210797520359510043813077673704156168861599679562711856954797592785100997825353486045365822982761236226495148887500778769781287622958883891756004614211456221632584936636081112722063584985623882159499414620698516457083627262062018976952064766761170062662777966246384472952303103163993291894790876700627820581363748988386144067942648853561633507047696075075003690372547175496966608000745770590711122085303818354895267874081494352927116650059256786173283946629771247934736479622130347313335098693134059143265699657110644567765241315349072090514257187960428362257433214499197740934607804027072087818431334071973759381820799218754123013265918925301046785644944609580398660227454431650235923903674857513309089500797823870636783692040603428127883686030964522930154960704071105334917946343127018507048457085776950367494878592037529138059850402017774431585249805576827755599232650796508812401217733289245718803607567288146923874507329875222770403552794916456382319628038109950871579584808974755303867821927639920426899285988861058491596896168564745854649213643830042296244424056815107158537129470675554910463428950790314807019272110989030715072071467265299541738152990525191388087794639959896970652576556779001369927799749477904830814604648804058450603039984322762709212566058390492307471697728614671827330504631941852974850192691658776420237700895041680407542527670861933170949802323597148343441731327960587803287067946584374527746558637339956188938863472290292009986564799474909201021536687542973332633014930233881864357132597173137247484942827281983059957556110783510160748302469900132384872525529028923959151626919329193085958325907797181177425098947473692073830028803184254712872582252186167639174390501602673315187294138859348934147248345489808755315638927142095000724279980034167212325459932616065755662544880358305525004016016738524976683498551960350467546886005019528698050238757278442635295214899917017936741256707094125698596833846054642222181924621209992045346662842691097053989709411556449509627034855869000829677501760973934354135928488)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [101211412501,302264220284781508074215539,36159041524856930900085,4558164037853321379,114096838825,4143687735260190951,34535655966782998681878,285334240503047360043424023,92450684013351282049006892003185265660871708678461,372367600248352166950607168,264782796933714012697696577,3724005351684450394136693709127,3773381483992360453135567821128,3525793483219680904740856797514,284125610047548079492995404,105504938317,128152926073697919178840400,3723878398533872699523302988114,2436545287220325404174139562323,34093060229596624230742,3723878398533872666546276145495,30506893365324092436534244784478554,33798524879930579917150,556420264434015,101210298721,2505856634630960262158622693732,309521759861241826231228773,309522350427382521453517159,4090301396164705704361229621608,110874171753,37783526084392492177771,25151356629110853625134670737611116,1029092311432568960873129787233581675452787,302264220284744117965887860,111410911605,6204260380158742260332020852749520131164700640294954899835,420059349457276,560817235499389,3837530919917459839,305892030635153148662323590,4125668937894861191,2436545287220307378778097260936,22717170371062339221214503979587977,22717497187232710561607077348383114,19797929666753426852461062468540812,2505867516881636036898039404942,11151646761348331598317585911633837668342339987,110876400020,3179184782133857213496648735126,170161711527151810058284479078405413281,33798524879938096109989,111411239334,111413270951,102822943144,309522350157115935939172780,103894129069,37634726994360536996271,116933690454824670323294237511402146103940581595575,1713513347334207395030744603065,106040891834,79197346235,28485069856414278293950,309522350535468912777796031,302259497341767517918271936,27599103485792448584137,305894539031988820267145679,2416692307115412004495775013329,2486010904538577139145221511641,86177913306,7058734151157772961433577119193565,10304078169458791172989369095231969,111950076386,102284433891,3783298311641361341467825052133,302259940045597693493189095,302259054493789160862652904,302264220266747311642548713,115708238314,696982703330798930958641621352487905663468,3333061792832952813,234558618083362594858605038,1361277029841975522937827631293876716837366,37634654943363300268538,15659902105347867922403093850659326,2505885645898683543118744263167]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 453316009963611744825880519421005742160451600290395690366031020145991889307589436815104118635484396951506492540797189971520414005066327188165292048163549543221514387980009397448831487445155662410983676968932194494208809338087579944172428122251921690848937356849720271702558423962493282669419723632946005598390944337394915227558053847960446090711978538734909351092322903054951399947049415799980673731072157339250922301623572096160559910704960724450967172637430679013862438138676112336821649419812760558920508103975551947977024946342155260013622692700164691476508579453122102792914660177398001674219942030505773892792529080003276877713154805751785375945808655861791475635958567494252086105173932368876526278669348336117138491321125434206752276682369519011535116639454130160832022846691362877683325673699309596450356070940198426396816962495158874084896473638461946683229218663846679804577489359457837598544815081235252620944156421437604987321586340615744101683104304870262619217223344264414511356246704260021086017655724851199774835273517884870254019301283169549212087162842746187775935398722688259637751914930911339139568766881447732769496408315365752373616760002493847130967911415098635232239120203751431539673903560670858956120942361356664318618440039838615048016196211477225446815627640883934857183366638320867862392078460392550222911196468042288504279980414385555806995651482849998822091806315728847133464529135987324608232796180872054198695223774133784486856777515707237928858777795454342520532721491230602831867838207691867759814811299394129123749443759824746352945199937753730526437802177112400231435185144308521478763734013401217892553716595641100451052588880758240093811133048259331955154554056343421180936317064628688420827441253359500331324417202829882076819947387975495454535249869706512758040006801590256251699496350988407397713448959782150966450297949260520841066099640412911813619702312387791083122464235100493902912018174397886539757667729042249396061409501887674782258198961006804765811707268943204057175314605318708182871143111134006833539059549131804505337536998150738591491008671579857397792877583185661689989627508181366365502923447745529641903450697701064991618215983240837262438650878316268432990699917244542546491051282561822938645055685316147271642484961819322112871657428113531487305086043530940349641723992184384110535820286004362754582107455615347106297285213499463500544378347052609042101877030921023705803169500916534186039970332658127330344630813667843083202050837682953510857393868662909454096908195003253361898219770130901343824439385100450150558983773442847224433025454261717374212832236258757175341563933397884831307046111416706417262573403638950876737714889032852272755223528928646362187170751426563988875025238610511181913237479431485057243560755348155964346177611153926619112304701959830861116790733522836529968641531072408646767581548329261010061828186642590119756804823001195771734512288198076037431844079383799425927246955291690203862362326928471340444024327692458755174708917033641347443001996113787212022264)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [92450684013351281643338892889523291097528296970784,3763491271455589190032745699874,27009294301716199447082,27009078087144321030707,48213070411175353381164875910373229983473898253275512060156482,32322497081878637582915,20284737199339529108391023922518598,691536856232068149970167837660586129234504,3060342538362460707106332809802,113023687245,101210692174,3179184781248341435960600042063,3441161381789243998,3235524376406090481343449480671258819382662171017838886267269708684233,115168156618,3367303305168825683815955045324,36896965337597373914061,309522350535433726526888910,30507289554499599320766981722610641,3050435380791761079496077876179,3873559716936424405,560802744474583,4486097646648433624,4486097646648499161,99600735194,3377247933536326666019334069211,664309614093431898200200762558128249773020,2505892906980521346705449622494,37339470982985224526816,4110115690790947402684741458914,305885979562621037255629798,3525793483219680904748104555495,3367337156862716405091914095592,3525928884092087371734522665961,3525934945249684307706268228586,30507289556917450959996240072023020,2535609513438380739717872163821,102286269422,301050571450086497807178735,302266581756288516842920944,302266581756145547311455218,302259202175839138057362420,4269924863460908021,30507289556926305397151620656798711,4630256836665089016,297422760919500493176937471]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 882677654244962222997919864794088637157972313557491042009216790001499553216926139887835139913484967358378193356416536332809316325421105643333139509151712185018791875724714053862186142076179931872646966429627878434889074230550489379777590522620904437257317162591003143029738678773604008023613685176835992043530236596134141087897455692519203191258215991572673385964540396771749213939147504306695172898494410384487764724718301839696423339447171489131937104730515202389228617636608220941205733724741494740936260494743122051503867429185814859517224444766315667356757532656786408199828821807439238692173850947392246722928874840828015100474213317738703500760947791301889749489247497913286331556102195411094736604689792528257647277013962123473174236112506450635544921426492546399587680552473858426042841234807381191496521536133829077226627491294867316143421965697195543563434247945921859779415887358061001034290745690171130762648689400663108472442968063609485215815306537096896649218142179427524097738622658979255517781115756084292061613328264672138345956122631058161700937712645612195254394976826265074305845513387258028541341419353445814481235555151197491284427119153978574052713253543661367892847535670148739497495680394051812329841683168342330348221172580122708385496610337756277471517759417158308498958551682919800901434819566830529172138891507364484078459248186627309432902490807172189288034919360143112598179223208119573405224514294162898352270321806504653016620612723650137190534036531284936452487207102166285713536293570184512344917516028588694486112960790378233085981337271750159943988801703379338616183633027530316227772901948490557278575362292451020243872081349295009474767097733480890031130867124156820012647373753460188028697008421172793390349912987848206948416665220784218954456298229255602981673121335572816742218189968967010474409711821144931335082096686856076586480933534611051083354820907109842505772535462008054835615247919403488121849156621167527337113897738702014718050241822112447184976473776695187339813755522722234121184642537634977891475225852124818957495955650673335687630982602633704212384394941947936640088399554330658604065998820349687234785723235167921670224410783987305208606780809456445005925572309912467715919019494995705080354011479986078599909407043054175854188000874325537890165899925046219619442493566728985778899434623023163190634592141363337430902749401331227945085722023840387549684534094983637701538279651054743911485701689953045513836893511579632230844795411254580770197357050929499049357569955592599051787223135141227474546392081848655313274555628712482130438642302127441906487300747970260145698776974714246604628776836718166226715660295833775810766750240480493360920643657871955423682057537844040794353121713122279353577159909336386560995275725870918706237343773760212652866876005282951152797217248427290559095567317107465284780738387618409468022388048424896905093117)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [37339470982993548123138,556420263910404,25962742190879372964783418978081797,30505982130228837687531035611110406,538817878301703,116241898504,1125518863953649527792207782608148443378821927966350348,115169991711,3369075193469049888,1862074615858022669599455452193,309521907741522755330186286,2535534551182082530048075471940,3260977809441561669,301050571450086498612485202,4558164037853322372,525612465724549,14929646220678252659882457786391690,4120175154270810457555168402572,525617834433677,4558128831200369807,372358007887384040822152353,36306561434251078343845,114096774310,116242881746,613539837320404,91547016462,36749283292020107582735,36749283289817326230800,394961471729259091960870297933503273850422628298040002722473876813,309513495017344054816709970,1399409255779554689429230941960204286827864,3477168186423909749,170156843362579415745483772752447839610,3098610698277526907,24341397401552581287024190825045396,2535534551182082530048612277656,228896806798896728275976846310120810009294081396134538988579731724282523688408,225988962712649822295285877308207537626,4583658308138109691210860256113065213288438414362816505769462877003233,302264220284761710151933410,20642961848524468951934603436072309469499499765606785209925891245456580447818289126896,2535602256783815497629397982706,90987086051520556532099103195896055358017074273786,23124452805992144227799110521593343]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 938760490019043522146430653492443695159306122538575478592807491128403624117905949172018095775884943689183559004945726198356203590352135619236024137349732191564708929743978818619785364241186477279095416532343324593753355669847567642612429364037192656800864643839510030696428379714597332517523927653928474691861632761260949148290680727703890892301077138500593386595354528173554298654460678388295662840431116110769695742809913997943376727949914196441300578250015644697579370117242575120311356457495614876142320241428897014990642219306831515321229275314091409212695010722805120199374645354267436223173947090039073600813467006253738196598335507307591698203993967121150772651100418094469688742397684370943216091607684491972277633160424889940111748771481070901515870541039932755170479800951913686803357299933280792292002792648751191972448674388777304390639687725470026090152243790452873018137928856264382787515152153566689053538115077972207053588697211642117250388143822828763358792857350401342368350054809387905721497474900421982416494630152471067534914294504996128908100702232187630466392903805127384252278743913214604032143046508208520001072691662207254364386827283495735779998476153971170881440727852172606276617990307303618868558845257242541534310579192433629320644288654894999666086433261018493604855257074806190382861233833649897820747052894441637163976780152273564361967847295699703558174340904956881976002549454201077658013462025345539260627196331930781975435651516673196471538294796298223127202826995869592150029937853860115480953999421064359719946371203072671821919601428424811054463115630100241904919949430969181578502951160854051461220916774191035014686214323537412156199657018774414539556238679556028894286215150788093416198068798189721546835316101035163202779005216567028696529191412410891452087596361545491325175716676548422991945751581987039183835741509663052846082952697817863081392528175626187464370736445732625517710368015619611370911323792749408110129115856322695588346250560922342492650422382376088314922844933852334444008155796264726682501751421402173807773484246218021787859506231530057106615348028824503905857375993265368040166279973458687658026670256449386573673742150713517556617345075585884426714828993939186066110532708367591752716785421697101554557479184544664831372854646679525844642396574809525898782021498163717105665014454781913490153314504883033565003890566805881588322366002948493583674196338226908453898263198326465303504196742034171543190506481368708203258403043232863628170490101171465797911136232585969915183633375953244784376906319728761266516496773691336145729630071210129545868177009820443138116215621386772807539055660569050933516882011563707660215065386710615586985168983655637693165928054671865692013243599769232435339234612903023150346211390262404182384423220646772526536517110327854845433285733535888881989637443078936358211850141714548319458189920612304624381312370250619389)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4060585991253355815747913457152,556420263910913,112484326914,231612119494076378844029899738313065382221001641874000817550266650501189082648,249904681062567996982391918669844487705,3260942620773981731,170161711735095510561006684581408710184,15361071409026122275999131041632383291257108503459440137761284350573418383917032283737,848835325664858,103778035609664949464435867131539497991435289239185,1241427178514370065958946716100742913597184,6277859094677916953152386086543173542620649591947741765390,3477185772706832146,2297839181240643429174569279251,20771693258129254581605861172223766,309522349868650262688505623,309522347941096425349848856,5841868804310112801934568667258652,870825558220573,309516889416123898327113507,311558188847755240111966675305216172467605775377781760855145102252389497248577023399760027283414715503211479088406527]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 330404280691169009654785583479915594235680354365325686492633094668059643847447873143442727518281510855429781729746600186449804412029549434879990556106362828119513593974397720621867791132786920437893003484382405857404033900016405362111513092878836289750494182193599544846145216189317606870916155637308850981579343690161309051622300046267093795632379758665755334401936332190542687005413816723628845679197265929951216580950302059988937679966732514713699567951047993476762606321085851638529545351026639553832825252889750712197100489304362447520337328509547378675252280599113454921502558393288364227721535879549984047884486820069690243261520740285818579888315260158033664761442890581098569272360704391374912192139353781131209884812530161729579401679900580431922622370418602739460122536479465163893108488993596347755818536210297022242761304036111928081000814065907223975672492793195278031730092731696548722816693399742070193189100874707111961558839542250702575658785432101269087923561563578216837986981009203671977679122274296474675022348894811561301157916273190174452172487809338529662314730832463605477684893396406361745602353980167452842470014404877427215840514176610638496277973954515019521853938076179065604215195852242812562975938211418618909860252679904833277865992735627017819984510935548945952232746652511791943404147510164855976620430326393822963646983606955683929923167734354981219291171208400107099439960851097866967248187114985663869297060168528848847901976030487284400831283228435668026899132089699813708388437370313760126708997959996763929667305160245807635826975013468172559325197444204718843867335775396995796468993570347801723179291018361586435652353914203473940001536222410187361930424058687082681748677937337725079999670580712201265831251876245562384096709041763596896354865919639584799921944236390441064242907402028817672200474434123052322205023561273926826983059399669868725936388486145362969401679975245579817314385595117370908060893408212863651505975183646008429010572575348148887544512105398630056692769540177221880360852209299051090442981592015971990730411446012667786737805594741352626476013238295365249671709976510193768687646578716523838105387818878717460547424220221814254027878402359755449533411330753593057930408328703264673680967546253859657674009515874999016695442656171081822549870256690325861523756017075649430301253617197435338889054941063561164799481965123798929240356070952575228109702821879273311136087234903698876681926063855226892337418320215393740424726718942388853187742672244144788387467567847928561845529728929875390139221091319885573889583639551056927162298279528871800603425520152267480151375677195761043683923316368963521417617376898183439220058708091579825538075589896286098742019369317688597307835342229111836288991511778900898447683539629788101253074357594887015626212987001569356585325025956906)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [217132697329763635957388698258330316498666666315466672134544745416264440258807,556420262863096,3050362845242548135563302150393,36749229174024230871291,170811071498944606255964545090828509441,309522350535433719812595980,20771713134087214172995318522618129,36306507316255201632532,302264220284781501361004821,297423793991242611088367903,302264220104494563380240672,133602343222582960454150847144895619365,398071260979495,769333376871172919099932834256643205613259185871102262,977878734784563274062001457234995204238299989247977397011669164780279664586357010985826558407,1897366484220541590910779420907655235958551008799515986589975853496569154551292401,170820401437080100964848232968076534258,422945495257488050277356880205501961761258377243472877750026215935]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12579744271861962390454238342333883897873164297008648853574373660676133479810190553578843441354922117000525290618473540821908055095566644031221086712722156257875880742010774032440835532147407603677761668991497869522547409256871701687664254393114895564417101532761492603702625178445368266815164227668607087161093277560196732615993138753741979888896107650487776334851337612162375377668993912809663590329024537944233384097142685336544464821353624039543287197521821750488349418320586550760327893071546395768807360679370037446067586236440056246249643135440115762607738051356665399887224674871125863894836725644136223216545853183795667172442818593813283820021460666072219255899615860792594158838679731099468517031470070020508727712749301882291365621640041369333669290719358160022680862547289617736932470892478998238500101050962828848792433449983639203757506920503909266354836348562848461456369838907085934384237544609414995665009617719331492311465721333398333482277072534721514259275307081016304276086858379286713577841871031835949245362177130336432092698981729832395094112510604803176581399525594353135829717050507478895347307637428177938554353035416551266252301340561239659987438348057915909086873214288128344183522333651008365559701727842210174702541277275537462123855625977800309158414173034916542984382369648253241076901459451532864045931581097274377000138345153367095908054275879703498720131242009795424356260051034144189813898101837524946736614953128767127888256564091424620949765258413055078866732248460999584144229580250211560754762490957092485464839539489195919157285505040260587495112533253505175576360669449801796855389763277487108400161713361742570739849733612008631330588360704939922932683084511104387095179456784084526374966355210688618328416908719734802143450064086941478842382256668069171145880098563873059043203179002963562892703673616132354610183135089370784449289716278906033288794243589242364309291602554679968345639449587891709401563436350618462468742983509539459147241368764310064055606839774588362525257966406604536598042284969940318091414446832126253319232713798264934037274637367189852092288518576822147480161846032195936649439314450138080004663404237786402221247047081134017138282931389168443413166276723538832191508850998066014099971395566558395686903252657809895163206805668063925140649982559448881972035055378490485695776324415989073077110551712049134723294520220702620369619723213281484396214487981648293554650209056455275327047713967777848157108928385787721646044150853331234925538325477691227857128880559789326774625065964486644562354438051706945049167197790025814364361825111413709429214918161148698520244704427458693831341768681053167538607480309820103067329894793030624889752842726419462323250548293913955423347426009443299692848988889812372163035493692574073131654135165072137801791342415410993849446293942294076544238541258989518884)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [383167002414207952024024022901933364040995227887247904,114094940733,159526508356994045400683799321101345365,3367343199720872966578720350815,15879981803174877145328848730622668100157973090,14571528655060578024347741558843297688498987093371251143514238713212017311345239302826,27586543299884011492598830340907691,4558058453864948464,25151356648453666738968737533436657,309521760131561170316043006,14571528655059694600815352366678506039748615634113337401565800903732956508244592993068,19473411068359431344913098601669423,110874043184,86177981233,295012731618481804732933031,112484983720,3733781910583041524623105074089,696978715322273208258412699375977610355626,295012731618629172310713259,11285532914929246585205200677338259655547855795,276875449492844469414929356,4060590826956706340654743364557,14571528655056270997618137478578502666502738941157671042730752064499889957556159947755,416360866072664330299710906362246125734564077738980499191428555775]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 26105826782790246636313682324747254284354902176950423610797773485817273203127313728138888371477254992090236734371146168506628481987342437501768322159019176169459066072223461777045614430292975992229867722435155177108063055250863267165912243035976244921281718497270818559482186284643132359163253771291650648667424507060113012791292165405798320636760527308858840047033528423940714477433224830389083951124622047181295178816483136403103313424776665803771892523685081466977171531674580616707133904570801969819025852703843791654272252577532904513940478675495670042339825623092391407498337652684476182997750701697353634332485138216296610125467061544879000299151599721457903261866313633316349857841083290432859000011018168372427293433878318914308517481685298821850569520656557388817073072856247952652980730729157518294007864305573898055157891540440175894847236721477943808039738831530161601581361533961150234077468995712181002577051160800278785539979081449189422610304960414634244928008071078008224155806250267137081524088962016832910054435665984624656608840079670677094390444003253030328659027154283572314606620187299823202548404123480256124795736619858995953813345041645530842133093076015368757629056684707029301411903403533917322952959557666303282220622902074680989418757285419310269530256947655535995558617656326786924152115677437441630908702670878002323495344578332665367922832573639880664021991514216403938259502686821032914810660821223509992741106627330762843790012817647875347108362621142343831171173135791526684171068214625757201680147861172867983251761326083883802034091446391200388607744152019825047697648360148954245115090646795320781260617195260540215977128592870069530775029757227171728413554037253788246381965167639795798976113212382982395339972334756804046124807356457227750134400137651893299786342457323114120966349021507310937361209284356573141501131040083163755148248779940294637317028424622327574836588656497646822275633364766019731362597940717448373391080191456942392424336547258172527099688379330437643410768893642832968324193791846858946517127101479911099869947068878170984667142388185638119964737074190215204951077527867925389976218789541679071948383581382445414354982961288619988998743701660615208144607196807489567886938144784309530432666107973659098306596660818514808077331484006667474943855052105098068330433530107466498751723914791478425044405899119136314673664298523977670468220966740247629534463904315322734825525437330449496877500258645278240828118008709113254264637296818496255738367455276912318102991317256416378386761081451008394065154733096184000513629798659652446458927090570420377320394807077549743604527931646220940429466818005849548545418486142700596606759676534609960001080595323391253758259270571518406580437647281921327489968380307290879116188938029024117406678150353178149600879250755461547702158804176649418466104329885)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [279289906678977981116523540,4486097662754628629,308312833230977064569086998,308312833230972658197931031,2525698729828128015974826484760,302266581756268709793834062,302266286428096384206185551,93547211899800231961187169478857418157346771313768,36305462417371856413975,26505456217012162592454675080362587463215983372712160752266314768892208437,508510929087963616202719597086617501341818918928500273802388055381,2416681425749801515345052083554,2069045076066631457016824010853710035854699,3773381488715285452732582471023,2069087616879955783038728306013241714058611,103778035282952666284568485669813515413290190513527,398071261111672,15118215565417103969036445411735683284791730822407261487762814701361476202560468723083,1845479866783200653903774894298460558810433869856641010444963936756752628330964400,547623098328498,225983445263407498683773650202392143298,46773628223384839725490372703166203743443511190980,420058275718597,420058275816902,90985301768647535284892867667563469383886619420127,85080733776917884225861687108801275371,6824839346996918887224108538233870501215086061,47047102496842714390577112003207103612647288074830941420002598517488625151]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 769319483551557017825712113404183506417903511140674568645020357621922145386236281523174549467353219139228326054129765663626710639539902165925330738248611631569271287740300694060268264586566426782144987075770019426523971597640877527110336708576096331885792957191804875100192011074015409861739103617158357306589765327273316682426338339232672851610929937792050914288427158156647948320815118153210636625814314758918984804349521077424497841078461757262640566663867311583305008902256000308779760929087216867920151212352369979655333895027871545196523923509199989857807917266544848628581797644523511154111681818130171059447558252189491636345847966755119376697480594892706270048983228311680388253309362137992857975773511373367703683903412332848155032427983480868373164868241045649760840647162577897569574435946636978258175539904615079577875134051397617276400245676702118960130214534919983594563204736486593236379923979280387490434115846337884724190879252864613081468956616886041765201338634902761232683633384198156773384181296062688740525897781846011659999517635154522088111813070252367419519851343540282341917782774449745338973193782007971668184396579372850937357099579640604038873245448839514199578947463935929523139555556899741119936782272324346817239507331240140118055262466901981731195384749982968907011442974646086666064139997752647926009087361472738822008967919890721265875635507766410180746241588847724860563805452065536648893382575720542592179439092791445176608087061029167744941483587416741667728544965489015839788659421992490074847521353554788708982840768451669687532282372916459897505780282827861563657181098851947877212034878575629635962278540461399506038051466833432268270127362709014719602839588514276193413445501294132788688552348507775312089796312967935716754555909845329881110037172213210204012585837361920070496102202956781279953937788676646349091440338876135012127613448683690776331887980578614633227152745894042096371796267867448218012863170380602858388024864307376807182930002430226396739359678364603804527681678738007206874245411996092563147001113039524241304690659717111903004186727541625460911685409888835183972470120324431646528889109677698946338401629648308880603832232761421216086717187825650428061320629274090616142137451426590576773320021838717755880926005173604295191847370253913581958642593765404310420029134865809608863903386953403005447530616598105018389789135346415793275754377178155844663905767696261531536494749547486821522955385696710000195500249790804289806057759352972417807973615010710413870934701793734066328806699810074936210822489795716451653087451652897922761529216801079277634317155001103290396772434385148734020086130051320289814404515558285426714304849045233967478953232852982138139150086474812950018904493838873287813835281423185186480524632351168565398210765106316450052715332051858381573322490997374717922545581)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [26505456217012162494374960464945700528281773635092373000667010949141669527,10385792149421420763507960182351516,3098698659208013479,4107661106390148776,424462761404096,4558164052885710536,162184964378319173952458463128876820171,2505867513192053008590448142034,305894539626554149828208341,19797969280833650696543419292231406,2337458098938941842639884265199,2535609513881102505116381751031,309522350427380325113800441,112547045106935424120458296917049198315962108618523,3060334074553449714211733907228,80427868042682279378929997840485328672,2193794235318894378289658209362915521500140265449455637842088622459687026226538278,57997752392816078759720,3621327334833530666,8194935362524659477645683945776943,25477212286176588612781986572216115,116242753332,309522350427345136446744374,29045579300823467150449069700458295,1393955435828610857809000506719036569823032,79795893108940175497635644,1838069172740068074059583810284315180504670660610205257456002918916384833027745722,295011993694757048844167100,538822172092349,8113419456593764877274853830436800,28042438110221288941506,264782796933714012695504835,28485141940380487198663,295012731618618168333969352,58588048203174784411594,229723652998956975299307468,2535609512847130060672430942161,862029465200594,231611788169811813699784767002778099714552104673724468984192850630195165145085,2416744296534042143285411194879]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 255292047011268984073521596677076524306247852653120317179103280976162709172022923465836021496544986683605042815753593247165006809206076305492068536999329921409331098862259681029121397013726143737612644844863562885868939917028272273142961239670320638694570169423479061582349409794751152378234837809158533716313394841983098282773590483283128706050992872161648617937270757104651625330278119490966090440292744898148957187550035118933327318154329541105766016381541632004112213306001649357798432008109429067444145362292858891898688683398424986247705593676920297894917227460075579126672342119003339706445775497157081366588329854486995722034134973170830511292381311450797060994666710717371568718312572282500468378746204361695782070640484387852776309271428241348232377122743119763469065664265686288762487877910331814700957899601476850539546058772020702642260807966387420708026876871494963794170143496979267609742220283307783985828121673161561189043375111998537852775481065065880908552726517341109561832758942160338527084025560392095921966048160389510151887662782777813801118463919353236737738484117556544266152227587174390982550103668740818474594240213493804315321016540964065199900002127743684233189497842275371063993807744029126572286624817895203544902942763526881765860473737561577459095202814559090556621551345985250367352419920885430865049538843128676560402005690814689056206268217115261103769256973106579241967937753630648165820185457270680207359444680833413955633124171710611808764337174225490236636653003407069518115675275122068987522682345659276598149498689921495342037428076284982328591583878111833711262151549315873874574008117574867730819841122717290702285865785009232277827848349223766581822914257004729531537705559290632532972410855753054619195203716131853513262795250966082826255485647683756828447687294704127303253323887881067185967546387411982958025374542341625980772744571183456026649752137278957978958168417286039807337646678068974780391893638733910167505390254934045142108334735486289749821377436707381363119941711383022919484139826770402991116497957047773817135195414377742710115410808731445014330213474708881521488127696067160404426063951310270467093509287492783059798382551896486690661158047647311833756745612035722632218443516508452597527198958445538398986437552245983895028461909190950224979381486281814526477153119083507178714245060439232229998259203996248157103169881855986440429611929685776898915565801619216368417598415225462542822089033543249398710259520421726979228270587085383275227661594484481920410759415247819276432920192166411557084626010799652222231735073822437528280575826751546385351975812005106717211412347052319762356188965575516503636354685939935593550932624413949772506557284169750882918045086082610940493848469179903258732271823604722064071876177212153268345121537539329422929167887462847327968899198882781492635271251740580639316626479014879039097261310752952911399799454440636)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [227293698547961409457301547,24989840239634091834669517110913071,2535609505025602478228135159881,3723869935315031414004725885003,224373678312996591071456799168221058282335862813584310747547345301105711294691,282916241343917505790716132,3733767402735228284338795325669,420060960073958,4558164052885711079,264782796933714012693473512,3369068582705441002,10054110690214818373734791190787273183625717249017768388853,1393964741722655566853817956724445484689654,101210368248,696978715322273226391857163640258417699067,20771406056040140319321290149996798,3723878398533908723922275444991,1393964742534417457558871813326037928651012,83493169414,20771406056040140319319091126741258,2416732202847744537838707058956,4090355797825615492788354885902,295012731618618159744035087,111409932560,389273023883537,2535534551182082501458357332242,4161697735454435603,309522350535418326652201237,224373678312996591071726539341347067932699055250269196466797231313035257948459,112486951212,2416744297419774144177620953427,3733781919438559667069225150805,696981374102832885620882680437318565538137,9318494858147334511624454126117834329485202790452313074058,204716771243065565530794877637966473613,229802316445327767260332200817919781630986231272884105631856693478752068020664,37634835091749662828987,115708176828,3369068596664084926,2525699947904505646831986747846,9220199642193337467432902521703137416487958346230148147662,297430878405752606573144527,658865096222726593342039800743729032374738,2535609512847130051867207084501,224373678313055829839004867572332355694850243307244674577233658505536561981947,31436801094388406168060,28485069869609223137789,3477185776999672318,3733767402735228284338795850239]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 862368907376385280935528771715857670255766691202029852901224424684798065653649776115657324925401248761092820761143474109725522922634005300354344685765133247732844504371845970990138846162093595033117980318671491558226432195217112416740007070482528414954034626926583815888796622046603393990010913620221639334195962637004555615767049565944050461800284237577475399727393603927149517066455915395272967397074921722125459784250431231799787725545097142128797266893866802439222777841724207537792459440193607706438976059930101607936990713766570596306859748409601196282154319701944592262643144298064244384510039500541144858173399436317330052706575219558481264037524939190493819841097250575360305822263901667908885965907130506851921893158857405117735799769981150414961954397017492143344714611219188796858603472049204414628233324274213453923291797614529648930693770689506457758857209711410995111174355958728119525647432773969854575956047369612014341076659537000670589086388818605478015490882440750794633855571079398878909998089067631792062926529071508568657242155562827005392681189716833863597419889917046664704561980610410369209040782894260947290100491858149604894125559716306654123465870141606990804044138088592390678451030081484343049958902904607381164500971252843156650679406359458007686994501692364660571111967378268122161539269901668229300910723759295134194975914570574114457027035849039705513852201030207449417858191688878663210231104027598130202295722691106410382162459581136026363345014852424460182373753170882636810214073162474958417068599877310651877421764545299326568211991268894324333099657315538946648631445755031670350168030419159330512737189659965965401219355819547481158201468554299421550413173580844945867054238233718611886673808045367474692694970231851503470872775077836716026460971019654718819427841269771912217183884928697941441158327254247200829797370219091971535770083300912470089697942701489358360838424885392821108668919878075718660918232451980737186230699291591082273178076660190057416592407865787015427100449280500718072254020685050148297975968055518050147791457037463139970646895311555774367713592794156308004514532514130833608985269609612712317524043248501258467712340334253502221886191239140476915601698914187358355186781911334342360048350602399722847755647060567055324450222537320609908559996728626353324177529205970312916075569372140781423819904986550231529189765064000869282165186214648481873799252215216274181186639918814185511775244167602080348101506724131478158219906727250842575010453619305999326837841538727654468284593523410084656525380666256346013656858736529932287425082867775163198578713927942075617464403116881513997403177093090085491294855682278430651834061674182285830619667407534874056501188030256900834360833096477513265030753328401922581956370023148799032159883716637117821228141395285872134688820418950292594017132841091024671846561753186408418197092473198797227950260)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [309522645611279106643569153,27389365028441966683527441304714484653605452003611366058050213049451391529,83086567294393786450803829394547681839,525611391986224,309522645611279106643831347,309522645737445869861218871,295005647204097173703240248,2535607095438122463237994523201,309513052259448690256652997,757359291949905724411261166219728224592439651837356750,280497946928769688545798863,125837836274357205027927352491483436225318750730534321076403506333549673290172219584850658,28042438072833595484908,27451980106500565478126,35126762484450406378224,280497946928769681029606131,393668919438068,309522645683396065987635958,757342849922610499171066440953840695638139480185973502,4558137662458637055,80425920792703791749186790071731006212,2756530658900355847,2535607094700252676099551636237,921985396192463806251533267818976231068437240087489313,6277865082452622803103947752397358249668640118053339376436,37340191385194177604405,11419370059877689411143608228974113613646113593,421299992220602992512157717303072664634399343217544642624266775360,20771663547568311732479262788135763,4558164037853326176,112484789090,309513494981306463583972269,83492645806,642511599809138600658772494793726065519536,327633950487478956175993777,123317222723173012349070258,4090360634119189770460926127028,228896806839349812514788778913983033895496257037394958579553607189920308177888,315254081576630413195316443718120878867858140141696580670069994163085224482333305401025991439216031491038514250689535]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 242374276088664102411302137756105524486764849454915315019402941560547322876394732789332414152407656937192782395313638474858517803329185801901031582948259136375199503166551168741450566955981553399506051282794737781371192565213405559419517748549996651051389255579673669095171204343497465725815632491415987837398525835159353810761333969931060566432259175927650021563960071212415191229385039422712115782401984732135731031255875391360368736985347530725473373284292789993119688409644220931000756528287788234847609235828409817656045800919127754718394348502244416218211428118636154790868761490311469623936745062213526785854331625682365499233060347812796270753512603005401745268856119552855407578162121051284304854677004260927848308780202166372499399950286176151146793342776178532636149602373777154123342450653731458503879333586520956965524535795680425600277359018583301334376983583651473907271386557704127764155192401797058708587042618400417010290048444500141011706953517919722858427441092393454632222193927140355646130043890464439806593401511860830140409662048859617982855564429450155470409040600684478545510791665534106741648659536661435267942416263792711091016818112591762472524949722782391072186945836178540068424618876029079969204235696430097454256310113400383432981830747110473403436127199963786307847712464947291615602286328126687669671810855818417650195963436412426231282458231275402442381089969172684116278475007281976333495927349471787157263117205849786115652320586865063447264775255628335606772342505387188904286459924866743366523813670390245356739692743677382193917330075377439876331605212083412050366111916221422300538213368645467411696311596140136037624248561673535579897942510375318388232686663546070967326699606297174965053219719165045226490717612253280514455022755317755008819955286599073094054142628945708444777757722016363302457509365453135250172672511293673012904058584204224727850344498050306182979423924685783164955516185375187912655045085972413845571497597664305109196618155918272787566980669889194984385896825631623942116927934617166821295523765755946972612356979957819990783695921844654488010502160466240761218218657754681126848071186313740743439520661615729738505245301054344690283605440949285861383981787805002502256806746045415035718755224350005300722856416532333755254357620840908057674282234417056537853873158244465628093760793112824108909608938850763911319212165622408055907249761575703705185951260098289667275880979104962348146011084614754017635965070073662291786816629538313961010169772012471139464605748438104083907822581306408789662971173835674253584616237652583710565144807929265550277159541564791218572812301851760809554055434063615706158391971012760398412929357464526665990219434848256608801053942714625552842315242211311301770171328017790469806395840922076548754878309215379297923724900379062674445639728409838551288366229085082260741050251821979888600370103623694167445934)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [30019174585553181871258062949002259,93547390294838889475476933378521460007289694825504,3367459260879326734260854467617,20771693258129254581605860367641761,3724005335744968292979558853799,228896806839349813519223211119351204338386910989022640017372683991731781151957,309522645683396070820261079,297430878405752597983210712,2436553755013400604274502839514,27941504741131568910496673458877109315183272154824434065976088377401715934,3332778084201671905,309513495017344050518043878,29045609021056702000208238735568108,5397422868256738511929983410149545717218880807,766340952314003715326676479235416849947726372592790831,3050387024349290319090062863675,309513052259431098070609212,642510937061181814068339217625901857287489,83493563714,642530209001119204771914347996292895092036,4485992062123257181,24339961183164980600140794237693278,170159115022168004117679893565305269684,4152248147607271204684199030585967465582270191989934201681154067574202,3525793483219680904741930708411,228897911698468330240762065202507183598994218394683111452615839164159535001067,4485992089235238380,27747505066844438047993996780547566,112487017967,11285538359447847526541731522840334109850775024,11285538359447847526541736097686973556850994673,696978715322273208257969869420820796485107,2525631028801529933625656946166,490412184972559835608677743082684302259260948922029015662720527870,33669998410690168318573967394483711]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 199909066901020803776852208636801714952337417079818703581552697164378123515406492824578017513378945138230894687745292773842195185498765050392608353111577859613412226134314295870970085423942973076195324788952685126769888994026564510040731510849911312268077913110971923908665738058512346251595983137254630732293178402249971419187173417762690362669001647891771676135057370147169284184921456178590751664588356359391127215257321849033547053294204733331923075660641145460975618972687452477740949800084207266045844089080844121920425209613420056719559053633616341992780974297412892063281458376937984116962685267143962386628433711311791274302289281071774753125211215753108633655657381217964838049506809194883739434099284388197636925510657988413272449444162362449669331116719263183085871657686128994136685402493632073347967280430454704534149538194501146064856109862482352408515548941206771686149851148695558177953452660025771647251270706432841857442561951215747424266152405512469108058687434765387527104865510744337382098026272922348791633386086670517052922875808031774641646035907988921254877756857324988385202442123716533622412959288727531718438875136724440630316759049988532547778901031685844919406478790587366382380773984151604857370300990477026009904898278718129281057367257529341276943825525689857365777210242378138449017835045750034157283479941887735352626427613309714071452415990429118158717163770994374487276485079977223156238345400484891615438587914479308101371541527496305932845568302085758838130717093381707827033264146249242621489082836624101797624009813418955230205340494452357238166529691277041503580688817901279833969186562578486888480573237743862959694330900305385095733280786907934950078179497361970516396355496720283262907649326298581458915035457078205526000607275908203992834054761960498431034672730173438784592300209089397976672997100380224716045511994012665706968133889418727846667335531650659396414731715470642107852739175716384479929194052700438602276623544000111589496046310873165085140587051646019845228715616646146557326908219887199679025351079198122963053843645324651835574441914751935901000147146904541400640757413466946304523937410604421939659838557643856008120086790199893306481219802523040335855492886845855365463377319950625599315201406343502629650759694353981204129672968312220655026402185207857580037263574154073224399609508297770123347141066196407653118153648264151321157520616529885446100541960791701285470918729953997974314204853348705958509183676383574226528846629410377324160084256205510182921301069624951682231937450982808337060574763351158861171960448968526036867152458563112037659671076832516462516815171217609454439104130558619695558415225251593928717189168056530443138963617885145425908737227567153935647926738458862632811510722141604746327841537936115137554427215753677700773228724565302527734295574957764748342840859901596237019551495918598165648525523173912)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [5527208694936770469071560785223541972266471511662215012645899076382321,13751394422475642929623392741713347770545753099432187412093473509029752226106472381601634254073504,3763492480381408776064148614818,36896965337597374443172,25962752021863695313050303571734182,30019174585550968207919423057211048,696976717179873870962226688604103273819818,30019174585551263409874401182166699,309521907741557939702279852,279289906697023172663094957,19960188889175517412317796097076912,114634501809,110339469035,102285618928,2436545286334863663240039083821,166173459780891847896168860593630818095,93181881091957907836548401858182792016517165887290,551983294263100,25151356629111296455087628258946879,745383382024293598995964759519422483211782113612181317,308312390509119294735069003,30830500685095894941917244101144396,552013627993933,680645826161777085219151454516237824864084,1355849119612852022355237524022799100718940,1029098958303061319685361187292229808566116,3945494161643089765,409778847843355559062101669877409330260431462954065911599481139069,90989182283455599148878410861971529284979394424732,419653684096155987980318925170292703421500908153235629465972584378,170826406882496293483929235733528129471,499230627409856,3945617310974357456,310328229685330564534727952172997324628822575611390189371768609633418657425667132242387885945056900864122753832136694,28383405302655085083929142158419581426383903751975225180609341350848311295]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3840090903519448525773433942880136388912280756169409807882971156309262068255241123375084999803634879555984725171106734074095793488258082321203201518933684074487261248319713298855618368131075029355560177011336473102393532265792831724813918643077521502167680285685665888196666821427984180971717546837962695143735873389120865347828166406722965029073105315970952686347704879973052323852506217658089595396399000824632457465217156236039869519285297320600945622376719671733025637276394584260806097559106467673963995897035628627379735636669261510269670015355778772943315126824358579108782386579407326636964575780814449196423103583817680422802622191184696160479929057894212089670298953862921136077511942331750216014455593327988393363548903471947279711936298675754035776646958468736420196511828527012373197025197384750538118035992315299231831088003186207938371782244927278335724425485544443613826420227210812839486425827354313684143364762356587762550949665785555623016097503752587339768212809608594479708207047039488417549239508278533306996699162427859860050340583196700212012863932913674708247205728518960063592811923905825510793010262414340912387381109678316853763693907405472160937979701620673108225398347793755979255831911936918505314992781442072337841921024258990630858258876489876097468709015096363592911972716415688303463849749396601311350545473118772785374778438885488948348669630379988121823001120756223876914620649419536863238432560882350650526903649587667558085061823553537078650928274676674530370089317642475895321487489162646987542075176326976293170289480186405190800542429418732866925503370605887524701842215049716808557225109358152625565048165701377784810594976336055635237663733122484378498554529382565627274396831383401600752696283203372206183038568954201446606938062262768860002402425347121584663548810726517346636014857884548956363573242751737702664902952976313590916552572293809750537511574063454388180512764900724315972716407764290025324442991981428228264340552734428240871965414069547369376250142907624017809385762514852975401155926964421017548392681473084940299186013881834237968004033301486968531192087977006003519810139110603310239961890530261062265582226324985798293065053267606648550187690143994807946530290084461010590198489625491477594751596968535036054235830867876916608152732411275454084878713615847222995804263034042924467384147639784286791740022924535028081337216224919482695294470249814489148310147022191662480311972250706589318262447918024861117640779216455706926797614501389371043949869596307209458630648986235088375700792012512646917311477006833038250432392113160732624664185099606841709078057925069444597912689764501179106736964824193937446042900243091756125639569776943156757579100815060674380737106678650581656220206796967776141139299084551736527435348589988595650212634401512607138351376664872488654490343495193001392690519015438448321342658846622997429972149609305181)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [19473460629487497931126910947307781,302259202175828147773616391,15118222976110815157325621724029592052962329330900652833952715491474155498132535685453,20609404308220521720150790431387984,37635916100801136439646,499230627410271,1845479866783200706572978645166672703306333084229386204247228764059541760100970942,628633566075210165462821740235907424727980269933561887413787111880,217132697329821240067211292102743737293039049303774341918499033010077667602893,2476175090564203125058901193167,30830530401702795198825279295762898,35340352123782553833303917266071673527973545229579071310195840069571228115,3783433712218764044866278076884,12549954695609334726286663398467549279378839982155112024698609784551656113547210290062169220231644,3525799529029460675010841686494,27585315147302701476153288563503591,3801394362704343528,977878734784533628576482629770425218243277034394888317731341742990292248770550121849896743423]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 31383821094458302011310389865756017310011612671299737119133323717113769154648454981337875828165586574424274073857630195246474511643431275754537016439376564243804490180160787893351575315962081044999713083793122100127409303158476089158423585514005838134871911219422863316784020236771371500407117513919431921275435184980990398751560882141542385260968313255695661843132614813748000786659068453639388472990815012681259825846839331585831760158037924137213334771507039991029303061700501967039734265172566740062036546643741594911944341899725280856111203219232698965367996272040782794867239512177542847070554371533760147971453525958533232640727376845178415015290169264710047217162425146719522168249372021187446593469889581488945756551070642991226447315329742425228417590649080483928500639793264473481360366916010677358080145958577362170977329710673341038287534971766341570228522835959292180316017477961342857647359493564206264395768277938070447897438815993856438309448443641451370682165002593508636499148544398335625221016206678876867295917296681551853364118454078902032687177723780387699747787151504427426543992917735026788105068994464242380576633605046340104736708806551804948140697878363852328166341324789238328543881518965565304500029050659368546880721019980672524830730346866701054566598840049482913535846789433785048175019340926602034297196777626619331506584960276149430332801490015091538476270544748472273685437650429684884890621550406399412438932441249141692195662235777291076936838301666810556182289505006692353231340844149714903254489646609383404168732575667629981836557728152309112745801614353173129631814904710286678784427535644394533450914896455281829614559940622134741011878984246644817121545379077901177020375352264545339870855374459362559433660246204834363239962349973057897408645791868206838967286637351937413775398718223212207544431675824962477211060828466064613569327881336103113148739841033608192068968455134653915122402082078090290840037019010460267695511468596260494848166233305273742180039116936802055994908174275854055533931879798277061921814323164150981868494014836828746744513405207353900527807683873810662038205904812515682374490115390713627199106848062963066243785958062551269810151193153636543073562151840541826511480866076846331454883579236621686486448921350584645102995746971241474990639441979723059581606166055220296602788293659538943110514157780894920634016930300767826524784386453328022305597859236254952238835686858981157252425847859197830406005165023291721472048856181955951291973759917397797287474570637503134667996178103815338491713389717980063054337231536980817946791431401154361475876115519613288093164164803148998381811011015932498040092505972070989238185571462057986435887751181363862934435395358409027030319718498331676041185820916261340954105632712315806704229941750258476845679679450596798708917603792)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [119369962742252640207090164766897609648837528389633475155549651958980666324518024195781121,6228810254617955777239687126364391347258586794694396752387,125837593440739344763857737583055201483335692001651567420207608740375540606077084376150570,228897248982504774273482031663794653156580093153363587212935421177681587122750,4477446897033540132271262790010685563503539310020566576277465031480626899934294367818202911437401397847306871,25962752021863695295038100595454584,149815069396956313493182174110342238733750488347263,33264419554139962577996421474923141,691534197045384889801127628230666098848397,137386863591409895439919785066314285941860829508242,3723878398533872666537954620051,170161711636103830518822083472770478740,19148615211296058764698471191425687,37783490022612003599000,309522645683371896060457625,2535534551182082391479542330027,20771693282295668162101327223239360,1017766367496549187474143863100638575840092488301720470,2535607095585696356448942535580,3437809560927852833858554262520845011916833712821226640609917608571809,170160656782407118145964350968360612772,20771663547568311732479262788465593,421299992196071075524097624322847684995094033102021343549087200213,15543226268593067241875676128213924991981017503366070524175901627553552691216973214719]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 35179018104970539112799620919950058347839564934007606918145330463888382622793181796282642534382535575897308938194082015459996479682083455026544790211852708931195463556445571652466294946580900029485708512611194950932542633597412374638237250984155340777193980191058069372878137403769974577653350165382871147960942448810834502310076444707617478888210628942043770648366277035852311862255150564453113777520933227560008872619647011153675751393696265305184130019756826209653559275812242756527453673821069289548428684176458745679900685890103710512304855001264302825437287181672335003161167615969097028736820285858811954983253135686040644961070707202966197401411050787051769362790683288604486043412553946774398376262069353326506950280163685794525564638724062352077193858509465281729107539146409801347800277610588075826044795860568748325402505134460253539647773098805057850858138326835900703569094503600402343446337082065153247369056465064051558739662303487488890233925840212184781548448755453005976302613606879286984849490789142310229095472002519941839945047720797242865765276523373887419179544142723567070387518942894699326322076634223817322310689289634832256469511133317774622583878124808237885634988392417584563263301031682184964388778136165998688591344986944667787810957845024549789306100501467460344992671643977731511937989916106321604068290292056133093776186502514566464381966943348320307479779450081841770666992290673303993472057585542990750475528352593572795885066664018199182030522182310026165980530851982953699864771794140815000964604425806914946527417284740570541310393089994624615762993128872603118714227304244612782711398153067219127593744647568913093203871742720581840995193941280742290869138191539451520814941279740601288810253688643877107051503393256653373402463479022409778562578759742409085681852451112741043754016327348556896871863452798792768423840115412692543229248031712908593610844742042273244018665623272136620610721109932769350660217786125416046898842295336777719806465088562805652877782228880184949751547330901734308291046254519264100589185713584791745208589665050742246945536024436628174527524643535551062531739058737733841490878812655279589281730464187009073504496405147094678145190359245496444265139287714440549041105656550771332856871406840381149835057900953834462883259741889106958438905371091300114992629933383823408171868829714956802995227369963615000944395595290463646532988742738906882780794319037756981102283029807028206071603242514394208108784717928458033149138052259984697470773862061122283204370410773460306386966008344954970677707300596179573148712165682923375118724037316847325240787741360874292877936562375174889549802792093247684501221435053583753141109617551458477427916201529299586098990343688250106354702743794536327657996858011118497451880570785016730343980850992929285888274280328540152011710550190999998461)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4486062439456846892,36749823435862002283724,309521760131561170314999036,25151445780136495340391726604137727,547623095973121,28272963879486391746241999730514253348391583526647358553479508581285803360,15057462663086637662702693596586359836891231118033952331668415956601114395442091570535,10385792154261699374935314304480717,370924477154327919152535599135873159076432002055764595608511177684379471132117,127330109599728723034868790316951222027326562526457935322860474785783483066531405143913978,127330109525585596588261678251519602270326594174664669764448072728230978544940413732435454,309522350427331935593117183]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 702307978763625719137866410767243267296342334281292547887132091416980057036517442695960470698763655346238201032443035609962948377406578307240501856070094399018008685044005322320765803197649163178458273971066011615539176505481875256353722222065578130141040314929891424406840145566450326703397635031680847905987478671905495966242814087413563360846107099735440371067609066642692993660284159883412958853161714950225979748442403973373762486596922393302681942064765154731935370734074392053339734715165770141611865663663800945152667284530922550769767959708372434472705499285648841481922011598483982134681299026001406889059910631620476540612070279145309949658110484321402771144967113735966348171501919438481490651263389304748523167464325343854333128152069018439554351170635972777096563242244223683054300432015964459027278568096972828393908650172448663237244696855456708041566388322741006912384505776296407396689216969852323663413450057847349416167424157360057173920187562266687981438496039648202317233253049192438308874335461957680297243655286168623093043574054173422046423920719558308449395252857710168199907504951995885472490176515315772631904621027011005039827915124225871415817761479658709244904943958026012661652752151047854011921266674317064850149873831491801522370607236830121206595976372443563153198538239685753370668340735113476500716953936749655173485535068689093878407178486297139960787187390002709294897856243290714869587007052010847573033335270782705163715189147664586237115892504104452837570958604250742803732406557603485549596766951059120012896844343252208389486795552445406613198097374876301701827442980941691312185078892204763278553331047439863724538831530161483192605531511854216747458063460092262108058014428995131487467082916045189824157811115417705556904963012327696029340280515875388903139245645230168772400857641557884723835760060860767017793720406388765604379290218189602032086760806223180347024456217473917071283569681042569726857976007598976972130775881394499529628726834947561390039552312366202094278601257299023422102513489288860330899973166958912519737903525138000486076764983601283590245719303164676701095629009930227685064371779043322834131849753629545043711855456482391777986869321471206623654480027621653691072816140251750073994060262966222336128727574244515826552675408199613928678826600864903096005200581111968365644852465891483034544139014620531791230239348061058593064990090289903319325846206304316889830082709318498879912582073721384556927555754911312142638576821755556909637513455576694508614931494683834938791742592132668029515551170789364649541969341490867980237160050004469055699551453617406126432868900726997134549425792597130060093438991623772332576132955667931689993034112081457558297313480098953898814757614163182665758990322697751232990193157842103141643231548890100802617686098497365)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [980127543970987335345176926189369281066519,15361063998336386641971000093976905491301875219388809541478942614924177760771652892206,1328608593064991703392811674775628544554545,112547045433564620571069147237368486332961070691947,279289906678977982727239276,2416744297272200191594118559552,4305958076245030777,1670495338552029056448938123655222866756894553522989460394588918120690295297533399405641512884,28272963864669619435568245402112213166815821316286447842974952353944221684,6780118074550355037791688397473029303391533055]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 47024860597976096158123383222743960031135586916026298608901420509260994828967906112907443511821300078679725123732655716983841970499247468751193066419672764666620208708911206765906116294243407791450740063110009227087213500056432569096290227831074776738712453070411430709068080829379666368469267890910050097765414842036637915415342038056048027469691646098562480279899719426240833797416006480517197410385567693085470577035633363155802465838445547384959113249966456548373360548550503055894769191156477096431025459534513601448609987247088948254758406789522278696893475157992300551103696178449164049107118997663910223090831750355780410523200582584090594988924267390300798749993188565253538296705884230825798332865984349457678519125823656640540600676829563053367393417418012432219244664689728384706689680401695472387107256698322446622730482866639436812192273041684691309904968137174078971835043373975791275797879382078022382391666288914409839365061862280429467845529478267241379714667733029789823681458477865093644368652603450282106572354403534865431272619638503153057518450210445510516625726215601626512530535177143361931484604982770098213168553518203918912010203397477132851239177780147700732770041718304019738168290806247898769391687036747515780935441271244484949184296795169641860239378771120571509434899134136837094705095019427357665680239106983521818672904283504983999493703825431615942540975173577289024337697867006083895858312908695449754714067186838542345704432001286341242649117509779502086666950238682402256231371745486840222791210005558840922894362802105108620762177235804473564184904715066959534883628834828298058012350807684116450222324128657069008792186166862395099543111843861333391977772163525981876909757116586612410894436357332399655899256076432441238113912198772447255996368036926907651555963379136701553850036204300711489275637587415784438028053274510999691911468734217199115860502713034729679983268176481699974233500652390668869325650487034570199059752228062352405331942623083659570141692826113105497117560152229596290886344181548919383629542046040453580204664064969502952454385108262550388765574854804682614784261819985434338871071986085056360275731515769264064722908351933424106627404323912224983161246240858522527585860357503756568436145375648176349749958106057613587629314066278064643095612025473578865691618706000855797519931433990786378904674205233354881776771425401383871433722923918753326180954104184299889542440718562401668697481988593640287743446676395909835792405909572473429229558485587020445261537608162783665546809053018558181539035992123318222233016903465362800274145422906024513441618854464713109135010135397810383992909705533718464375374624735807896458176778615030628516618424479003943772306315992858562016812753244713342436980727751694688977917)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3477185772704249868,2476109802223759500195539105912,110875097266,3723869935610143290387059751139,3451289534261428153755887770064354827253652285032496926850469413697806,15361004680216196483886905432899611793200322723135428053332947987162421327641353042206,11348461992879240879054983857367867092545999364700879968505723665237491582997760125857216267729245,27941504741131569033003528911662135734615383828792820140579741630657902944,302266581756215933235706209,27941504741131569032991544598057578246838868387006611385769191462470072678,27941504741131569033087337261374794947709610705682167440009519905066891632,18821442962609490927890328350571291913843740782075167654489173605645574731407544990070,15361078819722925594911625118873770820074985908534033529132182704979910399768929417623,10347218064817413936132690876390529772085681991117977154133290456586944479497494820590066458180050,25475914766626949217808932341201363,1670525675451590083468687849433233311723285678335899563715192336733989168769863688299471616483,47202000195674186813559992008372516996869607152277820893453747201175343972654938567344594244877625080495527967231]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 7796904604806144868211017303626713003178480876901628294333090721652188073827127516696772776626814453263376981290225545470947323151029481614928292100619149760275496320686971129908322128286112833453103980055209177255048855650247802674202878561511822943225516655371274723260496960133686276678935881150254042794382751895629173122415333128290405352219005872206751800662200863623621579353070422620911561565171664139799709976300153807468341815660835217534249886979452178207529000614940665260363699981251575845933001932147587508125351762785890026613537587560348466257472099551147867486800987546801686492822982147145249314917220894480704823644931801117555804899159260324683964544944759864669942391740787866426527018160104820383259531836800824128010470373676588412070824055950733096674634932315562235651814199873014273291099700754465916962460088417608020787870269628513351786633838407941864453382341790557276752926153509601481427548303431315051325332380555709854134412552385795112752384068458297170952350837373840994528845934067380522101977868255462152375281739412170739972114907547371139481878446883087197451630221034935327527260655619579996796039037829547464584450634789721502286306006732967948614308326108557848193954451817175468781578560427741877628208452819344098831920087169809105061871273450386012232883716245460869942242703627827724959235224882764940964682110901210912901914964279445711234155331242926904864991725479915991125194789500748976185845096830083136730360716409340016600474156817902348297577985382220073300793074506796433047343067251314527276284538930054630407248308642178756015172842074962383341206527494796786790356876626876494783433049764867720632793302062441887795324186574101163727594150250792119182828360789672629798315962896357836516460489013476938270611919156200426992980996886956522267820636440845524477750427703426360848639144220637870391577867887206764548366163228400022846889380929542974955792454434262283432921245830826567718097519294347745328222889961620100482929256694794674370959697478868432726543181278987665432593131446820901104497290284562969557688457553724700097959433615029766437543492248014273223143162267080902305562470413762352917690995806369179777079632082507683471898687420553707857179992525772022290476159739620458601885475720706400688644275772022795516805749847990647765832553608462196723758653661873151393975048483652135296572570938707336289044980038598260712253770756420145230483348638677291425394049834675060190117187479480171189791651822949277774752785179640585796909467029773680445101535380059502009898312555714992750255943765796558740502650841371577221053552892080690536438215641477962039937883753705274012953635178049259852591394990777869858665723546817306312680617349731516520755092695112861455151490848698332593061644555270814223238949721955947389619149544)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [10480949483130250164294268155737211850542516785797610702005061182387733147728328131078002853034501,27941504782269785764079432531675170887414194499914920781661356873772612112,24989077562165530448401335712135772,1875122641627953672349475760852002296286183116367940352266108942261675610069711467,345607878888910797693863985713505558142417020720801545017990354578184994536057,1875122641627953672349878378113436445319815235735252125628333253603513040295082969,20908316123470323114046437350642674656115902507372162668802760108505590924316497627525940732295585346042020309189682136824831]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 5073897344500433519989378137103926910941538410434423163462530179800620931883765197311144140423337649111518322620234246409188390042185425593808105932947794726042622293001758565620166264895509187786220852681816815184792659172952441639572997034749771280702604087196826953186899940072146196599435104041188719453468483874713014062086285273703647666311694378248052607743010195568310909622263858670191478962307717371929550100667325688180907576454281870443235056921560685354235945717238063615627694630489921408983991695618510550533392511822822667374948754151899463221682843355618330487306853117556683245087266499451047641878452100610295307704604488169615879672820567588888467470704143220972679633843219608669914672925083655127852687003829712047985229165498763852713896018569696905198373767420194802872711576102275800347460375174725070318860718408723596608902393702408292702756174520508735616960632504644764515012990094118605402412801270332949230042392178326323334278531767510327575615044400972327442019645613837635951352733535411848020466404402595540101753541391383205114046010219999443872014095597705017463100666907638247219760847382073408960351567570416128273546526372086759174968014276468483523568420404611320136494861200408777890578318324610989483965323687829142023980636063347395157217721862133387343199001573228675544260448911866627214441079161856904940293416545962572740811476322805762435196458220704517679935847754964359815243711536412697791672059072299079793661256085309318972596980788517688391369767574793719701891141372273765944298519207375133286575784899473212720169763505638888562401719164676946249512644308180649774396148583257387766213927058553808559039702749190086590816404594104031852890928571486976421134971799297862939080982118495198472489504809124808204413025776222574755853151192449888263245081557636866171048990577113079966750910602604735615768952399930803721089255020669947786090559704384358214061423878392130948401857872651451138182773545922788766784423570808568343805787537029894834370787948071998217486369355973076951197194500484979211107403220438494888893938070155498079753619833804271779708689845896118662527155672321779285094111172756914550057160295827472568854313132268644998714371169215396330225054860679243512901805550380019222900074301332408233374263804294919449691195197080019475533921333537678979974472428650390603555059895484728710450164376690141643325849992824851154904121385745636926771037299844895678059191754483000170610593703567718770968892632063025972364029205178486562560375281047897328421923571365470894587316228542163728049120425958864920782122869250758656798783385408675365652525501619510551702656025274068386691594294200980667436897909674334465727874791098557074797876660531568097708274431097969448)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8207545457616699517648825474011902729291709519,1875122641627953672349476545549595480691770096713695050194200342450461818984774788,228896806839349813519223139283622012587878063298916345830528581902511268347161,228896807176354084979338828045695603837098820346333273859308610718259710180750,15361034355557897726500781199721453282356745932703220536596464199983461769440828243454,15361004680216196483886911057182757717641885853424240045923128336277233341601804107263]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 671839319760953770939140320918562180029820622319573948962481761976527620435930024756240459673437879005621313639057273748872878618066302410114837813305362362695579139821141011918673915895790138633062564852866469005337628238331394856528783186301714319542768901851735478330778731026006268046798574379564972575959859573596873685844735035966336392189705291775122593629900930316851826400028737063494053755428178336205783198692317742998402640528113460257140053022749373418251208191207578296667538662468587047144507346896428352975565899488462726882182082639393550632666035733195928215002824123856531986270390290959284951218933674126926069558308441245888184590573855253797190399195212825632094903793375758644851430997001405584093085225207313242689458017910238556279050962323216379546113863294337678589851365434297407137967419639303513305865303486838349838543356797446909548384743013968518265530651330707005672830232497241839056376959934540575474284708049407203246885685632183150069266207852682492068694068483455214057717887459484954352083834334207015014662495926266454812217644622563375141453103980075960931741966832593994475495498739231332025114968251373145409890730259321013175831612164462491360251771722177749024154671857921300026174777858396417727854449841762144648933955333409469848877599570490152708428066934398644634753666231275391350094031395255897011764106391740712794188241378388101442068863892840581535551150873872608119737638175960902808777136207955933315556342843026825061784059895200521141415678275088007897692678511099912696285776379276811227578219972989133051049397094844217893442792811531698740781636569317233545779101336317698922875021535639560453299108457457825216459846353724683574813031461230168150271448389854274255415853693343689888267500052535063724405337636306627574861626576420794386755732266042163223234710257623335575818392863799344842940837013323363306636389177153404523831987884643291561568862633090554643227133475627116418118272123633946072132491637543641974398515654002962002439199920032995221211650211597798148847256014035932603693174610030788904296035184172810683915228736668192094354772113131035854218323579343741014779833763003205253488561283663692777134175431214709911382864468440369352138101016836945154661378247365634121701722606679939031509867167599415042110509646795307389407194814436510388559815642822549651034449612861235484442518350915993511917283461748916016155286954385713049578380216607375899457739205682106298811121843159775199954338236892516111742183934839124373342804480188935464443817843635152416771767014632102820612249273754199903968823894712599442526579783040275956635544195737028162774605262269756760483912621658025011847048822860445336811341485867131272227463648521681924622657159313922485813047628378679663411348)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [149815069396950325314560877586387542300908100075101,255111390304730586752532145,19797810805165366242174784928137008,1159815909864149206027977333562477043433276,3410828215470162235472600480498491622177168976313413526935859452886940,2290133253564004430510058556768506021796455233912007672513515734862760045433503659,15361004680216196483880326829487329579474258410018003580380990242549957993878975856569,15361004680216196483880326829855137501901958530616722993691359510491642704425500196817,84217597705784523944212465066652626330454869406673663186543545892777790584680075129484312752245489638,11151592299554274300851984245788710666501767157,15057462673042931341144915548033721153497879047121570834041096682869778391223338188790,61873098225134677682418545009225865591530002669380780933398527]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 70013259367357980513243352561056636010217221517758235256294592795713758143769146062745450381505405270792406080503743650164598860666619980833348051854458119202971084703025500104191747865123781795286680274857855185525329747723928052722705634689642257607510409346548991626017866446792390620396637924604096534112516840573539863271336970510073352830420335874095073970693256819469635185567885059832926915182401537356755949216966495878177445475327125060880240278261497919684245948323079861116047902180975446649437851139734635060358425649549825214533183175341734502946937887514977690380613447416907389415326248796626317547265797706601999789665573694863071854726446693312175864411789456121279089075654199140911723600052025501823822151206638822562563464612338510636633259268552817213822935342629517944643078717264002439598197984025510122806322987304545504115501788876377687461044863095347831806620956882472941171260197209702808164825523939553848426458625138674184715905375134931835126940328547816201327733052231155273242566816547645781382830567259138634853009730912785966046455160655910629085116226500378357321883996188486384266711590874120668369503547578787851138678124081178501492451199534652228212356683873841649138120641803390707431417772197051199666656873852826362426875816535208326770988144798252532748520810004252858233781695460102762025028781859454166294409207935380586698343784068018982884307492676107847620785366666846897706600763860368178663085012355690565451242365386810701803967757398818270720884788474628422979145504406663867701072672802719654157404635299101966466557332376128615615767783585723344081028615713353802857781676406579499591181159228055014163474182964297785048290088360901218416216420776185414627103423425100387475999784131008836987456745114105422657113623262025630055074663971180366956011282761537565540661017625603102764246313419930467001141489931399793226075717016115164781678637434403422847256969458875604980153779463894859117227027279338943151641970064310823924749617277611953689892447546139565118252973050105059353169708510352701466134029958619623765105790859453580404435262319106605703539654740277703962263857739372103607390400304317320970576305805309872544741012444435821151771047731611550296360897136490590097393184323181208285245515948225738986289278922907997005105360121521676122623137643472554012309783821924899171117786757152582361976513768287955124623134806574472343410246680260746518999072257984906823625228591508687046413474654421209138178568161993234767947307905945080460776089679933264355501076641880009733072354174254533508952023716477031494047896997758845190664326762718952823851632380803609407055740868769621320826788910234553703348329603242808351158908967400951041883531380972702512746319138583491456829230204142830845690877)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3410828215470162235479909594376922690135702458421826967929423515271625,27941572200237003771212185662917549444621571739744347141091193964892963299,70273874376044982344585150455592173571042328008835768285641063747924492860438101960626282468197155327]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 622298801761286909210650569003489890017395334293973362664222247834592608382319534024828903750639659612625293593880190111906857138696521296779083666627935620864456624372433549741241482714413272757668645640458839444055202494162237394148875378660212200183859290121797481636932820204530656334492256300314685039910669394412111436891538851831716231139670063417115556729786182994541918892113856723603525664630109002948868020616228123581493202776459029407157738707799758034972587687750313127215521460630027207562124353218714206638641513791594721039048069426488329400197662791011588760494671231951037188062369671053514222931648501551751205073632563544612320447048031347581904134323146782313802748929667767110517520955973142055924805819503141694205272464485756013338557716863532110425346532521861205447789348752000211567177393571630225610314530986681682645542894767751653216759908047009074772627888155419003931904980087337565267344666605080962995409702262259221671400751508365956846371908840666264987365451481413624395525651020633632078631150832955711236519368815391569166831133452893118554357563014949019633880122801321659110092800798221198141357245764546005538719333103430220164013009558664957387993133629197545908776462877549213320551972542092147747910713446890956942155914580266405501676809577884725304610533132725501862575303948061612721263151179011613004148740809850566382217499995160462057272749166208469421113680334544045018971416774853841869551586697007211253070525600995807872605129925368367586398473006461348954032250962779783448436752108586555174542097808380189638876339544590222612218220023604418737878080125344447136910911570899437044028357898731029301339588229824568027510565765089267514062212299175458974428954140186955690532764427643596778565650580071827699544730991480487343900409340625290951404682840736155029358311682457776162427092157077246277264142850706559664277415968069877151367355711851539342260901572011316040250638452674410879723588402236486460312499235746620674975578657909958040684080108316260571295028368771942820455762569906003510295258333896689865022583845259567173804241965658556375608291985896405759710474808521374960009070988536566842940277606738856387645450297939058283900255380343215310991793135774461369199023020436706219292188066047387725969733453393416302448348019486361082013364657621842060130434395494689224218794999041099649008042095863305616546579188720769940020075516575904479932507872846431693109959322784795899870856816158427824736700505816588194061882057661398700959904755221162034284655402786548454090500659595606691122797521958609495533005362065763657271672320009221483818631592818479981083991251668140803334606974628231296526942872867509175430299247106380663420334782959105171303861791277415966703808)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [302259497341767508789904003,416360866146260038509838925842101028097798947303649269207301800624,24989077512599129068293972283933361,3070215826380587320551079723699,4485992062660526773,27941599160183670921837014553880029986981982233598271930106074681482068662,20771653705707346338470061759677112,24989166711986083212767897655886522,149809359850769553449064513888152433492411775140544,24177870319380635522144524471190209,102285099714,696981374102832883203326639481998398866117,139213740610850934896288347365232899535729847386832,85080734143412212908225375046047023826,270832001112411450280690389,3981615318176514774,3981454773641167577,4630221644776751834,3981659298641625819,3981646104502092508,538793986900702,223669134248026608568681187,228505427822291087000519400,228505427822304283287536365,223669134248026611790430962,551988126630643,3404994012746760950,393640733721335,3404862071351427834,551988125057787,302259497341730101502034685,420030623597310,3404994012746498815,302259202013680962824389376,393664624673537,4630186451814728450,4630221636186817283,4630252422512395012,228505427714204695943627529,309521907705524744099873546,309521907705489559727784715,309521168826841096689238797,309521317409670403855237902,309521317409705596817261327,309521317409637418506404624,37783111678449780802321,309521317409705588227326738,309521316328595364502586133,309521907309106805178385175,24647768764693959983898,223660869926533203548226335,261155133526670053709988640,393664624476961,2684468656881681187,2684468648290829093,2684468656880763687,2684468648290829097,464033369703210,2792555049549382443,538793986376493,538787543925550,309503310901212357092590385,309521022117447701052932916,309521907705524752689808181,302267467199971058545214262,33501971603150743552825,499230627218234,499206736462652,4089714909279241021,499205662720831,499222037283648,499222037349185,499230627283778,499206736528196,4197854075820393285,499222037480262,33501971603159333487433,2416724952245134740109142934347,297431763849446150641566540,302264220284761723036844877,302264220104600132871078734,33060546916242464490319,4017696893364421456,2864630235773354834,2900667821904905044,2864621430015542102,4017560546137949016,35420937519715296002907,24647768764706844885854,35420937519720664712033,35422054412444897624932,25238064575053739508583,24647768764706845344618,4305962458183713643,3080695257157223276,3080820601482789742,3080809606366511983,3080809619251413874,3080809619251872628,3080829409655309174,3080820614368150392,3080820614367691642,3080820628328366972,4305887691393024893,3585291941550211969,2436495720376169349639012369283,302259497341747719458079620,302259497161586142177215365,309521907597407567254340486,4629977527157015432,4629977526081438601,543192570938250,551988664091532,551988663501710,551988662977424,37783435950801519592338,309521907741557948292219795,420047266595733,543192570348439,543192568775576,420047266464666,420047266792348,302267762383909433500451741,199496669594856060234285984,199496669594856058086802339,3675247393647805348,3621327334833537958,3549265342749098920,3621327360334906281,3909557724138587050,295012731618479604097106860,295012731510465797989483437,295012731618552189046375342,3008628865952400305,3008752011254711220,3008763006370988982,3008752024140071865,3008752024139613115,3008763034288735165,3008763019256349631,4197744124655584192,3188915817355166657,285334240503047353600984002,290177175409486956194087877,229723652944902799149253574,309512757039468324679861191,309513052187373504032687048,309513052259448694551626697,280497946928765282983101386,30506893262559936794384230951699404,4305788717898089422,4305718349153911761,4305788723266929620,4305788723266798551,4630226043360199640,297423793991231611942421465,297422908439403290253018074,162181556497696453617683797966828356572,37044485240390422315997,2436488465935591700976024437728,297423793991231607647454177,28042366006442390668258,222468326815498380091081699,551988126106597,551978998252519,229723652836627264711312361,267190906926366589356524522,464018068882412,2179028373230283921283397469167,4630116079847359472,3332804472480744434,2535604668584400202544489120756,3332804476238840823,19959753134280950566036403993199610,3188895999033885693,3405132552822211583]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 310307654065915919267234003494998982444380232239739601078619867639276484804731857128477167537741620986632439252365707893565411248866040204600007355190034287990780305685270205265603012613167531897629458105997983881603859875823899592770196747730785623308476223725203223231107431305793513752179878374646184344505076216867150950108237195395582044028206218216893079527025650873953749510780275106757993807736025561916309427997161768488562470015740809111722488531237055401167970127654775659082593083376074884999614151456737506072757404533729580384727476881941647244374289152286939489979827981793623951847856513958462499942026277491767497403145094569535928539430167029301442177779219028324739712627080870220356971832338964829923496122359378564073466978162646406292905544453157421348599482377919368633965466363254596769392099747601403439049576887103646634760264510252580662898476347322108935311747754532112703974275997053084786912560810821142890173606099875195636774083807854991149620995521955558031088732456367660224480729572019525641760554764965879402981045574300935745897324449272920396400650724964837882844775828357484977767916409578248513861136924096755131791314131565951838868140586358669157618155076479705191919225843391152900542066382962220304188798230133731197219171385823177506081698064632700544516934978535853405610982361647738949669804928081056776969041672197320355736977248494105227611200997512823777949916637404288525278550131763864070368686842773686762760074259306694265433760188763964668873742368666701056263378408980940959270964532001819988348036685949961898197955233473792497876145591776980432461165421401877444683209699488976558170972348095726268863405128341827256069224223353724178913593477244542506370400707857827564867341269166915891387344247391101749755482079329386286724416093679457717466156854707350037027111440739367644755137262284453398158599115105811864409257817796501453682120969871974087816711997732288135122390467932063708109578173746058158841638207197914619664147767993330480412755224414405959242562836584149761404380659345429357953156560888512796004139800185950258459920478754860716822200322161831305349555904746073376078792937124571368833884659105932232477911041965440302288155947452615849298467712945911546819316422354700574934895514464155000074621671558367415754763799501716615617433546501924878929179930679386146966485252382786772710118785709458437790990321899238180831311602138785591491513410101858721885546603863872876083413920472608898480491814009572041741593564605230251180368429055306387102086650809286479726849101230895415985206534779174239749017943425419546695747985175760306841673332686776121326164295726970187246653533069846202348841539943084538926013351924657693852728408782916139514635129181367775296103565772198617543192085739172864340778263403102930340746421576428534543581903862662841687448202425932093292397847785183285006743192905098511094199934862155033324256654246560698161710578445747298455346817832746158769843490361713932503056653370298680965602736326420181257761020197609491168890837717221705121299908718438703191744296944177373231142519809221450747397119466982004337296441962449812925796056350922982439928037113554957160435267100873487943292852525605564018068737518470391879911193831126201427507677803337672121838843552089036616447176553794655088243624107446412674676703056533046467808439699444635579761389803202699466325093168876070524310395614170779744313661311613954836010132108)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3404862071351165952,538792911586306,538793985328132,3332927621542069253,538783247909895,2684330109825729546,538787542877196,3332804475701969935,3332927621004280850,3332782485469414421,2972595670350054423,3332927621004805144,3332804475702494235,3404994011135886366,3404862069740553249,3404848875601019940,3405084197127865381,28632319499235529212967,2684437870556103721,23319477062011076920363,3188895993665176622,4269685154086536239,4269685152475923506,2972595670350185525,229723652836662449083401272,2972734208815285306,2972734206667670588,4269801718156772413,3188924613448320062,3188895999034016832,2972668251002520642,4269645570057323589,2972734221700187207,2972595668202570825,2972490115086304332,3188689285479154767,285332469507516692287603792,551988126630994,4269685154088371285,551983293219927,4630177654647833688,4630243633935434841,3332927621541676124,543190958163037,3332927624226489440,3332782482248189027,393639659979876,3332804476239758439,3332782485469938794,26270001170362353861742,393664624542831,2720497445846664305,393640733787251,543186126324853,3332804476239365239,420030623466617,297423793883118828311495802,3441097576556479613,2900650252535874686,2720501866173318271,23319405004424555054209,3909478559836292226,180151495297745367801316485,538793987556487,538792913159305,4630239227298989194,36159041524852363838603,538792912635020,34977260665727725257869,3909588510464165006,2684437861965251728,3224940212033045649,393668919510162,393668919641235,3405114987748410516,464046254605461,4017674903131866262,464046254802071,4630243625345500312,543190959735962,2972734221700449436,2972734221700056222,4017657310945821855,33060582938434899526817,33059466045701002937507,310729357425085795874423974,2684437870555186344,2972668251002389674,2972668238117618860,2972668251002782894,3657351735416800432,4197796888597251250,4197618762344842421,4197796883228542135,4197796883765413049,4197618762881713339,4630212847609857212,4197832090420266173,4197796888599217343,4197796888599282881,4197796883767379139,297429992853889096216691908,287752387290181798286279877,297430878405691025332061382,3909478556078195911,3188915809838974152,3621195377330111690,3909388381897639115,3909478559299421388,3909566502781338830,3909531335857554639,3332927617783055569,3909566512445015251,3909566512446981333,4197618762883679447,3332927621541151962,3332927624225506525,3332927624226424032,4630212839019922657,19797929655872503819723293088957667,3332925425202250981,24499978430414692041960,309513052259184775252428010,229723062036479717364352237,302259497341694917129946351,30507289400954952147174474691396849,302257725841576379597604083,14929616436357486114359244732941557,4197796883228542199,33501971603159334405370,22138362821424872441085,22138254743830445442305,309521907561374354469700867,302259201671372181002208517,36896262505542622790920,26271226347392419579146,229723652836662457673794828,2535482557924872072731292910865,24989800474418070210788005243405587,309521021757150937992021270,2416686261008466443715965371674,2416744297419719823870529914141,204716446090554823892958607479141090591,2535530919975171037148501787941,26505415691520300332897189295807512210272278321660885790897306409590572327,19473411058685072660197194968876330,20771406049994920781076272794879277,229723651539590572028871983,297429107121780425292924210,27586226269958409709451942761743668,29074987313809031054645,217132365870699336071245976127591975807581564655757645392049724778957591266615,22138362843415642260795,309521316436785116633449789,9220199638904512703145681056144708488726045123383648896319,19797969246970149214267110134695233,309521316436767524447405379,229718043657255400617297223,37782318842584285463882,295007565881622818643395916,222464489172058329090508111,9318494853762294049629396436273416801824271162985375483216,162184964378315537728825239904514786644,2069001871613449264028400771695840141952342,23319386809697280738650,2535598623363961233236098172254,4269685154088371552,20771406049994920456817099624203620,3801394362704545125,20284628258196744309849920029574504,20284608451149031329361088131974506,170159114992455022814199949761973110125,35340176819951927387896349422736479791068374459439495493251276797211624815,394962075606169739253143594866433552849533346153233055037243966833,29665679396960923829620,26505456217019997886723918887077298269038262999567670072842163886310212981,20771663541523092176202256616801656,229723062540843293210854779,26418584129381019338109,170160656782403490482611189653387396481,309521907741384206396114306,229719371822828707705013638,2436488465935465547409900455305,309521906732505310017308044,309521021180690185688597903,35126222004113118545296,112547044731221815246252158648963296593791482250641,32025709556336937321874,19960188889174779182181084745188757,297422908439403283810567575,1778751056525814692462520315134710503490449518677369967384650318852377657329239450,302259202013696357060920732,309521907741423790693762462,119369962742252639875631067549889378047736078155898330986815599909079403826964635642152352,32616077505669112645025,19148615211295320786583016111523236,36896550735918774502823,5526996424848876033492122794198992074051328738735548280843527105824168,297430878297611231344936361,255111390304446878120166828,19797810801536521937337894925256110,1094479033064837486977874296579478338848175,1536044496118944766206209256855821923229058149643421557435646233116801717488718707990689793472,27156453775780901242312,37782931336518767953356,3909566512446981582,27278937091839674786798169151003441644071228314847453025689966912513951183,20771604154251719831275347082102225,2416744287382799546939723793877,1361287664152759255295745901274572127028700,2436495720376169354037059405281,154208622293269348842152407516241118700,297429992403498334805444080,490433462781425,490433462650354,420058275628531,525617834214900,525617834345973,30587745598771291688005364313900537,3070233959825105641224507442682,268414002007379775994021371,2476109800747425380368759014908,22876683146655525815805,163514840995213981322181806953686779391]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 683517559609682622887185879280311737628335360944051289532005502362999621768576224027488725587392327282162471175415331982284887046354427956430181245056687708946929156083985506507555500133627461897356443490041439055434953055743452490211609833259784625181533652117879153397628359530364921356296540403636138238856532245630457101255174917971919295597343434926321115650190327569265250181527786082390509576812836776781001441348093786238229177714330838107071182249522295005823168400202588291202408336172765223827535056018502349120440463325896963047220270276935477120583190152905681521025769136220334202558834624567004912282660057044203541433280282693276098249717082024019792812564979332640053718776687266523336968560735161137386544231941137702414670104214746169776775160957635027697082961099796328885320149182168436488533716932995078550763300388595586177791236733322641666715757622331108529313037544865139481521541494066488088713123814751467172918023477237617824657514631800236229561907087967026313794966048663413095124909463161296626991491404485728763342008295585877965483867489244163734318196995831052956076353363892216821010999822244340890944225902251120236015642498258471832421109970293113703768904887857190855857296379191323027764227577519914061230831999040353090054413878561548080537302601396771116182845197503546323466219713703296050131351846316412935192753017334523606662102116003914612649419516389181939267441068381423081724586962338420714041065595700011591404137404478209601509914653785898561734734576048744090386681425919605139403222952697251230316056872855945548482063166208588995427729778024146096385354598126234752526990943823252218891798997780169339495695390777677383433237082558441100997615732006758196803798161492181483241841952540521304447225494271452858330167927181727748183968616066434177687742989051986486848439920001790262124176522715104258291630152014170838116338619668097672316062921605235132079486209175100421669529239616924698417095806542139362221674217914227810856227812086978265083787779668856081727506189246255576810663750755631501793880338129712712692089031093906210989567959493003216575726671224684117817664051719427498485787237479341340889981331803417864083247328722533603367111794018048989017761375796553497900532761583458573415950598036611449640540602845918158053470231900067693007436029819183397372424449991385508182347156255234482311150503160427678283864652887836818418778252982003910677584649661333121975695765260566559264418771143771974714894445469772130509565844506884349523859146341587731322780981715037840989188148496631783453456571978734828553761781621800105128431662460855884337876857843458671325524938414201157720909071070326481232964417047628218320154164577667393356662147170061666151002262225000362166614828015531621508589131796591534581859683109404268743226181139009887636471660537779241969986559915022646898923314753352754246955942278348518782542152328585651379162513522289515291534704187103961684456193354360840123255646048614678283352253224420350576838790466420517914945596089283886887853372295692132095465264731386467554028126457875595603029633634139741428259929174366005263027042810519257894723266133870662861586985217986741297651247485815999060437031475246044307310011244975613492891843140054222464724846096443999489712084108174378271860009324127783701476935112401956887159886209613703559310209779119471742676658877551820286953654359867502169615490833936100215727538537809094457103860992290045094778019449553839568395408771969838773284769363319904231794535876292379050274108153939334851619240536805143969546814736931296004703265775574235185821694630732108172332682656341450494313981)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2436561002960453925088301565442,2436561008569111050928561931779,2436561006207351190410150888964,2436561001483687657650998887941,3733733552221550857218802992648,2436561001483687662049045399050,2416681425305836516741895046668,2476177507677305794711426582030,2476148492572768019728827237903,6130640734375816887232296913329419763787886619539616482836,17710874126709763065371,102286083612,3773381488715303467134850057757,696981374102783336587683127520878750483998,3763492480381408725489834444321,2476167837747353129880640701986,170824945994332724951062966655589434918,295009779274642124650595879,420029012854314,3367337155829680722554127009324,3773381488715285452721039754797,85080734143377154059456550792464057903,2238449494673260472846085080624,215212115278336835681142324,3525939765605271714498201568823,3235529323365742471034485235670538482802471661841546936973978296567352,85080409565402373894641550811883783744,229722176664830570510566977,2416686261895963906239368545858,116243088963,25962752021863695295038100595459652,3109852876785534289533557622341,25963356212765635972201868583290439,696981374102832845722641212280020828735050,25237938357724262516299,1862014162187443454571139712592,2270080311458842194,3733781919438559598892255462997,2198847496917679060544667862615,255107700018984580598351448,2436534406887480372791229105754,4100204916478988746560422626907,3367348040441701879324831827549,295012141214655422101898847,78433863403456934176259075675624457833,115168036458,31141526850896518727275,5709682305686148162003793782183370702419805817,302263924560206647998695035,2436457025451485512928756680319,30830530399284500837703066202326656,31141527145600532694658,5709682307679990185418325197441509926351193754,2436495720376169358435105392284,166168915966497547089565319849223997085,268414001088504703246747296,36159041533649530734242,10385792185695836269889766020138664,252563705030938630862823896467777963689,523473735339212687660435114,455773889440793453876889259,3060342538067312797528396547758,2436561007091750057628170208943,302266581756268692611909296,302266286427966640489875121,1257216602299516447993641734934526008560662935718414007,921981742036880834194885165482206610022229408094963387,37782823236945384195772,59861433933177877938503104520613256460077342090579264932890306,35422054482813641803459,1361288994354340428671622123066641222125252,664309614093431903036346816948395831871174,37782823377703542736584,2535603459658580587915314546382,37783453952021460960976,111412496081,19797969284462345914264404980549330,10142066510860137600106537113405144,111411971801,25962128096456232308585561372673755,631625224633337783837866845523132459665118,154925819843454485548718666899851522926246138300132,121361441212643001264409504219531416414676871225760035122097915839417801044394299681064677,119369962742252639875415346837531948422161162580611203088729705242421375887991305457813223,642530211029607760399231307950915949741801,25152634223129637695820853473494763,3070196483567473495281719101166,24015403058947364315243420790769392,24989077512599129068293972283934449,2436553755899925141927996180210,691534197045384889801127628224063391549171,696978715322273215515362268381656463918837,2416739460830457217862635636470,280460471537316681091793876507211834344348516390410003236307300359144293058297,24989077562165678022353925388420858,19797929541008758921864254892295934,37782931477288739358464,80427705803212490794168719457880065795,10201218300473376920909326763647431034658673347777375389446,1238086332150018865164924667659,229723651539590572028872460,3060342538067312797524101580557,3525804365470518820070296274703,1043081789663755317396136464388030141866038530383501032449298990195274017233369575580131837732,297429992853818712708564773,17039108837282380971061574783131665621480359719,9367540713824520818099693546549743730491072566711944955688,3050435390384140055417203771180,309521316905196859664516909,91351301642396645926135422827269756965287271122740,23319477068608146687797,459410555597603895490004790,2535603459068176440475290060599,2535528505667360333466458343224,30506398122813768730704140727699258,309516889110017669915690811,2436554958774456262798872364860,223469052656350608019039133685487831529836242694667314302130654231360651052867,163505185884777625321891858855469139788,19960258221071419885235932112897869,25962742190879372964781219954837326,5397422868256738620907394854782036657358718801,3050435385071477768792365123410,1239275203828679883992106739692511242123570400292063064,2476169040031660489190756140889,3060328026086924428792954505050,309521316905056104458372955,84415795537766710180801712429695256412,3773396000105323967916474648414,105504425823,37782246776193080772448,3070244840157428127491185919841,119370994807349091361693944118120028131746006208548690748033381682274178514780421004117867,696981374102832854189106518362146355332977,1203323530166581819019400386885020149401485,37782354875779351005070,1778766435494260420462435473245731394468348026962169517536194899918155742339581854,1990753878692167527460882270115,14571528655056270957169987945829366384985454860577894529683469775385904437292402788282,3060334074257869426083951691709,18644517419144028249815057044126975326549592004,8010782595354959956513992412988671042496721547583918324268406964627627673875384528820645755766742,4659163627484135618354418036256620144371101229330077632501,34831073929591257712631,14571654639568981364428272200494234100144291793017130637579864258492372501398612133887]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 48504865358024207878329876678514868702660707456070196674432214859046232819285890314276937641860078499067109027732978650487618964462879285547829066702883687575912835823090364152887819410866398941752543764852939743492329148765888567099019174562782814491036781903098327400576894083636711302314398564041161985378514071122526474092268128941279864806036818208489009261947161479628127512341901568298394263660158250079119086949283648046394446618933757803535202134164018026330073769025764647803900874559296777978237765523363954495505340689136225931240877986708050222939985404924900849069324875872400079754935887981435481023025533710205461177119284302201167913249261098830921372856912456924613671485269667371059838342171592871786746077177538375554696201684650596926609966722827593952184617750552848633184738761362244998837955784382003000703642896759917656343268233073164255928661658598408417616856962524588078998584066425061725279436713938984603128176190219912785857270165771698291852844778284034202515658872040704754921174192591712948631833424624790885637842763152144727787510461624409730528069678380824651621668373576988409070793271593796673114441332967201315636436595702204859152747774415303111870280507861068288761593142302578692681833221221113636848138534928459554077062118280270346502963732870128522165567881898815057527190494382236313717245257793696698168673579901004294123287119271399762704890931778202458039718495721559576741688862737235899913382749062593125183939130044853964104057248135359879509839219750349388704148197523524694524963678173532842275495286774992171150602604606443866295010895405580878519671254039344482253358527597783718432765044598314230973099462104111360267407547812920502985549984063621116653853982257661166486543566285756259358434444537930772781530321647835659191584661226727542728586410407411344638233419311522294423283224878526929710625856456346390202600351290472617853762396384227134505677895461339924832682969975444682194720233520724726865617006677910560745378406258144236443195384722016408119397094288699080666593348409281543659339002558686600238374807188186110122714688069363707616111223478949698897551981476452087899035502948143320451510324707901115866203814196392789581687723021106695855444909617094769157349402645272108836087121103977022429754342195403152069192085533315019449616379879076808045041147988316591232017629400264397428078346590289392981956942938888444194616924803956080332920702136729016484457028066208271765467397675670490419913192823249018614206219036336262460357694330717123264705747893725315190730243295378130983372995992049388237246616992842687425706044244902960383843325491371995802670975367262620578404073852532266440617525200446192033360868230283551559207500410918438876395493515385033936019038716799744340182575577435508573039502447093931364276623552876157608723945577883753429683249174722964627501940169139779123250963332557862423872348304464391274456037484933073592880852263437399869109738407727799849654747738520659195977688640149219809053849151729426279885134155596418163823605869336864214654568693141762323736923210335283986683939453380280975851385704880792128425665423839239470293653760177759831981586634786204066461318731894105787035682059951829588759507168072761484628101798013177814344353730944351190092396064517141643727260)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [8965591106665461183856938516129087990931572748,295007565305025726360733722,2476167837745191388865363331100,309503606049121927511754838,237941385572923511346893051401599699089,217134574645295461482230892730191820613812015010030458683617433376737576536217,83086567334034467470168429595183433883,253892933046530587659153431943856244892,85080734143412217483360249268320094388,37782354875778276870347,170161143728586561350351380676416424144,12549901714770131267670375462022363260235549335214744888470445120386199313180097094860607172036819,29665265120745282652373,2535523661403207357678619347199,575680023070716820993408158534390401497089545072386099836853931682339458868274802912375112408531815155985,309512165698576534438824212,26505456217012162641524466499945073341404620151990582376721639715453716797,85080734143412213646149181190763694399,295012730969963458391591232,19959772941321579456357981559212440,1881891328335020603547405011354,1881891320659878027793502325147,16308295393163787091421410987624874,295012731510395413407615403,1778766435494260361218646930347020246478075425582577926999334468565730647075637677,280500455469658972357282260,977887189461803756435107299056776989188484316636041081469421608743964970132325435033919605247]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 453222041321314588111560255861120977802584744037105184032185479933035934640617996283706414384044679164527981809168247337827145393127416112707792792399077991962456624715705166973568873428181781026538442427722800444972318130769232234855989930625821466693283305130605259130158487726677573718124582061507930052143755610362156544678578138080698343184566741237254188356419156728055525411715269829523783060804779491051165480873923961266694060744055507341972798170776543056558176209936655594646157667654872450485855284775532485746348365260952971221448735882457404414558402724920771726764755345541126649613827694620695052636801663717870475143020803663465865082909440565148930250390027784116455763352442809944709857917654938703004485235200288303341793479139765712962809328546204736687872972838754751188346565513174003799207069916645740694015096045885927553317279548846806996699612771964687255278635970737958028389505552957582643791193359595924056051663441227803582245399780749010182427951969225978820889062249330725350959878856540640502710409605792243106266426372742530915338850719586158290326990779628259736781711380179714752598710993119174922596604986185250199181090083233637139617092494941193845756252317062526921505689921727224302341702184013842930178748902603199027702547050595421194936792354500364785691648898120546648576209858952573845428306067924265981495651295662132859158362059847502921043049871530538165882106523196143482653312226394534576697492848107995461031743784879031095529962724196579097399335578165536252963993074906108637580947887657417340625706805475201427300577207611711135313518551589689228512054342845747807563606853132713037050230928633162333004408239186285831103957701783001602479593481696849863425377659436838729579590765669559300657909522955612891253266570950184937621841102532732873855571619529677271819137019590130463734956258936728625883578045024596277067532349989469406979710739295554536747026065819273924408623906304677833588143561898171258150329623033468867404898351504172678160211978553365476878174946792597794613373161612543592441596120538949571952965802132996740719511664190523461212115524806103407928516312017083631352782391265041767831799699353131967907849798180444289847576271232002616716971180850215117566010991294734983544160112843592527436329172462708298717377203150197831675466342346575086551749773982645631055514111385107919754683580645699012450568631527071425107242352222346396038223353764046893949156582037550632677246241001978629231574479015302699660862087751135771658854582616948069358868871349122867034785185246910666213685227642098157604431917830812811206917146088067287716538866896313517607403005316573281357701117298304730453393311562033866962208176305743242087454211495378045872029409858453076503498404907068361845117769138575013517283371751220877679931486599510821192594552385303766478714750373242929734602654458440071850515964433861)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2535603468218860605868668307982,5397411960608316209544642996008855171534309945,5709671415985549354707040990286425612628937277,11463263677204340705106874959490401371073169983,2535530923518062800807100435055,3525804365470518820072444054192,295006827435278172752595633,1881891328040485209912439622448,1393930177250841719617660561489968872868689,20770663211000237664692967649856341,127329320049560440528090440362553502644938954366304323531218298941996957375922800247458650,217134574645295454250323111614626494931405691599435782104410837752662247525287,309521317013296446472276906,217134574645295454250323111614626494931405691599435782102934846020788035570662,229723062540966451398527976,2426592200061886076538619448299,194659046629931421514091501,17525824359296354383299051371908082,119371177058542250233635392854571446313402706014157770126324889255168473145537944986864639]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1801150551555031210572823203906953658811212521531789128526158758999183292094342743217440765148279415407377202942317063803200200244036163153319542595164154164648324642053152179322166456315171632087751426331345274193358805476202256846492338841467606985607783350087106188776244568887758800542855299302362159583633682686998623658204983423126912025583223556211065536047410282258358838842807356057763715750515442167240344537333725385745491825208144326891198951630874136183254424082840509934552443848796544381254869885862126343040282783141626629842335007930829862146431427406175332203887017004892762775586956766688691908249974689659101307100826840301346947359252209373814754592580369204943890868727722506375480678719231960090241380337051994163676709258736290315914810432207897674366056920547376151892584559682308389916918292523316282473180012193843226582269251741448489393253306309410045335496094018651475850531748047772201213883081145586285294991567419108120016277064719427651972639376494498501796694214862513095396543628601395848214110207971594863913276193298058331943897507239223935493104349784070017013833945729506881060411882324784582905785656552293613770464332816503326654335009441275175655398906747753645503899207224023687875665971317028114425032455487331929992976126176842965751728480567970140443346743710125057061507830239534308617839934963831159236092866334470271302251050355179894954103674851277246989629706116297872483731010670405018234983850110616357971724614025702084239814753747643941880397095423732739560098273050672387080276142172105800704195742583671983793310545768055139712815971937002854774258985504245439598209848061248011215548746224636771959836893659979737016893048764119915832250120749397293774968858905620558158240292205094032930681954204573269116241307307093548713585478747507140659663924740899493597200368183084567046830422647984955605342415158124732075084490648294152399812867758188976408355453872221502213594946573974479410881969648898981153651169415071725182177719145678972146360936012140345306365523608740546139524786836570130178595506415942206849366383696044069440515238654697182441218520115276281947097198449693795236512102912181367968538258349586129589711510842272887791661226814256837974031817580060395399716404287241591159468429413558410785961026086752277737903464963786086154373276203386949045475605774459969592570738000380022882985592342791276836121026076735192683951660852624956145534808590246350128182516129307549661556050468121089648892871594651929645035324214106609148907866948936151018040417375141640941892119191519215591152201221028138879792493363772506154201038328005568623347290469445124788739887865694990850958745547748039395186134106555357969285024584808285978127670437554660656932165526909037505609392289475443984350718982114259697412573889653430982842748935400700133421368655617636582714861613657968588855287369829804)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [162184152774844888305595464306929191943,45677368190949369993752153367073519962155180805174,166168915926854448217300275784241007673,19797969240931866588788846173637690,26505685381505792755166395460769835807056358837821750744987163820896996413,307599242492838156256379323818446144376834730905082458562383563176947210964032,1393922861709602211814303167871899021364289,30911660032862813945169569738181700,2367171069615529478855508905029,170156112561909234543367636710230608972,137392037870695274064825369497192414034984898448464,3763624253738522702411986783313,2416739460830547430605557746780,84416120135575130884025257987127823529,2416681425305836529936034581707,2535530924109403459470811221209,309513050025372972871339227,114094820572,381782168697245878993182965440528141681068449965795550505236450546,217132697329763635354786931661208963170430881687669373281659369696521236696353,2416744292843810414092145151344,217132697329763636560186645242616116812064442722883375924238221816253857582495,137392305316247615877633214547828922823373548703151,15879459189946867707707193136065737963343072726,1778751056525423700826414544168623826827431225022478646030135648065090607169588696,265987146843692323823242713,6277850093651942406001594549551224968597737705475480538594,2535598631481681683525235723747,504144057550165798729469421,1778751056525423700826414544168623826827431225022478646026507542350601420010343928,127329320145902174528456737633609558802911672735991286103275313859550509778516724499107326,2416724952244972388418524433919]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 87194815746169387519050976993490359078142867706218732681951738533967895753733778973209764944750070178856649349633638009769853356640828367405107207133612357560966991234237483711163999412705809344470435241318321849248761129911165779686219088125391411122654097718860585127184143103952991561194740501694149090233261363249489157650510403214648837978966209758295882903506305161731012206406993492434818564008418758361943021054980256685923262804115757023145014670300012606785422826289051351970307538166420630672023760916370593384692949636832061254230404342325092627180915167865499912045863595883865815570890350115907769890484401397138660416479534477297142707469120310280924444955049268302367392965660390213897305994327308166779546526384148616065412693762298262439499385929919236890551744950157310777084771793663453962017047200657447043419471456023344931942684575898769253882939957365972435506794866745039363607388797371638764362897967616174283134521835126793830834503046740192628796551873822067435860088297358983458673140752224855873043283290116439327140649076994571984541573926169538096555310211168547288172384966957739879887499697507948786419117251391401287744825342115311135296432833051088999772502400373359963111986094970083697711751756971868821268980969737707913188929804127185073422256127184024047816460839599016400626078822032570803667832829146342850366668988511823841750549633582766970885345326901855500005839108203723167576450208458303977439010246303488197872775594687742995461866516970430255394419124686755820004059411331007210588342092627800389152497721404081029134162596482880323000544323957975261772336353775194538615643277981306977395504417864390784205651578529893077834406926024863159092220870309212621535293813033878249445121449800369164654481145519233126769428445677267660770674673984856999914467114944430659185108281364831103614919168599457513057533761366373069302785652430400665699878392864774039985979634751532709476023477664507639343744921146648470932326615159214576788377905764952366740847257984475749269221012939433629827279893476759221439863479777496258925216215100373763113460198400859457285921657833582160244192795447270070207256334619303379279468793893048095295961550409291203424897373801622767433887759598418047537049306043758311513035571954341245807369479869718627444785375378097737123698956877817937533667085688166518052400138508692646394015763622241709907957036183741046419738970701507061502165496423022786737978935519769679107824969063091347003158113708210671939300610654368775802850915387617695725246508831190314880183772300858989084085900661228982280438236743897666053655847896220320503581215314720753976707553602528860332837979702614603375976179401420919920697167677076903322569206762789366457126246829570717919018782473515581579051294077778718717214358123213195991489193568608326325122444666702222670991161586349117912770826909187751722623713568332475748795330493250341017822866486970764949426089880)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [309513051142384443018300952,568753963763868382827240657091032364999460759868722729,50221473052707606506709027520201256724088148553600535186165343,6646319050536147369676808988569894228966821488,49017005099412220117898102602114214356354035881981236835831410,696981373615856914605422396938591485218421,26505456217012162518894889118799922262015488487264327793063192599488024184,295012141214585055775706745,696978715322273223973710376501420252352209,811318243149102535327345917434779437158187,285340733216375397418684268,229723651539590572028940141,296214868171344270060179310,303468423089032045108416369,217132697329763636560186645242616116812072418739915002195547173301532698267508,2476177510334213595597859082105,309513052187263525489168292,2178966710633524863049213497274,1778751056525423700826414544198556476620065925687185585427938795846580107463151573,309503605760807985791782874,14571528655056270957169987945829366389370316595384145068219439225993277706126995804155,83565437465094978463854837704216114933926082047268114773200895]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 334321772745618137704171039201824656233925686335359010417404949359968931819846661197699304255109486207988677572075498774637372455739008698256154829671438132652602175171569598105942617685620248872947271079026194629906851882772795809392145114079594977293655370438733190579384164253641316402760061541975978310511876978496355679394254230789200945720669562538486290231542346279751296650598992423723917882466777946912275838029055254228090206480865541901777742508308236836333767905145947036147926668996656546214067608689309801269848447469185823753076405870566380909897501131527893530883072641539637594635423366537444817510382330876313977052252946503140371709273225590407454622496614383425272643430095518090023122250302154841807955089644270058932368152687275399939363752136307723752836068876642804500148482991434973613644527072985832857287712157316339693417971838707289212688825623406016369289676458854901506129981785839543942766894958804774167102116699460391145794944873277040025164404892052651491044616634273911484716686624606070863310559330419265415813230436260851509134909787296171556550403171972117013256730414153754721693076773842812906347624037610819503689590564472540284228151901476137108288033105712861204387639185270662081255084240843671428968655238736350170342255985815334154549911687924043796551273726604672858748396506141167123908477188544964330203150739670024975201943172160570256683904479877641154336234722783854816959498391941009089703678952154924432662786429190112273841926612291859072665584380029527931196737779100722192442579771177564069786112330570245912426092841041147871292176160872390741305608478490191732003323815113817117096966347089218950034500566864969514376192143088135028054739914265684663092730569923130550866153653270307630856735635460510039150313425862506591272842218528473060501305541238122334240750275576996575330118610896755272383279934954248731838051951450279678996803550646446711134055338256288498084691494374328101521542571049528498177252396855704586525954895877678369386944074573647337307813580774605375376498425046818382636492514703128106913016389699191409446197269118528589129282557026701241178565142899887759590394172236246314374779356928782213220005992152106081396760998543535557461715260371937362009326135915897034576188550392834155731012575390071551603597280184940083266375973849779345428581907169778469692895326639602478884627449319534831015958166304674927905484074894942597372114882678891113273212524887636267516679083149137951844178354647112113895682860150360621510945271163408049091406728204859157065096176720394327834594746931956442984700943583644493312641204358978399796419289054704502921241424890001957066920362525311964968091185650994533289800400855454266452553052202929230111935949980894185891035075352202468133357960501958724385583165914562667084775734613973292211328274751063039172382619972693430052248972538252590124836314483917182)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [5395012939919215651070867133436331013632231070091063349314,85080734083956028188793194526219587847,234555518670024045330321732,394962075606169738157017366868256364196769721616020790295294562639,2337511298315580491887725400400,19797969284457771121734125011751249,302266581576001563022152018,25151445760793682226557656587096405,12683690181528010679483489120939211713120208909088920352464826960235588341814102563820415390503275,1393956098576577541857555434470402654261615,267202714842330342729109872,310729357010754630154506612,29665265136148109250935,32912612669078014513528,20771178269027692271105691356025209,2238438614045159419119593083261,20284588632025048371899715589755263,3525804363552057436403429167488,14571528655060136703568245550523605717621344452469695373614721003363206032904560759169,1852890560494388948012583024544880090362790334498342683140016528655918481103704455,127329320049560441190900785128838323804390569216478054572555531249334551572155221838582155,127329320049560441191049046730538442168282550837055258656466783576627796782433539986346396,1361292982524630194153811987910175198171552,3235529323365742494982286269384756135499917746393184812075493528359329,3235529323365742494982286269384756135499917746394513067720793163485602,3235529323365742494982286269384756135499917746394217919815613810659747,3235529323365742494982286269384756135499917746393184649941508627943844,3235529323365742518931914269473854752175841755048803190442115562656165,3235529323365742518932645020292520203634943597465161331951943528927654,394962075606169741080377491575497853223268913362983329619845763495,3464748108804463383354695333095554426574324434058974938386679127265704,3235529323365742509950986351225410884161579326062340129164190668476841,3235529323366625296222174912470467484859679184850740186983226386698666,3235529323366625296222174912470467484859679184851625882904741893034411,3235529323366625296222174912470467484859679184851921030809921245860268,3464748108804463383354330314536267136497392642377110264131777830244785,3464748108804463383355061065354932587956494484793468405641605796516278,28041753415712228659639,27156814204506832851384,22138362966560944574905,23319386932842583445946,37782318842579989975486,37783183533708445110719,217132697329822879143329830372356953443032261116931292953018156760000979849664,217132697329822879143329830372356953443032261116931301416236925959338485273025,37782246789375407641026,37782823236932497723843,36159041238945516769732,37044484954483575247301,454574999821000794426855878,265995560072443506052452807,243023017191882102515323338,2786637968104106690309573237158822828883681087911620101368600996182033843182555595,454574999821002981101982156,2312353570588059553851613105853490203274818448028584953728519845124796650472886733,2786637968104106690308167043761470919299971554550777826171462718237250640233288142,2786637968104106690309573237158822828883610307850072550383286069615526274749354447,2786637968104106690308167092801328226919212041223760202415213720946309104084636112,430395450176852902573920721,1830658479360824207224862289912643331745596151461164209308001185164758819235877333,295012730393408147817812438,295005055845179983930511833,222468621837166408423985626,285340734207171717782720987,2436534406887480370592205853148,309508622806799680625988061,295004169302566346658435550,222468620774220138804564447,2535523669077701467862737900000,229722176160273475784430049,3070244840157482172887079801314,229714501017697721881743843,309521316022434159706067428,2416695930350087028163940372965,2282710795743306607825388645189514369920156603065707560744086974669092416507236838,2297882708473485950775833809383,253321700662846189651580424595623598351290106782247379764337219771591530533352,1778751056525423712346553555148718001964105915711620258409760617308531507256250857,309521317409637418506408426,3050435385071423718998961738219,1267796895158452968055236776428,1823247785649636008570184426739214052327281375633380692862181622497040220499497453,2198847497360905413836845961710,3050406367162404153156858860015,1823247785649636001982340483085592005311465156947535967173644048445525541337879024,84416120105892372283584253660419346929,119369962742220972454239991630723790295908178249189531554885368724532171070335837610627570,24989077512598686292373216516952563,85080409585209414523171599816181043700,158196469005401442247471547499281207797,187505431655144624781031403424782949612922137407644233085406034303925838426341382879498742,85080409565404791746280773473163497975,159158007179786786067746673731765141128240043015763005952081853969809728923116202409906680,151278711404868149090034268351580638156993426706937,5575850609245694561698136528190170769770598906,748369230270485459867223744302907686009261301921927675,112546599326177628046681643148717228979767884730876,7307303946921127678039929751021711137560342171572425937406,1143498622293032326428185247381558152072130437067788799]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 206885017501208249551652984183959878210066539104723144562281300846652570941125535032712585489468792683280262027917313315345051020518137189272956086051803880694817509329503535224729013188176988719158837798075576501348995890753406562469733987537355800162010954892064085781258492690291013618767211661128431463084717948032629390734440036715425494212198996708501204698921066430664658993428321507136481188048777650326025194979540511468455817798981033407418455294444821574182505231679198563383873100691203563532356622016680155326196516779141392294752279821568885873472699420209888098424912744432036348495110792831130486929696410682383564399637467525040609683363744784116335919605587993801885406392592422624040259040740326517163956952737188706480921596133553139243528660631787868591785663572736896244028696192090351054952742354802069869096089411155233294925372195595914762303549488583241214893326932058841015438221119696790445465995903063622415998714830933837517102579164206761488235347897001556437755341835422193288920615651821652307782210652333844221385440728505805791226072222889422375829883137904262328329976806346981886666449891303460534035745252349443467321442570977102500807046775405076520282881497801171862603433389945116416757047842103864885121698114942750774427661135055919819459779816705444675352308347281184179774501867814369738509102157279683925253433805320951405503245410614321070590356332350403836232586639835940056778289599533094880657856171466463886779097190849492888239479176152702938550726412282090649240432832434378747680125903597100038596866253904176201562163194037693536152940404976533822558891308142683420683167956441465148577874890898795617817847008961849367174581248832498268776361122841290091224251365335241267301151120992200888051125053336074198460382985479320920491338355588704474062927912954440613140939414333235646443763446806783950954472145601592741305878567593664624035372122155420446184679522275152319523991440651604983749492766671247008743094852673975318063889156489411902496358943800658787904859558849237380090092103737931292605383188713765108094346678135208553959045791616504013317501728447864063338116260639504735528907727619379341438234354150568523870375543236003419045543312554178780209045294857753093653632288332381807938141511956839287799043261871102821807121409035598379945145285612554428977035470358257457199804160572366884028264731461134748524405444702812900113821075074576632670213994695480226012417555241216315194265279023982816372303175570583156931804807394839909226135946355718360933122426902582894021192014406487632475984313596018264238724854232640073399445440807875997819369758908322940548390674107752407058724417756020597249810719155057039175316590605816857398847750732966418002995199655120762773902900222087239334380261392654123204192689294340353837360525062123759733847112770179352571004398642575841661937704223379517696343694182945938611854183828974708771139948945625842139216919567737172005947284479853060892976611634518080642419799616215402475726557548688939622562343862648036864218153274398807355618379837112574960887082607067620185934615379893202854161013885329871411792253664604221624143880427115468370902366865464919060586342819384873630990553923738274838871673724)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [394962075606169735233701794659390108267879485345702184777644167681,394962075606169735233701794659390108267879484312666502251399795203,3235529323365742471034485101849723766930468743951992531890039788851717,17039108837282381347396556389648739557519086086,243012685898154169305158155,285336157973496149828751886,14571528655056271051542967728286262930868140483820589340776702159002930526137600627226,870825558233627,4139818997736120915357194605084,4199240119621819168552352567837,4278468282136083506145896518174,111410467359,116242305568,855432395444769,890616767533603,31878135707108065432101,28041825482103433351718,27155408843908717105703,26270433493932590256680,217132697329811360611232401546551309653063901660918493882454077091261423997482,18595290918178687570475,280504144097781209816551983,2786637968104106690308970635398212018236789450418406907482146286315321016808559153,217132697329763636158452134177868547932028407367333233686075879594098909172275,372364058473490014717530677,459410555597559907776647735,413466503827186209398772281,84415795537766710180783684831408706106,27278937091839673830449110075401204100929261946254011480783625730204291643,285340734099217268121162301,222564426959184075242292485365107457249732570939466997394391548029603970437695,1267801729533547841065360970305,57828314479712863985725609096101286469,14571528655056271051542967326551745878713248230215644797291953781884706234195711545927,10385831779219156290539107523154505,15334650573902816555840999462163019,18700085442395403825909276597779630464610197285134262679648896292577148036154605359693,23070971846237058140880956898025272009918710153404403179524093826479205840827018302030,14571528655056270889770121278001815740572673299475218127703102374247492767846557700687,187008108418734833721461788297197612303748142426281978541048066918524562293234354787111504,1778751056525423710701048997827511228924431915450474613468654186118987753175568977,3733781919437893022165328908882,302264220284728711918211667,2476177510334213595613159969391,430396040382586855653429875,217132697329763636559990464855451669826902450943521514505020038303400837698406,1778751056525895572302521938720533479694545916292588238489173034486900801355567976,26505456217012162322714501954352937100023709095692347631886433562498225056,217132697329763636559990464855451669826902450943462086128841408479895858500580,297431763182829821968077798,26505456217012162641494532388071030930683250659281808484922776830098723819,4514151839609883140224807939207675744467158088721443223140807166802347603304734750985351716864854721578030079]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 214083563958120237921945212782993040653629889788367922193117948219008163718620205437647876819048234418710174597395141777055091835064032499891793743431418000840266808221044677980146479251689726872364381310726425103082134876339821295156410256297283209232962388349336284362008948476290044894852650567211093615233271527183123759553003326016864583788543067467483279307253198973309936295345070139239515308510813260787905589989559103814195064089895031500547242419257423443488588268680222636817130914546753171760022088290648048465590363084360355939114861940457761682056663708078754498359186842077267721037479593024446633190005282962426912115401613489520533790308732735073470269785390686350751499867203944078513860541225711424276320414509198439120676380514099284506350721483760624308589766454199743074380265360706020976998369018609063261094878759518089499078717699764391891483792391150368044661196575383261934048353201428202007324030619146677085801843802623209766291745665017184702422488552148180909001075247362905075303668640947032532846545355581724855019113221389863388820350472241486157553550938238411056471269354507153693517818395620677689685403711608095674134299212869340537875715843339658375927749928039301806968310188940048971475109200958600709781131280780943891106486629792582912453635724842648037616522120565094082955457667383517307656112980356327998999907890821793790631468221065861313719765107616294283591422577044276074265975085409875407287995359033738292392960463068254231325919590569306654408337127591293985907361436071331082224464039577644693911844135761315018447038899364264106184485905897625053668667433990272875744977717372374737727605683067355975862288544251852775488327257772673848650780513708286934703349270085090918529553921646815876828232373658525011976867552827548453308311901099535633918435283277241648653284185826151441159127902119102367559183384956989977908275622633906149612469775373340771450424533891975632866468760622780208008527164484829875104250454942075954771633876971847533555017259494709942924138329311473619517981341826439093580953897966839125704367541942496527487431928175000074364924812816057113102675022463840588356383312181359102487942437011048132653737249849983069628034003764492206843578428399379623739352062530405272436211161772986987784765070682313374206446478012551084726885057151480298606309599534357243438099646731383018180314175085466875323551717599127913673592854139570887415247153538647795750718978238679824680705672387483083810621652153946135217962505299032183383791623073937642237807800897145268627225391072223461985006967438559449895666521373564289995190119636548094145459417722388624858894603803545820435481727590665345514586633855717673638063106979156987644480994060125169820694412630322570063695058800421494265493548281117704632691730408907268410265080605441756332633460519803372681870022580589548166007403838470506481430346143308780812847156289166895274773715523886274106831136587582163006132229232344956907146904029868625046673961319026118019986455196092774026786969030)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [14571528655056270849318679933183981310789327529785150085135447378624863751806978249742,2416744297419720045986912556053,278651220183509107400363977923004807085524248165684236877825875813204648317976,18699966838729167731292419744933932070048683138853817533615324781998124300857995351066,15543159564204059826856692010614464445526002452986300220494671280828081240153764320336,2282710795743306607823178933691266098864370438930430933972851166249213501184300204,1140481351538145740030682645361366135895017697120507188,139213472980127156596399954022987095874661098607953,394962075606169735233701794659390108287687733866818009700022146436,163510459935291870470231136093296448902,3235529323365742471034485101849731743109769559035457459078488241657223,6130610800633287808589010862452756550461955786911572219272,28272788565777515015803794496988545977006835087940250364683826120115541409,295009779274642124652565930,26505617981639124878542960992599871901073240098719055523455255512815162798,8010896676830637078911452999526939895825638468996710059950275966420848519650519463409668343125435,217132697329763636559990464859105557806373984558076841233955408960766618818019,28272788565777515015803794496988545977006835087940249479204081785038099943,15543129888862357991066394696476277045868804528098615935527602028341910986252849436156,298632719882710292117214717,14936075535384844667988808898403294170686643818177117254648132199560099013718564427263]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 68407294974941503989813976715833687283144831101368767107682960292495984037388230567701769861656308433299825647951267984344664030456407729686801603218547182649038349499228425538537781562974270079598335126110749522324498417574450454265748643000969527911091818003065178592233844862037825798124937819169896050831349888078312052444930787894514146010703914421169195968950992368139059808387071258101316238903312834989209405421188288624600505888852129547924984181129978580576201685309001358312085136262081350266523858259270609141092854202162069512130462019792948059410291180701863553438213460746572932417624634693108686919948576458661513675228047063944345325679569063101939245933246554351771608083401154630194021670291189151636633068414739366338772512336178326402977770209110336712286841744997181442860976162333657965729738998026626237096026370185697430747673170314008170407418766619572639187105984494371716333678824679599533966083651242573287243060539472758381890093228169418122734655750111586033200682074634122420193581313165612559211837404482291260195788886605346146839156886097739594745064810576441835454149456775550285389739403209654149417137343287541824090394744465282872917102148075093074216045841493826152544904340248420445753010420534474773119633707044274542661863504114740924926329546671459305123565962538205835279761808321696023478169724523424584636578598603572411936034331697311669573309811328408226551103045858925331803196378945436096016193530302855441916851888147881992204261934245938339961547536965424424278098621035242778167548358162500078790649418997281792444168985532117626878419105939200904745372583465696847675798653211801337467360506161879099587863073152484563306571799011506596227491686590324235230757911102199368404521712186618495800816986800251159172614156204120987687353173318189362801817649399471636606823421166148974043845444023611404500492552245922845364030020223272917483739410224133734246362274151810898178052032860301161828279315424733024406916923259520742703917674837033819626163427567545459297066567780058951426930773397728763880156538356503299297611062151367819653942746595239772160252387321970720125889014233495348298333751208578039328758196384895483831327619781586875443405363382595037198486539998834167895818814996851421178495005438835696657797172739852713526344947807840670750262372163380473892708851854264746657780810594073796233255944971991358524149008970210970593533385386771323937616534188783690218116834167831960527122639784418805092379360582675545361862061130774018809966475496799197204983748051323220572627708054862322513306423262494522364702272090463932503610374265853792425084529358539959678991170363678005405235839656244105472008646179292665178298239456561495737132185694295314450399805053991598285197043444293631223954152155451147060696559610376720580432683774263758399492341358002482138712535743885418497226270633250268104613776800)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [26505833661212462083661318328631310630150740335669964378930986817957058156,26505456217012162666014461042371283911910886786874613080078059905351603823,811314255221706436533286180672138687108853,696981374102783336583550480317240320874262,696981374102783328121069743014836098225944,14571624996794136126148899696444021604833208603343617221439527207226375241901963925281,26505456217012162666014461041925252664416803093677082835583993041679996773,26505456217012162666014461041925252664416803093687963463108429883605178323,14571528655056270970649961279674414482458406567030735627131011199910914832584183568361,14571528655056270970649961279674414482458406567030735951669371898966207700138590132221,12089583925510357095702651888654335]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 8396750981173153198049661534172891392851345851566379420218464337604901201701670240928526643400217326680410007471182179653319337998294446597898018079755110533067989481184302133350191735194068077935115402283902542614551854969725255576428450969911718595963082534475993475360001103061564236870510338830736803310754815042770113877704300238247154972483327032878057299972051034299463318320130253790866258571215176285968188769945945236845306957790912058974885056169332962734337575765470449587814445675495190111057386981948413253082264192683949432015381681833387978331600898661137744554375077331930763562987297605035443180119796297206487326002131194357369515711625171130762234527620472460021067888992138722590225034728286065595879319331864413833825737655533063285480116961366805208350069666327327236554048083431221328278101462538799708112910000814992575250192622930199910684848342141634369698451834875098543872648071374951326159307798362348419394459104333136478619377420683105269268169187198483764356036390706550349627135835973819150919950740295836026905014812533608238658743161648859655370210285873780669601376077396429936683878644331854497931888245908362094477102435250180502633909955404140725160064217886160660539063341967251642096009766868867012227146949807678918783713256728965966592111153131004101993187856557165446331393923764048103456269021649489462993536288619294234801925885956883158506952576036091946401224483787844517984470896108055516412912916110489590624406579778235523482274219651870169448580907872841652300027534864909878149619019092101125308566989772604328080899908535486503911410149487801781255555683339440478040689026638158736130518283309086497660409508341987412829555155853391933145164519775239841512644234299762326069047120155401968344879370035162368547252992899504270156682429317799809335213007532739058685725786151736968327782387568234795307351006852603583589382442790678164754915251251516930965310547080477952540508746868520091048464041945626283289072862905949771166100785410562948403519258030667539398394451483330029620635201856286432495636157828857031782006073252361374153202899687025181280132212623886383264113496983998550889101115687492523208160690672383313418747790310162576123106031719575616963315171226267417570824289687180318374167214840880859397886321171234377416120145724998599350377567596070336827049657798533329969497742345116983416367925431818802488709478359344148177118688342298233715159186329741657781084706491078717122243768213329397444270498563348000113926645224720336414850584500621370176804268139869734635505251385804594418282698310315695812861458886422664026453359680871009309397511431275898813445910954289163257846992646735317661850708430699005386980673968169098183620580365892206441829002383913933892181664887715815824749780260497361206857629259666710328360130064)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3109912123005168592740819753017,730414678998536768080819000676699746796266520883157150,231610683930849403009464684519330168643639993040347102611754283849423168395531,15543129888862357991043356226504914713202080227080224501270245091497213423508033296720,2436495720376169118737812445554,394962075606169740349269822864610741502296970690445319779193379250,3235529323365742471034485101849723767092737926720109705330422233094596,309521316328595360207100357,394962075606169735233701794659391081922579291874337373432247671243,394962075606169735233701794659390108287687733866980143684922563048,394962075606169738887768185533707823298612137974162300123260836335,3451284598953670849152356648190086924078737925411401210075026396830207]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 275892396499280479650855831994045570937389957708361258240637381984017876982243452236266624636880870757477671458910630776722702147494288983598639340611807214484827653410689072316213715938580048994671550998977773208557920057316935128894087419246174317579950038937710360368607583378489776128484392189858277889653037982084742091876959093076008456823677971091065388260806354737812422941652172089859162001656188389296617216222294657956810210293094540446145874267250619510919570330024752403664811362582048532713672662573261307865214206970623932892374422211475440507473764524590196425752690919164476726542910394096212000021335109123728481628039278429006074991502753267016331015212831153681008717982052547600977293621686337560625439400126898302631683411809837390458916934334499955991440679859810131739029496077777004511077766467895047454906204748983688887261760493945277407159142244662375112996761638946815178243640570040648313811495746099903457011870984695391054228462889134045022103833239252372352978104499997922213138790118114042373408983406779670118321594046373104087839132263550534457274976718481858187075287419140628742250662889406492608640697098632990959817473495373670881467115375240079077220453124688499041322492351545704591500898790438430991514584796300116456374794699183810487147964408928020167501721978501335913496369151260027870097770740624104329974990201502703536226753597604040227299365985154560215734851733870763540781413181986670272743475919037409766879269886992617552203784282647017296425573644955856529346784881848875207222169507883563568079763014139460396950524108027118618739673094799978688929580350527983091165906329422488949168990841878176436066179791126611953109047186548493444381883617321837835176440567390152428841953285865850768121113657831519629045851895271891884088243288216944801170422257610137432554868015662893783542949894213699747839270483003258317307813733222164258616210242056401752303980582857763119049051662397349221185131446185216476448020071429514631713412877290977349085711689170383358991908232253654851597607162252229404753409711221721286150317638077653915135316666268409109590006182456849125323038135460079268429144977119941879416523486463754861044099640568848324827196267269210222997123310409480433906261285963107953098667001158434332276941522586017580144595372194411927972532905684309071355734621504116040739623153471334419389441122032777765065111506745301539154015951185049973558327553823131826001080990764971593856100355561474753077872133522729713674859702052270700009813264439218505296030770492630913814976801586110139798400926736566229156529618840581246510352798969360306910361715516287500585408854067480817646273654050267335816094086959057666224869026095432071218688444270606455837448555802227336436709040080518007296421614154668069020905130455719490948138370977132742139893)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [48213143994893766508020238605882581578086881575539307824732744,1778751056525423710701852466849640724062202894502316373733570901108377061421800033,4248750463800889492696113764981,119369962742220972343812050081471996242962803627829760119682503304814467263831723704343207,66719158018862939312898674654852327979057947285365357507526691810350045049032793083864456375022049997,2535528496811896414553760324445,217132697329822879143476949944280524804682156677539706133636975074517959236566,204710522983212065327464264934603611096,1778751056525423710701852663030027888955219305317894212288472977230871924701060093,14814629083226063883684293666578531702649436803224566537365231867494815328504906701823]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 363958234708454528007563790714224760648167438907593621398673499761864599092482503018528085201247430077517155755271092371475136472244008710258101649994882160167498722477242146019962392747429696909730781254238112388929187257356890220212433177774907592261622921589194438114011893354631865065080866745322245695261391686483308928819243222525787103584011072205171453824297013669885469116684697157112139281625803094258783838707141261508883917509461526382497718754099226037745837772957065723422201407548534034176266636438614134991488495226115205598549776268369376853325283704281585248611349058713286905247030260321411456621571388372797295036350361448043277451061224258753069140728962185149181051619616066113249318562296179069165727987828355019316722237422273299111560022848307687963147458794323901944127612106005406611460862830922463035518731884760573844490943253908418880131472654694409380409844756560402697056364512840793122904490525582488417431565741340222844606943214304473605290331324854866121399589998532806630789102035930738212506248770588442955229172424287346920432834167456511928426137779851083486765361057284558794078349574985138834732984112218384424344544742471889314498952122025279700628261096652446420833807188565687555544495251678074707044766077098858004288090731230685798247641005268915456178629920223045147628890940666565266413484913414804115291563197159080388209073651092447793672270191625621205159811539736993615194608874251777628789395810309103622776602699384065837546899837706256272936281217321547113917967526385335691604361110238331017803590035144062312499493209822637432629560753341446677772997020041053552314669662204633796479430851682857572709520549971360405774279011794997510218769404437415303224278861578383659986635964872198864471761563416648418120104953962280444568775983597107410014514141139754231134882669789018416332209675388623908862236735841424462078440849023053253095073057260889981988585797323231809559946964346889510952085889036343723578237813856881771590557068167667169613079778202664848339559396997942872269208695198428314631048720196473597928049126390632774832224245104415846876526337460960854740083013037194050387697809355693553653872513741166260119132760624490725436433081229299613330613867245875062417651738322469588383457144494297286366793637133665254063680583538314533047261352352453307312119615436123661809330684104961374514834280095279535841697986964037137370796566611856934131742250805999317063185261450247785212121703893688178525336921994686716068176773989044514034647001133656510250110816999635007348053150046038792174845200057101095369375637280490456663598998554367974708693684201010828997471542458898015562456458423068125391627548367751106282987076956691948859362668780852973722934462718818114188030644627833825498038957637762430636134059112438468101404727795596284168383519767667563478607187485549736954953)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [14571528655060136312586484681832579063657865944172351157854624628874888423797636914180,253892933046530587659153431943856249861,26505456217012162666014461042371283911910886767059109970774673102742674717,10618087030104005717689111415827050538953965968881645575460,49419034160911528705139482704686942792175619705298478001610022,287759176592580082392259879,287759174430843465161399592,1778751056525423710701852466855632880909145742072823051906866386315268340426136925,344688896076666000103139060446387106521952429866180401067092105756996807875957,33502782352260217527701,217132697329763636560284724957231533698999376770292384567841663870768214105536,156865455840656334165593243044281245124,2436561009454392650077930544581,2436561009454392509322188578246,1862077026182183209119203614155,14571528655056271051552839751122255039896417942711323287335358039109521164870274178554,26046128270698129588337707540441834068550627227604800963083288192875715434395523276287]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 18803691192136824299024692413695393183737174931252655433460641586927092741930695166762794935682409623919237134763315230017690949135624795145788619628987377529043785824382476116783009759086064491906463838174796373770961862255934220449993480224814772646515793611144215961681896375882473814306739646740955047219365392118221626787431386470747844753337546213275022900553214527868426205483351633471503392168336999330185779347703209736161277247893306133410997491602323692583593305472983556226105791308759127135662547954931039075611543522734774889886818622102122948900769896279060431847528698591797961381222559983210354525876513000398300771349884307320271584540991371702897952239162283935033960487947077793150152600226839065685482845603461036826012304098547155830773267994798072844713961227465672968227059220598216000401162286820216172708508335527850960390575372076160269014128237359394035842919125966439828405826815535809571057192953685609572299192462139553219218701008495579625829662652289298169763304678870009640394216184326293123101312682906971063884456143631140498742580435974440722602256887690536094745768023232466752062708096725406867492923477502543958760883540345845167503135187358198042698909802831334268193572334388586936411362673907897194181322161603709463427703846607057672260041401420439800390487703406723169318015083524072623813479301094548781905185955285367622575778644075147858250373382107109300815651409931403086694477807437706355136315463539996815742898589499577533237585305168106472968416406919023011505895095245910560854780234655447453719022862424243056331137130111445139983769499054199975995504576388133189361942454181048822213634861025597740836525043476377953521016626674687344290237958876704120319577148873528148124339929183083676741574648301978431179960948095581671690538975901301041464232401260065709255300445625925396780698889830360528418646097420160924275204849461662990730649906078324422776141820557549609386471771941590841306441582714542275860683304865745429720398526714641916719125739695373787247668449693584818355261379449182916073482447955658113703593255364001582146762442718234960631916728911206265738981128643884802867501959742614468631166994627843268561348520586059331286899116853216184104933104224250066815515555716806208067309004583587131828193563621999268827043782981992376289584628649808629662686553053948971180527482119822409234629382969213876474808816127040618015227831538828940424592484905207338534158538298486971357763394614342974437612909151103775039251236697875824558435372444159118699747553507830649604664971760325430083585059533845036763603707828663133940214374205117399461915564950389077683782667708505363922057939567568680922538612465796982737555670652326090245731322843123459108666719091161004950221505063220870842813782087478279109116750242533660001038897197145779420139723793491835927258056696110557409)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [33588878675793662202545141379063338,127329684596440767003292909112868867943184961544826461115251301301928467664416196436876978,3235529323365742512941218388906891194386796968393018918378334267039477,977878734784274206345575777133204743323448988661462713238368173670138629490482013159843356421,14571528655056271051549550349117308364750790320672181912538511301724111667894628048684,19960248361078190906855340584951684,309514674455893717126700938,20771663611648464424212892707151758,26505456217012162322714501954352937098693913162720714719458170412102246291,2476169044754063022817587912636,19148833116551218069452987064541120,1611739474701883421101460301639597820174295,2535598632220308216141518102488,1778751056525423707408432773492364130563027188173689720381445100417906172543033328,231610683930849403009758944621110032515736918867177401050311673262940103827452,2436561009454086264556117319677,158196469005401442246895086746977787902,4110115682525761090597178859519]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 655664797835852318794200609101735270126155198566574813613801414037657535315126782762901768864961909907361243692405512662326496083520174991316485490018581299079170227921373517557341244663433260124664117289282825166728923237707223898473088577007321139658893746122724108506512697402493745142612448742250929630345064623917233257882831053961826877593876496525800424305966244264289000716088402301998371712794929611275898232833214326414400379590049726708025652636444154286876348375883112387804067284567797356180599882674571782329442227140559289590989439688505042304738598315990926725219900253080466836533306682430238110308455850813968633684655471988788383813367168412798416916147663326900271990960588686651723317880439890215299609815933121407321937656951887346410078363988446462796083271924715829018782302199252300279342449179340219923562415159343295935023098166115393142812510411025818282383986752502293165891772148909029164917537089359152151771296849255354679457186373967947959508386528846354277006262711264056501752132426282854811689619415329896485359339745785773563340658974984062491763901233637965292637732793669616473737455174457111525156304361479426314598698999252753075295354390693927701365814174897208734402671562009188404988938319910239169677369858364774380528928446036499527016974828365290070535456043286356054908147864163816336096837122312527934008014792046511430863627373417455503399985283649654831430006655765463595094509180495107514889330815191890867436018945093779065433835632833260811838445117338559981173118800887586967190051755340359499795573265303731017503395509247119593037757115137175496983981047152421961652090576286737952297382779802564306761318139532786681740697312776977834282525806464140607985725444296072719414498778464413236341202039594680460688897301919245311401552305936587668077955497854346396923429461582972393962491495489617873417728506644013165691243482969784015582820049581814405897679586593917891646580357437377989173340066993703140174333060664079084609878954502873961588221126759029797735719670940069594894653810434517615931044668732627644465960896727635826256935205122178355314439570535893392168832582142992108968389589671425844426780007607395494947698338004846115464721990468269750849102526008197602397607426259182307922646392142064201857224114557187972235188698155672868150327961783671848110778796227302891334700873796825144339198378856664529121664028288383736463000865953499071843633316047337110256569365701770068351344713970247587043836793148948892550170228509569688835983931286011053169766083208217742692147906522025089403791623038071547253304998248642768198213011583021124877040474081677597739014562377736648091496329065466127798865492566305992533834073911157224140631585874380236378031191065817698194982343254475518667013107256402821001828111318555327153198656073177012369115564149606272019980318375190709246793171255721440479476)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2535603468217941781359764332603,2535598625872718559214879072442,3235529323365742471034485101849723766930409321621180941964621418258659,278651220183509107400584657280889495081127850137603784921171805305334433505584,295009779743183609250079025,166173459780896679909233674677873631543,1778751056525423692598891757604498887258169428745038522334115812012211104448962906,14006229272341383121496802403646021176999371117,3235529323365742506954907682399512841424503893587123669867634571010463,3235529323365742471034485547880971261176411297865879411738700441117158,3235583625620010981477149047329467398893210254728029473749725497713144,28272788565777515015803794497523780205295041253873912082448031367146955259,13827556454932429084014348207517753926510502396,560852471973534313791957163277985508549119]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 55441664732362633428199620626760747704966298997443861898217561515991393897117377630878876210793323806950675022540654548190988085475045721050281454959238543560868724256753160861428216717470200211321361832960538655054654193014482863982901222972430271518615255185988603806704420487727503603008965177941982592264604793341382115145084554829256270952381605376604068619926908665333834180491436594066010793838870834958613791642874730175053164607738309548586829352761974875516499277096523238340214874877871937722546010165300989750897278308015276222476293802940128745766791048321603316118376654138392713321890877228277508649363026674387897037897520345471001266144315550926597924522326943933422685357483157748117331960673338758413367338924939059926767973931618567501835341571229261375290791742607812608110794873981578269209224981375923333556786449085091797476781799560575889226137546966648895773674732408384165173724615410413558003619119244578806823419102259321692922135743679989284864043939942539160408038755196011587738047162688161216589475918184479066711976980812307339713282544894650204543794353741438221373273500688085000685289601565240598950822854329007158678340800992477261217305342675678927590662930464366707483202732498117399554705651510104814533348206932699986388446389918421250249411909821930719062255686736926181495154642498976191139080075177453066475298208723259256511421365365607619762849581993562174559647127109700693552426360973813034301827211350141149116763928689913011178562916688791937557048513119371786810556787354468247987982243750396892806943897755056024817542362292684419678385936517062389137772017117732652163890206231045718269495082772873413505993975717529360408496064181662312142871335794504076555076934334939172395541029546015532872637186536303798654116421028455448427660462041933217694448408281744048549280543089110917762118951641446798546569734872279122152129512231771643232880246825018148459941313432983671430245335625837562332576639284782617028421925671900249005227679154563543573396084081365990974203133138875777579693927912412425361472380852899466112110532726723253827824002023428862436396065207248972602534205465199585773772370812113885155527307031140894400147336491355755659861089178523030938488299375590340482911096104882989175059226511887743144808420618966403606322158300019290233881315527663569586840957815346534638239954914505879330882423820973105670353228897957431349912913653767935420562912344588009291215083601653741915466478944907864345680239263735056953297103971811339744285455660838838380383907882897273931157617852379930746312037671247640376562208434838688191279379354800523947288762443026361460611136526304076261819690132979271619744379985230653748401307485557062157847184168530340840408390295522583615960955051128901859136846400241741986980378223002390175987710869357443058996747788924072932348862827809541750)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [394962075606169735233701794659390108267872230757676756882313634343,3545749223199817133236352672296,2786637968104106690308970635398212018236789449752575865971011075898139010401100329,2089885798704472254186555859501,309521315283769035771765295,309503605760785995021443633,2786653350716404942608598590762292690150833535335816913965508650549576094364656185,343784270379499467326416932057949277445124083649023058404822286405433784459834,18300791544543574385213,124345745148306702357054681209542364603145552712485681654335729537240290144194285968220741,26505456217012162592475629726176923253581838211204388336280093928874500752,159526183719609022944334748776437932689,1236219934611221810150358181034235354762361511324443485,1236264515272755527728561633639090366117269122737333095,14571765825304500208143016263621002442158766600518897509085174360032891315133254394808,14571736157199803949714609084603321918470100942237726154550388045750058736788989469673,122853411129374500416854885063061749236526456135902536904722222096560587431955048617141239,8544954558827612165487501810796421876684981576050970853780494844757045392708291677376628197876735]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1741345343775443259830142863915349714356570873673604308431431985600717938332317941513876071732778944828997459947601160983236383842869825744024949172717343443593606580660013375900752329726403916156850672953850378091571343565078233606232289463335259241411320782865058012156961344936381495381266437992275882822864684060465792262737475849129716293602630005730728640868163563395866978260212818866900351071956658025005579803572898458531289657968552523487964295713001214541019831011915195499782047690489886377763066536352886548513784398155107674336961123482226460300004295153244591767057085468184120006219128299658287505920320568470747684633863325098408618765422687848770297477564249134300670827404418735796448242904156555056405654840686250092644872112946327347287615760274324373833370071698349219230916718701051111817018161809265128204122788069178797783753833093345544857235983497588493542860589959255994800241262080970215283780147337796264366041949520395722426336361517755956882390265106917979875399552873431914085125635548793107198473531485558598223470400372113889776057092397685084030705885185301562939614687906832934467327003692340786583133443821404637289821686905411172471011722856690978774854002141994055934310024637795761667384164145835395333726791612188532752249409060147741464888496935108625287826146965082788630560642031601461494773589446176712252971388490255847545647049402946613288563151861877213999121707886031397628461905616524104286512155740382152342196594199557210099138501292385355783684219553921544215851950419120982355230799461261175019383329587125288834552507117396144429950339708451427288951791937280966096668011723932136209616619677354389703430648717921895596659674130815743810562436525504011761525162111526819538106992080669019575779192746943986129008866151969725018018197607783479031663160843042370354550196801003546579656536202178637278824200809073352077984624270480959605072771496569575828021042617304095749458169258135072129643819965438487705006017743179826881788866460998491467846972435512663822601183586033825320826024483470312999709097630539227035262847552654061283346998064275834598809979692349344111000497443263613887665948568458402696797181323670457861727704802967432728674664227358868029057567205965381601801210618322191411201251303248290534763956957492733513001367521919118205170568745670875324177058879113604559559695055792301125614435595373587931343086030498265613362682740313487198100224313830735740704663926248159493474998901150918509056177765017119176948711787326502484085119240610278330864004563732212496193952917159176493209593460030092441342009066548824118906491526755060264307638947034982872734632935957345618028959040287850732108115080368275378507334388938334929061417423276195574841146934973756140398909038975235783093820345115480324318004110285336388939589877497331520805260735265344206311180750659324239965258011176844845909800)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [14814629054277710115274484454842841025534932631762640144262951953534096496088627209222,3235529323365742503964310269308699805469735330046642388333699491882169,14571528655060688452295873431296714663004110058980289181478294672509866397142149129564,26505456217012162592475629726176868806408071823756603326204678840949597545,119369962742257159801194315175849111199432336095623019159333371384990145570989290816169328,18214299615672735463557616750219811063392694307819460776595375387223582567454733165937,15543129918718540433211841013321819566622187165907520993956465150360219834396229690756,2476109802223597346412715402630,217132697329763636560260225983223493758608836361004207629389777943799073269222,1904765416472706545963455821648881931864343316616817001528626993670336007008871929,8544926022418424603785527664303265407538387957565030426048666539136387309455069528519713278060031]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 46534366213133998312788328774856554249327630180533444772024189661890617435708012693956540890578269561536192088446952530200603645844708732330201379254386899946188755221729006704277771409134357986939713147379891094180305177644958694258196375246197915962536833918255504323702287027341269918367303788507809017547999615552630297790108276467126712088539850215466214461900908953546375173930366276306312438008271814857108849474946697680386319192382249221476272534121928764606997362733638942774248938444432429803762933039757780607134124883895858061241120518479594182185012383726059469500448950725816006452630906684697032111483022260266214447672847259157892969004386384214970612625584408338978144121925573062786368706361008804185528029229629084231405449310644771025247409225765407345642593254646323807722646040855369542672178445780322835980158173745196757479130086009528489541085979409968453613455655016409074309896360468301141241839570380375854069145817283785026306100618580864652475884209048912104590120943851561054573095717208655612547249893496827843525727067188592342056654240719544299480433274091144533827084663933090412159576795879807216476480517252938569960546726709161958643512831837947351127615723048662853082988662645847239976069846202431455586870555618663259980558717254461886963719656699096904081289852388464745549615888074098741891610788777191087537327795427214209136970166882526124007586916576454758031862764562631008039510418886101697037223151725088845093933801754467621033600882233143317417795034337128583019128780020138763609775657309789384988805175957002514808814144758517607877619786065360632178503256535516906467719779097012648588865196608147937201814741887241974538439807876013545892788040205425488499279192102456719699253008447357421580131533492219908057213354479137198062280093753893904112956146180287179917865928649863455829842105107471026148958677782109768237767349646473990336878489180429292467980309474328010576958014995384067331518494810349828954565698200646119329297013286866092385901196364858867652161971820866664715591874673375071729218658545649824320375275588891478313230863074139515217257199046943911768273656507302913208828761524322320682352753435667159380896208291465812144669074322570764645182365512828536570965529977127298348002791906598418103814662822746521187010391567497290717866974148044482709637141216788414770528017139754705120805054149161884641625638550632734750096376511468997190004408310513251189860684580132347694582615654640103938030239316609232315107355955564909641193331726318716343043763005353808568578772583001572204083416111103111025171632445118833239320677577958605615562831865163486279650470481344579970542210064553684534838469268425874631182655308137942777398105018033347343445862017969746039341470556856826438595619433054493398904671096194754756724067340)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [177061643935120947444409626395814429908796596744175653263545320085239376255386969424455177,19960307724162634261576700943754913,26505456217012162666047390867092711640455180219849146438918290808928921376,2436561009452933263878620211062,26505833661212462083703229081226385312165986656032557501860048383819835308,309512165590534122772391854,26505456217012162666047390867092711640455180091091292504746785568967288806,1328619227213506236057356130780558743201771,26505887581105796384982818415256559351427333930321402583005010591040333816,977895148394152275724937519387107906645887891351311606378703457320202475399467912526069426175]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1804059326278372064629679697723374499151667244763861743306649122233653059551941359880518568551654450373909408895916811171714563385958725212286930605169760958706092084000062462926627398372281696473081009288788880333592272117442823224100219904381403746754853510992803245479140357664514667775810612134131475288639960286010551855926175565247321134917159482457034810716330147072120050439710253298907530098495322547419404609730739413995250216306994249205815924020786472893164650260044360195821000612704415975983041343268846089805956438005203957296237660421805702699692772868325544546230524995550936348289185271731854025435548536762623439182474218684920003681976113793221932280516008477390863421783019444125369253728851850855199069090310727883781980622488895921663330360843797999509383462844891352806608542455098415628412441018234383137583222669713832888546590123911958498205757332638365295574573768566245847151839740377858554154655352164086744465548816576950694079974113933184263703575834913710524054792517585136028304921140541705494238280787858957257271658505348801094792047325377785385101719341558710468285082565998335050172435493782618417170925399701620690544070850951381839385148148174703538527633212365696828098110922778045896686891388032424481991386979037354774747442335968777861838418868318106013599996284614468382299007423178470319549204037550359410636137773077911486747764053848784517379821264505334063341186092045206592652827788360967281543685907030248091697465683816943103273811022995108799862030385343196926976847291753574628541679456863293166928120699491770197194580993928818464894567617077588642208249938692135092965103170604154596121234163902277452257079182479759897627051336275934162469255480563917841921013300015268660534861509028314041406827129494073350078617468213973446700659608040361450907667104363365701503087588518166784452325246098081135332042151789321561940530533678053934917247202802358655169698579874389317481671153744101578356518112920233837212637011312554977647405817263358061543229451805093604733089520487608512505755254833720786207327960129931067599560660884915934642375946162136241069451556584847008433732622163856226690075095379191585431724619511856594973583252328606166688188956670480279783844369873481814543269528209561476548762386646350668392511661566391077051362225248198361973041640512103906921417152017643445612791123123244319691939711344222735810264235562607514931251017532316771278652886641287030514733233525015466524934238346320163775793088469959241674158477569144720086922288033153151943255300321315994963097039635609346427727512885349979637156033495117984349348861733149406372215890344000152877584568824173351686101346227239375446513335706768470658676938856123078401060283544897627520796397828482798724075002099168637279577974552469951419294633287655012879970154759548446415136128866276)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [394962075606169739253455843421472144222379801031084258326918129807,278651220183509107400363977923004807085524248165684236877825875813204648159378,2535598632219749591649122281652,1897354722761518309454940938058471517446768453913360798883318178826188891693705479,14875337457159763622937831072248138607836067350661137975000480942851917962817362127143,279555845880675640177380381379000158354488063491757583794897214752545672456604,279555845880675640177380381379000158354488063491757583794897214752545672456608,1815837091938447707878153207061540357401863690266252204117446062927186300033231268,28272788565777515015845703788215766020574655524952159848332553488509626849,28272788565777515015824749142802827320198761121220103526060874113819273702,15543129888862357991054876164575028603573719814604763713511255901560551156980214852081,391748427337064235047298975755255672467355755163633107563435736285024390965759]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 694788521417970438710731087008572782260937125605414443615430960061124863831837672858188946117695559144102313737928613614104559501001578818411127086760154572962177464839620584300044432885236429271035571665406329445477223266030597258168470487493639360065680384115478585031664481116748956485935094802640321977648246529581760175298386255056154987212601398106665153239325211340409419073609885461313183711744634552919070838756610290857455620001099236819955277084679781923898300990060163717186957238151128497659151759915803451446412843143195541874855425659670161573863078019055231054269016755058767648669010313057551363655655484296235097763870407532401779762783655879283204186616797090215554794866900668794173841724378666627986339888689952815473868903420833689554995819679802555375696081273828961556614512568369777165386282499296440902393425255154982362328911716947742289658757381907313867943027910351673930505739358665732162444743295922657496540430287742814679767340823687390198384732842859391102912378657728322542209667777288953695048862423042203419628652704706483769479957864215144648580732490202567325996339357831038422841313810665670045464129202798560754929182390233833295301531776353557255969605047655963466916520107183787733718140760234954448215703068779759547142324954531215070922975532002483303839536294603974525544828286391841093487005241746552100461742770369427427892321838023814225119753269002850019919209974720860819467037747329055617397696678279416973348892062022155832789264328710558736558030543796620004181410125084732293540108066602873224361957204082874359040334860359817974664480491105623907940238399401316221539185286107347578622072142236792464782247914650483679936139206854984559069939444022011174266234113008027634204754101935226071914019679311043692065753587799805926533764131052655260315076244912427249668021923334162236696686167866292240397067450021153085662929553940468900811126342615412203873932188994604434877340179044817814565516523245719281391486546270218740319040279641857026762267851645493785598291118370022929205881244245623340078051506820857268251642139539124905682930570370079649527748856591031786727793033882668169438245219725348972446356087597504540198613075975037628827524845947355403189969502632272854018996996080067468282620418812960834804883599155751178579327318608715661093452397602138525245609828066082504010270026357421109978086888995558648867960004300709794980916301602501894091825657575508181689665447873214034346649999457487703823997791424698481285890540547908396764227018476277315785911749814265765646053868650729482715732422708043932734727155366484513819080245764137025166047422694885147875046549801017889331733756066213630978269160574842536267480061728714243740076973186367795671328169435975769200891726279204908789172966678848508653948083793770677609964559651123147988403577132130201)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [20771623922597570891108249540291135,2416739460830547430605557754440,82967494856094449565397930636747843243666048261524813457746568,163514354573912641961539791053739879050,297431763290788651957250710,851200342829246903194142226500054024148965596346619289890246347708595637364061976829820620350154169313953,3464748108804463383355061243760894176201479617079214586828497844366025,3235529323365742471034485101849723766930429132288586804758922427951819,3235529323365742518932645198698481791879928729750907513138835576777422,3235529323365742506954907682399512841424503900841711695295529901550287,394962075606169739618519004199159282400452136333090628103201286864,3235529323365742471034485101849723766930349893245592752071061535648465,394962075606169735233701794659390108267864977202831126701303327442,394962075606169735233701794659390108267864977202759069107265399507,3235529323365742471034485101849723766930468751206580485260341081467604,3235529323365742506954907682399512841424503900842597139011067960027861,394962075606169735233701794659390108267879486231145900315702651606,3235529323365742471034485101849723766930468751205547449577814837095127,35340176824891052334181884388600530896920545881024221233902428745152522968,289506728549507500721617996911415549107573111857350420348424096391446045584089,289506728549507500721617996911415549107573111857350420348424096391446045584090,394962075606169735233701794659390108267879485345702184777644174043,1778776386376929250680488824515882582581650078272358437119048748169992708203408092,22828138234708842007014378454247755408172380667270749090215308112447872539125271685853,343784270379499467326392412126006732301740449748102546151441887162935869893342,217132697329763636560186645242616116812064442560604290845175324820468933782239,14571528655056271051538030210106328266555988870997548154079836567783930415350377310944,35340176824891052334181884388600530896920545881023012308082814115977816801,26505456217020197895710106800676390406090994229581111600184085646658169570,26505456217020197895710106800676390406090994229573857012230715345365560035,343784270379499467326416932057949277445124083649023058404822286405433784462052,217132697329763636560186645242616116812064442560594380070272854216389509671653,35340176824891052334181884388600530896920545881023012308082814115977816806,34235897409404562128147423561995895967924430950904446528976963470858447591,217132697329763636560186645242616116812064442560604290845175324820468933782248,31141076592100663126896,297422906277429148981685193,394962075606169737791641957535530634645846094257145232815874304979,26505456217012162666035415687739534007608729126967816476749391302732049386,1778751056525423710700848130571978855140059953573549488768186264891771201941990389,300476374605019290373690499834058811077005535247280925573634884421552938671423208753029589523895534319511964626938879]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 245723360481803169613373804865178791399794916533480966193945017535624883293536632774825501296472739500235437483240216884578680921300426776178265571847970273079612834789130606509863762481630285911947135620619725123206985839375340935908918812639912313065771025233485493958498688753114305083918146603957692757256478088503570445343434811508653799508636837204148935057903165001078538706780010505123853259196241007996956754035177769925942572096882184038575639579673152557318391751227423227519622959479229006630781531694700107041302183973728768417775997036228307115696771440706042180587344647965581089974638077356902827587606543771973664952058704024266648563823847176418598493968546444334135348962340500258436975661981420607680667421180419976336813230194346449059344735236524370998778508779085748164207442507434554235169938730191248779805847822864695190053886467119337591762664650556379992718781462023870093179351370068132702641857294308823323258492630703031906688977259740536103889243627559110774764304325483394637036677526489221725037691667506318539568892291993030358807698433103995310882736879281688339383904280820294090635757837722503943680295636992300787694413346458642309228056376405876274226257633123237451207056621618375659365410939382928658364998384867225383133920758393708371494041562057813947939813847742154925556791143454797453001519857385144847916507587628812440953314606076661674960219158414094777987223204257532819375866999637097534983091024211580040337122963601805576991218356263638171057413040850882442673426189086798519415601088366325228040212301323249413006097563614640147239625925546304052413525209182635292691128360964106820337653480456858896216597620670286915269557026723444310488918357853779448886273384808059625257323645607730849657434669175906938753094026590689254458639149579947352910826003973967607675021667684380957938398746542368200837549171705144099232260643179234426067118843719903469634873642760561086981774838936187899839233533269428039173992849574745310797488653693861587556688376745359833254875756370488791945697224999405357942915629977710684981049986956519284682668070419466365445307377685856165465479767911395196370472522479142462725959572598110665874754000675110963480086432404968622395557096907553790175323831617147192540078979377651205429715839075938055288420932299158044678362921748649034629273185781344822098642577909144201853686519904346693225531618803896752645726495819199082749086210744253397405087027313551599581367576691432249571692212687651323601267406515138319852792230826192153802796763000330105907343674551134158569533911772405262614887429479547885875887822513335851788136750706045755299801886463188113429438326715537404982900662026633096183717089695819227391429591843353245378443221314067831192170338397884687599311745899200624711873948046444759941378449077383103778386266550567225696355124562495973537817422709968317279849888255898834362799146877555720503467291255642901535885363240648365160640408380857002610911005969647391454431045119009310237888465527856191137532026244883219127431464028)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2436561006207351234392226950280,48213143994893766820268793644473954424541759426742597498891412,37581195467252119832254414274301757725880522278033789626604339075835409991335591011673792560683030120006402337965,26505456217012162715093231927567499610134720875005755701449340714725862627,217132697329763633747677200010425305198639049850585266622822439610764378139920,23192907433127806467181916721259494487405511562377863719527353322262260264324498910540,2436447354487362119921257049592,48213143994893766508020238605882710333522373812004930731306493,3733769820882015423174544158207]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 157400950140790835270277956431684838053647645973758372424173291592051521133914919989709658294180643914982527571600005874294569558143322092524640836757371965607678547026871789224036679398190113454751148224714986433902790189554496652501369230601686689744896787033011614172763793025247381147177672437051073260015448326623595148002378208712815588733203138959792351250274460123648792429382722964679564169839567548288247957889733775136956316177195643044105162324612277020692605449035003469139884112013822969773268793724963202728062056230044180653226273026057202244786787703534050707829112937420603764294015912879835172125400168478028035741074637962468969647282153285027932260762460110121050933704731250145644711212090623481154206852025452366589814000636372476194130123257487763466194845383848236676116725546135081912675327861296335614963424605210460717478863987818622164452437785703284785390440625496392522300595071406410858563932938393301274060625177029938238839098785731280673310706742365300035916512379384971242205598965375358931920553663686892494796246072444691552009925612074358137095225208750661276460489425906246279053442884934355667897479197681549371866982289599594229451339152293816167090161502734231166652492250071932868361772523637800028211148619801666052689184402474440728116521526691586815459285869414142765365569840399509685649859476924782165478830296042707356282821655798154067335455919616922613863024850271132126007670303440712479129920157417616207697534176876201318539243264943614871431256364678630018837567882107035600187404135516638865805612820304276395809353206955977757273435999170620663598664979398804419262750622906591223179634579720678787643885595733638301302175105014017377922268173932651421489917427025507733542973573182446522745665389502332050013800868432008692530391840840220985602642308842208037345432030874919325137318271430813293531923178106268357845560627468136079273730429602515453136755213059493030204127294516665193334047138702764994696465670448635724465310622705245499643917524630414754699165995847042171574725370107127832101810833293704046210687875529112976347424240648844597832669880358938279015713889562554808200916203670695688710326481903374560810800172153161690037494078811708335993054255817886176423421504569039071561919486466179071928451531122974206821373538730798688691888949791631183955358075568416447565593042129495737243690326054354386745081359522354888480573517727120247794960044890663877664745476463906886611483430462214334891904175719802342830086088536585674662416510791630228555537582895964426830045988122731182771125769852877641019949364475769689466547199553902402114513365998859219059748481607528478402101530457302767940250726947828822822453262724583878128075267017723612434626512083910338404533362088460263223947436150738159468380950212930485305808149032216581894374036969565263156455605865436)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [3060833635418071441072388486914810050348676931864087181990785397870523037908921884,26505456217012162690534389695779474398150193199489021135862205622931746366,279555845880675640177404865387231432026432722550146933168095260414085218365029,34125469467855913107593367356839774417289150701922232757471966712734609149,217132697329763633747677244912505618211447737180106943876484306462239265419039,394962075606169739253143594866433552849530926973428252471806848842,2416744296533825889122256580507,394962075606169739984385068048511848309354503135406955046932246518,394962075606169739253143594873079936365935645458599727726953689082,217132697329763636560186654224640518078650928724330504955207290496344782598143]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 422111689444574726342682585768091723490327638498732176673850096116150607960710784681617311544680614352944072717626848080589848390603154540710107524105207574075914265674824828042780451026697972355005738965804228350117390473175033841340753657670561088250238527645384366590766812526383858418846519141118419604870203735102110617685217169649437044780150201208916029333225262626614215095480790652265450016447373261811054232994174634520590244661958048774424192277476621847424208368161258754777719620414123441036598116795603302559046264411520139718422218802124063595960176797393914502024834680466211737133239153214382620371027731177175503132656181354927882349317522488072622032907876685427796714399915331600571802941656554227670473210675368565261626511483203172991865173927825464124027164708805323246948435019466503408165426684440719861702576381167539022042670917397296211993493719703032643745260301570395264616601710053850595038193555292703316893020569952232248562616116795469215360075294092573283709503322210841599832135285764014609266179071949352605864472275498559408679950847492452162022511050620490798528771622761948418939794951934658790142560301271230197332442833316161315798809237655257814291275315536325598626440146604886336395110544609013973567346411629611396163316078295542789398784582336285135497091957816506655824987346724073536495328669707364639103856480194388333294682587319546751285954370798056983686710625629828243298120323244077396404331108801629722448776929870315600031990826354090119889895941473506716829626340423396575552022110943392627321121354937560312410158545506697235410432722294514743523777200949667316510385667077233697844894789502208121647038770899303780122187012483170773302247226682546097397351827807145570051325499737206565374728282400048692649628100149836573082785254646110108944019933945065398028929243561034254637451428435073894655665352264322263374020474870168498573069797833406461715287163454417095609953172428244253273098486657263725746266915736205684696516146837316685145764876704099483318497540436704097810372005614868801819618750005763408147242392126678666667963419187731274027086141159241255473323626998380643414726517833627961156868443960357952466832722876944185629402655083160576268135436686287589853619411092884191755849940725122119659299970887989289868651039366808883408514643092896329997980024127608462342868419055856805109648988053658949460019109779547241468208832519066668462212877347001442949162092880409509610148037131237859747498276414486541970077221676864293642596848021874945138934866268189186039059422169885362574020292705272200792922350396534565075718779950686640139432820004572216996236718853367048678581702991662978063378154177417266675022558735243938584433603301218550712428046678899849546985045568577300123984755178683128156412970631812439251568881663150224788363021380678156846611563000446565262657783705498117293704)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [26505456217012162666023443066326519250902804540823040389530828420038848512,48213143994893766998674755232718939556827505607929489546735629,48213143994893766686464322453290215575327449790852428463009807,48213143994893767221682207218025170972184688334413104606539793,217132697329763636359123209323077885384155859848322237743113720936167835103308,14571528655059473744935545073244018411422664673355648843417127101855220100733531517010,5068864935499926451132632538154349956752051024877310960685005314781292,26505456217012162322714501954352937098694237720899335030679425221919567997,124345380631101716809870146702266395031335901063377674298144036262645557857354952200876189,1778751056525423687660971622488397255540504782893857439495909927517333417286627492,187008351519148529503152705574306991881135279332659913449190577824707402601655324686184666,26505671901532459179861463904028560743123427732118631185736161310846939480,1808426398227259471370843625104997100810027709261496131136694166475369263087251900,1778751056525423709053937330807579842748100186788937873272436264429808731332309453,73446166952741033759294510521272639320895674675671,66719157888477216467659701788810707852645215153077488476364646188533780758360380091025681982465798655]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 82683233293564457396263312173046644100423134839088937650134504788215887409267440455087756293644408081107722921684389314999719526973180098844068002650444001190540193254826854975582725921929150563306081251314320293493955852327546793033056062586087218263475763946773957085777649429234012884755370552859791382116877393013555757566286884338434086203452465575745075090401591623208647466541384877530635963144811073652305029918871588494831502445484730433731480487382023571172772732215775102868716453970642751445186435278856221421712265235872159982156342502036455378643635486270776220616783246052859460543445376747322547136673106871166857455354254454653940522762014480241096817121539754194278107326398951043641122243823553285462803735507105728961272157854480893374379533108814901197947700093750617973780475737134924439744681888792059387415177725721960110692726320979239664092509494070854160586889921185578664493216998962655361094479828796516322111654462785299840690193620405857641172974240440950441701019114823614121222906926077403089457136472583532171423318848973111666481928801781434745059365363680030654991317950120300867405391965010049022466124513017133386061041759406212544094482499854322781039123107399640839212671531686006589006304861534022819469498240515446429855901410603060062483787321608391235742464428767669403881639986640507036636572108818279099488136311715488211479086572670588423396394138761693628211044898115544707793729944761121134825171348957158882573466095613839624602630355286764199103099113660489804272818429920441104090437125318098907526051553158842457130556647712067005376746143514036733389182335750795914113386453072486596860497998140763778070289527809536421095023303249599241247322882556414147393642721489943348710459489272173814996612938976978437669425856988257474605837371015477477036430560342719447899418026492684702341050783669958298293443926019281439242961749443011847729097851623841011383442986716415419740106241293576336514220263025807368000553307109628790758988501058329726645926982875572141610848880716450838835555467721098782287769200758155702859272639821872699546730045517203571188507031636603636006112400545748816728608609056078510748136989992664134805399703949595844036161031408935254779686456497518621893912562506606960368940168418286663507318425122575797545417495607613686730295203353253483183806081070755339074553578678233147529234358296393990434285771905341205808784215171664269443344609617582466275760929022658844710735961976779453184122667169700752070965437335547761464327347515683135401618973622781269668505278766704212570967470394257288376238842002146999255517800204517139749549797858278026536115415681177655972176965747206257723659571415096744063441531482856537305488205189524872729088725562299306343039841061389172646969302288271508704612456620964282919388508501387601789645038279443733825671063489023458689154265681)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [1808426398227259496058032275100287764307115928990959983114896195465139855280763699,48213143994893766508020238605882581575666668644982223595828129,48213143994893766508020238605882581575667996918641921740436386,48213143994893766508020238605882581575668292066547101093262244,394962075606169739983894413531885011951373344069439525248155186124,217132697329763636761176536338681752913267446359466684378146026593327059497983]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 2564085565939822296274206758617806944887820663906117686949289356687182837067452190111535078868736895783358054149419409107345344664638664727372185863755246349436027419521244222286633200517534992298333579399921497163392665627687815722917334064421069766538686815208507171283634836812437518966545031241878013179105910714005080934335645355189900932634124082101845893543332392130084284874548876292679311437348925990857850717380038373557133924843079871032980907406619472665321622104664087085333473067737969441045113578710601515317687250010588865683671012411182892777247362043299728085040321601626349041462582194644921754560091320709633174857551501785425678009075827746709334333082115453878069500952045326472857487804764764486328951313706932416804415464846368415090958617170641225329978903335477748136211551839392424676463587293482408615188906598843607401757252061563676769051580702905376260288008765315532182817079469690379354128323402278657772123235313892910233928862971132797561004372148734387945776956399754579396646735464779132162401159638201685514765555163956321237587954165913952700865577548154300786679171557073825000237164408816330369926935609249989217833339244665393747248734894854877264638063170160738042875636770585749126993789469802428703542437673200076368481588204023003245136306007306739289331033265567773608390933164934394721899753990150405159738322777216621106293384662205950062639942421635131549891092044778196176946518650070568989941209717159376423357255515251148644659386371130696585572901478289373453227230165465164983783300128775429954097156599390904244545326157899846865404307656900282273127844573354818518987204322663752450189886359806501377349353564315309720662662742296021253971148206153447953951955682479292167048881137578054328814957110932728095919889536305315394004573265230275990516609619416060963816593801083636898259376701619806168294418128697511329847693344180896655666306018071517978402024495978514533759033465721281487698719163906957240705109101611985273396998599447780441001042210368126445826237193830349587073282154661399667954993190919959161990449319220592409523047862651292231774056865400016428693279518420559968151461799518352508772918838217966735681779894869019097150774711741267760251679390906075773479449430904541514229567717698813096621611794864268804556282644643807092513274611856342393304702683667848291777303336704314099655773486810865569627452817345107347826114241584495964260234480773682084865745966328046504047931385156540117362769385764555210552739061318997963184448529268148517767626506870078358442270419055379523014660798348029201598933041424073839983210601833577519162078923783652627153845504127771836443183960168900470659545100160250170931137315850202575182492253377502621340552883211952708498759126293456665054835635636248156285502852031953495871069583691431912011372555745995058072299446545868294702833)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [5885393554064180481936064282944651071248372619734208672963]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 196 s50 29696 (Replay.Compact.unpack 196 29696 811236829307201892284193725074083361555844172116447298253864293815128253680135923016300064353010019981078662302433864064701841317988521656960161963795226230071603395431441336948179753087382441483772830109503152946041801018056576982440449790109266663344272702431255310870875945458783018446509518370490908690179486904074765779492792917189374062841850732668047922359796771933691099343249139597930867494099960182308025001686641305080696480928977440288451532885356265570298357369364175710001783018220632731649097676296306746139169726545107375573077550283681221175913030001507714091425951135390394876302390740349532247602492311030213044632554714484769214295168504335882222790335091211643519539454199398872464459122647857403844939460393318023785213507984328804294360391950167069447660493414750715215176532711732171871692261237749249218174105878298120437654740510522446771136773591101772108457911996673999093490983647140447601613196845995421982418253696375831182288304601527853480277154940745475647421695516336688797730568083802307646377918488391604968592502161067812993517015209253100674667994683574173820981069782785477495443017349)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1766847064807309214379959326416297679853070488998333129847492894166876160 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29891
  rw [show get s51 29891 = 1766847064807309214379959326416297679853070488998333129847492894166876160 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have bit14 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h14.mpr trivial)
  have bit15 : assign z 38 = false := by
    have eq : assign z 38 = true ↔ Seen z 37 0 := cell (x:=37) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h15.mp (eq.mp u))
  have choices : ∀ i : Nat, (1766847064807309214379959326416297679853070488998333129847492894166876160 : Nat).testBit i → i=29 ∨ i=30 ∨ i=32 ∨ i=46 ∨ i=62 ∨ i=72 ∨ i=87 ∨ i=90 ∨ i=106 ∨ i=113 ∨ i=149 ∨ i=201 ∨ i=204 ∨ i=240 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1766847064807309214379959326416297679853070488998333129847492894166876160 : Nat) < 2^k := lt_of_lt_of_le (show (1766847064807309214379959326416297679853070488998333129847492894166876160 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1766847064807309214379959326416297679853070488998333129847492894166876160 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=32 ∨ i.val=46 ∨ i.val=62 ∨ i.val=72 ∨ i.val=87 ∨ i.val=90 ∨ i.val=106 ∨ i.val=113 ∨ i.val=149 ∨ i.val=201 ∨ i.val=204 ∨ i.val=240 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
