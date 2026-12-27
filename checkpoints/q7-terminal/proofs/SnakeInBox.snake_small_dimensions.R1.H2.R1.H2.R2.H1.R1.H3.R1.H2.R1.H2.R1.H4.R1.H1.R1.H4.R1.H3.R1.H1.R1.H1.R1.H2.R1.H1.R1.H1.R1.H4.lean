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
def a0 : List Nat := [5100441600,9395408897,52349276163,43759800324,52349734917,52350259206,28589718409224,46181904453641,81366276542474,151735020720139,151736094461964,81369497767949,310099059052558,327692318838799,362876690927632,362878838411281,433247582588946,433251877556243,46981419029,249064399554955874580762646,59379802542103,182526178594840,332092513292313,340888606314522,393665164447771,464033908625436,340889143185437,354085430464542,354085430333471,420056665133088,490425409310753,349686310080546,420056128131107,490424872308772,420056128000037,490424872177702,490433462374439,85771840229416,94567933251625,94568470122538,367281180872747,376077273894956,393669459939373,499222576205870,376077810765871,499223113076784,389274098044977,389274097913906,420060960624691,525614076891188,384874977660981,420060423622710,525613539889207,420060423491640,525613539758137,525617834987578,217721826545723,437658516033596,446454609055805,446455145926718,464048405712959,499232777801792,60404568129,494840100851778,494839563849795,494839562014788,565209381769285,565209379934278,248519427788871,248519427657800,248519425822793,248518888951882,283704336617547,248517815210060,283704334782541,31947657294,33021399119,31410196560,31409672273,31408623698,33021464659,31947067476,31946543189,31945494614,33020809303,33020285016,33019236441,26577834074,26576785499,22281818204,3664450022650534889795930886237,66311589982,67385331807,65774129248,65773604961,65772556386,67385397347,66311000164,66310475877,66309427302,67384741991,67384217704,67383169129,60941766762,60940718187,56645750892,302267762492004626020765805,274910391472238,266113224183919,266113223659632,266113222611057,274909317206130,274909316681843,274909315633268,257312835670133,257312834621558,257308539654263,556419732115576,547622564827257,547622564302970,547622563254395,556418657849468,556418657325181,556418656276606,538822176313471,538822175264896,538817880297601,279308438048898,266113761120387,266113760596100,266113759547525,279307900653702,279307900129415,279307899080840,261711419117705,261711418069130,261707123101835,560817778692236,547623101763725,547623101239438,547623100190863,560817241297040,560817240772753,560817239724178,543220759761043,543220758712468,543216463745173,279309511921814,274910926442647,279308972953752,560818852565145,556420268658842,556420268134555,556420267085980,560818315169949,560818314645662,560818313597087,552017926656160,552017925607585,552013630640290,3723878398533908730531425292451,3723878398533908728332402036900,19797899945310675616858589046214824,1125520325589091331218215216968954785251485132386996408,295012731618624758158037179,2416744297419810179582448144574,372375571151522777557373123,24989077518643758166367118157287620,2416735833167915194939288621253,3367464101452977980398979584199,2525695103050705262469591109839,2436495720376259463441191571664,37635789718500081963235,33797930334414243959015,295011993694757048844161258,20528215258356764188438848204869870,560802207338740,3723878398533872701722058199286,110876004599,3535704258564855341206421967097,135204780247999487831008955497707008274907452805371,19797553283410212199752756032049409,162181556497696458340464649410822934789,191337842970886,51629088932200219604326379960649817512059407296628563962990939,3367464101453068113964715118942,305890850151293329282339168,2476144861367694263810946142568,560802207469934,37339525026180752970104,309521760167618547120083323,302259497341767517918794109,309522645683402679970107774,309521760167585557207355776,38075268793209763008898,3495149591802810756,38960820573146229903750,38960820608330601992584,38960820608334628688266,3675280381415920012,593748628017552,46712951188,336089347386791491111817621,26861305980577678692758,31583672463447323906455,31584104822205691007384,340930363831959589640278425,27451601799733551108506,32173968282603196322203,32174472685761461817756,32174472690159508328861,33059466045735098388894,33060024498686499099039,355432160788891122726408608,355439244338615427194229153,26861594246142497984930,33945143970446965805475,33945288098829181194660,360275537912893099765469605,27451890065298370400678,34535439789602838221223,34535655966782998516136,367522894778619702247952809,35420937552734740287914,35421207775309989286315,35421207775309989155244,120960507810221,129756600832430,129757137703343,402469848453552,411265941475761,398071264547250,398071264022963,411266478346676,402469311058357,402469310534070,411265404080567,411265403556280,442057099481529,477242008506810,512426380595643,477242008441276,512426380530109,442056560644542,512430675628479,477242006475200,512426378564033,3927587530309964227,4215817906461675973,239718501880262,191337842971079,186939259064776,191337305575881,481643276636618,468448599708107,468448598135244,472846646219213,472846644646350,481642739241423,481642737668560,33060583070399651058129,37487819673483569205714,226526510551507,222127926120916,222127925072341,226525972632022,508035851194839,516831944217048,503637266764249,503637265715674,516832481087963,508035313275356,508035312226781,516831406297566,516831405248991,37488107939049464074720,35422054577399292957153,37488107939048388497890,110337102307,551988661916133,4630248007552471527,2476144861367694263810943947244,102284038638,10385831804612796554405292660101620,37783417923231691837942,424462765625848,37783417958417406104058,459429742229202728121930239]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 761376053683818953448191842380308855849912752028899897806792883953394153327557192799316975835505034879977163702465000786419946212513900290734472776172264825468452993765862685751071967673073582049791248169653799218808276997982114573607015060646169190164530205003495470295369459734367264361999224977164123408618979293030234542295516299103762535421700288050744981649758475619712904817176669990687181536377245679468754280843867641376232437210065235180196768085297920613099540131797587030516923745110006936452459106274874293388632050114835355721042394949295671628632203029712305449782123884853733529425681495030050581712568560974951911115968272939381312605051204525417756975933278382866292115903592346542492272410934336147532652212493981789629303917097626377686707101627077602395041225364514900396019347004526631772534354058552176439572964724239062445732855723695680779264286808865659807594717539284144048305968677159625860335678360781835517760003228374321197886276955376962793663294010401624542927670821163744907510466651677775485083148928891038956063890151887787587081139135600344844577336884415918361427580028165295393119144270473886834862445986341995918543933475651257542484890579360189284479085954165760824519713286415253791361646548410710416931107840147749241770635805628987625404079014858741647866237572500851609111343523041284258043676657189920925447244806810862260748692682313387930663882860260751227988297732052107144429815609830646287152773090178630468806888768740807977528541317096320419934124859707615682846435882822998049869070122173632319150852169042442063739868520146939050216947539638314907111953535382129623050166637066487247374732236479241990304871515031781065168955479356954838732377979934924791901818676642571697886312152368407478657969397408814450328778763296477322836615304416809626724598341013882787874307541500982747304792926645515986609084445998092376381406087886659941517185750590109297953207795775513247915946377745314164295721439738831149939809297490312225708510037379033879037791781318590829745761159419925280641103794080416235076339134449716463613854717482302394257644099667898009059280843970224407738859689200671960059319669567311336749605568039448499042834622267295548558654239483248229003870232453876386800475840200716129334691377801460637026339301038608941679679016378680815133934676437409145651887631931246587511320206639985150902117574217091105616387074546570786298964691339788951494968733090987527827322478070495134981193023967490417797392965615077107277594583144479638874720765387382871708206870887458450666838435022439084594239340986837193327167889562262076963150953116882072859517590541005311265146851653194097655904637182603454861512633263191150281224318938794439575298501216589270454371588098513611625064083599490750784264771314031405632585698417195482893930396580129597801691804995167514150712525226287963392985315611890804849801527623429345975258209034544749278491359754702883703827935745955963274641302615645486440930879838446475659453169399972748648776769787400388821057990580150399633983970365612010015936422856508827390211725282641780309679560374153573880992607557116980239989912468060154398135184843451136035214175964096838281877213347470729869482841454687278139477546401249110136644047439086938167712557275748978182416989105681903815635748712115235546701704898897494979972244674211481619251232367297795143466668664137048654464576696160270543559696899440625338065275141544668788442673778565653937421319494821075137528156932587727444024242856033583936755842766354294358996144461144607231425402364251107134614956932994629649853354050548157709508864210177617697724375050853747789226403789609180453617502686915585260376507767586822927768920376010828520955309194196877389201688875502432112461446806417454179755637845716131425569489475055123976301570354675170003699235781142092149197242844335701150240980730489390432899971269093521809510995976927986255886194509602353334488054819446275939762178)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [252568005337581484426898824344882745861,424462765494791,2535602258997208576270645039628,305894981898014571919806991,6277859095045790350848329217296435861810161489108626215447,114634297880,19959802656719111316161719268184616,11285538359447847526582843707624543459730559587,290177174923205966566691428,110875611749,422945496777912224470104618401754693256006867216122288998404362947,3367337155829698741366789116612,3367453216250228667713392874181,4558164018255500012,204721639496670498505683745761158370033,6130550931679190519998742130196315040893330976712008962803,111948763892,101211345653,696978715322273213097510593123601095463671,115708039929,4268572015819476077876124324602,3060342537476944929574579081979,232516745811405616544986914013964313158277846433157421397236907779699394908977,2416744297419269468320873190196,16771489008520699773934527769388038770777690938,24989741192331213057467363187364683,20528215263192024294679633137406800,33059466041336783442769,232516745811405616545477336534111279080538987164462176564513639666767847396215,376077810602887,305890849557049109738230684,4233794912984699805,166168915966490290139852170406266737571,305890847827435921559163812,27585275527173273435013798521607077,15603934672380189169586588392549905188681935919965476009879073480582671420120571483135]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 48906582428666022247307325439359560832473038892546735669041257086759188569076740703809518042408571121257654060053137765400106576158740054080345848607194605462905050360387589605731118501751174573276179511371159339505828453669196759092617350097219586189671617336791112228489477283263236990853226008779922689374686021044155024948984270974573093206071230587424837453704500647402403117200230540099253945767684362106894403267856209252793841251967970582532863784106756167397127058660630053182841391145023390526705742362549416105651930027571166473927211164183981220710713951985511325675350191927119849197105096222504535475240534227138062316797108594041644189754519595537230093538227009244655977554904994213932590806683396325012484885110223949431621834461263432380444332702678793083189866332384610185873857513134812782903223279091988020797765057593746512295229396999538631176477873125590656943181025586436091345149834143346352804154590056832926629013046995362240311326592223221926475521568120523820947214651290853134580325044854102334096800925919724157063670953199295902053128818054841685999935711689403548434247154212560836911655579491324638930139174448034692831890473455855281001636395770258565063795019580533075925804926162686439545124528807882368792206573992581852835297350481912593723077065116293729354284134794624081797064735925313664774717165317673577778044756315297125275779322823436690529188374082646249497795797082870872196381762688635499153079946506488876437824381184680653297076543662572318125660595899341376270205210400332911375335925352702999816480260440935577010987841779760727190682881351115429742700363420577503163728179116206466574171033044274571474667376774785851128490476838018608771243206152294016194750019651600311554785723587873105046345642527879338894259327462079174062481047204524388013813238563471047977426272173471980018996256814039649431793814108248128312080270811285386731701308812469147159748489385085733369523989295008462435280788004211826882438104560541453303821189182107348313174021825530588362667023714579431348185105188743338386168085599989953229875733931336573727203242187571889658928444592708488327158651594364529815550531345678761854283112309413652429279500791985380911157010416911280556174934388161374799719425909311631225722540361584343788394275838738397411460103848467688526833779805122245579756302364230312544903010540623362997145025906411505484648090555726181743620845650893850464272908981913171427052660910847337770105101049984738890208251938597914626911935153555981164571675248742793206739102206464362374049517963454088763721721344451071938341340078401677061174642489865389012240324699220904330883085704534022959808295951096330782988154247850947887375731919839460245146816996732607910871075143377946766297429485167453885475807577102267352995320735783550024037271820607217507531196568615798446030)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111413072968,101211870281,696978715322273232442242402471338898134093,170159358411083247937815052924868105294,302259497341747723753034831,95841588305,389271950136407,382673269658723,170160413096382637824875289554914743398,297430878387738208871060584,91546621034,297430878387738208871060702,305890849106689129548911842,3367343204000643734258934486243,3367453216988530785022095529188,257530865491579326502671589,416362875799729251693460290954844481173568945671243195014531945718,33060546916242468639991,112483800312,82955900153,631625222361400860412625312357990850499835,37044485240394988852477,4110107227867452187326191244543,275159607235239617199951386381386388739,309521168916921917546140951,3367337155829698736959615800600,275159607076763946997125635692680582427,2535604669322342036312996517211,37340479534194119316829,295012141214655439283819870,93547390273066135310207827205463595834354300786103,3297006606999295416,2297839182273679111706720343481,9220600771409246614411905397070417508953457531567163446714,3410796953896581938614875757504158143707380644180604598370091357836753,28042366043830084113875,116242683348,3377240671420984715371491235286,30019174585553181907322048366581207,27941504769105146507574792629130447799845684346008164640442208223518168575]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 448431026965787440873733811661721365293504483071858262950799971964188960083455501988134323642868770026848520481241771474005551756704039397204872009427171832572010501135361817227416296424141911661902867080816403791945082673824533968604641407045826069311811858554761457142075082392980542901771149953344147899376244989888043930679330332516298701832909240722982600342268618053185451188957650165740647498781172674647873441358568966781098366851382447048312080430566726703137642162822694326467177422788857758704372406881701168691470420529628002346510416104522312324880045323536063940081527897911992900824365815482368038230322996243066894544622723496342808156931247014481038531610139085667194844706128518716603493422080657368752906848305174760895456378851863282198992752539329757359744997698638304130252303355352948366256073254723793090819098924085572839838400864235236275408997133228345626989154207045825732209237808379689218818021583939041929657591437320676679070650502423994700776820104541887749133707413223567068386932831929807440644402163150950201780681937219615884543162005570863390046552388034041904611818399718290141755107580551690475605726439494818230871572521513287821221262499726498570879537425851848834793332494515904877536675731984183745488698453057676062311666284218516488490720138559272509704832054855524466530041894945026752418944607915599828080873448697593285858431898907512229780193375308155192448546245714762528492749952808445590763322812839456429085969688430465946162860215748213696934025247316060984732056921602745439883611899363142560587926697136594601312766322393091313179027249472490408337564375562966986559644293226434476663665124606228101143649100611189209078987228216676125967046481448821725314000205902580100714641272782596911310539526236469483950169930265004789986190302362812970741404875498838474840133490046823886977728772449968264754986224509778044329974991648301485223494665068173679956269576528744101748320300303076645858111023501826467518495303683262777032025095782357208148595430612992164981805596221195061048949733149444651874424431102661176701237429066265093455937616362379986402344895780049916554488022695475691358934056906219291650631335966681009932493839033818242231130255755290897678294824449338474686950083746599042020605563876678192344766351833003781483857518910587202188739921992891359690954995478584227367541436846814662403785026458789086760236402964631463346078212967964078833246261732144381880199394187204152394024959510219073420248179725042686164981827898238820401078934597519798274476522246305705378139374908240724883795834559858669570811344389051096740818034590121567678551540884981808593288236450311402749140665073732857765956983489243611230383423516991242221960353634695191943945659695621370539214529850318064239506017893019679224395863927767902642714061783687120757778911517280126958763349393860)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [113023030905,249905248999749882156587609855086532234,19797929666754312025852861617870491,4558164019866113693,11285467506272755901037916843954420189208647334,3723878398533908693135144031994,37044485240394989377284,295010370147111172987033371,295010370147111142921770780,4120019211105230444888230467373,1911609144309572045046792853318,4060590835221856577763650639774,228896806798896728879436915194316636799107046657721315164081162377314526205951]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 299726754287381539318122342439353009243188313621449669972355895088803309726634837571583025815010453026615692245039932167919467976773416408978325669371925804668506950154285166309022583083488717974388331172400968224877774962378825904189136231629087808622121374359852897319031975515482826183319619448066945369907166530103544585046643756028390917173803608210273808903348944222816533146744068743051927131485434470341213000010588945025864250402858318397862813956628255130731560565738478716916561260032149461411416545503537705694291364378456989688279648936963433223045620013097639487212140588149957713571939493311308801652842054716072307305697766736809631956206370821395320812816339005717291963763485878674359071744970182824588796601355664621850227572554581831351435618656740422239140292777356124360692465730779320239157946047150339786751891655995427288215237382690846714367725345571725093327366475484740497205727951214779646917273956535405020336866433129430107080559555982805834695077276925156079665758037466699114834578101428078227543613356658429263403823230355761510003387789496801703341842956380608297756434026697707689638840880753756331622418524658425291939778412650703705052841028923512143012815119549760692728014614872431023712493885035227582199866939510967921911993580893659510711170143056083484200589654558619337532025671589304352031148287922239541673188602391476704223315086441782151298984519682357831093717020539004262823588399370052574787707940434966553702242982108699907614952901383526620235859395895429086294779894287988620117198454189873297238034788013159177611379951181281676590752160255343452090045945936851586412270813458113672023253464490255368750829516135668282976939544112320712928010803713637246928617768982207436225151832203057170751268458732249598700962568703960091430927628482579609416404510706600809410080277781052280207228854016818307367351038585632098018567153974951228385563189058487680127078713748880919403560055008442776836611434977777073683902612921501064290155831878874800445514139164476587582553330963543308426607513301495116657620820697132567927805772130395833203124860250621506824761772279763457924340327305321249708612630602221521128021554502091223008025804415221338899026861795446503829385247686847886612353495010978189647647217407059829581833281361822271530371023962423868246528695474285835273341981054540573660904483151013718213183897643628795343589926052999724827839092792853044694950015269156769183601582325349966255881499853740375571777557379709941515380853702260270069547311274136381389908758378616086903765467852951130958311213837279806380288777714747088782653637420539632824520290120030587426623365553709795617168294623843827730825047435448981017092184914458253396347188548844980210268058610332292207342349986773429706480804794658922973212)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [101211412494,302264220284781508074215532,36159041524856930900078,4558164037853321372,114096838818,4143687735260190944,34535655966782998681871,285334240503047360043424016,92450684013351282049006892003185265660871708678454,372367600248352166950607161,264782796933714012697696570,3724005351684450394136693709120,3773381483992360453135567821121,3525793483219680904740856797507,284125610047548079492995397,105504938310,128152926073697919178840393,3723878398533872699523302988107,2436545287220325404174139562316,34093060229596624230735,3723878398533872666546276145488,30506893365324092436534244784478547,33798524879930579917143,556420264434008,101210298714,2505856634630960262158622693725,309521759861241826231228766,309522350427382521453517152,4090301396164705704361229621601,110874171746,37783526084392492177764,25151356629110853625134670737611109,1029092311432568960873129787233581675452780,302264220284744117965887853,111410911598,6204260380158742260332020852749520131164700640294954899828,420059349457269,560817235499382,3837530919917459832,305892030635153148662323583,4125668937894861184,2436545287220307378778097260929,22717170371062339221214503979587970,22717497187232710561607077348383107,19797929666753426852461062468540805,2505867516881636036898039404935,11151646761348331598317585911633837668342339980,110876400013,3179184782133857213496648735119,170161711527151810058284479078405413274,33798524879938096109982,111411239327,111413270944,102822943137,309522350157115935939172773,103894129062,37634726994360536996264,116933690454824670323294237511402146103940581595568,1713513347334207395030744603058,106040891827,79197346228,28485069856414278293943,309522350535468912777796024,302259497341767517918271929,27599103485792448584130,305894539031988820267145672,2416692307115412004495775013322,2486010904538577139145221511634,86177913299,7058734151157772961433577119193558,10304078169458791172989369095231962,111950076379,102284433884,3783298311641361341467825052126,302259940045597693493189088,302259054493789160862652897,115708238306,696982703330798930958641621352487905663460,3333061792832952805,234558618083362594858605030,1361277029841975522937827631293876716837358,37634654943363300268530,15659902105347867922403093850659318,1230276010396232994842373795139010559375076960591682047]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 14504249588386069184550797934001561762944852995386855393305025132694326910783876639255717050606807313752898581868606440738885395903398359300315046211876291267851479110891202751548946190345658324973917385761626742465678100083702493447834582313894002852407110905962313636649838667268431653999423293360015352580103501718099815080433272243107515949479471765122779891646813499735042355892015537758967752924388842349232248313135776488643011164614311956924966742496238155203651228869768147519967625595668680255536508270087201490770936348814428880934328868391498250505084418755059547854534289188715704221688857674298255923929445979885316556759358326615658246512890116306710727543118919282957670179714869863795353304103558287841411995202879087882032854397612023820661863120829022625324513417814142204518105278395694100038130095587926655083620747263275516263162458240707177801983205312638119824865009474555392779406787239022976811129743675915680240055370531000950598727952066182009926831786427861904987820096356374675486270949213561486430448391162609975670167451145633986791979462827556946556457619980813283376886237844893494643607759981956264317382620132103345609764832092667213488544520319497144483557838732470654427933982238438055022007380659407270787340714405747023959469996013000964117662613710738994403176072912863087050278802622025720118851883959621243269228458337694576283935772576525371545576092402669894454653196178441716785365958968795068193138545423150923365988947817307411595246127069917666788874400270252997393376550474237620613054013570368771340618366941973847808928381890867751390951695675594093528919771145987681884875774128603797133341447491365216036205618379128741111323840447376964300974509600894476502375323680723114861827196233654402193545027255782219459468585015013572975012408219981024462594269456843379743874264596707588044307613207323377446971503273130297613099989561927617707428675196632895209347112383433297958081741018109763446071146105408057601033812840367322989920212959115014516860891568686870909835498723186323839982437197975756767416877808003731129547248314039517762145157630566313523333659785329809088640393860258407266153421647548101819201612062561056834152742575225596239273609237775542155598918008861073457175090637996764482065838755535704565273487647374845720533528049123884679283470651071624332618100361467077464947215139427526130318760183157007623796848109768468630134308120885986701345712455974338633435033504208039884782619745754666503473802508850444635322903916097665312392609415970506082150588444135951511769377953762811077372113517196909574222040534722618852795163104888591705959952754058513627904367283542322468911459416457596381912075410616516847014431799899613144785938754375772912875631437306961387943277968101921272377975265416082393399358652384682958181460623098288639671012509228967042947491042364351681279539671877886189528124446244501727483808839043057625404700620020829690474860524730159975343091483170600443776228033620218215706068847731204803322035629854315856165414261555964868166360406861289896)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [92450684013351281643338892889523291097528296970776,3763491271455589190032745699866,27009294301716199447074,27009078087144321030699,48213070411175353381164875910373229983473898253275512060156474,32322497081878637582907,20284737199339529108391023922518590,691536856232068149970167837660586129234496,3060342538362460707106332809794,113023687237,101210692166,3179184781248341435960600042055,3441161381789243990,26505415691518693223165538146328061725929377199148033113176704052610898880,115168156609,3367303305168825683815955045315,36896965337597373914052,309522350535433726526888901,30507289554499599320766981722610632,3050435380791761079496077876170,3873559716936424396,560802744474574,4486097646648433615,4486097646648499152,99600735185,3377247933536326666019334069202,664309614093431898200200762558128249773011,2505892906980521346705449622485,37339470982985224526807,4110115690790947402684741458905,305885979562621037255629789,3525793483219680904748104555486,3367337156862716405091914095583,3525928884092087371734522665952,3525934945249684307706268228577,30507289556917450959996240072023011,2535609513438380739717872163812,102286269413,301050571450086497807178726,302266581756288516842920935,302266581756145547311455209,302259202175839138057362411,4269924863460908012,30507289556926305397151620656798702,4630256836665089007,37339470982993548123129,4558164054496123898,556420263910395,25962742190879372964783418978081788,30505982130228837687531035611110397,538817878301694,116241898495]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20214342084600664635281885368289451308728197290471066273821321922854232975966352191199811267616547454350154463448682484389083357643283434344623738248782057312574471580436252162400045200989218261731478033881002418549892850442571709392397645157467062718111227488358945525237024568032242065043037063770988459465282984520069332971409359648263132606297880315676697851293489795471235519890367605270050815381977679213526652866436007519752796415946438072790900904791534834165647447396889429780531946103906242091020064857349943862486123724346562318787666997276788047761761571136270358114727979858050865317364627004576292095095733422051839129318302305122133208848972125603601612415202318302473435873158607449149172550094472533521569612552941121575298877878957168793773729920552470558838657420684014203626895111186339817510252383167230171385730171269783435004440782955280584805394196116892682342225796015668646702710881738406696189498376565762343306035892053928395807145238035837582055951225991522501161519789284011036233626896376809376125834730225612569369681563360689919392572678357510514122306435608231230193381617520986615328513257217158656725778102318260843245775625442610201123647741915566628162590675100702842619626891307979538456852761699381140653060342349847484161609407785142702875062720943307787298610634609438542550174389722093859545228685574830359474650518440704826396430814398427330272212559349314983992574270389335769302463909566380569347610111262255301053154449333167368167627717633741386585783496857102076274156362228876213827858953326633947411241318187774059591344494152896843004097478738753719681138567684855455552197859982961909714846851905047072450868282170443564548720759640564533844766449069677441765642544300761093082276676519816449789133311417409227972817280372730977288425141885193208764216350559139043770226390955166327384154255365359826624298999735123974911090950782471080039797322306041878624454508171946341246352180268441255569618378341840100026409358646870939908549236525752278252004411380347359721854547908747409592196081713852918451875737619599844463403066829620633856503282515824590393109957228189901578479625097162783922687117101204150448296033071705286706529436933723143114802881479132890957091613665012743375291003516807025486793649003764920380583669578368983284559560832933451585157879946373530355316683574077371842499750477883849640062432203151354933237483202756261611934780177971845952619181106859297100582660199005710629002813494748565954616404501610472698892713268878291228735100347521456241063517222088606773532301409070281858159857590017538730365570429162801059197339717057272176425868370393918841464890589089855454168299683142465201339246668914844132521957829108938884025199548030950079343886398320387080124649975762364221955554291541425163451894290896991646113720470807008182671444857700131576967256545135958363000468524426061661909199458430865240012692401398305585198188442333320184215709032317)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1125518863953649527792207782608148443378821927966350339,115169991702,3369075193469049879,1862074615858022669599455452184,309521907741522755330186277,2535534551182082530048075471931,3260977809441561660,301050571450086498612485193,4558164037853322363,525612465724540,14929646220678252659882457786391681,4120175154270810457555168402563,525617834433668,4558128831200369798,372358007887384040822152344,36306561434251078343836,114096774301,116242881737,613539837320395,91547016453,36749283292020107582726,36749283289817326230791,3235524376406090481343449480752937222403488427630375099852629307727172,309513495017344054816709961,1399409255779554689429230941960204286827855,3477168186423909740,170156843362579415745483772752447839601,3098610698277526898,24341397401552581287024190825045387,2535534551182082530048612277647,228896806798896728275976846310120810009294081396134538988579731724282523688399,225988962712649822295285877308207537617,4583658308138109691210860256113065213288438414362816505769462877003224,302264220284761710151933401,20642961848524468951934603436072309469499499765606785209925891245456580447818289126887,2535602256783815497629397982697,90987086051520556532099103195896055358017074273777,23124452805992144227799110521593334,4060585991253355815747913457143,556420263910904,112484326905,92449836122182584907418568093027265896391331159546,11285467549477858724538804175555265032232508927]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 251123356418289658579309187079780059829842923369200444968072362713934038716440404020771381663363316767232806571643641496914296166867515743071801730524342330289174117839440573196145534454687402271006738078260803075771140873084876285305333665161843364981577229440821958979642175124443362825274445986975455605211894553998515071570131697656846345660392487347875624996563406033382881805423247063944733215764902906895090730062510251379218311306340952585442632768883406356846331101132287562371075047669038038301460935449867045470823450375773132919161824654674460802257658940174014068303029615966281675108794770695740918321023013213444376155283284653797844366129079963366124464501310552880632263000385939715586505524906971113446082381655623269853671769057597757040701435028661869804195506846818435698177345034275763724462555916702929792239339670348718378089192689237945047549069908403826734914615643774959247229285860345661271174409622837239126253831633632192102990305599750806014979197960199193337790851103304553741854720045073317074222503785912594449173848758966778063834671964856206406147155235922339359388924836644132689640266685556206814928931442168472541443378038553117516191330984459360614936173388951661794392998546606589863490446290708527666426374258349415657303595659324079465589576816124444165575506151943725801800879661446876729735176019184827817973763302781585156543480039806223418470056042432725573100271586157732200106686576837762686996809034309301578576532780338173878579832988594585920750213340223886156895764209911938280079742832229418604646024952997883979904268004058149944825476720367003177156480266909680011136964608215279612730025745057892206348818692064424338292237858076067519833683079263029259137980908316996145929655661190689642571912049105454871012832662066619996513822886320264784981040502809311024806776715206939209755691814089850138593671402463646820412801938216366031300510861247052764937335293759084583900375349945276219438306253911046058758149342567609302458528572642589900918435661976118065938365601477725266219681788391513890378733908367567692199239817332584767837190896285193470329837881149885357952945533402736750727906258046542444842603075220941309951523665680635557083385311405226491643880621741480515708845363867214812327470658167558989094122152791314102360840840574404523455012733615449646857394741386541718258581558944192651968891090135171053401199392670791116913489153114952358816389793507723443813451175584805762107954472803016129458729614589905893867924410490403168825519497618954378198572851706549013732774683684625464172478312477373059351925909683076709158502618520026302486370285911093719199140235011936473532278548355560144377095889128840485580139548617299398874528421382264720348294772155462956498101679530069073670919500085411718114025459033448023689552121425621798833981834570637588128367907697462969196655339024963529428795420045839767360359018004361750326868940845034)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [231612119494076378844029899738313065382221001641874000817550266650501189082639,249904681062567996982391918669844487696,3260942620773981722,170161711735095510561006684581408710175,15361071409026122275999131041632383291257108503459440137761284350573418383917032283728,848835325664849,103778035609664949464435867131539497991435289239176,1241427178514370065958946716100742913597180,6277859094677916953152386086543173542620649591947741765386,3477185772706832142,2297839181240643429174569279247,20771693258129254581605861172223762,309522349868650262688505619,309522347941096425349848852,5841868804310112801934568667258648,870825558220569,309516889416123898327113503,566721044102005617081825540126767323213436203109780343008371997494667454086397152117371694647864289566719]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8762744112048263195634906157768248749254370840544220572440749714270429234443547169543780125237601828046830199957644455094766692654411137587660937042236968798029092506143534258413133785135072747094750474228731144347186229824451678141228555038318729946333941634064166313467732808843128842818122516572168205102802680157363557226921809204099640114916916339910697325451715261878459414205558319927014541940331459584279065102652991853667288154140828967979049807772934213577777503312174770244143366522376358702333474341525527183947591470133881090892511892565113041571505704265976657699006831291627786953169818478003883048022310903439798202814703343373900857027594253346394184078204426923104791601257839220455546912536606051203114703551666349554546614040953869954702421830273743320003159224012505167144114097543546373904475555723317372622159579692853207383360385522363367866993941810801827479897959857915090933023356005790308503549688119548096546402879544936711701175243619598852715841647697354725519976140762681236325699858193350384536027074284787918998804523954343064225391862210620709901765700497897995622772625163433502914534559130548998261597233278283752125777981076010806615979875574643588643722759675224210632112158302995215246696396194999874929564624901263510058818067622952062268221055496005860749333898706199221259386761805053390547461626552359858384418498034951505091375813810236929514175237647171995800364625515277950421267301747648016950082251990112085454469802799331273883872750535200550285159941808807950579960050426895269367515216343276630224344648887738256198883879351536788840868140057129792372050307071057159690076593948971370918228168824806161212593722700515379563453134129078878351555939021434532297511860199598201830536516635745399137423513323398401560804942187126309483814393949663551782869795526102302701508030609139090880925750561276475733969526801903372820136870498459384211098598323085742367272447230956184363662271287663051437204211475374396320493998428122076946245836804859812658967444158473885799439680524970690054916487049620348986928557763355036902787562818371262536281990866102791905023710606204076820495202584531761087259792250911562320960659778585798234164151215974737626659435871214764016038128165783433659679963141941882269153215607580953062231176556732539180207829538793757702172975791531107254663559547994914043412526154668183013847652713783906131897812739361242416414182683516058693561656855470087413999793778624773361878613208976902230287003817688211586108794798548100467694202564304599263268300389755545358793530331883976518021639893344815815728999251695815143075803279794303681196865842774674254944052062778499603970535775198750961382545949176068925382092792598481996299773430381548084478303881528895795295781309614444817385055645182007217826890614735462499876817608281884847416960713)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1778751056525423705762928216132241952980128339915101298316123028221102675468656883,556420262863092,3050362845242548135563302150389,36749229174024230871287,170811071498944606255964545090828509437,309522350535433719812595976,20771713134087214172995318522618125,36306507316255201632528,302264220284781501361004817,297423793991242611088367899,133602343222582960454150847144895619360,398071260979490,769333376871172919099932834256643205613259185871102257,8010782595355142341115915937669080713120153511919431059381494950389054972398844109937475145867714,1897366484220541590910779420907655235958551008799515986589975853496569154551292396,170820401437080100964848232968076534253,28383391779887784813166517568037511459943856263413194462535584876910584319]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 89210855458119227827022560776085331053572923905126626603994206080024366789213199748180623640942127345111339529187906575465721160269602565092284271684418939305945276928415145777146923105696251067655695641188137923771652387382951524684999776503859836008249390105612123453123868739396444374757579467744492473342473855747354742114712344254012740444664649713414932849805963338069082864199867607234670362639181312404979356733623722735843568698765476344960392045299836997385228300246985026520525458787774472810009144552253031787213662007463556864435361637602935749620733954621970222413512801166589843171810068998930166746508522939730500390515111266136850594288573277241169074961808241663383993603037426480693755701825264542117503966938875389126612816238462648574976067582063257409062567346255961145788979367417263655262793809871558266172366242412026993351012647610539852869305172833231746333319679690140307654164921273498497387340096327997354384476402746990893531916993831177928220105616232235755956157618229897269424906613876905123840678442174641548950334099142829125512723366034397868055155749890346603281330371995408586646090016527812864707455647799550620948656261251468701461194728930916736584814945475438106494472974034005848949464812491785934682709644031394461270284422536934338406858654520351999886192867874871186752404615019701742805643618012915251185502879846064227542229020627648364845964114554348021714089165787764101320830410466529658367346033087311917962103653273130191297519332192418803825941498769648216302484564955498777312892468789509839194341836640019400630272179889163104944711004971525293284482300323982053102710227443909426540599103597431643941049930040834446501133107722967107406392502018124903229378145582932417880587389953307435509138459784997049588231210583177130019150903256708764911601025859800605544967870108515316276322953263706415612679500778022065640732628033014017481913268062007670533192535244360880691662427129316561375061195330075367534585220610829303111442317080824631004576741251844844830057216156743137055300724584817521225526372382413118289874547793244220380709778007399841741787469585169108623042872462104340230441983377640111923826850660836390152024520117546530232271313621368584235934769943339076511063683888085594374033694925455234820503946281497360169597919045559328509094611837132459621098889846708402978312079264058940344831543001619018154637405640638223122469413307223352517424357133413468804757073212819057033495682876016465455150576496239675992668783313723845629343050591075234874086198604154821042124569731484035580496971145919628773828429672963400326646861451855985316598744424364067388252500074641328161698169874557602206028971621989564915385575999749973506451686501744796503871815322735404323679090235661377719034766799662963267704394934819031618115912001010653627543928150763074181421040495357595778437504569085)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [383167002414207952024024022901933364040995227887247899,114094940728,159526508356994045400683799321101345360,3367343199720872966578720350810,15879981803174877145328848730622668100157973085,27586543299884011492598830340907686,4558058453864948459,25151356648453666738968737533436652,309521760131561170316043001,19473411068359431344913098601669418,110874043179,86177981228,295012731618481804732933026,112484983715,3733781910583041524623105074084,696978715322273208258412699375977610355621,295012731618629172310713254,11285532914929246585205200677338259655547855790,276875449492844469414929351,4060590826956706340654743364552,8444801630109631943670546482073042488941009398234581515481782660220004818461296813691647606039551]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2722494748379300746028583776800885143713791474039299647736228728023841787103049762653535480249151144411613803185844779827929164730323539438009056437768158626931676667141834266041051214038861383526888324587630678951810207915205846022686925590398835895506281146216473661359250958129389442761107718571463217958090770704719948610769755245027034593487258504623473916535536675739474111452143571687599702981440256956300935155655199613784377980390790148222076319682467726572700698334903765502218962124717914665844312519098790331331468548025859486353300314326174663787277383090463745702859171728282592157557191924009088078224126946499244358648686959427095824693117458979964632165104199199554744315476503838490625684192041728479196539179501112510287098714411220971906731022526933812063318473222513000678200577361804764291663481477093795231665895798993852403459187071339114794251166672632518819697074945356847047810301041851060786363719825160621941963135320429388157459552497220204261723655323419673208507693624918646118425964023583589795052980325829967485973150987369122866992966106404525650638303351013735525260978822522007408367744347005854116250791727847842838196668588026414596029990859576577141273182708179049154294546147253147978271753076959846543143502959736395510727330825750453326109755222783903994654449193355553011784580650977922671153855927370217874648789111521876985371395866128730604261683675040629928434562731559584235310595113988918024146115515953085196088264875356564417093993031272352238783356450269631650148281622965817975683900004483351599343562088242031032079498050920240471990693719660237981877574796026801202606022603601876633346696336291801975991917026712597578597451223104997154564958104613278694454452386916195870164562337829081678155129949361049352798612228150437468378594328522204356254254637333639378606995583610044645205152986366034512617683068476899687938698537889350137750806675763337332297454758304955309732759978258817723645785896118833300002822885084864216773722746250490182543057391027316208235397502062322679154784622419814327954152245260529142862631139289661101251849788144833707482123778342718665659452158536677994580357387736695007480223108334778312123555486122887264423784726315558619785400065676656547602284452070834484086424105432156710029225332939703470115647098757318447237908002530003415230753284625865183351944308062612777703192440044392688492080265406201101307379986291010254288739887183638262375600029840966186622153763496904814522266049408709650287868369362423783813618939216075312618815423352228751238648421577897296169437233309756901534190436488506404742206510930657058685151303491140066882729699920798711519537948757895630583240795498330710239862512415847529461044232036393541333140873276205903465442503269158568316460872884541050443790434296738977376990741137874655118936874853060729497793991899779644112504920)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [279289906678977981116523535,4486097662754628624,308312833230977064569086993,308312833230972658197931026,2525698729828128015974826484755,302266581756268709793834057,302266286428096384206185546,93547211899800231961187169478857418157346771313763,36305462417371856413970,217132697329763635957388698258330316525894572581124888875106329239047018554672,508510929087963616202719597086617501341818918928500273802388055376,2416681425749801515345052083549,2069045076066631457016824010853710035854694,3773381488715285452732582471018,2069087616879955783038728306013241714058606,103778035282952666284568485669813515413290190513522,398071261111667,123848421911896915714346560812938717469015686131029765937127595325592513567230416371492230,15118171068687979756779723934092988899602308131345432532182436609211833386343852058027,547623098328493,225983445263407498683773650202392143293,46773628223384839725490372703166203743443511190975,420058275718592,420058275816897,90985301768647535284892867667563469383886619420122,85080733776917884225861687108801275366,6824839346996918887224108538233870501215086056,47379316595971611094961470301338975354571479760337604859591084772902446591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1983858282299556197017671228544407355567713746334937539117987574605806469334464051587468525114935879611494763575118541112139437834483703342227441770318076882388974055604301017271694462196528404242821747693194718945217742460743905159620698838322959424694728894135991402613574899067192415252963768982878014062885808193301781297393384382635241601862367199838478216946442591582337753889881686709877423084184224383955942085990801944587444829726635618470036318304486497899894014802226934433566676321044289626741247850493448967522122841888341989101218917357767838481617137503581697237724191464199042028796861257934457726512840740732480739509172199083544675053626399980150949339385721997087705727633214780974363865186736965283534283842970381483554644040621808333564446735091034286347662158334026816517353697546683369976909854520026893604578176600804450914307951045575809191940155490164221337476076633276909261085200754305740919601916306758127520874490805066539994941558293572922040755629847072151710159001024702301283163015761172461449188292131166530510900100946981739631910146679107330097253762619001835284855390100238943824443928603742104695834327641388816132870191329345726115237102482542066511913396087008250715584051119301439153099562943473627218929332225043174099543580738160812625434572319573213348269306500183955932908024952176594125405170071713230794144374142082112249276479420467988295750960573539064046858433265706580653013263992235883200408776476269172495683926642796652216537012747217445263563859606756583665316647700825971225732968930526904846788567616324036983819450018315874301955960982721625483797426674457145436520595276584293368713736490941254272354881705937789654424721333063700477948264719634245408806256281471073291761122594212997778130517726476694495500002031568670051186319672715699366216301871730480154795351754347014530278601608744439293635111996183159307151491774699825612843783671839228421850301109279873423352425468497718489652838415503362960628271839308834355395164520560399685961674817821747418294088956611726650653812112984015560517287755500657144241813812350681010860715224310780342691390528612769288984891664061780928201728034058567409242497297256365821560889738967070658654220491637594573254457809339669337796768430886457309507510973772495720231751022100430937052873871285168643846403165884520445874824288790935356848075524484585158062092219036495186047225797093754254558626751657874999378452930468031499965114321057374116492693460332083468321390352662277821982286410137004107406772754892415574983857314941771660841179756138071712827559190768625729568414041580021086965970862872339858188716875217819202731093155834252095785239226232974138701975785634382449429986309248510414489852893897274045619725360573787581744069578241867956157701440979829831553722166195870566797780395461061298555157167574111523391372925779057023813055760)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [217132697329763635153919676128835178754913526410543587614004832347650600904338,10385792149421420763507960182351511,3098698659208013474,4107661106390148771,424462761404091,4558164052885710531,162184964378319173952458463128876820166,2505867513192053008590448142029,305894539626554149828208336,19797969280833650696543419292231401,2337458098938941842639884265194,2535609513881102505116381751026,309522350427380325113800436,112547045106935424120458296917049198315962108618518,3060334074553449714211733907223,80427868042682279378929997840485328667,2193794235318894378289658209362915521500140265449455637842088622459687026226538273,57997752392816078759715,3621327334833530661,25477212286176588612781986572216105,116242753322,309522350427345136446744364,29045579300823467150449069700458285,1393955435828610857809000506719036569823022,79795893108940175497635634,15057462663086637662696110573849109958694485102728259456063782124170165728415047788464,295011993694757048844167090,538822172092339,8113419456593764877274853830436790,28042438110221288941496,264782796933714012695504825,28485141940380487198653,295012731618618168333969342,58588048203174784411584,229723652998956975299307458,2535609512847130060672430942151,862029465200584,231611788169811813699784767002778099714552104673724468984192850630195165145075,41965907273904429211527835720305261247245680445169653825769507336424957951]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6625212456402119392897948289929923064890569121587606035753478975548449172495316791099720830944181771839798828236412823265651189288326128198804539497385444076899871622924734886400241269254624746697232431534827552861295878735262081816768099770254751268599743095976848931908680140589723823920294796361360394456421752828282059667748171472001239244789357322279559683817320430340316357865762049754128471818906635489214343453521537481571586016717965048402672196094695884049886029762219631547388692163915379848258920027364363320994653746027424449497515435837298397636872380873362667815467781928801049078606779922729124710976320417426692826662068579311970781204519345442362259220757794684986995811608682966214311428450703819229434883744506510581727353747671772813112854219851183598979545967319717089401366888781815817499380592479835304441170689171483141581929390049904828155687051401284412956785582262614593874062173719857664727849731536385374344206322748950229813050996595755909968911145347785131485598980600355195208483555701790985246529001580628856697049734146051935773617171520131888494692749790596978866484969335612749750524062055517503793822106745736685556514308044051669093794901593665588608282262247175643195248285260603536977388810523305128253075848034847672710344346949233026293772055321940717512172719097227146320881495518017032898026204484158367455459919571304670737198209022994435731202232847624576128164713107549330654018806929132052977208974945588159167692708924856020019569794281858950907036454654649242027369878322808531169546295453880186906915948140286626616541782700508428604152635544438556458924117816248930948540935661682272648086918150786790626497853641888199567064245079438150664593928443028873341613775924611492739732006275351362664233063064244325281977062112840437070638385881656936399175789723572510804884533469946406524847706094564096573627175744822651631909679285703259074782964092144257631979237840165131782965803357997822550420604838713509130322048015826059977489550657576304723789870988927735727712071670250648058745470522652246640197747495306752775517440658124233386924025677627670940259773918876525634988468681989668124930743492183437295157350339881236893204392759268636658308666489982354148882596229468162804055672333070415139491579645122434016003080430626239477200949256607034411584131299601491403336178763966932137198646588073470378662939660733026406791731388964709699143476463542282259734153221666485551358611452579420804357839279937962506826441022938145860016730317631071626667455014954802620834050751235807913369913282831976304896963436191061444754439914747735256794701217804044464599394403158917470373442718261351592841620805248908391756584650940366559427428341076216589011327423803447450745440137153706669719642282433691722666348428961471377669491513720035441057579608041022993471700308799247930643824545082135679270260159155050844796970534513089679803049752881665471833309789)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [227293698547961409457301537,24989840239634091834669517110913061,2535609505025602478228135159871,3723869935315031414004725884993,1838069172740068074057374098786066909671946397626869657850120259847834238678509785,282916241343917505790716122,3733767402735228284338795325659,420060960073948,4558164052885711069,264782796933714012693473502,3369068582705440992,10054110690214818373734791190787273183625717249017768388843,1393964741722655566853817956724445484689644,101210368238,696978715322273226391857163640258417699057,20771406056040140319321290149996788,3723878398533908723922275444981,1393964742534417457558871813326037928651002,83493169404,20771406056040140319319091126741248,2416732202847744537838707058946,4090355797825615492788354885892,295012731618618159744035077,111409932550,389273023883527,2535534551182082501458357332232,4161697735454435593,309522350535418326652201227,1838069172740068074059583810284315180504697888516633234382785903829365933644425505,112486951202,2416744297419774144177620953417,3733781919438559667069225150795,696981374102832885620882680437318565538127,9318494858147334511624454126117834329485202790452313074048,204716771243065565530794877637966473603,1882540576320125069396641389100398851121066434493894570262953017890918041754773934,37634835091749662828977,115708176818,3369068596664084916,2525699947904505646831986747836,9220199642193337467432902521703137416487958346230148147652,297430878405752606573144517,658865096222726593342039800743729032374728,2535609512847130051867207084491,1838069172740553358041127875152546657852240421079376351063481115390336616285055473,31436801094388406168050,28485069869609223137779,3477185776999672308,3733767402735228284338795850229,309522645611279106643569143,763321485470502833529581662432606739320320873575229951]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 200573929590005370542854734023011425194745324154125499639037344255151428661063167961618862945442461841998604255947286597235746643186454833619528152970124563859909563850749255147733751408888745166855241487912663626635683435036485629320527592966686823906468650961278701685886168372106824461635200972827239564991285610610990065476111485857041124388192724587495596800468325972565667569525499645455662605684606885201169846076529691021241170228715199062415568175181977079307558795612594560035805281168541570102412035035348343713384707158381462635516561229269982749942306716752835524428553227492780594734084971375851619208228183338423725214030712762479756973589091221641895109423293500261284408444796502734817614438810717538589101485520028095773797578078160508315767969874972118438278456360857534375718379183766230110094980622749031994958871412684153829056342573779003367549443955844045821740152599377178109015379914623418697723384978477212105558685208979458502318404949797207600127999874357607107466831091598608782646513540362243089916780941573093997626342288140099911999122613517620626919164419603073128810144201542085518842777914441081748346201488419684739881930235001598049499215706460276251534189371053950376303085830154363199324406581450954366136762996353646888448951137651840304618664274214538636223663158697902965903511321246782044533685130615171686599024608598474593623632229842905445594809512092030021810754713483964414168758377963470477789555244207673468892011149919725149673194598517788401388393738129358657968616921367380169971139741686995660702249572661095062070656139332014530789822852458653743457234475069285377485761820111858619748388947311842591768193619609346367974416753353830449567296422165131356372884551942701499427460394622167799264424887681055571110219063881428688970384425639628918155850965746796715881832173076037203313572098126224730065848288020480704015584293794577325783649279512474702682546248242667595477578849623403227236674102035880173545643666832032853773377445954999794512128718478489007553945281495892976878975592505049491881871926294120801759138518826012997296085041642400828917843326262117300081640393748194327420822907504293430187895371625263210803514005220755081414878067524813075356261703607564972850944497841959633654919125462534150659647286034992081733954456831629170942177512953626474841906291939147931051936270402995957767400742055758356143706076201081061944701988986406468553776602608144379164757805881891660226444168848758995556271560578321253204383722880358520937538437696930255438837362863863849738104215769185651331895773063060499784391870296160301849106810366172821832951467109862671610192167694399944161948106707495256727074715105178402503997319783038462235309826945790691582654427284007918776444836891973774241885404470451852380965789093569708342306471322277926300043185377936161438883793438186251043393330121642943449687720288976862623725691435281797758978789347277)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [224373678312996591071456799168221058309563769241561237530532258282206327974431,83086567294393786450803829394547681829,525611391986214,309522645611279106643831337,309522645737445869861218861,295005647204097173703240238,2535607095438122463237994523191,309513052259448690256652987,757359291949905724411261166219728224592439651837356740,280497946928769688545798853,1030863554759534223588780871610232309557811205984760209267355510779502573134690171195929570008,28042438072833595484898,27451980106500565478116,35126762484450406378214,280497946928769681029606121,393668919438058,309522645683396065987635948,757342849922610499171066440953840695638139480185973492,4558137662458637045,80425920792703791749186790071731006202,2756530658900355837,2535607094700252676099551636227,921985396192463806251533267818976231068437240087489303,6277865082452622803103947752397358249668640118053339376426,37340191385194177604395,11419370059877689411143608228974113613646113583,421299992220602992512157717303072664634399343217544642624266775350,20771663547568311732479262788135753,112484789080,309513494981306463583972259,83492645796,642511599809138600658772494793726065519526,327633950487478956175993767,123317222723173012349070248,4090360634119189770460926127018,1875122641627953664121149676863349013671905337650339550213396341146631864484539350,4697651886591768461396045144172306734996505063139975349418455125953213408633757446812623497497996789401168895]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 18229435539898114508598611093955940644117397138719522360871631388106064580390776571326027902190277113967107362268849400724263777201991251852540208664852058062426024942404597867344560423401112035344594263020924035239990939671166400145257362514294373276990090587467905840692331962867989576985831744784258947568405882325102431883004968495451129278967397704585449763512918480322772379922963973216645929851050775155246666004478529224036627293373971879808562223520679933668550735424858241312005921685598500340531502961299692043647689599291939402146642780986221261276713815748906058128273469731677888380088691771143569454965921809555933881543122243119507050206512864225498959439025704693346907194526709707568403402045730214334033496808321091512203703143573434344900429651477214738982821253433546444491956521507260183459103973253381675310001676684734480100562720303397119708724125880296125246876109688440763477676125923583444024995697546057914416967622689600331531224033288312559609569045689846293178368338236923672291498817009275043885072734905511891759801768429263733105971807433034234017421167764105305273804641158849140831684988310711767957851809882829370073373536917373925178659122914267893140585507840154962456002632609873588631065840425582295136409265481590895168470155529618300970297660995707474203372082497695495311674201405246690718055041305760622414297187195942118158725859425594293415204231852119193468881688225833523850807843609328293588619929897639257094544588404404043566040571056366797813943763138680392758758986194154861570016504292158227594264861629134425438949703347426793939644159779980978340279581541063890970488387834164468392604937363368584792350807163349333826508925805197738860743100005640868895079008369300168275777929096425933198187486479248668831996639576083695936346239647438822239146349952805541823924340429871187188721185089720173719010945333425658222909972730710512643280826937526392079569004026628959174088659936779957662569747387718294690791142366933932783648545751573726050358966377703937122063282848685421509197041765054217703854167437943028593307355753080104434157614668882125663484964908447482534437035796882463010256616698490528528012775261353740624214942304253486430855734040945871904022212906741971564375392327961951234235858894281152042951486573935703221658743442898167935356428766545388007702512949961402709714846777067129619293403000886924339067543640454622093646868675915253520950907822352738241542805484523469513661387901327685728644133044820439304616143262398165381773823346821095281432044699247242127971105597148218749756524442056481603611363467573319655280115418977913708402827326335716028007296425845200536612242945654293108592899048908011105593220749257804551775517847309601114591739232959184793876517716584621474354001024407332701733007496698260975358842859168289537847727412123475593600390431415827224322230227584868807438409520480382448926250342801254189)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [30019174585553181871258062949002249,93547390294838889475476933378521460007289694825494,3367459260879326734260854467607,20771693258129254581605860367641727,3724005335744968292979558853765,1875122641627953672349476545489725065940065574822073516552010218307071451086105779,309522645683396070820261045,297430878405752597983210678,2436553755013400604274502839480,228896806839349812514788748975121279509981365492371293561667162792374746131644,3332778084201671871,309513495017344050518043844,29045609021056702000208238735568074,5397422868256738511929983410149545717218880773,766340952314003715326676479235416849947726372592790797,3050387024349290319090062863641,309513052259431098070609178,642510937061181814068339217625901857287455,83493563680,642530209001119204771914347996292895092002,4485992062123257147,24339961183164980600140794237693244,170159115022168004117679893565305269650,4152248147607271204684199030585967465582270191989934201681154067574168,3525793483219680904741930708377,1875131692633852561332322838138938848042960637089244098549522145479599610615737801,4485992089235238346,27747505066844438047993996780547532,112487017933,11285538359447847526541731522840334109850774990,11285538359447847526541736097686973556850994639,696978715322273208257969869420820796485073,2525631028801529933625656946132,490412184972559835608677743082684302259260948922029015662720527836,1507541412567104506829081501810086638590415855579461214146729274856976809166135432646700379647]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 205761398062561742896706399630165768851250003738130626588729742099711577452637656277114445915912453455154763045746684540429846839960765668043455928738931085127241169415682988542872914720576011128883261082643452323420168918347110844789067576579424498571293409109253476290002476881375708484264156732864376234635539581235826827149963831193886832377784022712906046445147105611065436396620958046764406183957436111938264021635595192825048014948929112948232874637308746773443615903352695473248526772896958504763431462410974455719545268437857304373465725118587377276280674123145089949582076499999108016356990430674542160707553034943673967052691342822862182292512479003874114166444296684009257224581482442034275594593756282403487381358185018002476330223159334229596372447983938634252177337562160730542078490323391956746680502434708307048700495860563825151148040969580568710423491847135432032646345195059389606757512983705848622894871645173800561086314661977911839163769556472011362264082920578220513364631766769783808366264331712718760515558688318801501469610866782371692488363288332168726231654680405144093122318893794950107324707488608438797269737854171070247667416847365319249615101193291837269826709730702341554817859295361790446449193702154942051745804879314084491332119032811062593766183028146726182601360486083878959323140025601552747250287511313302851128565132815786017777511966554298405304342800076468953352492692455887432495397800212694562854382078335249831440100962743996546766860577906378371097186537654971521235837164011771889517462139622474598324479418449095081444281234300273611869293611091356841350963891848469902096915973785963610589760198359417744107372884428733296415128100714898006260088805332606304045611680104657004149352830128286996729154984035132812967247119160921154135645002207400484224625203548954765850259549853400678151147106010328700355762817897951268792804638749676064847452803441142942179952259334324657023207440271695642870627209846168276987590793838092597220681760617012864629773176192831675723025827888997770351183346681640172544653613632926007984092146885037923003437838963376924464194849725328393530267329834148993813191211654732808709498465048682177854616791185428409896208198594089924959012386479457800692488030256848339878051199770610807332112429628167551356671266974491179823924912476522127740103150801028677686595487138964479206712999105278467036364546742366932015421017146970206771389509996968441629442187278387123701856566836782767796151918582664942905185325966170048181207050616663597488179833109149811157524714625348986342137048713655658812654169151686281941170201184762477225579963348996556129677314043453161984762199968366330607389374276811647119590947653661829279134175983846547658585458109964713783588342459393279634405789329122686714413951241541494173396312473079982718735229017436477721186815869046418025585758395193314259697391067850007424856)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [5527208694936770469071560785223541972266471511662215012645899076382287,112651423108920466879474833340115744936310809390563448710523917564521003748561171694114052624098274942,3763492480381408776064148614784,36896965337597374443138,25962752021863695313050303571734148,30019174585550968207919423057211014,696976717179873870962226688604103273819784,30019174585551263409874401182166665,309521907741557939702279818,279289906697023172663094923,19960188889175517412317796097076878,114634501775,110339469001,102285618894,2436545286334863663240039083787,166173459780891847896168860593630818061,93181881091957907836548401858182792016517165887256,551983294263066,25151356629111296455087628258946845,745383382024293598995964759519422483211782113612181283,308312390509119294735068969,30830500685095894941917244101144362,552013627993899,680645826161777085219151454516237824864050,1355849119612852022355237524022799100718906,1029098958303061319685361187292229808566082,3945494161643089731,409778847843355559062101669877409330260431462954065911599481139035,170826406882496293483929235733528129437,499230627409822,3945617310974357422,68086390003233495258163491701964548693975648379693131644375836275163534639812256852364330087983525887]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2929699577007192452686485556899450405520972278268981098911030713385317989853366287102630728734266252760528205724629085982665572154701582343984602926932656991388475754549181071177620594734028680124602916651403093249860829454693766182714400447986477171231861421725914635631992939748844596617179943032298480854230568049283828820250471771375417646592247718105702775150825093159517928517869931968397321040079974583967255278578572955692954278084682436641462023425488832384738577868945704587249654366705068921826650880469811816084303190663737833443458441417665609561514987497596588488511425693706305681190961732325810805939881167037423579421459312765632587814582580775512971482005634581916817924856786123818272512662754522672329071716127163949562751766025179093407179744140544177533288615581173166276243467821347442039136763778908026153728104343319569534209964161740799608979409392659024784498390634982158054841485265975917858117732913116829623638116814115080594969976651195796953075236946871401557179404591881867103564077152939144521859816335383616930031139238222235313970088305129949191897774153637069940455514235989726506630064189957895028669410513118565336326809044275258522567570249436309557714029156870110475085998812550328773943430301315469278016361003956755405664186878020517290559552872316956358097140082196364944026820696290398233376234623490744896507137511048988850333468696880103088107019398805685705718613520225023640828400022291422032174472656179394325242122884668982906271177924022430126174354551092526517716033949313432095532601743129440242978195702165837416506328724738243149640033446099627233624714138617362730569705081897476048592200938045501541752650811614231189628294933291113312689924375420333157103839790652592341835381224312606089720262217159799264014084997078952682388645329703701496465190325130382917084123782158191976673443325320069509969086852742582789858392347062025704958696932936832268553295952351628861694203900695929857894450127346127013297464524628462247864890831231464413446420231292151631139032669968115118930959805624925269907429731417377091568535396443229577521258432579783308630499444249618461337511872185679531459745009503331780375822656644408623783053110155248022905877522623202088071556816559079290737459270051249161746393715418380294066572401708763868291334909888658150806508195073986703452815848214654496084040633949097877564054155864417754829000179642837300252547494011201573915295053936102058226014516314710878133289933021545451262541779139892738721548065978955877596508955039022225101820696400039611552756916089843076140388178287246638997993070911675068129583784825206523133194108658862265194694097207400893175021434459034333945273667301825418964920973924772257395198508731973211605113995170658408660069759245315151153921562803280909221924059926885906246633618739848516043378240993245129195604822310976373821204696693630300357845968274382948130374571229988417)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [302259202175828147773616357,123848482620299797768811493163250418097867401878738148015740694835849472887506432215134507,20609404308220521720150790431387950,37635916100801136439612,499230627410237,15118171068687980188245841061205382785485480626007131785242827728366812903447032934812,628633566075210165462821740235907424727980269933561887413787111846,1778751056525895598630594904905676695904575891896519458526037269465360952881754539,2476175090564203125058901193133,30830530401702795198825279295762864,35340352123782553833303917266071673527973545229579071310195840069571228081,3783433712218764044866278076850,102809228866431670077740346560246163696671457133814677706331011355047166931708439887236094952016359866,3525799529029460675010841686460,27585315147302701476153288563503557,3801394362704343494,977878734784533628576482629770425218243277032567877428474262748897499311721498458911717372383,6228810254617955777239687126364391347258586794694396752353,38182550813333539080788832354034583683054059957924163422782159659556420361662636801195332213069708950494214271487]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 33793902672284580815631666300643126515342685177568445641225021606572478786583018921876862922720357341807372336089620125838493955414978952727682147593054688859857249712685958592170243364157077777697054633061031419183318382024114691924113469779246485770022288951249099179224704978439630255589052649128794822226707761663427598334106426465882988627803726350747709078171006928052998647910608579842360894053994214837450540091117629552194102711739187336108989466531097374926473389201020603662457239935947080798550969093019933890782068213321670504679534876561777556606926981275010436881137521121441182189547369036563140042853136611427135544192779192176658381347633520813601633267570538890433909140533296480595823051349787936456262880363580673470612847831523529585416348405762007920825713009049344234005326794434146931123780762302910462348253709939767386042954286604450806508983603321683360126216048151273503319349685651643256735077428570858529733909211507808484313616823613230381113048958943350252992947889686223232247625762514261589961917446835979945097938971057864570706576534201580914338750224621877161063665817073080598288227201366418881666438151073113761518972617385107122975878609208871296273330825389757366226969648309192216866078026121894296972618915099552114619661286994330058331154067603924858331010105050912947617780984038821202302759880790493481013180133303018795050792120524191355263361342338896373400293960256721953128441048930529710583366449334363915680485979666445071850513752983337928379745399709916053713094424420912304405257061125230526208581809051588861188155126403174230508971701789440695020075694465126353833286006932737719484756136350452750512346606339941034790173281602873209119456366317100223218139354050559604330892673026413377141975222583363904408690912927657413625627550090078336497767691773797084635702955534348716406608652175240238148941836868668772684367700631874865074347393238070925132400410503438691860787100086862681945199090765220566138999810382943921464652783407027296644253109751367156238387186273249243502735061125110203890681305176819942542167606480784107536760224195397748444535122428962070125741499292692937745712813599666009358666523021904988788127276489956543509228768832881990974894828045337163942068477724280551038285424685572282539986219024377350636989772316670769570884489064371591638507302137883573636459494618265640917330096401061876710280584364286487954653906483988014759293190696854312028533803021287306997550036390761469342422587908746762644393536737488587214786167154459286923137648560745310957057166559990456666752812861340740230656169639099470609479424828928278550194700274154679382681539384194807334793131887606108229931543238293109188473110468276734662389812914245673298384497900279032187502563895300020130323145422457857650183763134183529340840771518369450736540837235727333541355940417123649968)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [125837593440739344763857737583055201483335692001651567420207608740375540606077084376150536,228897248982504774273482031663794653156580093153363587212935421177681587122716,36679244980498760763566184775767536136220994027688481392864993537889295564261739461216247943686239055865015349845,25962752021863695295038100595454550,149815069396956313493182174110342238733750488347229,33264419554139962577996421474923107,691534197045384889801127628230666098848363,137386863591409895439919785066314285941860829508208,3723878398533872666537954620017,170161711636103830518822083472770478706,19148615211296058764698471191425653,37783490022612003598966,309522645683371896060457591,2535534551182082391479542329993,20771693282295668162101327223239326,1017766367496549187474143863100638575840092488301720436,2535607095585696356448942535546,28162535923120970414969276518570762337622701824961181830923249749295281023,170160656782407118145964350968360612738,20771663547568311732479262788465559,15543226268593067241875676128213924991981017503366070929923139785095275863936783528933,74327162406073346257146846427885886411689242627394501500122097,421299992220605985667734201697381427302760889669858200067844781055]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 55255266779776522902873848285894108868361667280278858857437969530544053543591374536472577927673963289596113751845850943832315706882040522700608789372048554024575615257513090902288620787645496393053714991123329727938585555961412052507681397732268619111283466178367904888647054482163633581261850546215031491878252113912592415426394436158044265573307564085900216135900309559978783878109287769331279714694784351635700460027357067482973429225399278899786634851488218032130856431637290491595250371565113615497541893230875009823661271885126092665953874701145277783514579322850198480247467393360485718967457469835280739422883933915019342606801512706048272399889746957106790984311139570616563160159848540332873785989826133008775047094956463473233154336782174140060657094493547045994124105355130289834176612988906701643917963422437336797593959026962868775597962301195542542076229235335074301942659624651287905997146818404479287291769826524622518794345535788896905059326221132581251458678136069463207276775787115350750834219351988296678919955716519936715449397843852917210446824346981970205246538642461824109881774856140145437542808448669572667041958381549793663245211527472398208702975938479938196858312752636355529958613848850711229565921160094510394549487405491047100653872348112945546567718511653678984002042466971973122307452280760268071783033355855546969615780385210209158975905872790526713076517298645001576800795034136130266603872584260400603933429455972598058544805560331539316034163370468773533963406523743289496980714435309181832813765987321186230677148150825665763141115659409254930483044633558552115002363124885042684262321163621598026086437286224219874597488676642816166185072143284655854108129281630954810371447999816684256095424304796584332948420166283034760100218388372795143303487574223850958482994495179975996749353276053117359567519747313319514125405210072357005516643529903738650926376979004051922891077763148141666974212102555131187985353778173656134250214079628415798204735798447575178518997477697521269512835995691827915234492880894761114538311186757412948152633086404888217391154674499446444710002547458222765627043297927732673065615057956798062776943548515775050381388170139620931784986413796703734704818237132613326196566513254902105463251382977960830712779439231561468413097518313770532551164900735485972898791734785146850518691013507437541629904632977810882401488246705482452579165318409869029639805603233921022366129918217252422449774067956915137497516010574663826478690456351199251857357571217336587706200134061819454658266354738658163411275404299690594500740135870293327259370254504013050735529215725372044196339347615360257744536820010494264721422605689543791495827983580227291695997312725605539189793651331412441486946626809912677296055286723530248016038044781419787899123712421103755466004068600067559602562101412644)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4486062439456846858,36749823435862002283690,309521760131561170314999002,25151445780136495340391726604137693,547623095973087,231612120100752521185214461792372763430023852250344690963295181102593172485438,123350734136005735732860465943235459783812965318961365407455650340733523702060851001210181,10385792154261699374935314304480683,370924477154327919152535599135873159076432002055764595608511177684379471132083,127330109599728723034868790316951222027314868907667511546147379778868193109693930025170406,980127543970987335345176926189369281066485,6204251373651913620202809848760647966410570724677503989247]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 140209916981785153521682203072468583610706088948055359639494240993296459764984819870420606897450810268238228597843774556351095555767642697154060198563278668975275857731809084278356802507806380070517372501118561367656338859697670613826532675170965507753026189284300527690885279369228979887393486246466474647554756854602218917236234339603298080139250646718510727053482930361932613015464710313188003773812190493972237392765228653776714724160948900777612830111024866575133933899956535435789855543608379523760415750129839839215243937693934997086554150957629676892055016637327314089394797358077947164211141727741826619165637099564804059458379852935249728608606476176340384892848483388983098119834919163790169828063959130215264296061064691279088848178726146086335495678345936878106564701560522571481027033002337140241731733498821114878816157499275279147556105300764022025479475484846308399302705527622573023551764613143059167436429700729127839646428641209839301888379386746306101265420264535779470392989659632335131773638414248578332229598944153483069507378859593155447581120347943222965817141376876717139268207581144363554456052924480100577029393315960566186040035236558709064526410309637780837836822404894061936274611488842425416804607154602524964044416343642210365674569568578232698410706553008973604816723802013240834419144695390422609826719778634696030015895621224483744084873325449560643948580188766822554763650384033748694981482427684910762931442411146455184139461085157550682766947478118613045940546035449277325139894472174611803699434041592928469305963758983331136909465828402141162120212575061578916994222003893517223674179963514706354504244570394037765248601130291894420835771372794826244851322298679118006490221822530412449604763196396051306274022770115205360080042245248634343813648360833669333891228652356366558473771765179385639299505311682547794205006892774338230873217476053530883348484792433091082344070446322629435492399370852467937924302867457994544006328520206665669943751181219567325502411173943278867859753602772610042956972311115058537989526521753834971218986722456368474495027475722080403361220372799620177967900561870014936605255399541318865847816393104226484365061143029585965755888121894132985677655583349298742561670484251171147758402792746007704148538513485267977582573831305495838359168894014231192503652810331314078759321425178549349630245271505665522655635480902912267390616800194246003963724939921300512524027826494890142120747333694986906480633521797983745699787619718297196756556528129126926944481374244844633046807087188697217718437108112501324788496486397447861251602164401939389719683884129089307920874084914023322134065982684038690593846971439618893830389530891457567998735135724044724226884793977299138424020869006322827399882690842406775685820272679927771817251746301985579893186461441021)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1328608593064991703392811674775628544554511,112547045433564620571069147237368486332961070691913,279289906678977982727239242,2416744297272200191594118559518,4305958076245030743,13684697813418222030429701108983585724472480182460329659552472417650442137234935493237719868290962,231612119979373522416175066334103250262555208223068110422841856488210929989586,127330109525585596588261744082750476911237579998271852929871159032002865887712546451797993,3477185772704249834,38483164263928588932886129588282651383182195718384294056545011418937292558162281299189273152390975544723818592253,249905167870109049255238577858746759167]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 85112131962255852146298832851075407823704388745403121299600177069026445210078683756452660529670912862006444484202019734807613102774949391454661347913278897011016887195232747463475794282973067765127364221481307646789723608180577794128933527594574128607831431563316339042425170705581720329208912781493211475262130572202177267109680880978196126694355208468699875080674345973093664830651442890679640094622984101192895110891307309257482519049461862045337454044251934926532749938796540498771003104421034347224386609579560339077972881227701506659737495770300033807474399487226036819127320195771282201390913070945565683892422445089833456599885648946397219941672844691733649193324744939751974766559394641454509523684220758831571720461648750036392064180760266978716953188128692123788497686631040006706313215103467072713305823062859262496000690674955595165206756352444666433416292703454230798074577535957548991186846098239847916842838559118186562677907444101648035741435857433876285487989186287878897099132213768317342297835075977867424674727838684359856879710929209999621011079070399773616029089421600676617776647418484889690062207466655580487402088570584027500342933779051779276213428912075046730667411272716223739369605720723404026443390477375388949666055217285744372194655772806157971768679678530003190440037806818475834099387101506826563381196375431927582369535612258661080435335548825486911527510869026891241823949146165400927044142383172045590017930720968259245106425888039812023182834348534866055781329621468904574380956193454679654058208520506787237907815910703622613659902715482906664844620272177600746158439871150426252417695309787701631347335619258156048218782798269521838002616410334006781877953219979473190139420002694570896991585567268958316995153028876586374338261907241606055435245765803716453891212120207431621537591942971524474819265998363643784900536553411816361702839575159396734936053772297578784758511366076679763809108385647022259185596132994196465256297346112979409415678075332864587091328667795863387348280967535301635254209490794916797760292680499203797002724418256579053930964256220318180184362142380039221138739332875250378241186970879811094005892096135340245219550165513114422785693655640195038889321452043526990500291428216018999944605013828935568285069683748781684365247113673858464866898723131890099238715088803564900908469998194946493528606369443807792106566927142361805968152996915413613660014808850423087142607045318357696892851998661918825558889550228010338347310572291847258267336172052618329205143525100569488419684540417315839497366897558367358391144565538029262082004762853560511643427694313846095962419981370462492412639433358503822386855112367284873013295562191779271367297305234302115295797752992599501013993470245031242126832444757305861954674749346301)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2476109802223759500195539105872,110875097226,3723869935610143290387059751099,28272963864669619435568232612367194744861919568515908015805850136876071142,125837350340331081596001529306313619809897043747925426613309257141739427927372431723772150,92966600645666741281218427759557567222136826795629608701998888265625936795148555823433650132839479605,228896806839349813518364908844336215937969224325520312284820290243049403889976,302266581756215933235706169,228896806839349813518266733347287680998104009826407690165412263265254698301758,228896806839349813519051466845182320211637130900997845361749033867007839091016,154185260749696949681277569847880023358207924486787001332003257386416297692269367840913742,125837957691170206473516032973813930558054284562710802671056587950100298406241537390197103,25475914766626949217808932341201323,13684946333299425963775490862557047289637156276927689225982084858261921803963119908538641539840443,85859938165803009345898644731799239479644297509254026870825488435356047048536950736830639434046912989,228896807176354084979338711299482999909697081343352560736560882314645099952616,1532005239767825273565109630903670112809107436745274127456620617162001023413658128220278405624,67812783238640041552046544181980128020442316048954591675695314393301238698449401734014289273611532797,1678645471932378553084403485209985724317213268090556403845620784458292026812800003713843247615]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3613367778562439540482015230396360658434393963614992292263907614754653428028657241264569763576153696956157195307051528694948893107782273971110860293038184897990897408347044405633284159390834743833388652771217206616310437715842811314087338923818366248122971738441423552224144164248941939069549422005535965341667327585592077800640158085515566602410904590004670893934531901693181951148827069213411082734064377271262643366220928634157736773070769943350039757332543474241055513991856394820760110174484334538642939907319226961397484334461057855713505730980068863613089195085198463865221242807334784481838224186144566255626246820778612630785112353101219494436352422900925064947897050184757307171401527807565596318983960996696596169633838145286976554648258624722341123103998507514125994159980402510578878190557027090158226985493019120968993184346734248170390169368830079100705991819868957002969813358292578625475601998430385004781225684524425684466348721647734681525060402645378609629558786572976097567518646128017623439570115438095030098618584567257576731025994190414652674813663330058062438550784855075467413179380978583994056598771283717023366034110889039621516673496128013142679710431552352376163080927804651938123019086218040007699942224291671294325485145763595207238977600628397483198216531023531438539098192060459990573446281483535233612831888531312889874282381216495687886122668470195265102410679406957640116896504435220527122548387276911214307422648966975893515088847612794546700604633546766547499351934491385368572499112916894218748831264749484773026761840647840634066043003745528935545677006180393075632396197391800171225925721670246195836033281241453127614902309791490221519255645339345133568423237099357738676458545341428736589897598135253319897465953225679698653232986822961726158232335685718214502784758331951877564336540200323772350288725171723141271387085478647143331243974484005457044139887657615616257146465600542250101702834300112852661956144006158584280618937646517128921054982235192853367430020820077289173453253702818988120198501802639217496049018644110683972564623905228742338533722225063677476528921263801450889024490309768788146145869675087209300070636054774363607536720309309530437070517888908805394440770358253197313192140566350857975261713749007946696820541954131273482659583811757497775886478534198864764987089781138737511034539220475572706545516527830601506705376030513214510588335440178513785740749499105406969743291887202649051423953670313820943267907247189978926603494102057673184858046236203371972205854102905334402030098044408390217704880306656185780102028663692967136211022491558973843608555356556831890854318328011721991849558017322428300374380091206257093676877530921365661524353249749746428844810416448865014564480403893014373280659347459616146537926806001095242416508)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [24989077562165530448401335712135732,15361004680216196483886905432899602811176412089286167771511195359880057932158675630659,345607878888910797693863985713505558142417020720801545017990354578184994536017,15361004680216196483890203673505271360059926411143185818894536918392390160564915977137,125837350340331081596001557282101492386514907967665283461721686954797179989252248800508902,3138931042638356453982201214102928263985545641731453533174,4715999875520523415651033064186931737195289212013965460093616584084773428418189653510275291969767008046595071]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1206736698258312395211824434533430113894320730229166167716686565895178378653204141008262761952038683530848995350385730407922644397885510300243359680226509479090180354948305232444987413543245075212081136340806855689380718768895412024561786853716701649741917027532262831454506141212231777636582841746041641216033663017909346548087145528371389371613152397316168819350476967895683931584907823374014618060674780044685175093145732851544064962152944685508160881484745975927870213995571127626690426217057419777478715158364363293550659613468892438944348945406492446628308057842257680145440185497671268695158486941581016172966635322112921022325615761839667680591210972100397660681109171338191444128435345282848748395763300455736064996548014766952824799270969501560906903459531719428855642530700156379390503788543778849054345094215200698209933277732006609295617281191998919782366489233774727343775029713391737510322312323518865403600538904325196800745707199175155052478559078639139632420645303475724347175223435857419418201507057818612632311508196467446419461935781870656134478447465647456860771364546914094265160484884558820133243615841527501067664353707103300247334056711821392045268946399161993215344002733779403800215275463936002462660286825173627041464086907650127753848348072304573446778138872415326589610572411350193980064013883109790026380611724759103535310250842654393465933975163486010183101709393170171233043384835687739585501102669853161886385374021431162125373836536426659901092717211268613270653297936638666978866503476220254379742823085459857583619571365997021268671602255124684373682138923139340712364981202795887552317799170178605858953292640380384842524658139788958509863084369230107668400790728013804837372194901918743930849069428979258182884258250734315116483770629888582946172368281126623543295524358227140352544757064178595137716432549443799472022482779227560235921788874955981825565886732746834178023490669943301987602658086443344015152054286802510423930562456389194063979753877685089749970739618711243975666467966803964332239327943874388309240880862925127335276540757190770171286464483467722617866338514133495405796051003510710021025243068085991997769944201609200921630373600927071825816658344409728345035666107910771243231230143654755795335883495348642254847868336460740778104463058122194794717962612215232200573599077439368913443681265422839144516325838110099454102503173066779565612044355238933575451276905449929875064877847030226799987628784568804643240897075232367454151052475946946179450864954630470022647712033114522400758327307086110097216957694935825722415717248820400252528751647148850997627091464608677377654544498145988407283043121873646538718644188038530783879307336827080714341932713210347225303618028)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8207545457616699517648825474011902729291709479,15361004680216196483886911861142286177826980632278589851240418898545230025823131450460,228896806839349813519223106345759299763771935728696981237102278668685329481189,149815069396950325314560877586387542300908100074983,3038613318394097202506144054261220848426387406886312858385336217757404675481452021,464046254800376,20528066691042578636283996023864825,112546510123176228374770149658267427321805380664831]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1393915313917083544289534253254187227995579424885452408341359968641266841437493537426917843303946511891591238210905532135799533656276786753892271467949952447129796180810443884634563466666215189734843302503854412262528470250800346335900628964383366113326942988445363174715090859790329417017454134541714554150579130917760484394322269043174365386285905785060211599325789855818174729864624432702805552086000532754363603734215987174910673413229021509874263178346719736666701997383327466758648227219460762131190061524264627453075504624415055983365146398403243486565227840839654460986416943638754955293932647915877272451855065930080929790287802396528418188093282179452845419452458205245192959104096391764590094254431572919885418593171131464027637774844867161063858667735967313925553410833626167531171867017429890063713143254602443352429397140788307095172146736099011010760351741697305225394969523378141717099913208868103182640009314937651591240982624905483266041515892888434540683576765786871560054890672494584987890086955292317336837755163643293814562977608973915745432009819345790336658176845837431833048702176436984018569377541994690735549373120482944407888137439506100512367351613656917831405990904935545713918241388431448066780675834813407405913566857207166376680500975670277330291640731611536400598203202046769304031109927042658596937867773646840174036414683951999760235754172130700627811969916265832718550736317488103560950759263645461591824526814936258874314877360821310771012743730453088488703039104279431430055940267239718157688301395088900175655994814575510665758424544608860639496430961180744486731325558639669331533586162574172488908609417138345813190982524070367846470339360675020831839167577697533406692942598085080560605269309751349926742442554965106328441836150316748875638768348492286916241971673110739004738861100707606115165141322526002637550771925449439673506736799240520930630899341604122240446815729204721512913841552632523469562469149378959016539464880393904641574247981742017748597039741721032857672109936381012523204130557540935909673331158722532527664090228266838887859253857479995828276551745030053106698079202753454356655411534035470857357495018152681153389438787265989002605026309309625937762587445207109525748460722035097574484835489281943953417161771896955076176277740974536797331075573729581557268395582311424571105060821299504024494052879859683159056261208249570461590863822853193118756888668900513397352043064072587813223401769211312829749769382139941000653466317454077438387248837465116414831566404045087675320554242290015107355035393339525023188309270871844983740144334866918452129143953040791165805588330984840540872023433427178962494379816724815153631169140374283716937445561474809328301892890008911949805499761908560955901)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [255111390304730586752532027,19797810805165366242174784928136890,1159815909864149206027977333562477043433158,27941504741131569032991543136243643368875774001190388485069895105638219558,1875126264106188687316989426662485136547972082374208749957044575719135464148352978,20284727257128865654763462301925332,125837350584886688825795760951340683092338962509396031251846998775408883822089778619891680,166171187616185033736987177361410179041,156865455810944566955363599172684890085,10385792154261699374933114744651751,15361034355559775041960193275107420916149800645059620673416565342558835145515939577855]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 220611789689150887361854020287924277093409540464158220838870739686224613226197470847536715828460501158523547438915608766710523673357524146496537857094672548347381780634469304810235016910053094799888389617396753611502189753971895958805846258668352679367825853304725046477361710282681755652281441914280142809209472567410154087694057794604644992351144475631926741938341739128974817399200546230295953922783015591152295024650139103270961712384612047395696180844965717305780501763056042539089419005322911814976645769747848492163429569741259389514515264920388089426787612464026534067220834952583161201847231373168216160021838482540432629003541379903296067309353814238205124534280428635060863399358448958836248635231897037984195161576914500808438987569974571960157836920813053761639169140556598560556251864086936970976569789961543553715898221885375529374943733678447761089021090512406810858974045422091875427987923137446293225951319216969992757945305340840226485119136938651559087456200766845433380463392666610443479121987137501701729573813763962037810898876093819951863781872118689046115195383320780549865665530974015307002777094506911304705834131980408483374562243262512396491521019187620474546903608118327659870863153585470341121642673958718678137551074803271471781206086280048201397370297884042709079190530721257334896538588393967152395856907571624299711984566079215052259395691651346963766321889902369092193025592040755717163313184385240185987438154133810724290036797245734511545429508003957730473142190408801419620237264800724142050812546973145002323248826402744881119111825288925260440588966861797414787745017685816962012474947280059324973070086966803086608341158805792720434241952418501977685036561051904007631188796815617896315558812736806085114708635839801602739093511970406047942091336035848653619248244509957804064662300370405566215554988077550277586238571891151494883457385477171332263626921669610724254884356338275062544057648169005664226050076302124630237298189504182405929376005992691468614795353521857703454148174020659741506468545335934183636887259200215589325903541351853383951911881088773172029433995996962040684686774929276333699907526538547347954803077424738394006022743621112102763146819088058372266314437497913689074024649420315044077445554750964385989014175214825518770541324214382707154794782449493192583790729763823838711548310267352703714992937612697351362574320533759019342579687623675939789455924013646769227299764703537986234338720642295293881790279934537847043744304337560853263195006543088820709859259912080205538740811436412024747227901060763211732099380757649633729214741245157385790127737458850558764325149083922884103080439418840744964075799713103207245582074870758339201059821555201212613526139582861596861017395723782301572692009454320864674324160)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [27941504741131569033051419397135750677591674588921299712324642136950489427,228897359464341534893770224950620565050339916097732929937360946267107728736621,1875122643505471336299675876964670024886765104026033106407184190598059809334804913,8578353805669310430678882541877371772967754703313518505175977540815956738060875085636211758252543]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 349355770806359002197365015175557805357978194339498840072616363636712561496670209595346777462395314510382913908719419663078055332007839366076338613260530666575601599240862700901844796482467397897974789198477464820973522993520460595933399264028258007911852946398704634045080648618427225682550239773757544649994757359957305190574868596499374115520869329963545678551360066344896337481893935853967926866710558349733342634514114998271837783575865751169467511281181458281431348073755131201042278410794884342083121269987747577351244549261057024794541239034079245581957814677429079040990820959110741391072846495881922841536409987264590001915327038195552291928064378022202768802714184391495229582194878604865451902110504235628347097575756835302751903055333644108018173108483585902065930275296533073596575490323582502727141296622538573180218270294818325467610455569075688302001451484576806730695275341736753809455360852469339060719921301880168475698795196528925885689869755423012198047993313053598592381353665205312594211238328198590605991481510578817406550743041563393094262438278684463247535861048507278299090861769197997692810334965684508853650234696392886407193780460530498864490834857090606151625881349907679277414935032444238385613876878078518139314569766131975719589025954518532086157358098346512771349101483666174071414586479609722020341709958804438226709265588812893043316946939017156457805096775563788440924989854126063867152124037366789045207862366449112856378604652300598376968168942678640671694952608998776640380057740007786811233227560355851795878157452440700463784262746482609719930505700027919128370540479690550160851128772481882775514596085919545586289446249974082502678773985837815479708881899815725113632489040643845400794257942797993299165051564200389351552645535646570953577531991202071324016080358591972229872760103820806720661264053856346674598557257762444689866627936836059938231381079823615550204691121387575972139615714148382718712592960949013208049262794202715578352305577114244770237879454111509455050232454419041197477997947004974752749479444493325859712332183231296020749956594076727976615162524264336566133892381819079550361794068052077438732266113193116012606645860594895903243510813258176421910971655325777418110555536919417619368871316512519052570273911641035466239355572925580547178956216047100592979775401946508746198030704358323988616705853433789089090595116452304500302954351687356239873280383901158215231450759974220112401200088678305519584892442303006990800541650610773076387989524188488819489426476190741636041349774926346100595369614433379417802538271672598683918404774071684865821049382446974321153796615376513903253602725932779323556816234044678254587293463704276081623000385061768)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [302259497341767508789903885,3410828215470162235472600480498491622177218506004685860150916194157114,24989077512599129068293972283933243,3070215826380587320551079723581,228897580320224632191688823225385205653356398457686573344620010595400949875264,20771653705707346338470061759676994,24989166711986083212767897655886404,149809359850769553449064513888152433492411775140426,24177870319380635522144524471190091,102285099596,696981374102832883203326639481998398865999,139213740610850934896288347365232899535729847386714,85080734143412212908225375046047023708,270832001112411450280690271,3981615318176514656,3981454773641167459,4630221644776751716,3981659298641625701,3981646104502092390,538793986900584,223669134248026608568681069,228505427822291087000519282,228505427822304283287536247,223669134248026611790430844,551988126630525,3404994012746760832,393640733721217,3404862071351427716,551988125057669,302259497341730101502034567,420030623597192,3404994012746498697,302259202013680962824389258,393664624673419,4630186451814728332,4630221636186817165,4630252422512394894,228505427714204695943627411,309521907705524744099873428,309521907705489559727784597,309521168826841096689238679,309521317409670403855237784,309521317409705596817261209,309521317409637418506404506,37783111678449780802203,309521317409705588227326620,309521316328595364502586015,309521907309106805178385057,24647768764693959983780,223660869926533203548226217,261155133526670053709988522,393664624476843,2684468656881681069,2684468648290828975,2684468656880763569,2684468648290828979,464033369703092,2792555049549382325,538793986376375,538787543925432,309503310901212357092590267,309521022117447701052932798,309521907705524752689808063,302267467199971058545214144,499230627218113,499206736462531,4089714909279240900,499205662720710,499222037283527,499222037349064,499230627283657,499206736528075,4197854075820393164,499222037480141,33501971603159333487312,2416724952245134740109142934226,297431763849446150641566419,302264220284761723036844756,302264220104600132871078613,33060546916242464490198,4017696893364421335,2864630235773354713,2900667821904904923,2864621430015541981,4017560546137948895,35420937519715296002786,24647768764706844885733,35420937519720664711912,35422054412444897624811,25238064575053739508462,24647768764706845344497,4305962458183713522,3080695257157223155,3080820601482789621,3080809606366511862,3080809619251413753,3080809619251872507,3080829409655309053,3080820614368150271,3080820614367691521,3080820628328366851,4305887691393024772,3585291941550211848,2436495720376169349639012369162,302259497341747719458079499,302259497161586142177215244,309521907597407567254340365,4629977527157015311,4629977526081438480,543192570938129,551988664091411,551988663501589,551988662977303,37783435950801519592217,309521907741557948292219674,420047266595612,543192570348318,543192568775455,420047266464545,420047266792227,302267762383909433500451620,199496669594856060234285863,199496669594856058086802218,3675247393647805227,3621327334833537837,3549265342749098799,3621327360334906160,3909557724138586929,295012731618479604097106739,295012731510465797989483316,295012731618552189046375221,3008628865952400184,3008752011254711099,3008763006370988861,3008752024140071744,3008752024139612994,3008763034288735044,3008763019256349510,4197744124655584071,3188915817355166536,285334240503047353600983881,290177175409486956194087756,229723652944902799149253453,309512757039468324679861070,309513052187373504032686927,309513052259448694551626576,280497946928765282983101265,30506893262559936794384230951699283,4305788717898089301,4305718349153911640,4305788723266929499,4305788723266798430,4630226043360199519,297423793991231611942421344,297422908439403290253017953,162181556497696453617683797966828356451,37044485240390422315876,2436488465935591700976024437607,297423793991231607647454056,28042366006442390668137,222468326815498380091081578,551988126106476,551978998252398,229723652836627264711312240,267190906926366589356524401,464018068882291,2179028373230283921283397469046,4630116079847359351,3332804472480744313,2535604668584400202544489120635,3332804476238840702,19959753134280950566036403993199489,3188895999033885572,3404862071351165831,538792911586185,538793985328011,3332927621542069132,538783247909774,2684330109825729425,538787542877075,3332804475701969814,3332927621004280729,3332782485469414300,2972595670350054302,3332927621004805023,3332804475702494114,3404994011135886245,3404862069740553128,3404848875601019819,3405084197127865260,28632319499235529212846,2684437870556103600,23319477062011076920242,3188895993665176501,4269685154086536118,4269685152475923385,2972595670350185404,229723652836662449083401151,2972734208815285185,2972734206667670467,4269801718156772292,3188924613448319941,3188895999034016711,2972668251002520521,4269645570057323468,2972734221700187086,2972595668202570704,2972490115086304211,3188689285479154646,285332469507516692287603671,551988126630873,4269685154088371164,551983293219806,4630177654647833567,4630243633935434720,3332927621541676003,543190958162916,3332927624226489319,3332782482248188906,393639659979755,3332804476239758318,3332782485469938673,26270001170362353861621,393664624542710,2720497445846664184,393640733787130,543186126324732,3332804476239365118,424462761280511]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 241403622427856486606425110058993156974347541561581228989269209801691635754654890636925154911658072502315859313603410780928780292811731512075670884751699338401763400549218356344368708032154843988404424303727567024606913265078306114654177228104849466867878184176226383777105345568720784553270828989630668106644986801215871997864758602439699106769520780260910598617181065759947061360363385812784067065220178655670031177708377314466603150235335077744930531865381000169461344583886904119550086163663284012025632691853218743403166403112848498399369545677190893313117228509063837163426966363097007872123000830473084381000703044021089223045167416173338402776673899379690686171394165208197979823702474942889331218233068702673302496927137467730787354774777407619790147019970194546850981116925808821236951868546661444748170564985614085433804139306609103038528011541426733366733408977236194079258308629285032342613840653116955545399318202688238096906579132041205355626455036652805111692618908868412136336220431099634054155204608727557812050391856628759201204466774879169496988198665617428671145880623432224080000721302114730383142126009424199413005117141655024675016151753587654382395250872005236115619794634830980132059054404859257228029614933720824291437252543648320270844196574645434335266536620915001277151040760650215255025629748299441582899618262210403964668556680242819427063683245036766471763257839807281458424559779639390007138137347325022565719092254008140324577291526496449739475628295355418190890863914601657240422375282680892592124200307584512340615653055732339149702240115857324244733081687025399128225609426395178395487575813337493930735124366602147132913083729716783022817478154593781012008732415360828576347800722640835689215529537770129650733732404780926294937279022324236380341474844930646275828310864039995076916840632479291761711108287417341664771023599551713362030186565793105257035694566907600434586467525220126626928847762635425696699123558873519356346280679158841705475793597841480722606750146255960841813962363048106810295731529395528456398299274375444401823612008251371319218250822705043960326498493831000480093884683453344323967112976287644250076504396876752082261153504298484248958579133418773978750921250842041118411136291438020315326655823018649497939977016672483115982108797732402992747366272951569103879795052426882375845999026552110693179711869110627455013883755839076429652621925585448765432412373948423330829552630269577088266718041412845760498081580883423220780064907172495963958073651425925530532050043145349547104327585838078787186540394145546776462366143630770678446884285643606154415532822313111281502115731750917344536837317965010592464390552383903311883989433629457997397607904785117518183983966410011763105772407973487072660568023933775302262318295378975749534919512028410389902217064530091663053400285426581175863275105823949595925744257506212028908774060093831037277359132424689463091833697982527901141669807832917266963367548756194600859542253039528573288351259270056138173873596640671581245764577874588151085862829043267214170096163910289838422938365980465858728982203531421826781802401952081769412727715370307094963177960939665148517113282915081133678923022639655163003273969980422502842711684433541257511897864006042352770687442579153735563378735115075381444823143919188320191531508818944843314180213462391939722347399964680437305887358882096210029250121696294312917588909002232633639592380218293197676253806391882703344428956903461797056604514660143149208899379837437696832018399554747964750909105245006943759580858654771315011780841280685926874678010206987974101502699320536453532023966075288402827550221978784069167088125)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [420030623466496,297423793883118828311495681,2900650252535874565,2720501866173318150,23319405004424555054088,3909478559836292105,180151495297745367801316364,538793987556366,538792913159184,4630239227298989073,36159041524852363838482,538792912634899,34977260665727725257748,3909588510464164885,2684437861965251607,3224940212033045528,393668919510041,393668919641114,3405114987748410395,464046254605340,4017674903131866141,464046254801950,4630243625345500191,543190959735841,2972734221700449315,2972734221700056101,4017657310945821734,33060582938434899526696,33059466045701002937386,310729357425085795874423853,2684437870555186223,2972668251002389553,2972668238117618739,2972668251002782773,3657351735416800311,4197796888597251129,4197618762344842300,4197796883228542014,4197796883765412928,4197618762881713218,4630212847609857091,4197832090420266052,4197796888599217222,4197796888599282760,4197796883767379018,297429992853889096216691787,287752387290181798286279756,297430878405691025332061261,3909478556078195790,3188915809838974031,3621195377330111569,3909388381897638994,3909478559299421267,3909566502781338709,3909531335857554518,3332927617783055448,3909566512445015130,3909566512446981212,4197618762883679326,3332927621541151841,3332927624225506404,3332927624226423911,4630212839019922536,19797929655872503819723293088957546,3332925425202250860,24499978430414692041839,309513052259184775252427889,229723062036479717364352116,302259497341694917129946230,30507289400954952147174474691396728,302257725841576379597603962,14929616436357486114359244732941436,4197796883228542078,33501971603159334405249,22138362821424872440964,22138254743830445442184,309521907561374354469700746,302259201671372181002208396,36896262505542622790799,26271226347392419579025,229723652836662457673794707,2535482557924872072731292910744,24989800474418070210788005243405466,309521021757150937992021149,2416686261008466443715965371553,2416744297419719823870529914020,204716446090554823892958607479141090470,2535530919975171037148501787820,217132365344934300327093774711255363077559961998030182611437875279216394355886,19473411058685072660197194968876209,20771406049994920781076272794879156,229723651539590572028871862,297429107121780425292924089,27586226269958409709451942761743547,29074987313809031054524,1778748341212768961095647036437233466038759187117953615257883752530392438081832126,22138362843415642260674,309521316436785116633449668,9220199638904512703145681056144708488726045123383648896198,19797969246970149214267110134695112,309521316436767524447405258,229718043657255400617297102,37782318842584285463761,295007565881622818643395795,222464489172058329090507990,9318494853762294049629396436273416801824271162985375483095,162184964378315537728825239904514786523,2069001871613449264028400771695840141952221,23319386809697280738529,2535598623363961233236098172133,4269685154088371431,20771406049994920456817099624203499,3801394362704545004,20284628258196744309849920029574383,20284608451149031329361088131974385,170159114992455022814199949761973110004,35340176819951927387896349422736479791068374459439495493251276797211624694,3235529323365742503961752329145823665349104594343045934358311621018872,29665679396960923829499,217132697329827822688042343522937227419961450492507882929914053361353102378236,20771663541523092176202256616801535,229723062540843293210854658,26418584129381019337988,170160656782403490482611189653387396360,309521907741384206396114185,229719371822828707705013517,2436488465935465547409900455184,309521906732505310017307923,309521021180690185688597782,35126222004113118545175,112547044731221815246252158648963296593791482250520,32025709556336937321753,19960188889174779182181084745188636,297422908439403283810567454,14571528655059473960652966421583548444593762457008338654199944305371090189273164334369,302259202013696357060920611,309521907741423790693762341,977878734784533625861169705368693784967053952253119127447317275840067369482906715612546778407,32616077505669112644904,19148615211295320786583016111523115,36896550735918774502702,5526996424848876033492122794198992074051328738735548280843527105824047,297430878297611231344936240,255111390304446878120166707,19797810801536521937337894925255989,1094479033064837486977874296579478338848054,12583276512206395524761266232162893195092444361878909621574713099791902873045635850429828059415879,27156453775780901242191,37782931336518767953235,3909566512446981461,223469052656350615853450601685020193948231502355279864879643255752014124991830,20771604154251719831275347082102104,2416744287382799546939723793756,1361287664152759255295745901274572127028579,2436495720376169354037059405160,154208622293269348842152407516241118579,297429992403498334805443959,490433462781304,490433462650233,420058275628410,525617834214779,525617834345852,30587745598771291688005364313900416,3070233959825105641224507442561,268414002007379775994021250,22876683146655525815684,2436561002960453925088301565321,2436561008569111050928561931658,2436561006207351190410150888843,2436561001483687657650998887820,3733733552221550857218802992527,2436561001483687662049045398929,2416681425305836516741895046547,2476177507677305794711426581909,2476148492572768019728827237782,6130640734375816887232296913329419763787886619539616482715,17710874126709763065250,102286083491,3773381488715303467134850057636,696981374102783336587683127520878750483877,3763492480381408725489834444200,2476167837747353129880640701865,170824945994332724951062966655589434797,295009779274642124650595758,420029012854193,3367337155829680722554127009203,3773381488715285452721039754676,85080734143377154059456550792464057782,2238449494673260472846085080503,215212115278336835681142203,3525939765605271714498201568702,26505456217012162322714503050613051251118253581228608268438323414522840511,119369962742220972454253476539968264125434357976614275752162918150388192952571717363582404,85080409565402373894641550811883783623,229722176664830570510566856,2416686261895963906239368545737,116243088842,25962752021863695295038100595459531,3109852876785534289533557622220,25963356212765635972201868583290318,4129922732009881355036944909776,696981374102832845722641212280020828734929,25237938357724262516178,1862014162187443454571139712471,2270080311458842073,3733781919438559598892255462876,2198847496917679060544667862494,255107700018984580598351327,2436534406887480372791229105633,4100204916478988746560422626786,3367348040441701879324831827428,3050435390384140055416129865189,295012141214655422101898726,5709682305020884909122945005426204608922535405,78433863403456934176259075675624457712,115168036337,31141526850896518727154,5709682305686148162000166709504564041504933375]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3818134284265846246809851765815852355398815350295379520004936172984643233614831508905208733087276054811878941121967913537858464659636458906025950171140042456525439389583572653044285174164851678478912640873238768382060709532395152523734107850060613428433236147499680729477785201513697435382358304780288505758508998449492739103671056370730241041348549340715695326586057530488103992473948843004145372236310110013201191346819343413337181980072242592747030511464028819091315907629713926177376954408762770052222412679297406197183514248191519938169150703232786342560775424872787637864237284150091531373266123042007798622968270635072278531865438096730929323672307136752042381800133372881838735061012627241017642025577385385794717013060531086717909747190717066826960261977685484793081377507329440590563514396896127154769648351490614775956285417264194227117132552075325759414683088696645592673151132910009816100271694989795887385805988808892213647547759306607957713312896658230905647340393421333892730242656341456807009952673570176394123914610105323539257804190912316484103988565031477390577878067477492434618523325340522636674437386642027688094984140782202112352063187812212567267621259501242505958150439934021606667906500126649341630811284652094040969828955852562967761097261807850743196856900676930941161992877066192823619607839558658744453746420324159726934801519762034738061670934465968040944817446229599179786473799756205892037380184322427991825277529357637815605244793820981982086351510163684235954427583183921779684212944010907605280087479741664057947929239921480385987024352638193384385530858006082923706941644005615226667698770737207630957687433095103096337460136897380144388852016196456386337050461984308353101421854445857517098832012200404375009977459412237731098007237380823269232935569658216493859263526253524280768588002063596796724542685729467818743123929738160888497603887086010440550068292017826488473149488395523195184404614439174990526150816606817833696508312131229240567600763095984418873181065340156161895431816864218226169684749501921024192775185296864780210400849273781983830104519657767946795042115052432339375245314826405355825779950548518389193819185283469148251208109179337886489948941240863743399998574878104292924988706040150060665267489609171104237389587772416524548347387857319874228001161755629584993024011918515746477722709938682122693825524740741453921833336994993903700487766172744445935683332958100816729028451959881960125504969043182247781752453821675146044377893089247395043657330988131418857641851085157857406853504551117568166406746517400665295470169402530890661896060407903049626063208750868520055222564348777495116447611034370415528976288037638375061995391792373888098773843932985418241539055435799065871233358210129794650188059718447545184304636276976872373921755418359829145723530606847021222275030583606830286544077149689069669898449862713648082740233162633243671216566887913008567749384645767866766229083510745114516640683599647775730215851236705537105820774366879060344374727794078331127508332353185033483243587833687980389948147495392837912102597157766250022420714278770408374650956367035027085670230367372352790385355704760725492715611227748380727020837942873696790967849422341985307562471731715027207516029646806089491992847652924939744569921849725231612149085045526370726490408268835276690726412797811032794218299478503506200518256370364745332646542237151514221351407260424669569451547682966508637715196422021541624557794109101370683051895589115701305380004004608007175529750741881147804651217770607256977643763360527955239855493772702337734141)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [5709682305686148162003793782183370702419805696,302263924560206647998694914,2436457025451485512928756680198,30830530399284500837703066202326535,31141527145600532694537,5709682307679990185418325197441509926351193633,2436495720376169358435105392163,166168915966497547089565319849223996964,268414001088504703246747175,36159041533649530734121,10385792185695836269889766020138543,252563705030938630862823896467777963568,523473735339212687660434993,455773889440793453876889138,3060342538067312797528396547637,2436561007091750057628170208822,302266581756268692611909175,302266286427966640489875000,1257216602299516447993641734934526008560662935718413886,921981742036880834194885165482206610022229408094963266,37782823236945384195651,59861433933177877938503104520613256460077342090579264932890185,35422054482813641803338,1361288994354340428671622123066641222125131,664309614093431903036346816948395831871053,37782823377703542736463,2535603459658580587915314546261,37783453952021460960855,111412495960,19797969284462345914264404980549209,10142066510860137600106537113405023,111411971680,25962128096456232308585561372673634,631625224633337783837866845523132459664997,154925819843454485548718666899851522926246138300011,994192926413971466358042658566401363269032929081426207723550007941399519488090523419313882732,977878734784533625859402521293061721474344243860367002932109563577899602461842963403792893550,642530211029607760399231307950915949741680,25152634223129637695820853473494642,3070196483567473495281719101045,24015403058947364315243420790769271,24989077512599129068293972283934328,2436553755899925141927996180089,691534197045384889801127628224063391549050,696978715322273215515362268381656463918716,2416739460830457217862635636349,2297532182833698251503975436347079347171954055728306810826767359659059278542325376,24989077562165678022353925388420737,19797929541008758921864254892295813,37782931477288739358343,80427705803212490794168719457880065674,10201218300473376920909326763647431034658673347777375389325,1238086332150018865164924667538,3060342538067312797524101580435,3525804365470518820070296274581,8544926020925483560109149916266742922166587640901640680875666785504340340619163873869538167539370,297429992853818712708564651,17039108837282380971061574783131665621480359597,9367540713824520818099693546549743730491072566711944955566,680645826567474810608463695609443868526257,3050435390384140055417203771061,309521316905196859664516790,91351301642396645926135422827269756965287271122621,23319477068608146687678,459410555597603895490004671,2535603459068176440475290060480,2535528505667360333466458343105,30506398122813768730704140727699139,309516889110017669915690692,2436554958774456262798872364741,1830658479360824180891968583151516315892418500155120386000003083102951118488913612,163505185884777625321891858855469139669,19960258221071419885235932112897750,25962742190879372964781219954837207,5397422868256738620907394854782036657358718682,3050435385071477768792365123291,1239275203828679883992106739692511242123570400292062945,2476169040031660489190756140770,3060328026086924428792954504931,309521316905056104458372836,84415795537766710180801712429695256293,3773396000105323967916474648295,105504425704,37782246776193080772329,3070244840157428127491185919722,977887189461803756434996790215639270455263284687664744085059894460344489293106856047527511796,696981374102832854189106518362146355332858,1203323530166581819019400386885020149401366,37782354875779351004951,14571654639568981364428271396829031583484707064101999115593818902825297978553583716135,1990753878692167527460882269996,119369962742220971681136541252234169440769546076611092163810228077366728779710651964376899,3060334074257869426083951691590,18644517419144028249815057044126975326549591885,65624331021147831963762625847203193180133142917822427612265546836400497949285393932756943622655067999,4659163627484135618354418036256620144371101229330077632382,14571654639568981364428271396829031583484707064101999115593818901939602057038077413257,1125538957415058158406082981677914097154901292168300428,8965591106665461183856938516129087990931572629,8965591106665461183889580103572512137131902882,295007565305025726360733603,2476167837745191388865363330981,309503606049121927511754719,36077669433922037080491807126490813755509423053391324466924165504150077250069206856822264534451626097666276902911]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3312889245254814949581902995850250771324669803503042450316350094128551130497203609442650306453877628360575149712399055744885301596526282758685891349375544981848905073268991441888034071190433314212686420632818821784335922290381205641974502300761760214861335648623429014521688263158293796469126516800041224305531234300584506671941340649041457821404498099069112215835167379937837046322856384620134560634327371693507145264851482119337176819271960660515962086898241115295100917655043856834221870655609034503136577161822233058854955010453984518646195960570730540834821062880645270961203312040357633286906206737817579627458572621458331604169367722988735688608479798425218963932351312584828057976093614494629685698312688009958760096460727328574646436812879655948854775265767988750530390577875718004673950073549069332021216157359921289431733371005608564406566295616573732816035365099580336117389911249106512818234340805391595852061572326306714346703272224521021693199688570162900924462712620203463644953754687565438128254653038161788444256317351075320795813661151671417146126518732992262144432958220080391697682909139715504571122653831242195601905727747437938029983608322236106852336629437941427397858454219996288840541438192898775258268986371649504472732014314901931290318638930907524683706667732051531993168635107888477097886704739922205452700022150280508542794618769992290052688944292160881172257918464003641516166819491821355955410261497377912447922135643214571919716689915464459911130007009457178821970135715752416051941901304922096032565766282901977729768661976227156722608609043024885163388992981793315608953009917334212217446610821612989880839756214048614726444973938675261231281538198420736656333161178398665642003294480915260819313786607989394371721027243571174510798417613733285735487698345201889382678947700309311792957694908688166955269761496493110504915575890588953488386235155519932309430548229672210067272882946667785062095572370439964826359810590006910778833911696385854981862248663184156555846989288926756189467393881870820976520855755285972316288197346158332076830341698095816324188838085164298431032203226028624233088980015296654793133738378311857843995674320778231047654628097926830918239239737036643879424461158031799028838287006029895668346277914606038909867210699830866711031443198895734675358376624214057788053757878232066170006359769916164246071260243762181748407038493684046394889877562906223189183968407165294895323425848224717527499922810948377470332770450218283936147867207027231549532345618206479259976983438413644922173099051730599418566117606433233478157779072307659911323398119965966302184740980116683843179675282520743026529989177337948879176335999952222437168436807898640968248514487495131589533925079772892140228748406605788564787041288365050170880104407298550661132644617119197394217858359794771391768969929773355347795005700191111650045223277823143756563235914824720620453425623358186671322182178269680121230266141374068113189317793623960574090028906090166893835722573408899091309094274792645419472849293389587659227024133419946195682191052578440296186076604895949208673499356333438971151528)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [237941385572923511346893051401599698970,1778766435494260420462435473245731394468348030285888563915261096428174079228299298,83086567334034467470168429595183433764,253892933046530587659153431943856244773,85080734143412217483360249268320094269,37782354875778276870228,170161143728586561350351380676416424025,102808794847396915344755715784887199827849620154079191953583755906032470234918670370392161989335894108,29665265120745282652254,2535523661403207357678619347080,4715970748995312197577999634713726169064157553232986929878476108200481827225631558772788001342185077908228250,309512165698576534438824093,217132697329763636359368429567550040812789972004153239567411843785165076613318,85080734143412213646149181190763694280,295012730969963458391591113,19959772941321579456357981559212321,1881891328335020603547405011235,1881891320659878027793502325028,16308295393163787091421410987624755,295012731510395413407615284,14571654639568980879103155653402789859148616937381936040384767309917515443192128784694,280500455469658972357282141,14571654639568980879113030287856448746551026175732385279015599108641350372053635484053,2535603468218860605868668307863,5397411960608316209544642996008855171534309826,5709671415985549354707040990286425612628937158,11463263677204340705106874959490401371073169864,119370994807349091361613051112675654526145469951032820042832013795589993723179195421215198,977887189461803756434334114715038961878204643753567507092285656847527196899526460764133968371,2535530923518062800807100434936,1361292980658767379454602779324195206351359]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 56941803127032474111660834873550971685959243357630614969305934177699661291937864700963263246010791989579226626851323412462533324471289574971878200133631296528785315622067808979087728798523740462403503555720732729221884968115976115996203935641995543303775099422239337746934845446251205729895728606180787895657460038085343007110841631371957915786483159423247165371616183048709414965142256199650163503315641258259656109621234367646981592919418787983772512810100836836167462659470045659669277985853509777875354105376362884361281900456606806043915830939502479153408129751368049699979262281285237495871129674443872854833252321194032917031485008227425940893224157919919204865497388763575636631536098612640356144575867312920277241966046058559734872800738284840557444550862869925629927122423593698180424484889567707610842072931484866817999336437565505337517682677728933266228352351485555331088082117998914869364217356264675538860674828011525443121949837243011846707005421286648392586696453333501616178100153524195615764525870872612931676614846922965487417221661503264001204884936760577950211756000048912511908672365895360437876897579460459732385603756963235779673431794234724927140943157563980886537033478866368641674859318228380792453578628487342531087868001881874818791104920961418674862667302866943800189495386470872549089043407728905510708526924420259527509698224677334831638806615164092274178391048545700464256766392172699362728305198795998905006324519580471263031316413721212210810838840344388502745920510983274049417722558007769342813591964363158755716277433778951053910060799918656544985346152743297302631228648159713826755668432937029754694302236994436919269585479925524898183083610431823039850336890758994809630001933164978726056986043123392555230158257232711161656915856514840312258410496500800875092155991481044792945570253568782841242922010686757406537481271901700192109955639183674590363178356799157375390729475102596498031274485313042344262921601340283622703849945058085954991842045023340840253127892034540362953094345712014079958137916755795027339309278265866785060730768893835365489282387370249646626094283351322599284891510018325360729654973553523661884150544918471308479553455853695434785607286749459666366991843116615153646710613186934073760297402815583469523831073169424514973866047097926892291536830549336532424167095577769902778070356180205282096962381177215263482004767490096721313212029566123139978057603319694180283667109866617785835734230616930406520179073743481604792676603899228170234474324581459614607585476636183633702016144842768449795722680042834617667408759048923273319810273512554053805202315641445346091121810131565184762876077079695857555076089168715417392390374961582456436040979529033187705987361536275054344166704536096543437578750296049204984583271347770454043179343132354171675948304427529205155206329791218788276757313553712713230356520584)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3525804365470518820072444054073,295006827435278172752595514,1881891328040485209912439622329,1393930177250841719617660561489968872868570,20770663211000237664692967649856222,309521317013296446472276787,229723062540966451398527857,2426592200061886076538619448180,194659046629931421514091382,162184152774844888305595464306929191824,45677368190949369993752153367073519962155180805055,166168915926854448217300275784241007554,217134574645295454250323111614626494931409015318482161170017051960640430590917,2519852994501330176052259420720710814735030115574841227965701910293044761247796168,1393922861709602211814303167871899021364169,30911660032862813945169569738181580,2367171069615529478855508904909,170156112561909234543367636710230608852,137392037870695274064825369497192414034984898448344,3763624253738522702411986783193,2416739460830547430605557746660,1778751056525423700826414544168623826827458452928906583327118831397687709590801383,119369962742220972343812041852542746520364394880493386343847575895288345244455142014372844,65624331021129926930906725147085723431028136638127415294824518676097244393637830379667553540184525823]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2690602675665070661214308316010898555144581533574333447962997171540786256088306129601071709512365603555708035715742057705228113936282090350694684436151864002616547817999033435941906275507344519365236235393506157384603033621805812421059214897178652887674010787624862203647415935205797456956664754570387475181927327884860564661702292142043153876955780717784763425261549033981761930690233079908815513995481714318300438230531763199487574232421051106005321659819145112416555475850116958998240686268643408793392721641577805554777507791912860933966419737460059354310633086671737577708138177339284867886457696869205222346250151340623544848570079198931391496592584657676919384183745362260802441551389265354993436982605205249919438565574895333099695731403690986733895503513836831608369456495579307147778505486756628398257238233097904605465568779693074614688494522062225594245787815420219279539277939406814015327997189003583688827867733735822337261694618446837963546154325329458418534595551113029099214922884045249204074956299555372908693000722895866260013658843868308640329154933743430047692860922182816224377824503678236403050336182330700145275839169931462069075247201954127663769157884102167258185488547857300669308276191835671905819329947058906989871647033790331880820382227620671006844202892460324256850642871813300141141558446614385178833852373236903124108865540803532927079520591677922682029362793675054041826261167430213094122891766288095816560145036278781969993154759857068576653278999436584913335633963513791008696156239716727268356907513462636193713173929400595893312954747547406571027094970399403458741681426056470188358968634747779911831272560613278066292257078713535070200852032512853926811925094789150316608404425609055300508338748681770536508984416589814823183491055609119405251828441252517414523648257022197293279790441402061736344725992646190393297201391415543254530648885920150334174852016333284559630259378226670925851786873023209207765539043514071931228804835802263115793589624333304987263888272107017247104207913756961793954524253989277687130857709190602400692230320201122822397483897943518601857953349061897792913858188026411566381461745499388633809520025475273959980432077673008273601320952791002534665639469685578732145735093058111334555863767623761430983609142779650265238728273538969860907085956062494874529032263907991291087331655484042569830638542439259267933632071333487840041934445169111069935557472808419687495446236781716423577088359118241579945338022330326006647670662206259011847044746910869125981078940425542164661622820133829474467018522790929972848057403887698041236020941215210463300998802375677839154282492196577727206573817796156779733554457790777223167594485164753259761746823600109939337504915420941299788242131518989126366196320914989259529002473379551773115763159301099211584388455362223178540434020237301607760143787738694358405954798641514946654768871098288428439117824604601797207148436)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [84416120135575130884025257987127823409,2416681425305836529936034581587,2535530924109403459470811221089,309513050025372972871339107,114094820452,381782168697245878993182965440528141681068449965795550505236450426,2416744292843810414092145151202,265987146843692323823242571,2535598631481681683525235723605,1043081790635230613737117594694529505713452424880474485235866579173178977706285113475764866416,309513051142384443018300810,568753963763868382827240657091032364999460759868722587,50221473052707606506709027520201256724088148553600535186165201,6646319050536147369676808988569894228966821346,49017005099412220117898102602114214356354035881981236835831268,696981373615856914605422396938591485218279,217132697329763635354786931661208963197658788115606679937134702926195114036714,295012141214585055775706603,5709671416650406979227041929918243225537236461,1778751056525423710701048997827511228924459142692288552873178842451664989303131640,309511723661265907695898111]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 4663392664789813793577452160003477760355916292543763224491585925620523117941757969677308203467053572335862870297114386571810414415037837459150063889272888206193367197090085831948289497476158864604769100732885786951774258010586518063913142230069798290923541092037973770887998496580887112491376822595977883685305215193232271971748560117092729724335899183779711091070868357298820396568288298490346134915834097450016709339392293505738189758378759562439674746105557551612205804204035160515922207178669807383887436251301771251164056239380822570102248174547722507809483893929446021218601464348587185412333441676009971249202926142452643866681918893413887514434280349206127551420067284051058616881785421746705101585711381639137641147445567269187348439586484969922315975816627606945458162238339096422596082759227315142374596891085448565872374549695757516922666181915182513951226282502292521161995295707433464625736998582168974927716860183880514289597157152055012569346398654077263039243060398883601781132099024987668150950344054188556281968411930356589330620246301305583924888189548217463182259658353895684001381511397349270931424550065980542586043066829426353525015829183484915163560458763813190353528998249138207773764805973400717731886526310370577464661013935912378168693346526133358543113608862956873883016728891495049024543649931205938820875108399937043811564808503914524825225354657440324083234463740506617677975260860822211046756250642199883096935715821290142669892755184673558145300431575262479043685149995630479805899182268980098037585247164176993694305198527526612975596179827310892525834330155550935942452480299669687065894021755215831875601580180578211445364823639832510793142189851544978366480491432301739701253045106184868563443181702128060159949122004592558124962755763813109514096779997044904374946835413814451526706089713184023455030938661501463059124156850080135553657300921328402530288932275236349184089469256770827882089059248939289355867314931826144765513245056956005853826733971582131623344420469534254089733191917759601834996970055244379833181631180450798191822384549598531176286724617802812381178725821063601460043157809090797966661812085624762382794614223372827228011385314442722717660846657484717067333347302147097100323691299278180130755935693775932279524480523579523136409303776662963163731782418002026542934281865720651655274393347502027799276082432040213289898956689754900361633791291269080071126876927660921333669941611797934065589661253694944481201806916228257144955851269918312235816546753112427836409863651667137579698210287962186303117119482687770486855344259237816724234456563180768980187513664013119596050999549533117291928990422820492208742554541652219116053961206478322309820905373773928458095272423829943286600221205041558946819511697949774046108694945764906775384153017010818262328639074927847941817136084470465396565346613832289326770827565620866103353059995363578024)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [696978715322273223973710376501420252352067,285340733216375397418684126,229723651539590572028939999,296214868171344270060179168,303468423089032045108416227,1778751056525423710701048997827511228924497257641102744364989525892095716436659942,2476177510334213595597859081963,309513052187263525489168150,309503605760807985791782732,127329320049560436662802425380199841031590254830568619805917466009506449067747907761655687,1778751056525423700826414544168623826827458452928906583333162574799839339958030249,5395012939919215651070867133436331013632231070091063349172,1778751056525423700826414544168623826827458452928906583333162574961973324858445798,15543129888862357991064749191918925907176544779122145972402025961622255070936648404974,8578341580468298881710165933339361318312086349321461590425813384193778069433665279383253476462585,44195945970906296142018765105790221494404632102058101505282047]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 57043301150210975218882885141410733474709043195893712919249551961927661174226390688799209927645668603387796073688303787491506592302523473620953879851694551147134620803240665741165072711821558353797491923102561587551956074950650689660869672937262070806657666628581607648014408523836808637709456580957696623159780009656203955945721424456327895249125003036698993289523830064486070844774822265754466267093009542550317941731767129371492972220352259008008120788853187379398739319505965064178097627997164672398927543943110805520477095821786187984628319654327486489170517699731508820215999518349408181600238351616969348084582124121695620768512573631174649956492826921869234966327679843025703329415344556740777280488590281040736889157109062205666478471394689000531925109979758022967362669845400902226384238102572104783163382527157348007650532628084273191057741477395536958374165011475739224601791017279856098146851457017662411883611852505598141479465261089959382133670056246357969757117749096162430294201917333106384640757254301515648665874605311855044103760835789909460169726906196664168556533606088335666804921490640968093959851102487020861180432776437504563598665720355092198024181502860484325751301918185368561652483593455720110400859424861900135596838941140715143535915259680221124822992472881423828972343659582153618022212306676318193303812810011012427761693649967136767726779704608996794267113885478346347164922341067697582446120778993959634426238574192958417158377072100768922443776904874680676552700078011111635156854481975809708051461065931986741683138237649579621159957943604842854632941138525865573063097166276697299014281749501022152876273105865043268267733501161674537668009135778389146253387079436727489916553564818142460214362385697838085668603468502061382768620731827461005101376912832413687278811614710271115122901097649836024626811970606528300478489011998211026961212326283161210201063115648887670932001099392351362500567954104106779350148005436376961900071377379036400247431161617899069660247968765650489107994174498160317831290891975331560496841415312872003547342807368506944193584876504548539442098815889986892539618173837425648264157686473093136233288941637383780360003374123563653604182937398782736070454806110587204780376583840076604836407051736344081264239291726507170210929559911277349687960226614602859895216138984888220669135143975285053569385952931938783766268349625611652077977896210078004400584534108518763199441569114711377905089963888778891572800866844858362681700417233990567135809347931543370620681848480815611828943603070793462800371875987009033374200580492120819279070831440645528915114942556279572401440058215593422114472958697985741829520531605867740539458346126378900098176556323389216813084924556543118084550193681321669617527350026276910158693640268193458912282835802110582188024766847867659400407334269301622969950057106983542311191054845)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [234555518670024045330321590,3235529323365742494982286269384756135905664982134203061592262076977345,2337511298315580491887725400258,302266581576001563022151876,25151445760793682226557656587096263,103904789967077463486328742878734022353880751383256437354625731936084985432991418300177881337110122717,267202714842330342729109730,310729357010754630154506470,29665265136148109250793,32912612669078014513386,2238438614045159419119593083119,20284588632025048371899715589755121,119369962742252639875631067549889378038754053754631747824533179348444716233974593748914419,15178879471570034262119080137071657700251978420213746979329411394792748566881885802745,1043081789845999134235859231775443548605567543021611274067833223457678720315468389301156237565,1361292982524630194153811987910175198171410,26505456217012162518894889118799922265339207513830306223061787375070794003,26505456217012162518894889118799922265339207513830307551317432674705920276,26505456217012162518894889118799922265339207513830307256169527495353094421,26505456217012162518894889118799922265339207513830306222899653390170378518,26505456217012162715090241695529818129824495706889488927148615389091385623,26505456217012162715096228006236325508177457999964294822397126088787415320,3235529323365742518930452410986478413605068467962750483050476306616601,28383216507326164036441664168718781862497271491233778456011168619579756826,26505456217012162641518480189238565963052063586336012767015708502709424411,26505456217019394426652056882958069639294210928693255655230960240442495260,26505456217019394426652056882958069639294210928693256540926881755948831005,26505456217019394426652056882958069639294210928693256836074786935301656862,28383216507326164036438673936681100382186640575882980474814328685177262371,28383216507326164036444660247387607760539602868957786370062839384873292072,28041753415712228659497,27156814204506832851242,22138362966560944574763,23319386932842583445804,37782318842579989975344,37783183533708445110577,1778751056525909025942157970410348162605347512305962802479412207284485635466645810,1778751056525909025942157970410348162605347512305962802487875426053684972972069171,37782246789375407640884,37782823236932497723701,36159041238945516769590,37044484954483575247159,454574999821000794426855736,265995560072443506052452665,243023017191882102515323196,22828138234708842007016023958805076614215115472171992276158825980450605875288358179133,454574999821002981101982014,18942800450257383865152414563151791747054546595729332295836018753814949336125039989055,22828138234708842007004504422493969770905366974879972357743869207526941876727959179584,22828138234708842007016023958805076614214535641907794738487115222275785225372255048001,22828138234708842007004504824228480834922185041705043983932677421719548812598201733442,430395450176852902573920579,14996754262923871905586071878964374173659923672773181084036034602202116667612316225863,295012730393408147817812296,295005055845179983930511691,222468621837166408423985484,285340734207171717782720845,2436534406887480370592205853006,309508622806799680625987919,295004169302566346658435408,2535523669077701467862737899858,3070244840157482172887079801172,309521316022434159706067286,2416695930350087028163940372823,18699966838729167731305583781392501718386145954215428278642736731299134540316205011288,2297882708473485950775833809241,2075211371830035985625746838287348517693795783996232185648617270816291160333111642,309521317409637418506408283,3050435385071423718998961738076,1267796895158452968055236776285,14936045860041818182206950823847641516665089056416561063923723257257593322572096491870,2198847497360905413836845961567,3050406367162404153156858859872,14936045860041818128239333237437169707511522592942121071162443149185498683160191226209,84416120105892372283584253660419346786,977878734784274206345134011438889290104079796217360669726856596544269784015131400113929245027,24989077512598686292373216516952420,85080409585209414523171599816181043557,158196469005401442247471547499281207654,1536044496118944766206209256855821923229058149643421584664881970189429178686100551798142849383,85080409565404791746280773473163497832,1303822394816813351466980751210620036122542432385130571988690203772616324121526881840930804073,151278711404868149090034268351580638156993426706794,5575850609245694561698136528190170769770598763,748369230270485459867223744302907686009261301921927532,112546599326177628046681643148717228979767884730733,7307303946921127678039929751021711137560342171572425937263,1143498622293032326428185247381558152072130437067788656,3235529323365742471034485101849727090811764503580495484007339376169330,3235529323365742471034485101849727090811764503579462448324813131796852,26505456217012162322714501954352964327929974813331419005222315748347531638,17039108837282381347396556389648739557519085943,243012685898154169305158012,285336157973496149828751743,119369962742220972454239991630121065929671806843458271203524119073133803263173895161565579,870825558233484,4139818997736120915357194604941,4199240119621819168552352567694,4278468282136083506145896518031,111410467216,116242305425,855432395444626,890616767533460,31878135707108065431958,28041825482103433351575,27155408843908717105560,26270433493932590256537,1778751056525814666127215833469348328677926710312672318421090567591020072564347291,18595290918178687570332,280504144097781209816551840,22828138234708842007011087445182152853395779177827589791840976908702258090281760903586,1778751056525423707410039883185099144659176716477075165918167329256698203333382564,372364058473490014717530534,459410555597559907776647592,413466503827186209398772138,84415795537766710180783684831408705963,223469052656350608019039109737686663994812514269460098999343101626498597966252,285340734099217268121162158,1823247785649635944384860040110960289789809221136519389901476616882617983332667824,1267801729533547841065360970162,2476102544535023492533533168052,57828314479712863985725609096101286326,119369962742220972454239988339111902238418929501953791415477296374196207455598080653447608,977878734784274203631367388324050618725341882296368812700345331449568655682746170330783207866,10385831779219156290539107523154364,15334650573902816555840999462162878,153191099944103148141848793889010732766086736159847109107907608891576685270799753732346304,188997401364373980290096798908623028305254073576688874170380423015254962419291102139830721,119369962742220971128996833509390874546773166992395223602713864402707348696751989492175298,1531970424166275757846214969730642839992304782756325013773870169835937830977311070518305018307,14571528655056271038062993390202971987349169296935892439174603335692619896235043508676,3733781919437893022165328908741,302264220284728711918211526,8544926022418424818715547385289236207720610947459160070034907660666930461709560322672517077324257,2476177510334213595613159969250,430396040382586855653429734,231611346983782681871951784250934839928447907707979902550298583464948393759225,2582557742338079095391441551732484249112820668704169616220680973719661524964265644239412806503310271106522222038174355967]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 120950999568078144417500127493579075126863371881625563065686564229315753904332033802390123640632147046023563345940883449472761121720341040663311668346284983985253594386088412241465912275049241109783944386931823118613429202334084651961511807922845399137033629599331503267999065307963442630978550854471271959224787890293531555580884751270969024850507655350585314709999395175853966943792624186812732007312316744420576483584565143591651166658732953170894581851756600930739297716991395762784593497881628201531330182559751872783000752209251084622069734962971228694209280316681675393721364468498205535211483787935161094998390848486532500337381104675669651784059512423259452614923200948712301707769606515879332117501991174373862834689622293235757687468153920867950477210878624788982438860450237211016431635314083713536762646411311354026624785374228054396857854873731934758073714450017216748533638681041842416463230646877317090158101494215846977374832342819175836893524213841915764031586250294101793378861277610409604980476448978588330432532071137409773778309156380676760044121598130862770469989655373482038601864035025801554899665084997976789126920659332006703875302307915060893410406697761354569503466434444039241378827771711139515045108063965933678296272152968932339632233395096464590215643359734926289686200328169993544653144703091273104055842970193513878770646352062190298922080389245106606550811511336583066492077616544441024219023293858216590194847739117009017914124018973084587170621276265431613659640645931596972663584926552685178750930045938079184426176929135615449423174032504861390005413963349670815473895218400045028429677993647174377143836368344260213248416306384387637477729856103319880068740960029310634672721154855972944573845627127359184047888371298454025064699302845223161334416685488563952260878272140825586539127962857496122477182390832653877123130496213406061925366988210165708417715129664452254797629755355536673143417719923852922573111226989926556938854265386416452811908017156075119733621394087551317923972056684716848919783999842429096621316099661206509965082542763075277550452267542615317863563825373545313403405666141366679046673003701292896091817687128458349671652166505307397101679761658739142823077184767363183686235400543686717521172231652131711772710961006310390319533596560182238640724795598496144660672903999900516650074785450875760985135358114989222476671713228470467564260770839382418080819422831259709744022461035061773131875240512764873038969759366380478067990639191883852161121911155484184796109024427934718581059488562641243529716037515498833078705420510110989680986726728730567387369222274691616085019823949866509136415017489684080996943503639947440608522436809793888949393156988864404209605327137937880940981571981524671780370739212186525646413451082054874547051176194803078563867565390433484499983985804178850703090671238841078800524827791056589924629140569522836318174019881095705936105910222326551781688587032742540896534741148044395232437489896170983922871944684895891505105015580175169407740326563370503566283096635543067348494906534975156260677492375172519568432737906541437287948639276503303561087783272505281769556465896060157291950361275525086211612623043647413872548935412082771799455892813024062551065587925652757346899343182862387649978600303167105606164867546694689675419007365899285002980024990893648016567003819845588749430481183379416)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1778751056525423710699441888095860079445035887587152932130755274292060854598685401,297431763182829821968077657,26505456217012162322714501954352964327930137082510559606814943317437764479,119369962742220970797618626012643174912954870982778707081104049864634554768523461720167297,36454189438824588596103,2416744297419720045986912555912,2282710795743306607823781707145255379644641870209346849789213431296026899934663563,153190128342869342054747502550498771517840639596584709935946790351284781852209674512683917,26505456217012162322714501954352964327930137082514186384273787204961883032,2282710795743306607823178933691266099087432341412086784271210137879497560816407475,1778751056525423687660971622482407291079914970972044780293214686320265506744882108,127329563149959658101610020950953692737749012094890999312720343863948222875643749115810755,18699966838729167731310520295064465336512923099425115901661921603653915834361832068069,257250428508204295732905096238816308506551255237496677992290165071363405604084546054521004606811098846810116943079141965361370092,57123088034712483551176215530787615477881063889413077475395069928696234505138661384502826995706128230558561260543]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2134472691924070594704414867602084411874190253733538631642644888623153711780513928376131023757236700785205124251171655241459431747678306231200738786579065231052805913388440029091590775190321076833391224585862492004515265554489765816902186859362527401564642972881774160371306773792822925333656954839875881205106549613993462674191571831672680054756851247641859700931056929014495920529198507490055535467732199339626027861530855682967358744483527805782815804460919920574943653663737909471804287489075102603963707752991075036925150934094600714049801070077313865406564749832042263816429941980903439541743980214378749865411558910852409288793114009968196788753720770754598294271459988263901151061166767117684099302797742389568438377061180565570480636851043917795289651404314906915388296229859958475143449897244530896674569126984830613501897973884331399884630259755833638044797346168287712459840033609435029828697591855898037570856207792655147652687321830871981101305406056597918829259122581652803008210900147839599210478112869570662639864961970414656159721429326105003572677769799695978091442835168043670322629069057216728588257955339467039306497696551404219792269165570201758505008836299666057578063806019867126903358868117046375721465469961401606040809396005111065778556065945592033729028334916986956546205040752496192913688798360492484801880069288498720740874917854506279098544448743789486609749828423984197836757293865459337880572339125137035635577268536547896376722570144264672934605392223789182824030478408172652912431609054872082200742413652442570839710474844938173251489459415876130976742366556164067407785054827070419316728888127623051992491824395482034935624161793531929540916630827699903544307782266408299741295754499020648844576086256123927146915849923674446311085023583589709520925214187775269381116144415573502915593660536830484303722516160495249756337632130433970667398399219373018619701801352964288868217347642606461001495584409525399644084777284837554719493578451238368615359029446441257731682066953631003927985124815845038699723039394627442606194952964778264094595130301226852189823851821242431274007810720341434454849824896672588311327226410573356308791059897532442550246143046130345902695339605293291655952399749358271045115619216867392595298115947824256379517080680805134641554336250992666048597312871014435813942579161104041574656473030007058539281610893350432480652632998532123432527536324016016671809209250379028710319012921645999315020154288476870805090945927980323827042848657562726683349401179553700872691918436885461289403612295798974204669136744262698089307787755874041641402655428086187689535800200537555533649220100104523128755961426851390274430220792508116140391115944817843063369712785320002600526969856387021870846586631657503432619066018374593550411696114747977727595668405521060678161099261841450755895696828792771502909738562441135736362528)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [18699966838729167731287481824798851883724245729954791105644180635060216743086288163871,1140481351538145740030682645361366135895017697120507035,139213472980127156596399954022987095874661098607800,3235529323365742471034485101849727090811784311829016599832261754148075,163510459935291870470231136093296448749,26505456217012162322714501954353002442878951274007204812942211843858814190,6130610800633287808589010862452756550461955786911572219119,231610683930849403009464684519330168670867899468363645892962596568434251584776,295009779274642124652565777,65625265576596578950442622972124691626603630338021048811335711726377334638542956274045673364245108002,231610683930849403009464684519330168670867899468363645892077116824099174143310,298632719882710292117214564,217132697329763633747677200010059483774403682979985935095272038115446640006605,217135789352652489389353519748147696682198188548854734511954323924793424795091,217132697329763636559990464859105557806377308277123226342714891644001363875286,26505456217012163156413034119009687342411570828172013046803112457667532253,26505456217014975347030344659700329243540272731536320777841884255004579299,13282808782132792940006,229709188535561676523984359,302939601879729460713439854936284107170473176070969950489320433811274206513684989726324904813100818280456045095474687]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 3018082106507582322442504475289853048929736814243325991531674301017056343749891957546014039332940264283617309130075266066790760475001856729228149504460971096743790814742815441453178148543625608206881472061744905653009162630696032079426583088602931862250731740246490110100620222643344468903935546688922051662201467135912730878161546423826802490389962974812716380706420542670290856630993784750187298083498259866548496786585842594813554285654397157039177082080174861976717898264676895548117219004112172412419521164203799400237791254887331852256245763334354124736471784100904797991498353013167618028589967109393551160371429851238085453219332495105549121214045764854600179611155375500432572500310601388752107053036645065073733898227272979998648209194141455830282803769983068566023307206279153151193232449212496372206761623430100462064214305687585343244574292482326714250659852953636162251739653348940795685907995260662655764154131454048300596623134036318342123917357406173157100206949768100492836506624439317347228270108170608535692158567962322381105853992125918944547952120153570780302447884226399247568368964580579077242161317153072676710144165051378417264326837439192887001942400563094093774202664393170604401611957264275469561945327876595546350359998784848037349557688372047721630033963409105365028843688494608820398992870083661562429056338834061262102029703139423049444121307235255962349935647115514032279120435237353110367564424656196303303819399449912873132224256025816669145843396883109699532059191304965671644311037833897703075563286414099895119961468282937129208557410527388836862509777892127001599083273943848333442671887675608935729526823959708074676568535697789438408058380043874162537057343627035482832145445792598821017353164539918773599818250434388397212463970455668194256852662435695931046067762065663267661155320064074517348358673092942778286879873997828897321165795800521723285405350744218607249329886759188738137012304844094369576595249232069160220654892784407119857484949333824108593836763219547091060601652385249901292692333625196758147797545985213004290724684528906462338314566819146982564580784069200695290644873551993342462376652781293332597064776288780952455785684770256765381873860023932226080391725771790087754071768829025562353383445036063207738401596290030889281884422006695232433211608737888372466013801770232955889298118509228389603760518032732729990238102057724049724233272185492326473678666320062503014982760959097706757813840075480129030897628821512674656321365330012645053937112936104371754447471951434071493727911413995803935177780098888915853210521218070593841904699965316160484928396164151590411877252377634868350052872149139848312311022061644049998335524973628245180526047311383651462391513254269146805986819691617408751115040272415150165637180143413963744988541212085459108109942078518013178435146721)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [811314255221706436533286180672138687108700,696981374102783328121069743014836098225791,119370751973737563145411786313269424986795472112460389448707734752257923300097645599446664,26505456217012162666014461041925252667740522140073073108124900648956123011,3109912123005168592740819752864,217132697329763633747677229942709588581425502020524001442095768659932683884461,1778751056525423712347758758681911513786084796818894929806597434727144498532374510,14875337457159763622939476978539970878625791232563454391287368783121359978253897357301,49017299649878937874629123155643333082994694557126652140804092,86181395446620150715307979769484330638608357336374917947086847]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 43069924126261977774443772389462833762784543683675056192492865971015362143698595816975056163745790886245985612562440926724146322850987463778090966599652599290746960049449864408516415832200502188781262907397835640026204773272113734048720610990917476347845966887867472050113954746069358981398226734821454403312846797803606683860289961487610537007516247922214166411037181371986925921299595795665146102963566308556974885432207871361295241355662784743908156232699620400416219146341141883807225474646317155186765629173516032155800508550333395809100056676205344241848500736810583089797342658478087273521690124337459247944388121369130627969286090867671135591728710444664786318054479363263331701925408382988415281122272492553811469933200533029434722553011735842228516348761864727740795030106738759516503126899689867569569985702829139193145588549728279851785373177514644422623027926855761610302627950788724564479713648384964078402113913473899981365105593802987228450403797774991598691210854539983256406805191979919794543698388771402009905418127027737238434300512732817206004992869066341301105156480494082496859255216886716199496857489310911750741825727715417989485614401629426289252367704994806504013031039093938204490462534426962186785992092272463483612729640832062244693493351490192421064888225049876034470413667191145110725383175192271097818992836532234123766386539416290460503795837977419333699494591434194790948411815877939938319911721743013059002849392958765896275912403258312517028007051057967787921312530218864554625572383891061711058114529595528003407580806321136701091071192735063783838420657265246384041649567758622246983929017051542323821004215491317431110244680742704785667948278468354140334953404012676940965570129072991469909078696141741107498621921397993847066350405278422912586975023388557939120382984139311321656695845878769754797212166965864069421917380594196003276273400590833973079129631324779784733854537819102041331253430701930713184700528390884897486953948633807936011847487847930058849280594836626653883595236759030198236071427388307620925893605524170544272105488883589452001750028221549491776171706715477123562134256156806087770870707868357504328884628489769115827408666856913975748077910423311592228999307758061070188879336581894802533418035025128081646482874125525934158108958876448377823105767963430253387927448650516970763288599628823734428597473093036536007130038839991109061727572740048622228109898253500267185148132642731407883067832443499049674698260458928913276881382759162452554444971799777878017079459359831075250628562898303935665665910986408110664109045147116783456806605907661049788106329006819691971422456469289739652109880164949654632340083758347157018649472110013297966886176365902556276576108820662911663278770652861058757477400792444761509740460448265427009347064362051978932)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2436495720376169118737812445401,309521316328595360207100204,394962075606169735233701794659390514015110389627565502909211662767,8544942336611996992182511974072549953666443157666204898338662090198102350238322971873567635855811,14571528655056271038069575408432256811517789173664127512373497934768646713600266525128,977885200168858149857382762295484387107339807975262402017847254157732244974952935177235388885,309519249212351205114010075,4248750463800889492696113764828,8544926028386485951320157565285101947190198796430434610526003492109197197390805025679930207164918,51428000985343184610379886910881118233624089786567877720824319]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1073460864337033632698401502230710539975572046004992191482025774866862094784520608288260779937965989889536130661248608790711622133096129143256632375470120264861384506528386512402734928057398127014754080116992719484173696228809372660158592295395272249845613166561814998216178914002397012278820823389102430328385218594038043728393350773718702858413872790109812447860203344185110953931941614633733187607462268717063337317719227819981318181246633055221731227620736234954343099842559222552428124855202537816626850842758276966589555592429605196606093335557224940651870421095347684010631605581669203673960260794061944032917169865735553101116150570530496215525758880610498170177172819721249017318844698891432633161995183018623872636868266402555144214942855807682549626056828136510283452005010556180829099951363700862754117403616384914554467274487847416307395497030806355463566133412668080339579184417051456182034464723679981959178958693660774999707297581904654969668749126945076183310760726817499986695106974624174364096055794142077425210294660222150504963873511807462811813202562015338944478493925915026593843833732726747198532258467088236786211461207479836474066868685812614421208733269620319263604310106042072749610281321574101626861312560346514793849897526313418335085486354744136461699998485466696370836933033796296803548418036838419536017407901965253004350959305663195600583961721601212106726116788452860127182342787209793378358790962578560790699074074723152842399666009929822520111700672928962435921379765786127109382935258977620325075123835027921988001021248858609735940797258668309840041239200141202207114906020657716886457404066134825666620680498620733090787211646214005743028098911907328394719287808650806722610676813670056185501380800571174043362797611536799341950302594526234136543676740543944247619972650372691448312911649791969112275086945346002936443743232594284315065459656660660387364995412748468501531267740553517793685465843325332705361099695349662329758919871235653608277138184924557895925851920111535829171241272923491314109246588805154355046641851083435279308177716608927003530044101188600256728904819152149486506433506074013926657405079057411224253988380457383946141327351612878158864865282880324768179289299352416071801617053258397229887537205701691096204807110938149325792608257565939365633626682488652404360701791486794150670069755149877857362340797678689013119646702882842658816175774128543379318090038532358936718271941706777049120299137208582585961584153042424531091182830345598282334573680189926357808271925850671743007737656390911414089427357718037795788293615590699383800622292697254943817535060934709969593427651490404123860368635015620579605081035625851937777370865040126136655153991522542215158993220157755786485570914762827874173401276796806873520155156211450327999242770716541)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [546563342490525198851265942772550270804442704161713023671089268902365421690510503545806635599367672617524,1778751056525909025943363173943546059199956230826286627828713119276650652832291645,204710522983212065327464264934603610943,119369962742252636672708482513572487689485237814659904009026469848635828156417908920998763,253892933046530587659153431943856249708,1778751056525423710701048997827514882812411389643194177657026692787896699551931306,1778751056525423710701852466849644377950182370689364758958287794284788095969582063,1990830043823032642663236393974,31879288672606024260599,696982702600483597363175713735588781022207]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 366550646364469556547466801797510043336820546422718229698516956380791167379016721110258047023387882359466916106186104223340558563649899204493148983190641382543033283843481424636730711950850356028025983874256975500673876042378420514094580250458681414723382857968489516715093522110718083239608292750674074202905935221999841228305437636274482405224690535243769238702965353379912344352283329735861315523696750316086145322327011721655063795972350608284201763722188275359018816887971916876610688434296068948159568823988978919361052690870990199787395466592433854923555741935886793356115019927479596754039030197166709696752074941469021938704448962236779900207677296219694962285059992489468232608557028619284914053606168399928073488727253956975892219291346312413442949843022991363059114392350150439873492809786947364241721429067344885471731485232517426525540212170160128020507267719773017673598422186567787451778396682776481305734250541685748844719179239700764714758198400741828809127540757675358633646034920430399256257240958812543024434472763361353951949555294074153019740095554733896394545996436504305528357332834895685902304892323199494111648195674441959668998261747972700687439056794522781574116973576827962654642518500616581395041177607550785695093393313613245293983066203083517813602332404175669469782284896454891737734565862015449183365943060772794668854043617875307164266330180961146481863533778182936345699414690782301001647821271972690265104494428816026338231970247524095252917173971276857303609842407301450520443084966274356837307446179867919506336357879557941150587216686691109028552214487905086853783325635927377818917781670009332794956004125177355276118219771151698888652810875574312307474449788767846579952619096463449791535682820730701688473603670633615714539266134394327072045982998145592634578686107550548102781132780194550674141817225642714846371470009739879431207119053897733877534994266771862336607577528509551156348494126274375077412153495934041438524481190268757897194428450292372646059711853705624904150350779694814804808582860470738426323092383027908081963230766716985812592591332819000154590678861060508755532924058040718282035458693526311315253836946551033698961659530809295963188596320731918684304779681520983196844216892932638189427151024191843785942676048041146959006618431383292383865331408735618459439155801155670658816816054755833553659727605475860884495884251147969805819164991393669002794635429368307784169935757548408450760931713142236526605504828255126127614667750535477461070342583711177589235100302172821109027536213752232197794354839538326345254793651364520132763994514157373994235398815825563805658459675134818326795904779097644467442767782171540671449777810032523817320855501156630341886987783623463945951727323073909093447077718161422224241204546502789825835231227512101017512807229002533554488956548110847359781540)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [217132697329763636559990464859105557806377308277103410839605588257198754946180,10618087030104005717689111415827050538953965968881645575307,287759176592580082392259726,287759174430843465161399439,14571528655056271038069575408481344560407721946289802097183856404984352905783407467716,2823691436660047872844915183176803176627834308787631161102243475737495749992045788,33502782352260217527548,1778751056525423710701852466849640724062230123738296805568132827487544881561132327,2436561009454392650077930544428,2436561009454392509322188578093,1862077026182183209119203614002,33588878675793662202545141379063185,1778751056525423710699441888131779040256350287758993434680109167201067608352677322,1778751056525423710699441888095860079445035886257600388081620031830358439228268001,37781165881482762673637,4403974305587989396811720736959370008954206321094559101652196120339288635830934129543142138075467099071766015]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 365175845140343941186253238863056670841893538682264424447084103166913994855795924470290737353396858150455002422920360622716367787550032960014531709641279338784005930943517024209400394256545516023876628784446100031264249138033896039228053984033805524790684473926181001774346837178090753612959879287380680746652192594961173054355241182237122567672420286486234617803977700834430367412029517890942623303007335225946179799112392587334883235174100451316538952135331093033568078920548759813995092145523555365255019957775873115924612114710910426372735228223957521289527465849152476536427910560159012109970895117633460689394648071836944992757342959240357973556378101167626075547298284053277647466224091964285536912678726774141269748887095751826863337879195227922055463408855222871737049234064183991805539286460194604286563491308348244510713132515245264239115108053475615484043926917469926695438045531969148600136038556903943345099916630866658940527335889743390099470846387560550856239042143656519503152843955065536698630477431499803793629957330794479966861809419333286903972397885646887524811846165421118094779881030612814942398847517472467824481005493476969369992580037482752713655274109619774740932293143898423043069578244305969833036469912837865447915053253467794348746827706550998797529132835532512309176322820042812569974297334107657682468371935602664432740694745736142314837133464869149869910071071808417594590317638209729408431437354659769299596777362903090682646030410520951537626250003005426358035376451635609788620915928840610095294523087355153090121741964291466547192971911793468633775767184245017876232435816390044016904782733931215721351368137290023923416618797626233816635831791620600247366250267472964979194934780784775981232254953439041372910274571755093023930879195225629128418836625787763597007476550268046498332221504527918544443826858168268285244610580292638437045524885325566999562559759865874291667411311627438466031755773126938524494237997434267504003366361370459354201849968668931060348088344070096884113718915710290588585646812840862142557304139518279471692081224639104708254479713234088226294468068784597300432198152544144907477675192526776869370155440966696950053644945847576707292758419930037594953040595831146326944906930446266105548125715784085264515778733126593626323645884444338877557916690504630852459091357840365118103793116580482269226063517567023080642047925774142519494119572602191656886109803106798797618699610123040766882400319514923351497195961237574206792826315389682719736808616355594774539099751882154073502844080019717038368431526627283566363926033095943030025161487697625714000249854379405592030945557848287939075103318040517898696680737319449521229648066564406821550554289522332320814841988621815095317604961680978152876261975903586527794648587807080287669475591609427805382057460753376220640470382101968)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1043084776214042763290975511452621766190571204975218396685374721846684069635492265312484515353,26505456217012162666014461041925252667740522120257569998821513846347193948,8010782595352774298382956766275213257305694115114702769910610572353050721724270353330585803349612,119369962742220972454293916459968990124038474306973743463577095576720616768459604616994451,19960248361078190906855340584951531,309514674455893717126700785,217132697329763633747677200010059483774402353184023250482679425574924809330426,2535598632220308216141518102335,2436561009454086264556117319524,158196469005401442246895086746977787749,4110115682525761090597178859366,217132697329763636158255953790704100968639834123859370054088042568286137671583,2535603468217941781359764332450,217132697329763633747677200010059483774402353427441883541292385381843804807082,411425555765044679988928029286156438114335297296891491051109375929,67265970569672969448700940727379318361854971779830784255154719793645777604584182537670678395755618303]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 452071284572538847254007851408573676215937721237679100489919983560671216150352904892862614015185018381765883479998581188042142155710027663057131536276240361201385195268681701086846129271974599482185864579489956350451691604558738471464569316363864266628884164172074923513104647808451877543263928867906811658543218920203181284626942122121334953767803112475471150546763923424789827904744424695960554718811164239471248256676430582146629995242936070768371143282712446010536117062896217743984314835417922582081374853032007014886123839904473411175566351618457285887480131412940504347744212585719453494152512119196877861595875296591394670426152475713523508604075449814203552689328334470067649749868639240189879033357044281833956101309693769583001736101511730335010137112754983531936116481179663550701184304694860970631450836652595977754625453403442464339817488143109262945976750897146267061730440732803242047124852930688631841937203154027841888906850368429789911302909639112445771087969666874807270035309627843834460492635312396781523399162033249296690692549737702584726169159978140019233054170914728273471666809415049033491130856524619113719171180164508248563746242021353762891707390132910926887190350308505386644053059660011421899284567803484885316636258650736630949638456961122178305315729300476904584452776509842431811236059750560862852036653599179506239619148372770017014616831940284864479431260031404785143329844427291990750861823752500897421360819880604639098830331417111719988342064012895673679976323082284158228803070396250093266019812033766350929878346472150347118420280731186355531339215758710512080026013845041956462252781769766553578283513308330299036515400128136759528197249125230732842885381486680069328102331029726614549366671943175513782296667517413950354221732312443750695960685898128182751467678317606673368533781718522114597011883535301096197295072987143796680283301298944994585002439147342270941809334472882122526314704573391532022673930581540880550506733127885123056853164465220678621591063049472847914377783575599356917912500288156316381913070442937415758599361252794736386353125821367167026184144484972969114103246298763784208345258179747201443455210781205798069472231810022190331667535498238682757673118564586476902015540617480822261606638859828254005114474304068320672160559019015490656506935265563715963611149112472444254707375167852258563194781592668639878213122419840691990597775337031901014269932301636022272557167146037239243107346930788842467383501054924259791528485007605399430625034704201278785038938718328576578383180610463104646733422540154736314239177769989238694387509153640338798431532300262905421844611786316793798405581873424132266359906420209128170821114850607492192268450571200922273532188689908701535459270696265107110717241455127762052980777470449245899391798489190957147975857571115916649337044060209307727439705929494740609365893)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2535598625872718559214879072289,2282710795743306607825589512445046743704626577563230667620571814495091077220851863,295009779743183609250078872,166173459780896679909233674677873631390,14006229272341383121496802403646021176999370964,3235529323365742471034485101849727090811764496325907458579444045635982,3545749223199817133236352672143,22828138234708842007011087445182152853395779172376425375379802382716597015485851951504,2089885798704472254186555859348,309521315283769035771765142,309503605760785995021443480,22828264249068789289849639655524701717715628321474336040590335758486983847276071281056,2816280742948859636338007507418720480830456493252796943981997361280118262072271265,18300791544543574385060,1018640344254928505708991948468571050828968367820682731341554114660472433788373731052933276076,217132697329763635957560358716841355293342419031933595870681470035467904672247,159526183719609022944334748776437932536,363700099997074771119947013078702395477601784500303135967370207743]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 23156146679622191233197066204350152189266002541478366850168479084150324618268872475301026895467832866498058684699832142387755521179292554856094241821303363058369533858457151828869187013878956528198763549026242881193850097479799006369766264902096344423846322428376261736829479212042214496930295971959136123872641568325028837782479769375198234800738681576553659257811676788165544004157086154936943695812265797583172702714568219144933509636848033234079049221579254531552748072797673267499601867687630652978069873061235727391636700391156303974810608888903401544829918556439816532924069984809756055642862143313819583030303692774135967803094671717243101166398346444759428255444881768395548192825116876813222385338036949329164305783791308648253255052583770331795166546133502293526024784396160927362515231857979106423569350035332218594391030686328018108984207965660329337169902203438950328962719739366176721963236715364392098523649818057714604236127405537158979545173305665171514944103540171370450963582555587435055477620781925132926568316124411908368669427115871415174871699427931584592410651131845834924003670371405532242694869826518032574449520816040540926661641979059390931983925851303369163855503525440737411722495009489154993139041909469196768854643350341427647821613205912021417584735884304149695560085139945271250366154864886408126268390317308757392618991303731413638657374394721563038682530697899908045124731073750184816743307336871722998449659439210605418695089493256940221878492633248850550485230493646684733772762718186749921929123565440988808465134739782654262285696560014324695814366552243973481434884003923357707257322508589771804955141249728285517661667075938517674812624154641866105645707367925468872520615302721283827393739963569864006586174655983585512775135468594254207346143023768238203128755868153646722653253821336743794392819476081821674425955322849447962605623870241953225135504367642994627197370258532082382699734844325294700551163366571030300917476503357021821087625178245451933992714721380604750464465537393326096910064051390970293023106997197447907833204685568756726111675489488647853424526940722594380026406380614983252721048262640446989941024494867361311924736564068790147144049280594573590404522051128427063168813314314553040555482748602310815348012702261212951261470960395795455126527347792805527067657642655792775897394774000087252553819527808460760633828262894044723432315988971034599821989020689923497030204010465243209419224716280448958603738370818231274530291899668858271182345465079778407253645100649216102872056860160879522335372516471941394026096917921377651294729571429361372517739533151803560322988712693611442018724836525593763520652254431840027985875948394915224936795392982045164904586267788562395674314429443575840757645718726754282511004656906867263420419972441666384906953095158252907192312793835131710503388229285726240437188641699136181245672)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [1236219934611221810150358181034235354762361511324443332,1236264515272755527728561633639090366117269122737332942,121361441212643001264328576654072553681182168119399551385683487292244650908378466068915053,217132697329763635957560358716840909262098248261539558592052540672870330590125,8211178061981015533501617072485076970218577506526799845619645325845094387287947563216354149327871]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 37198953777653903358011628990215857164169470168030777816309341382273235292559906132098084517600252937620956360946280297534018855695417903001347620674252192970064795738602092431824504670132023108504207616796912533368921844239564509154134235128327178738426421566239773614892236423932111607253984008730964235159861934497624246149248061298015774187656780049131100338498274296393430458243143622926481677313312457324381539956225193870919213342200583916433224544293288556978224182670423892973398292781590749773031108938077004278211869296178903023570228197440114213236674993316282263944834819279152025895849432657564811364552475218009124148331004402528264481364681700374969272704752695134830550974457122890984012803783190565428720445310207400359329765283847323187641607336045732297629185631829487814115511632072548289268467529597575898404055516561003862307765769280547187093632599411901514420348980025147171219373004742292678357079331419389394222134039605515991012748154345203362081830534446168162660147264768407693392953515583866055086443943356431078321215532406204935142999325879293555491516262751826978100077023516856962648175973182607718798505370049890347567519601343652285227336536633198696599579115045676365107278858951620848616952599796547004107488726923705126246186305315722856350301169782544296844292053633810771806660862786199345865002504036332475031322955788916925184301978534434111951359602883223718796916922862326301410715082609485501681683703213154499720743987296059298801694448465071188714166343335459975587107597005081642110187077038121265286582054723905104872478985985371529819149146628999419846103163456554440549605550551076783281450513242182814059156971900174503430486334257715535055915397064133028048330636709474876160825644818434299338703683022679952818969787553983300710633385840014806132089109127224548243812805232386951372655343525076352425497983177386695608263666629679827070357786531098018759148679253670202686271032265283788205249754365312216994005810806873375216720707334981449656500197104828138697889726008225375200447312910734593355605242920573687064025974457837735080321398803567805640443982158626438521801910181799608383874459368729637320746629779569935892453463357882468100258340538270711132615818704041423709237780517517781723253844880661120264038008919859460743235290986862062025719547716666820573630602033426710880045524629485167084723078012614657470039747720668528136500009552159771868624865326098792266420977441122144146577486769230381860611925606497126958102085620496321640365423170533739665789560192912688417139494812027867509233539802651883136083163494138479971022652523625288833709218526819094330543866025507048781111420801107737428082082057738974207709302439209880626904810978585479255956287693268788335733606766071850683613688803781625793965805771727366800807121527377862827089529425)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [26505456217012162592475629726176868806408477570988714320170236365488710688,119369962742257159801207795149182686519329669826228428797545480619305084686127094787892419,217132697329763635957560358716840909262098248261539562219715551318686970078416,977878734784570653091383829920555918945749699122666856302253359489792528154202401471787066583,149211542451591048917463996417800692231314779092729488621548132484318000805680168957830360,127329320294142283228871401581132345889768957263114411982897109743864571540370420633887979,2476109802223597346412715402477,1778751056525423710701651771254566860870523587469752216132074711572598515227878733,1778751056525423710701651771254566860870523587469752216132073973702835566845814125,1450488987116510801464603659434511809812861720528286951534963667885527590749294376417791763824,1897354722761518309456347278608325905761734037598216054959793866070760161511662966,2416744297419557916401938359672,65625399026895967877085041741006808933948924852545085966486092725734239773345554451610695669855708671]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 51650292565962344110197082733831564788089403841362011046213644933104833221300723467477633311244585432368317065997512914974026082515587624956838335633172454372948334142552685508624407902874237466197581671747368420202037039098678778955470724921199251626307571566707848198518905540628740576624093872902540738904195387524818295684166009531015608582136451717640274473286293923647101296691194326139365971482430024477228207284391709117722365274082607176274342297980872890155431946207665360239942865325132047397291776090123422429528497247375893287488825512904203023949646824998384086218654091548695486717638399540850393181817799901213762747018820133575754423094194585847274383269245022947090174997977578319514248386602366940909704143806389484465945643676250799697736819667350786515993730166908796046654245904320642419975823302614360953746002688486906920298165025962104181581474454150193305104485002995290197063067228144773132507355548985137980769152475773111003975965910363073358072162959898806767508988202202489649550640779489000357978665493415350635974026630658128235237592421609839287701104855841972429799679018128219533699567941513858471760816900291946615828648966011167621965819226311205373454063298793119012461028247867131438605087909478262903144227486326572155536776048385013792777055506240132585685041069298740758661678065709151761609053852941710736691261286419420593743692008183399433954047675650555017067050288371151296791545282253526214012330475319865083525437634618303905509064480377929905189131606655525937240533972958831232468866926297152690558689958531119864246631064187861386924777031298068878239299196048107361301501796222808058470730894862318941139161635408558461555783824268285437291692254018120434262873051167808552754232853437256508366675662578560500235214366247469808746174144457419805881541249689267619135648767467631603100457957866542628927361739667335339959362106312698221937154183042750725976001670583802710181026699936531395723755321117140758815279568552300604926924507934041397258290212298051464848955945034426527798395381995360378516220198580053505327433623153902488523754706532046664605520942568391182474857298133390809721878346911319531936747346969487372921582524674088857887566104142815270129282041098870256690986204162660526834035062856675578158464599922323262731229918006618315652350389938029513802109336252104120538257339102204388784550733659204910018015656862193736550874663899752351287155319705897760687232448635619677814247384680000441386202543897781187295921726164148757843401536840964066555603722525176580893135782086051772354913708285767509890753559767607797904511004073204121827406598688131983567647660301951316509907442666048627802282492056323494905075242696303345991561477052296895876558900506685066566035425374810671556980194908563326912980750293776521435272159113399308176)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [19960307724162634261576700943754760,2436561009452933263878620210909,309512165590534122772391701,1328619227213506236057356130780558743201618,3235529323365742503964310269308699805469784859739833291018813083412470,2282710795743306607823781707145255379644641870209346849789213431296026899934504953,15165900693751284091479714176563541305088174077,2416744292843810444878471686143]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 9367891847730971133215016447748316041653740173486392771369346346306009472252796625439997852100290848087116668053122728854780410017465545771609557975893547613648952187759142978553323867954624532257253498146402169887655681670336886077935684011828711128612266073898810803475814874614598357059812812193254177667439870544487110221286072597447156812108268217631080633405038180169086114313283077210436463641529640295315997344373844278062511828921653889646277038068411743845850585242221382587020318734237503180097365361200462905368040734462443094426910621161085468547248504599459657713544497506094368900598122278671090579712672874239760568850303028766512595563809645869660798810661596542245321251693934461736637766842005071033287253893953736211668185243829539801460747181757709536191359427299046851371875539021964770153770727874148218657032333647239245829704264632837707024603814084058172455890141614988390793297194437146660146050074252086679804332696027183395953679903824073876280907162297767022756523049085359383392689302306146863824483995136398547142343439346263775219945612959146550313977868032539084577938647030334910380161605506794534765957542965412426189181038435071266953695910929243237666527234818544696129856800081682058905008714699223778263826983673159385246061208621535745424911952631089203735337325741222939111588529080424262655206313417549477332982628269837873488134136063030770964028550817126145191175827272087544053673569391544171051557410185803807043718883720026204619126649625095918931269857049201788233892751221317681141804613935920065356377265233693695599072095141162952419964396085380666746796414625462183906479634386150441003821515852993742419318654006308302086592454148964529417358894782523583542690248012304365150256761853500304336625907527644402059559505709386152243885456593590587908562471131728235942470012751986157327525965293940554881680499437648635938481776277022394173669788643507920085355738180251491312127298700667344816764106009500907383151507734778351425871726960360122921293100299683572971955060842910917518703489021806070957240068515159953738523068335632496416669260459352944959216245470701886694041274764924289341592317956289879069274151751468490700949478104841995912268434218719272020509676576292253741650607409575033901988655901266481010198441202481949068005522551054547529358436106898818239733367852284470452276405146976746871855210659500092675312231376305814820207252262155128242979996467754373040878199940309861082429122372301184587182797336159994797399296614987189578298932808563490968275674100781771319037916707763767389138424638325292429230321852836223712245804460767307241668723390419958979937374083633599379286860652330831595877254293152500403551393909015366767190417519004566803313668655334161400204997796304168609008148293832338747142761046201580121689179951541178781250833476602914493)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [121858764449052783599106712143856751475393063959677942113835792108265781441651359613905038,2290121489454494844333100084256769297239966219448359442008422928629032048611223811,2290121489454494844333100084256769297239966219448359442008422928629032048611223815,14875337457159763622937831072248138607836067377890373793202749236507620731672169736459,20771623922597570891108249540290982,2416739460830547430605557754287,28272788565777515015824749142802827320199166868452215405578233567473756642,26505456217012162666035415687739534007609134874203556166995468749093399013,82967494856094449565397930636747843243666048261524813457746415,163514354573912641961539791053739878897,11463944325025804908398554343401751285510007287,297431763290788651957250557,1778751056525423699180909986847417784717090760768455005927085156460625358383671807]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 2853620571007639842391432313888336551692205725897686425139294707624572639109360190109853271791575943742976655583085854906236567188500311400603521780129692710443507614540108059635944312394602063480506518365105395140685189594257183469978983006143396223988299887791880223987607944026662179119653705258604735864722260377812075035656246545716884154892685401999047014909622704021869639421343376310395917271793355307616059575842281172595619973473593554235452672777386136970417887892160662234875681687835469538947647831054826969098374068660996933920522852091979571923437916512606875854568932903969403705408779159166957858819852890003178711453469623688219611256804853437534069054997821304197965399745524810437133238449438778886320826230449417761231459869887080103619870986219230087924418097215891350867048496137494219353533750814840959735357137699498049484343427613514234999834052729093177318396483383074098889397035394402161294261404242181066160861292948331110183473969281359789663242730992816129814136254891475535363761030439783709930874033734702208728857123334117626734299686104198898130561024009980205785078206641386933699657002405911074739679900535114492499467070526689029509866065146288687908028097369908853584271258206251735026123942523167597931336079082033914452171822321786741935226643721519866622048796324380246650858796795785535837978878975754289771771877746677167905052904211914095017110130135597011193457042389333488237283583721949870178233068516448866251950874412253161555587601945323220297508671794434304477209521508238589617976561397730662952610513628351606274085485827561078367075516086127847272731280782246818167889176539158834885053714163674327122869031152588720409390992302454146288891315605457730449212164075723823954963870628290947373959069344249297540646787682787828010852118294724963379872793435250877878408197729167619953504419842401751443757237256641842229960730011969374231445922313205449775718465340338740416351981104763098580405012053154442954618876057776295952574746113355559808120899037789531246478561975997181671333975026181674620443063530647352001254511953670628940709737765895130202469917241661876887465360332919607501677663678459764440680951816612559422348095800534201576466379713081054853059492459434607827266906977642583205120502615964861001733421123092756972729073030527158379600578190654726688540790337101997302283666281516311194105264592778447074405763202794937826156792642784590676267855946152260163652461327387696479495274015785730445326303371527073212099066473087927294179641019264464602485088661083860180355831312436911977667993405570804666919179434413250476982941203007702651882024974053941328326624006883367579960614995151111813224122573856759181902084748754020515845216338327883218855620843583373560426639885205646653504431028602342769065216889797798823984215450859324882868818223098924319157703066462819167739760755841487135449821304854277)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [6973033208457190630966413119488442565828326165271505222780898080428815464610277089176471728077764861124078088,26505456217012162616974603734216809200273417251454930711047289831802464822,3235529323365742506954907682399512841830251129327994345431813443217975,26505456217012162322714501954352964327929974694480712605442496770094328376,3235529323365742471034485101849727090811764489072352612949263035329081,3235529323365742471034485101849727090811764489072352540891668997401146,26505456217012162322714501954352964327929974813338673593175686049640147515,26505456217012162616974603734216809200273417251454931596491005369860942396,3235529323365742471034485101849727090811764503581380927722877434653245,26505456217012162322714501954352964327929974813338672560140003523395775038,289506728549507500721617996911415549107576435738656078661685609030619294001727,2371639120277565445911494630698316178289266161571070596396528804578944413040831040,2371639120277565445911494630698316178289266161571070596396528804578944413040831041,3235529323365742471034485101849727090811764503580495484007339376175682,14571736157199804421574564450434110116508877441210484198323551315450018913493883742787,187008108418734833721461788297197612303748142426309205782699727242807187425153607225240132,2816280742948859636337806640136247151015857764336861805319231076799649818308700741,1778751056525423710701048997827511228924459142692126273792936811250907005613697606,119369962742220972454199543481191041159628488154284373771760879361557740011076582946597447,289506728549507500721617996911415549107576435738656077452759789415990119295560,217132697329829461161657194911140990206700748610044030479988142781442064050761,217132697329829461161657194911140990206700748610044023225400189411140771441226,1778751056525423710701048997827511228924459142692126263882161908780302926189587020,289506728549507500721617996911415549107576435738656077452759789415990119295565,280460471577842172953783693819870379796466174086891767829289397538193983466062,1778751056525423710701048997827511228924459142692126273792936811250907005613697615,31141076592100663126743,297422906277429148981685037,2436561006207351234392226950124,394962075606169737791641957535530634695375786414922163410674052088,14571528655056271051542967326551745873963234093533307269276275154030426676529571228671]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 532165641662213722848610981357758035532437005900265088556943564730056532772003935136764355219889417649508101420148428090066742151430571483049109698066453317264272570509344473238050798790342628803469350331888029951526169869060042454784130801046653677722900831901910260753361055323199099008973841298833091397563374058050307488066801715341007025140425431064123201386631846184566305806242619090585197451096172662307080413779699349777551953227093626929780766674149630353341028320720146007331660235251884427276045828132768784716761010076766277064268234262483830623091416336029328201868204043998837935566196950326215464224217852715852384943454173795919564141503451546355575375644129522001657958605061510461255968753802816885858633559430600039152093799459773697596540150880924684038240683446036403147782212169826503270708414243165562422786734267031615487956269355990775316729882071377742529698155195338854202503298881276610474885809753944964254204333909806074623188786360418093805389331868962446624730289587750320949080215621756417690922213898455146727452720021992876868331392013155787648925637793849967604496194696814556565922107046187997826970568775318931808842878989031544734188270928959572955316776293971639321767462877295885942247331781092798604538153740388441401556169648513310261316319139299979013797935406111458016942608569865847350046803648676001957264202692628291647732507059516382245013979596455130721828585067960403400029996196825424207992747718023966546870712762537934837419150521912181200769323043685422846295560112174038320973486188954448076354145079892832223445220371355879868379023540112521446775275140364602528089444895445853129433897297687505722957529757799577557588656532329581573516848943632907369592289722856619389407018918959462083837195392482157841002564631479597822191036132795258631243295357450401240913516055336024574991275506971617267954488592422401902974098636245592832436190737749022496849090205223775001828068399160687872677444459578867014788492244852037898682984220462631059142742093617784310524852156481411602167223462170692547104464833417823409937327658674362209867675867535816317061005933790478807892642016785503276001721668554166525684513202666286495773886871112650433306174142158772546629956486817851861185317548798155145710636543120063168147544530517774427753669547994082510248354189882936900102611224529840033313041533677914976721578031568248372779281837304012139256945477505708965770798186038527918661570387474215426536133042487002913146828203365218328657403571906787783917607055973788562236436628675946297826657299328314596294829783844774319271476805747444596146772394884269161644560927036812975596349484130690644829266306503991847871971808719772527334265875712403194351941328589762308197944956301481394768087350793515271751750479433239266803669068628735128279256747837423764470124269961841350522190544566832008166528721238407206322722385048525945271962527056222296749239470800230577202703718667225518603411357622813733690444604415790814198799859857098839180980)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [217132697329763636962043755950632956806226957289372618477719821388662117952583,1778751056525423687660971622485404100410312995534174687123313069225461206389255257,2436447354487362119921257049398,394962075606169735233701794659391163101744979458991197250615438651,295005645690614989957918020,137757681030514551113789514374402315880849424477512,65624331021149323933457036534136648895497087313552094760082462034821612495141373754196503310296345944,25074349141344841245265006484806123932456361425833926076223691102524028586966788271450,394962075606169741080020641530062200653666660026558957636522274139,217132697329763636760857720387825454296875618751795347208839822717477725203836,2290121489454494844333300657252199891160564092366459639311542477487521888981675427,217132697329763636359392949496203895034523705556567829011388014176907081739692,217132697329763636359392949496203895034523705556567832638165473020794605858280,14571528655056271024587956570299645640792231467994903418042931623606793987727790206454,537603269362340756013045004140244738081393966765580573582362573705426367356208720967354215551695909055999]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2795501419566167700547857468138774184351173721217751977763636665754563159608878000446195500091241808847529705394731797060038796770645123085129725751542128314489584864968502968421812812734168895331945160518687354100610293636958193886563962908005518432807738986571093617843557314172105624768495774226139782763391231021551337108980267420003291816482691437323474528053130788490188639976148637646983523343481099574072892300162184421342401714884132433723642651152055321588724658618208237275523198452354025964659558731768877096940019239959430306547775228473941955188949407516670545230873879493424597586740033248285166466081184863451519574765027456213554825894630836785951274185240729993308133719304284103714262527149067077407170183779967081059288328339271069494497824214111678565651514141509415905910343262357701642467122632088672176238287881887586425076734536731734281430364456131126493786708792148742134255531199800365437239732151463560392684616883999709319519448112270622523708415922548435204624495234274755039095405308194689222070918990420793078222446168845729969117609840240993490711980898121709052951179084351957342055384849223876546948232330333964471223605510694254990758316162131053589741916521472195269089231633357366161712847896370219178755919712234130538975984117471534717566959513845674337518028742797997701137072540787722616512235683355358109954640430244602676526106572445622063672168203204046196396685062710670397943510690377985359181320479996197473015993092723394599273348091934494483838687552869292143962724042667581555399714824432816559044904521411023116707291866514473116956006339993889944981130507639950059084547342717575243584645836253809682841424685702454566029057702255611082236349519917146562036931993736734789253978758157604695667400060385540233833704563156279434057133882958079117762414858762909486863622768317616855825125594282831651684414594207261941768644481825666949106520269845090136359145677706851773530987927414625786084353249095898000240612783714372411442159127323107523540143378783603687382595783337684433105493051091091571147527167473329050906863645680427368480892091230168912502770157431456218459205924438753814507340729184984817208995533311186943713018318801572279343422595235503332871817814722275218805368791631967211037435138634833193974823294888778744817090575694750311601858340644322834250298715431232611354577326583124651931813858734629437992612920340206116848467400936374290662484216172972602428592334116504049533701914224545576178644639247652005522238225665330972781340456469249966635458221642705021554966361518536872317291324707426775292306541813188629450482432355238592572014451101147299466644071647888664469790493139541038239345597344535323059716215974463582029428829712486543514557866660438985891879310034332866964750549967323295425324158067960516198299124748211719637364134828150970190986357828947809966074295503774244917100992)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [279555845880675640177404865387231432026436046431452592689102001047170230185531,1778751056525423687660971990323246024388207092215254296415229029513530143983562333,2416744296533825889122256580313,394962075606169739253143594866433552899060619131205183066606595915,394962075606169736695515729537353446042612161877709898668724645709,394962075606169741080020641530062200653666660026558957636522274639,8010782595355263654180112481181579377854834507232670215904671419588139361701099390989850389704574,1778751056525423709053937330774654037290066703700249873196572777715336607351893898,119369962742247208918511985240014998826374469227191375148148395876874707005429451309641616,14571647228875269690874876067646355333333289174014374639329907157021799097057707749270,187505796202024947612071320009856215596710482529606809687574514254868446187847628947910567,41524141551615397487678525752560434849036683341074580348973805818696495018,41524141551615397487678525752560434849036683341070953571514961931172376492,2794048661815294926813668452577380790100245218040425452771274349847895558490877879,217132697329763633747677200010059483774402353508581429102990646829734626652091,977878734784274200916496243129520473625637950250692780883013190530779190886587696260420923338,1018637358129985264106456241784966308096703701511189935079632006644873636645284213417300651995,14571528655056270849318679531424950319215138281147033971137369955587479724977434587106,217132697329763633747677200010059483774402353508571523164824724558277084245995,1778765530868563260511677078481878451985053325511297535736109663113209538004578285,14571647234303355858695178625923094456858985512590487830716169872534907365007261724661,1778765530868563194684263073996981366729206316530993252716370783279105392350359542,3792979984814752010337934083620676563259764934200495111039577646566116854310518829205712549706107699373572307015099510783]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 3201377666964722828229834686298661172787308504364661825911929639298706567621670085480500862780807402730925042701643922341521457564613609280642666018076830168676427198009476433425439198387226363946996488760416019913395333373048970909678564812468723230355578111697091567014715393962519027549606038238896750499540150556783098091733562982115983322388019366711303985718365579022144158087624225892385153603650639997720931568197009470636802722860807708301524818307442701740201847697310865034462005728663399693046217824247447990199338310629168162493958495735992219788055652187313090703960412005428901431543377664553468870334891211055752316076610617183738647963607600651463556845724352850706024951595570615608632298457257549123493820599945553963855121285036992887555348221979898815343962549738033692108002466554808790375474593111866543019559312180276819630361723058420077400765829244649603203873240851105707630342814983362934853688323010998310197312124960055191516700646322858739650821387997946918024881270105095992932528890816953490318507544114589021515425989239893531024330548876401882066996489828840163192993522122136514899374753278120277471572887557481429956909090613171493229296885896696697261713711779711397849473120985830428379799567109711452164358503866072622863773990347982687395565915752244661321576375384608260296252018507217067721696449534029301620568237073507693741062858949455068171213126154098139050086496078023772348575613272517309241596187392314323134094481243817581217863413226289561052902376016109667291619974050166623061581569261465081831241350180702179893601128284448162726712506267082934199777228209203700735802421438849099493470197489123655162084891513197001920358639368321868773534716866089426863657755316301280345135048864426306566648022053340161059571828709931883049426583911588774232346921435939408130827864917933845394239316391414475280482899202738830264363054063918478735940633093545945968769031371986460924070399679919077224427153756875919339285742415475354208867621233712481745397494153675679785127884658497817667609311895301231653543312882936780963367921833046387245834745373694770179546536430368339766288953790147106893181046608546287010526371963401593413388178178301362415756518180708203917960311676581958511210174772257509734321296272910550278977638626464799851883312859006792723887118395403739102064894437015678612838738905619934191677399594606727379719465312856123878135826330579037378181899150882511262822257781335679771622796503777123097370627704189590011660009457741934394550369874094792055123869857631837912505455058603432887156225777105995066759578865420863175283230180966727006125352376519757640808706643427401060845532492017686185309532922577129865382741591649456455563987408257939805385513997009977536226754204321622057911039301841741100883180204250208447695035039057862623256299426412850969613513107365615951956048184305274394103621896)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [26505456217012162641494532388071030934006969685850205209264444234550669713,26505456217012162322714501954352964327929974753910297119289870974251233789,2786637968104106690308166970180730677432238816732995764502037403252097998925001215]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 2040760920541782391672276377983155347173802367847077976329723665366901847579869085640687899091592091317907229558601686525723529729009103134400952381638703560648962385401892219710331101409337722889733453408676078992887616442694513023657659212865681873359245932151620685190709032592924742747876296279714920738482404276669055381751880872120374740585445734971042923621452759576598790568325264526238443511121370913336726281345595414011135279396408985240690375062057756764998830797446754675005548455048658921095739692164133260611846268729521337546088988824432083580460004697716587306775155981504236609587537952382546251322775331478338259589663308776351943550312993778158376468457918947761788457397922548121756582502625099009975737183281587310520199848576757049309272024796719197401941891147597312620367197663529840791136841107290295281600977656218048510997305921727659827658691298848783424015119336533122275448088580545226895695145156644801798120254975083085957257575260274979702922840920285801436426829732326629143469143231181884498322800084415901469947267172116359209421010541784848442480094855706792733206998930293662347760785651697329462064545166565446662942949726520725377045315026521407579137566448248906867896702958058859426399346071064647280720336583813576367620902417221605807540892567192111266603884088766204258807370447212957857010528170907473015541460546586171549714310954824733468924449948712594099321765477214718479566423411866419225187414857173691400590088088474737062957552683567066888628502468850900004205759686534467551321498837620902171174386076064914610982819422242844980005805709179656089152157302043357860876350161150831150844965650491894809659709024374874608219425632703510945693908069346861874636142312816846483482319823947440817433735635277256729057074998620504323559581191787249978151570987990098845452601762199949559063330392210540162579013695898607481757382727583142357385115949519506290458252960612229135414173541913426655910473394061157328770898846361132864164116650949322342291401907227313277350658984160488777821763902801355155950584044593335869893493038748843514143695406990823582628049109823987327051368604902278499483388310577134745593041345263461592636893819363370899560090345532617302329974865400772554321256220753906923173794465023243308581417234048345945260715091665670557407307183474018023142577425653324874517922505867587785451287528564863943364986145587150106973805415107893573399315327921634071874492425852530850242747941516360931519750727161992793995140547274456551036954799908167834732892800545809375775318565641754159469874478432892657848127430857550720602168384423161867452989893879323241008701265847763356923103270859522615486414399304325172132526293902575848810220856641190341086707270186320034494658667342336844662987190598187105730570329471839540180682831607938978031008498171612)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [48213143994893766508020238605882631105359859547667337187357692]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 509 s49 29184 (Replay.Compact.unpack 509 29184 53407352542999327410407761481161722182956337395154008155021956299986163398871907861662873103554737771408904191142008809162879234358894245155054898914214889763913189612795849877355218932969706468292829856761191658879652373795972318502068583186044592485700766657397913396956118296514639847717988861187683408028309260961343289327866566345551992714858689164256203951059606803500505420522146206662747317712020496362478172173179539927849218831859186670799185244035157273848721328422892782918246096400736154407767609484742145860238621507412433555184918036657733311925098013684399579239192508227115629167247253833238915428661286654991200488759545347246274010259200347500895530193734900032671586385124384944447359421876790381938914825469356780061483844895972743823787096108881045970828229367856197642550824129072217267256571050139669142353041364310100159728659577297913552452422000890474340896332201725908483443699212161577087347089283614217380832391912749311061450352910375736264711575594034890452511598307227434957666601607868453300735442854348584610045914428993493471451019989579938206707186522946940654173401724890969944231920325742590284863509307840376443582143834717525547211710187916721237419721425409461958554503551327688094096891851214996925674223788586989731954521302969097845428741078097846859304312565788223337418647569118040394408428020966525403913874439521711987598722689277390785085771843453885138253067770457484747685715009674887878044250586120873837004390358505289591081224551750450381002348557490446158314002792002905073931180511615892585582806965570241753977540202624686163470117279763539296127540575395129720260892789636088984579850767328992804701497237659508596536344328977919870851417358940170026509655877535040271621962984847921774683714281383108715950993991427420185637377185341109629096664805131343280648625737036966361872098782629458559443824496849705840427377672442970649258657709540862221504204709538300090950142145572672260544056805026756673177737195195130444942758809994347307088308378050884825602881431562899112500703630991778608201721264962990508981013463991429719791509374937711141047027271794543134179718470235729785330550385996337101824746661413477668764672349952474904248712675409962287772205682371923419949584488459811129874272745461628318037913179897995587592129159726936943493014113510483228463318779209004381846097695187677567131467096452532218076130069866872255812775924920392044266198813021153113224711581406503733830160678640770457065216166884321726152675260479633523252975255875853163242667288777500580760949699769495255516095495250110980589269679431907655718947861051754784884077125657604331324520903212326525186978591983548233987623710024713837056927527108105648202023750057864222713296004337387110985380622925916848776173000458808576392421225579871883110745720549139351819794496166819386568908277153767988618476459857079032150082709925509356957665)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1766847064807309214379959326416297679853070488998484245574944722813714432 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29692
  rw [show get s50 29692 = 1766847064807309214379959326416297679853070488998484245574944722813714432 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have bit15 : assign z 38 = true := by
    have eq : assign z 38 = true ↔ Seen z 37 0 := cell (x:=37) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h15.mpr trivial)
  have choices : ∀ i : Nat, (1766847064807309214379959326416297679853070488998484245574944722813714432 : Nat).testBit i → i=29 ∨ i=30 ∨ i=32 ∨ i=46 ∨ i=62 ∨ i=72 ∨ i=77 ∨ i=87 ∨ i=90 ∨ i=106 ∨ i=113 ∨ i=149 ∨ i=201 ∨ i=204 ∨ i=240 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1766847064807309214379959326416297679853070488998484245574944722813714432 : Nat) < 2^k := lt_of_lt_of_le (show (1766847064807309214379959326416297679853070488998484245574944722813714432 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1766847064807309214379959326416297679853070488998484245574944722813714432 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=32 ∨ i.val=46 ∨ i.val=62 ∨ i.val=72 ∨ i.val=77 ∨ i.val=87 ∨ i.val=90 ∨ i.val=106 ∨ i.val=113 ∨ i.val=149 ∨ i.val=201 ∨ i.val=204 ∨ i.val=240 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
