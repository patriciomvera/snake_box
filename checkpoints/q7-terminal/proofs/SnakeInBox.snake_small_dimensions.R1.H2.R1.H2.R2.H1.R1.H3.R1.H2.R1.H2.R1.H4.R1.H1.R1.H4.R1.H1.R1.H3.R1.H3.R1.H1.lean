import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,39464374276,43759341573,52349276166,43759800327,52349734920,52350259209,28589718409227,46181904453644,81366276542477,151735020720142,151736094461967,81369497767952,151742536912913,327691245096978,327692318838803,433245435105300,362878838411285,433247582588950,433251877556247,46981419033,249064399554955874580762650,112155823804443,59379802542108,182525104853021,332092513292318,340888606314527,393665164447776,464033908625441,340889143185442,393665701318691,464035519238180,354085430464549,354085430333478,490425409310759,349686310080552,490424872308777,490424872177706,85771840229419,217713235562540,367281180872749,376077273894958,376077810765871,499224186818608,107764757270577,138551619981362,244104736247859,103365637017652,244104199245877,138551082848310,244104199114807,389274098044984,389274097913913,525614076891194,384874977660987,525613539889212,525613539758141,156149175390270,164945268412479,182537454456896,217721826545729,164945805283394,182537991327811,182539065069636,437658516033605,446454609055814,464046795100231,446455145926728,464047331971145,464048405712970,55035859020,60404699213,64699666510,60404568143,64699535440,64700321873,213330760208467,213330760077396,283700041322581,283700041257046,213329147629655,494840100851800,494840100720729,565209381965914,494840098885723,494839563849820,565209381900381,494839562014814,565209381769311,494838488272992,565209379934305,248519425822818,248518890786915,283704336748644,248518888951909,283704336617574,248517815210087,283704334782568,530028768432233,530028768301162,565213677457515,530028766466156,530028231430253,565213677391982,530028229595247,565213677260912,530027155853425,565213675425906,31947657331,33021399156,31410196597,31409672310,31408623735,33021464696,31947067513,31946543226,31945494651,33020809340,33020285053,33019236478,26577834111,26576785536,22281818241,3664450022650534889795930886274,66311590019,67385331844,65773604997,65772556422,67385397383,66311000200,66310475913,66309427338,67384742027,67384217740,67383169165,60941766798,60940718223,56645750928,302267762492004626020765841,274910391472274,266113223659667,266113222611092,274909316681877,274909315633302,257308539654295,556419732115608,547622564827289,547622564303002,547622563254427,556418657849500,556418657325213,556418656276638,538822176313503,538822175264928,538817880297633,279308438048930,266113761120419,266113759547556,279307900653733,279307899080870,261711418069159,560817778692264,547623101763753,547623101239466,547623100190891,560817241297068,560817240772781,560817239724206,543220759761071,543220758712496,543216463745201,279309511921842,274910928015539,274910927491252,279308974526645,279308974002358,270508586012855,560818852565176,556420268658873,556420268134586,556420267086011,560818314645692,560818313597117,552017925607614,552013630640319,35421874411419402932419,295012731618624758158037190,19798008903380193011783305884504265,19798008894916531484673210390745290,2436495720376259463441191571659,33797930334414243958991,20528215268028465947680331072147671,166173459780902727638303594306700218592,169496529641609581827912319566822969575,20528215258356764188438848204869867,268413411801764570440962285,406217524098393871046938865,3723878398533872701722058199283,110876004596,19797553283410212199752756032049402,162181556497696458340464649410822934782,1377622547479747857947681376623301908238595,3819169040028045572,305890850151293329282339077,2476144861367694263810946142477,305886274782447447846916383,309521760167618547120083234,309522350535486500937535781,20771713134087657903742970188534056,302259497341767517918794026,309522645683402679970107691,309521760167585557207355693,38075268793209763008815,3495149591802810673,38960820573146229903667,38960820608330601992501,3603213990211227959,3603249174583316793,39551188485080512336187,3675280381415919933,3675315565788008767,593748628017475,46712951111,336094069753274360757031240,336094070185633119124132169,26861305980577678692682,31583672463447323906379,340930363831959589640278348,27451601799733551108429,32173968282603196322126,33059466045735098388815,355432160788891122726408528,355439244338615427194229073,26861594246142497984850,33945143970446965805395,33945288098829181194580,360268454363168795297648981,34535439789602838221142,367522894778619702247952727,367529978328344006715773272,367529978598566581964640601,35420937552734740287834,35421207775309989286235,35421207775309989155164,120960507810141,116561923903838,116561923379551,120959970414944,120959969890657,402469848453474,411265941475683,398071264547172,398071264022885,411266478346598,402469311058279,402469310533992,411265404080489,411265403556202,48110657940855061549420,48110946202017807438190,4143751515256983920,195732667863409,160547756872050,195732667797875,160547220001140,230921334985077,230917037920630,442057099481463,477242008506744,512426380595577,442057097515386,477242008441211,512426380530044,512430675628413,477242006475134,48701025817604971893120,4215817906461675906,169344925602179,169343313154436,239718501880197,486039175401862,486039175205255,521223547294088,450852653797769,521227842523530,486039173370251,521223545459084,49586865893890972717454,4323948278252310928,200133935993233,186939259064722,186939257491859,200133398598036,472847183614357,481643276636566,468448599708055,468448598135192,481643813507481,472846646219162,472846644646299,481642739241372,481642737668509,423138205676134613663027614,423142632912737697581175199,33060583070399651058080,37487819673484642947489,235323140444578,226525972631971,226525971583396,235322065654181,235322064605606,508035851194791,516831944217000,503637266764201,503637265715626,516832481087915,508035313275308,508035312226733,516831406297518,35422054577399292957103,37488107939049462239664,110337102257,551988661916083,37042233174465932136884,4630248007552471478,1137490387857496048809680612583738525801581997172068793,102284038587,37783417958417406103997,3763648448341628748774816747969,20771653708129330985201923576828356,20771653708129330931158728048382406,6277859095045790094953995450757033963543100989828510683604,163510703383654836381505426718898950618,1377629190455334118718071789850288647868902,39994558975562005877225,290177174923205966566691306,110875611627,101211935212,229723062631089034366751223,50825546362270175801735434074656460514076818577352354112934395,11151712112846557724096129975971703308659331583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 435400828145952004565166897290779889467839685393411357830257731156707380563841929079557709941439836838970987217236991755351143721579149042446764952064363236433238160012393791582072077037416392943128357592258593408258062456635980537711387884485911282748295921947599543181623124452378959589789849408588223760595145155963421396119746014461403603433434033534039912950522049739492581672027295096793652728671022009399229516474383538747873791636266073517483732735508431727933148961200503228650806141037182443141281950339000447462514029965086669194723644861011763895730997419443373939373529600214274730489793825230419724786805384490352765253920745885710489738748936422812919696369915416781598642024345253963771453766449352328052655612293532103158426113276450969002610091049984676064131779489566556322301729977131583996744599312306247465355050270867616220866611852304402525755132855814434097202822828194028077279365075766591544024382494601784312516615176034005944557652817007337159369395664272928108962122567841841227574307786836356342670007491880086377785155799624364101855531838400863884402545952664946330947149858984410286010082363468342935902395683649123004968573716216060989205382895267286029965953497606479650913812614767639018534263599151112921287175338993735991949730038651567864463219711320946864243604472159228924843961622099866517916532862034895759959527912787824566668364563228567241658142638349490698296199856684936803433512162581933852246165750834091463624317261037929998072902330382137562598423173122857099378905873967202945090852799254590544801230195400504708070361668102155908161909679989626834156173563365585818568149064448427946472920337401104515298804762774631380706858271292273837126617071852510300350839372121883630031407718552819595895418315248283645844410255784585644583711757960613918613219440703674018321032354135706978429401461290070852243686919478195574260575355956781373270856339545351730963059053979101982627060348536057529506014672721993603561494721651375841815353141345104838996438100862669028686851639937103395708761055245136779287308369861905552753757085450841819139811384791291182434705241070427911431437044548662389500284143792312436792733173274087151314277879108626657282415887005065087791947395361218645422300646829233971727777363177066518410305450408012915678594623630194982800235855639755463799173783022856892633513920491357280196954811389905829731003425132633051876262089707250222468449740209151857275015996437900500181978677761710310177430063057744132753250566209316703799314514020936990422381820205434457629316204081130060728425835494571661094571663161567885926833763555462272645349494005399525181787272095602266705107733334783181142235553557718487167794933316976796727022283611566014497315761638703283906784327397357426253530164852058917267389001316547100875917772902210328539017399895576730694754026684320999167282826979936174926717253894710640768880592342375489457050467413185704599437580256920835917077108885237889156866480668694098282966519193015266029489917987297885843828023838783973682087725772562374392107983988228463909963485106202062198442455031909669269457039364269507756483169649109153711971918066151269038327719165743954923027166174837271221479900791889273400547114294701610527579538880040567498062701022222521472773507637532451413339052794378229591763628761084448744375612057798550047181838127325106141193945543995235085983973498162421406469007085499399218292375083015503528345766795544599656193051338721039003962259607233009824890964084781785839616245551930636206193162317180643306892084450641278670024488530387552074692311875850580304054041197911054801219333187173224243879885893509051172129823298438329643935534577674472332282323010707020774567031818252899956287118389082030560689862681934492210142834634440362656059182990425335946685980818350030836084645117804543387079482395976665186515916548845303683752001888485142434104587244066399031454366832347236703840941677066934575216976472147139905099007466426609811358240939996523355564537763120699598274929838653533223497133066810740354751156712353444814695282600300675111648637313443979769743445977723362426278164221701154970452234424865295082964681880567127877593421858563589931010)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [6302379023699644316687729003191438910923380257026297074196,111948763673,696978715322273213097510593123601095463452,1377609913728114161294613526773420278813219,19798008903380192885403207074452015,1125515575128907065831035414509762289199233933121458740,1017761982411774255477146182161033959556580027778339390,3050500671640547503446277362240,376077810602606,297428516934245598341304953,2476177510334501907366596383354,111413072591,170159358411083247937815052924868104912,302259497341747723753034449,389271950136018,382673269658324,170160413096382637824875289554914742999,297430878387738208871060185,3367337155829752786761340818138,225989287270827243716491022666669101823,3410844678550916067416034229648490952269163866491536637975964710507269,33060546916242468639494,112483799815,3060299007143878265346250642185,631625222361400860412625312357990850499338,37044485240394988851980,3367337155682124784374502789901,4558172851126014740,4110107227867452187326191244054,757356368455954778541091834893231323955207797715407650,163510703383648790865846549596322042663,3367337155829698736959615800104,275159607076763946997125635692680581931,20771673451088921181441041186231106,305893209190821344698340163,295012141214655439283819332,766340219020627838779289885559938315677032815057081170,3297006606999294803,28042366043830084113237,116242682710,115706860375,11285505692343544169766191274552645283064910704,297427483808464691270554481,29370187000672422627866527957062514,110875743091,137392037979598261012378450374056088659063774942102,302259497341758688804049823,2297893583935381533662893151140,37044485240394989376462,4268572015819476077871829357519,3060342537476944929570284114896,295010370147111172987032529,4060590835221856577763650638808,6204119697838009910517287955689985096922213240554872804320,168167463994241642099348482992297382883,110339331044,36159041524856930898931,50824148564688977231635343229811387481555006187566011071239158,4070501609533815233887969481720,3545613823508074340164679439354,696982703249669319146601815768845922800639]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 927264511451218785899565571485176985805519791926535932817218413105858172093823846916927152741535702359516466787327084401439421067183560763854975601641374372748295008266612670986708116856364453234962013605306004944861668780701685857683261590845061831170920339768209174418449016594311770252177320432796390785402449416521206015513734260314637728076220147741840107837981099569088240461685917652747063587657320344138430147669735552590213706846177996851736746058843978154669218320089994301739860227156220990862284131809508152771364124584187702793137804086640026524777662794059898299899768860726264252337896699746310821046802643712414415876031784832630944003118998643293345093580637393619722691164681060452343020621188617998412086851910338089486918701572646419590171682219787997675395231467729162664034681599946748022503651837075966057384534814156965632229860831026574392061951097134880645227191895947248731361179549690367356592626552357576445824514368015865126814715151918600201279984634645215065830254726838810363326110691690877638701189127522273650941225066195864350475724305279101186957694859625049734198534436387869020685808419992474573135698070816917206527987850799234413090580538113519443471773497221251249127459928405358874814102000697621313710919992930427331085129683188673058246257408919051608888734797067082352590236804424721061636430848176535354345400481579496633476183475040539553254469678407161124929410461853462780191402536622808336330847282247888148527172941040224804827650543729918299930502651047235504891474593244751302383846151333313295767083276365835836148361606244242066606475785059099231751840738499257555782006052177341963961620354685678769251504316444872317318246377178542168854328110244205259164758652013138117690730386186914006384295262847750332037156701974566462874299590845308473536447872615470859061909417920687494595094236749392414369080534590481298387961944417055150483968434994209959201775260154603977191618311202874092273655253477735941206868982749362030488921140416338192478176357138516117154297084024148195126459679437444151928280654873914584277151520951740281269954061529745129340111131464674337869311473829202559621018062769132274259085449933016860446797481604654267629409495504340742207559704862857632545135800288773800451693678156329615836315749322942505786272553733210697340414738360020778514065933113826530239945321172490371239819814072227840054797546572796728205087718971143953588784283943845643927730732918358591805825672255372591573090675775177361225230587249463971160321417822719038769188301947217262993514314579755042314279096644267759564961308970493802392240168627846310467131325960851274204416641721846745880246294899355834383732310835061341009587285684151358679861201610148195457759632589923337194848976196654853433590625466336565707739940270519485851631511865799641694863192638341655305162241785635174347849213248358876067495867385253967713017228511246567961676278702857751500203243309261363896756723625655646187575062715063698297272006242043533346278178992152765132832261994631843146647731612255589271429541685554758959284)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3585227905355520340315736445966,4558164037853123599,748375440760741016554272645288993876601958342449206297,4161768112786183194,114096837659,4143687735260189782,137392037979594937616959302094109279056584875218008,757338830302491444153319368678954081610697097924744342,264782796933714012697695383,3724005351684450394136693707933,105504937118,3723878398533872699523302986912,2436545287220325404174139561121,279290349526967332749218979,3909592909584471204,33798524879930579915944,37340479921271341323434,111947715755,101210297516,295012731564508976067548369,4090301396164705704361229620437,309522645683343297752044758,302264220284744117965886679,110337496280,111410910425,50824074998909761268295683318297771276394626833337632301028574,35422054577399292466402,560817235498214,3837530919917458664,32912918909462147306732,4125668937894860017,309522350157131351112619252,556420262860021,2436545287220307378778097259766,1361292982525214582860863865667549520270589,1361291652729232089999307235295945624720651,19797929666753426852461062468539661,2505867516882050368063757489425,34388856743289251206419,11151646761348331598317585911633837668342338840,110876398873,102821303578,3179184782133857213496648733979,33798524879938096108927,111411238272,766340220626406718312613837977562046101270886901126554,273244834714931881091110301,111413269945,766340220626444845225534855122970596933469013776700897,162184964378319173215183153337048143334,25151445798270825302425736919586279,25151683493646522053589219925366248,6277859087371880773577978594453306137861161555401116653055]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 190676130919336525653985368554254461764777803436512058014908281095736020719777388925556244520491302089008728320377422193897224940047029787236668588055299216097840312709125897193382229573767126729165582608002620640507172858946783982057780674748649340969254382977607219654141619856338394998470053369927205377208416953760469835255686572451657173649059542230378255551481098252096341892531392201850963093890641435550464080919041519714620267088497425175286519420481280619618965509685229814366536069032770930113305802408401715234869469827703266545457602389307420206901576103153834607658659832846540750221646610973261992807797443938397774192622269422932950499127638312445924480677498812264177589114561511462492929729846529439470788777849735446283733782931545406186372000921082851566197833061944583695015988477709195095189063842374129544925167630296101583347812146680015903981459274547467374632633117212607740761347764914330588303001518517779081640078943003048675178770936689714568391794594844238827111273344488996542500516923060979585720277965359282570561953371089279155693956871660271716475302367915147764504724579893227167449865829851242289400992516426693134433223337647399425652757831667556522755584202537664302021758136855697891077912711604617049192846157177065607646239077778451831206055064202788573453083907839403823747991315041555580751669842383446315844263165916554227683517091674692098274979720959216919815687321240614410743198471806026685475128638998445714653926866072125535147345423974562940581283613940119740095265265797905435168072495945265868435213914919509810386323076351246649698662016079196992219114182782773231915010888520939975721530330716526498193879371457774994017259286313946328328357220666672295700890028101085162574155443934229520929492102661846364685964195059422952063922389523470531471780983507416604916802367585636239234341265282662199637521299929333169790864387480203794627239635224637508132188841312022638669115425543629968800613850270908691613893592029354021986008945366766948336960068940030564693297737407475272336206963865147287349672359308758555833326284649235508262791693298865956269256217087619199048735760739236626284553989707762451560440488925953076784067438025751218880858881137535273307457539748437484494844087183097005627613719622000543326562620946093531778635173010169950634738616212332506102659032371249985933316693616443815196688731276700397021654680699710893844193111409271203920968303462074885879083994691738240291706746882549533725600084945448048329862273355193109186362520051268705953951870971979248295567802052149163804725803811760685064092645174598372197541145517071383545485635711540585748745140689936597101817970032110407840885123503079249050472962583077027186208005644029473636425311764703117021075609245123229919092125833848901724631719642918975522144659020877525180355690764951344528162112932694214495862359552913979314782508442541908283884968916495459430514862904609937888900516386070328699174317479109019393819504805885)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [93547390213184413856520243893745366955721543816706,103894128131,406215605348744638285911557,308304126421806471120229899,2505892898568103465560987997708,17039674997348030052505816549367170410730165774,106040891033,106578548383,233350725533622075967346336,27260836212560645260475276878845602,302259497341767517918271139,3327738795773976484517232514724,2505888063750052415641021486761,259947093637232298174387898,86177912507,38167402482867231271157519545922596464767070053384203014412214,111950075831,102284433336,3179184781838709303918712461241,568767847627906144392152370102484591272705329742616515,3370306016825674210273561182766212385402466999671011361691318312376271,3179102563518393888297468696530,2476113429296366255859754145747,2476109802076077461208628729812,2535602259293131206185735329749,2898506950150905815789852745103379792386675687783576942346290768254960,3909597298772547570,124238612348590301465328887235282166740904663717876,2992907905719347003006123427869624881952932142129266898390112771905535]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 106924377776445036455746127746327420148585436667725079887981623391147403717112730610665234671933236340710374265666411483087224862103610883017637811294865941373996045399087073724292737562044040363061633186427941884249463283783673275437491142377716734800507144775410850326946586767908123519585281744834537785885147429909351815816617577851092275622319297961116744849063025305639067001023256222218822341033861654323941285889459402031500076053900894362463532022196007161085416629638090608520677871893994794613456277016476069868289293490197976244590460939095679713493603253905047712142686228915864366949039654191857044305820475083876210793337038854487048091911262951512684328517411123866909785485604949192125598074981121242029114640752802534007164155347009812594521984672359360442374944469881708817699740043406134554106242774441073530370934257032902263831588881501587880906122902888357604945919813584850492133958850457479421580851462434404976589347837183796159786634045497135748088588929725346544916833945388557342769258485319057541838450986163368665204536834296120355070407940491076072079270711449052169865395467413995187136959380272836019499748067195154019842981201167591792210670645033188302846523394639989961967170486193680034617931298493191776826096830655180470544337834214364211676150369984024502977878836064317374487117767631621063567470903468169698763200001972085036938703642824738379609578362708848278744592863278632537415235788660874319587089550113897596692391741234746392850870972177786770904126288857860070397665443271218741049358486272088986613923764962648324510719992536607530904483329367143772788403183036455708650277340543492570047562884345813516123727942915240657236028447657698213724481258457970530103687954657365489916896111902826923190802720626254975283149138800452283626001485399541480877290253144113307196950938297749543869569611164546412390932514435666181847959012516256095279673279703069596894650598797124816802069025886057543893419117622460279654382427702223577247067232536704168201346415072395686948005818567443518385882506168390778945349486222450811922292761450734172434439196746938461604022515749879239177535509981689041834751842254402175296217560282810156886607673765092626274428944089932244361881395592664207155247186783936588092897018693102162311389327177063808586386423696382680219300935292950575004776143246542321710466405510325163923518986097385181638450119923076318073130983502752771750953087376876893392371607483592620267322680585562813799751796253042319040607682677203231078603971934479246534100862768605839163156114654023922495227177548221805422134616660926532997445251030437804917508721259875125783664965466788749119511175337806469198342720765694372793164929340678183662139941465509089599962719525095376784754288787812800524562099760590565640096822095356163131883890336976578953117743863685)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309522645683343304463161352,309521907309161797939828745,308304126349755473883502850,15659902105347867922403093850659078,757338830302464220234737697816961138738295496187484423,3763491271455589190032745699593,3327733957856566284404843780364,303468865919259913826801933,691536856232068149970167837660586129234191,3060342538362460707106332809496,3333066190879463705,113023686942,101210691871,81881700641,38167402482867231271168409912433525410391297896849070975261084,115168156096,15178508888028944181898014427057139518781236164547141772034694775356993373307393972735]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 393879399437142017923587239258302669059366835410887490148219276861918736434105737621359446761865427029264852993462686607567069954783240252284462441293588422287051621395616260843528887675292615581329400451965254436568115419287760810433986765474045315386279488386645654986054824794485599166603209704911575105221180039344964349321824947968877707015821441800341205710264834252650599581435213004260609133126553258345691695001573025467529348088858002119238351631444353299509005510860724240075398260061623833142982117441215288533814862866311907093246536303524498375777853433466369750327004114194150747197048689658666765516116243538523099319963335992088419090183059955572252998397407862287984765247102063393062092427550712001317437881534371565831627857471953808886950299666541675800998246372838486898663481115427527435488584258726057522516301716496325191037741902815098928001074301595947501634295736404266587737174107652259110047462368692754644600028442091210329001253977999181072453523794067994124125451759970000131076714356294259676466882325295667054413538823688250649185324857301952132863424061812857809349520965822298771995063279496653336977237372178274722258017012013071215557883264353362829746578309247792018931743285704739241467014611517592004367225112373703880053224048264371354182861818397330637285012905388115309584281208471475742534301833261773202557060418080178341996519670704705831886492212294610153251431106756819720975294353163442867975123582354786743037430524384325599773472734025234155035632711838674933374949387593641878553859404208219015265675930156628511150501645769683156959561637400151453271107253023443481702345129337083292192201260651132766457498969375774673387035518780271581654518578485904355945396139152394796485281708413115659938740440323078297178657055908346140119406058052415451368583537207936451456229661748523741631588620986266737532782028551149659947425365266262734557641403461280374610655971802826228867344109580010720988845591114387137389143788778613740099230150830092846626427884495204666720085020585102016582564049962762531090090320747972498587273607314773306644155005958953031772671871683987482961006719913533304779841087054494998176424472191006435132973960091762085366535624540056287885096520255031076161955610639179907105092774025445080422328006830258319565938935602543143926589162933001199867214140702701752256365634454321213809348036341304022053253274758114954642612906766992879796364659606030589702886206322108986801268705283611270923849654003241660902227814870213307220285669832151546011772472308790307298324685202158260217504052740573829971965920110613296909555493347947974131319930776845170847936931834723878050231036410926163598374896278270450663381163654570813965975436250388302769847189747716784404706437237336656041876518215410685736478041953955692676954488034058229011801992890881907082003750)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2525699943919648548762325555771,302259940099654083966474812,30507289554499599320766981722610242,38168432340824607899847796588100407703637083170025503308552882,3050435380791761079496077875892,3873533337514744501,3873559716936424119,2535534551182082530048075537083,4486097646648498883,543216461683398,168167626342667077481096016652961880777,4594162059823225548,102286269133,4017560546137807568,302259497341767518455143122,4630256836665088725,30505982130228837687531035611110102,103895571159,538817878301400,409780054101398350593865513102706999626550682684877711342022826720,11419359166852073017717579523098617330851912420,116241898213,115169991398,3369075193469049575,309521907741522755330185961,3098751450800823041,2535534551182082530048075471620,3260977809441561349,37635663859645491682054,301050571450086498612484932,38168432340824607899847799246718935850076063233732587810888561,525612465724275,170161873994442462489728434451227777911,372358007887384040822152070,297423794045288006176938887,613539837320085,50824074882154047030408575559521213155314430028476778096532444,2898472382100181654223397559799678797130596649244112149489188776319996,3367456857047645353179303517183]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4755276232709452496856632499097383152564184872828346518626994757927093112281276152319878508879050419814085368127960054491818311038230316554672534752915323770495309628189277452963288321427583864892939232948492381482230909031780780775119325644009187540892377122669800048403470499341324851374491356888764179778502629136754328082112001669116398720942135649767266050464172334490161158612476646891175917463172678606795674872330864150119711289271237275802546873673712147618240300354284379542287372649210665524258441087915650596546139665794504280017365224718006842060411991597972227771492073557812168703109769581109726534898573214311677287206198537408185755569530098134521629938438000019304335088119302007137779807587537087852007049879474794552135980119943388027698414420279984029568253271356642936380868225140229493552951859235621426753861622604978956397135335644105262258924984498805432963846469033013677934229770129494963650858849502237135105102038296703870557839476575020910736184461412211882265698309672941002573537474771220152464880497943021996225877693480804073713998230447960214485947595586049305736136116631297486390312699220610593649879313582841841980428059175406373374836167104573416957443151207752840618325187104548777202186747894421889175468947326173406979313676682002280127060775355249028085963493272286297874858181041958550575522353845285533470586775627001070808324074847616681338184039578172585394797866034309429472450114495224031119161899682648860723253208800527867889226562591678560558879878772796415535155745957766447969787233889652018801376878183842132123852936333895336299712935880037813477469046536949198429881036983830926823429480622956707128049753631356129060935562021448016777970824408524780512743269205750868074782736962982188779660104080263228251630826930808350475510022096083690668221985920855212828119194062431551704521081605944178358062658160958182812225798168721042055973691954276272015785689805748718709779264146070286604426895328883119497517408106246698492711675680696160291273341103766767153505678784610160188086325254155509703003459251306786966780783705756084348770303513692315304275263757534054507154021509370072366168899386789248698518399161963505149715978435413625149218604700831782303421137064459367474490240743876140901344930232414580201682877180724627430347592802388379521370169161118871504870971053297988131481097365207846502727822134396401527269415831336045055622783505086021224016383699024697997560524785656403859113611564745915902273309078142557993016001340356344676283691155008253760677683129424130195271314496504156409945970222521261190477702464511623448250241190830372626694711970710294011743141287732229083660021876529727748532485864364116858844128113635722431592164449065950142414870067826682583184057969033341058422585848556120187492044289562839268571507055341330417733741442406890363039139277577137493597819313320167062178384622643096388359706100652301941137782157702591749567545289277235086551985389575864864)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [91547016192,301050571504129690919705602,90471635971,4659232463479566394024389231945850549760350095954680126548,309513495017344054816709721,3477168186423909466,2535534551182082530048612277341,4486062457980918878,302264220284761710151933023,4558128864218127456,4060585991253355815747913456737,112484326498,249904681062567996982391918669844487267,3260942620773981284,848835325664357,103974409429161972156931174,152214780576929233297872165124455013480,279293744178296237845060714,556420262861931,170161873994442458800343588710858660975,297423793991170010300226673,297423793991242611088366706,398071260978291,114094939252,6977792708647046767179610213391477,3981525156077116534,290176290326257328072137847,27585225975720745908779084602285176,4558058453864946810,25151356648453666738968737533435003,309521760131561170316041341,19473411068359431344913098601667712,110874041473,86177979522,112484981891,696978715322273208258412699375977610353797,295012731618629172310711430,168167139317195381720297941947756354699,276875449492844469414927500,279289906678977981116521614,4486097662754626703,301050571450082092241329296,308312391139695820265954450,1377625206584855772932120388746023237393555,3260986605534583956,135413860265539705246784661,398071261109398,25151356648453666738968737533631639,547623098326168,57260711428554146192537,116925840445514799119525215883021491739610736827547,10385792149421420763507960182348960,6204119697837831324859358530717693902034142608275177872562,4017692511426780339,92448587683383674004116380872736833452640322886838,20527710128039209132660996386266303,1851306237761580915619839334568447720430793,2535570819399428864289484545238,37548951416073322155876458832458521141635099320352521987736062651815042266,3367453216250156566133521128668,162184964378319173952458463128876817631,20528175640647991043404181798165739,2545510607488192243557146565872,305894539626554149828205811,168165922283499571558478465624914042104,178057079557876155141560439260226512421885547540649016617674727214151368194214545754856711,170826325673629719019530603120256785675,162185288936486913341763872886028016910,170161711368671304890050039421673938194,13203435082390955150362924989260442791627070740,2436538037355279008066840501526,170161711556881717504136761218577603879,93547390294864148134019076853808666781500188597550,1393964740830447425367131237705020290571579,223330831507091576362619126708074454337,297428516916231213524131139,766337662775544839578062151176573165548823774724037960,1350403945161003216425340221478259783310666,19797761285142696344666353101872463,1393964742047550501437607606881671159094610,51428221688647412354487418952842086702713595068296192026385756,20771713137713991721917798349020515,309522350427380325113797989,96378527078,691532202716999668798188919050690333285737,127827432435914907840637145529798693800588308576713130218107776428155277980039632113671571,228891616537349418129477688381052711272858941247488740671168816074108927876508,3377243089567825904003596885406,4110103592824771026743878426015,37488107939049462013344,11330156186060141332427985098080980770498059692,178057079557876153264244988076076088942048257445707552623927532329731015620314701725867441,130810061572923127296508200649235032119432618909112,48110657940855061650873,1393964737909532843551772465828974130634172,33798308702757936340413,168164786280359813390062701796255899077,1949307559434523993426324142734820588592588,1043088255715805607616989672071888604649517165696160164645953695407720737760070098660738637272,127330109177270325525217469892441006614351145511317737817788216735428324681581376150871513,295005647258153567938289114,1393964737909532843551772501903958960053725,57555030535047049518558,106577567199,39993838276458336886241,1399409260242427677482067524500887479918058,2476175090564455337637176745452,370924919230066558393795078757836959347869216638585865681620089384132483358203,19797969280833650606603383981383164,11463960657251325120805684117071213408402710015]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5069418204625326321285726574454392508789724353844840188516285951904011562709025663890369655805174692957660231646550378180084597464327911275393055980270799553186203288297275313760197840535109470175194982732497109637438073230809361443059740302392670108491309410662023221526282315669150138860554969424952995127491161337752644535665535442818763912403697610579697341676250167287994163949023580165292906204253185667450529748088036302845334453683960373085030543310978856024814706856260665171061898823183171499302401566913378838615618221177268100903114059726674601762896755415053360516161293255615780238776157081777083709298133634692901029496127780232066189807097561274878237361548420076280079170317500126590478029701199576440908517526922451879302337458512803160231349070853344724535305936387204243678040331352463883015759048538567030509630152038534775081261007205980822804852373440260615504430163154713738720477167309717170887774937900434951754881594420718739055539238647623656823824485990858907112987148812632956330343231173892114159588398734838086509345800998086167432692437382410466458263091281178673833742745266433406103945144384086402540443033391226277828308419081157913843988926625449710202212027771963070793855035579922055317625465416205799412022387537456410527658778296126447612215369709763449671493255182574860662340100572840237277796019083820085010329010287841164306510462371332829174584459118385071267637937907030745033126300683664047196555824944441107543637413879185428133365315715470212336529680738584303919148478745875968572798620715836823960992505710542168702115205903570172028018232733069236619414094133153404141269537165562724119048151553846609955252326883659458586836892108495989156434371968126484836733168975395907451163430092360054560785176252449145653298732616965354108382412234117038691193649951764139970244625003351755514663680206409741735786107501852698221795444237627898117755392728393735820167191259027206936926819571654454836509378562718229178022948922345675801443060746901555626964620869979718042728884526522046083213057928104046950998477617640456593368753542785771250215686272351360160313597384200112037533589481420065574024935177840379316124260169056059245399973616591193829744177996771273247367742301384149879572117385536514967508728622676868081922611460248746360644288821593633315118098719733928712950209385228237288206406711641052767940331918666823668369051936030643626393148737252095093614838486348998357475859145063461726722929156273554630355287870747186257312432063245868356124530243075537840375995592356824634025062014941775058100833839502760796169324532692601880462739324117796734038699893419477692516276940160077770470330471359796340264388503011428693286882715840369500932329690069368367993453780241289897978672197630682942723379188426154649601970187968471071108454284809090577519757637488908656295942139709069174446524092297893477793138857932685528034336923031831924134152688093164784470888871270918517712690147947390281427026075418321899833995604052674587588629737887249813419616180953157580891343396398564587218400698195298731815803360412798013943082346648131092459454490349406)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [35421784280022890716673,137392617869762123607669568329290313598795993357833,237952743860952050345676086492501515788,1377625206584826056324924623715217712553489,3664450022650534826020229946899,4100197654363700845708936093204,4179213033399711400032596091989103822302094422970392549257402774593073,2535609513438380730917484174903,309522645737406291200908857,370924808802101967658996157888670322872371273982112231474767868512904442682962,8778891810064743765136880029307346527363490689846170328665,101172295461786119529827076561268425324389257822110053312938283521553058066021445576309581680746831465,8337542082531507854649829565981000224036837564273692122731,1017766367496549173514978960913362285877699475059383923,309522350427345136446742133,29045579300823467150449069700456054,93547434945367834914785031583124854213318544760444,6277859095045790345431063928316001717831242821108490837634,168163244787524219478769648831386754699,653698837713994273445478801041,472846642585234,290176585600294088685788819,170161711675726379569894354636272180884,93547390224084085450633326139954841504148473159327,228897690074134594227345079167023246723161713433470745474029879947185359200105,1030863551906009541248557625050671105182469680960254648393943480803728277273521447677917962184,92448587683383674004116380872736833452640322887627,3984774177632283448725456568177564511354487543015245076100134923921411255318504010819030920770914145806889104139455438847]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 49456060616057581284501980226274256294955867617524856234687420303940055927019104485763569912025894624041399925581241124575616559164001079571402682828092312106707105835644353775419902445027100893865630462565366032908506562410746486537053915014851553905008528382702370678708764622402348364232280483116175044538026763568983441618852947942297141143056208043546604213097200878210289028892537843244309662788848750584526264070728930854152985757990427422241931214604949340516527733192558596055374189854814116671984658992718352041269313194036512579819044064651209386890103523554226859436019290790113491568438644334913315946779182565561733176877882045800790179061559436564087966454531554472534209905181766009352919390787092290185666569056771023199077837682579864471995478272081130340532528953198730026418031886568662471988149596220237639134206008727477679069947385868748191552940169699701824705174282118050798277242144894280928683623155001817527328782249061290369975391956096710357577237725302686637527586037410230598661278476382883748218609926955090916200100053365149147100038952612375251375208076707479146642516508670461796836520897457497885942743812561564293153347953490312458953683560432552844403149359312883356191997887871240855034026456670942915769920938289066829759454126522843927541480518394052630699075038179893109692778836627444796499424941565154242283533380053228667286655611152588365316107227530812822179617727340163231438011871215851673833079607850700441320350013690220146188316768653493575554973851557036472179484178830600014364365929018083844977040439331681822990144027821703668849531678290023244021880927757748504986074380128727042302172512264750005608901699813897623951602182586054658342999551900023062548437786907247274127178908229893058016169246693815255288613388036122315921336440192650862549675778425792147480214804064907339565810828841834837436568975622006086328879249564607880575979357878721724745916863879973400191124820942664141922700221069579118067927296088389872356163123312946781859140326293901543591501392355223640137063620825238556061455032950337546318007463200800105330135504165369924738724531789232400521188872697303578311675892992941446072765752245373321721194017600472486497488997510965998502440450527033405907547872615708655711196600554507291880044568339744976624245412441211127263318349409635604259057901704188414152837457601001761445127908491922088740877450373528376412716826249836439307579078703226247258567061229274964218137584038513150232465595821716679321776090238459399435337262319816014847708419496122454353110306495712948263952723619448413312130403493415874098360658702019940675060431332716015390581685017418093684396594946664381628088340868864068702019958498739797754055955182029145432490956240571153134361185626180884388330033490445126700963611516631402852448521774677118778968547463049588972231053410537631521790)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3343346063128047045167322262193111756487052283335936929434286820729316,19798008897335121065679019956117992,3451226995042949857464108038606595499836214226906051436977356865151485,309522645683363095672463870,4100197654363700845708936094207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 63877047207356142880369590530834914422461925517296883561881319193312243783582755802530991106344123325562607142483482087332723073472723706372690699595280647296025358650359130990235046763700239226654445500807418068266657117433628132443008102594330627870731746989330278729658790329607887782173319415338275911566005155261198485078890274648324008325559720775541630472867028442165900858937286298102494639620031114246437680990719511020449722606565472148812731455334643574341536428918027534049756417537430530844116243567642139029194896854180103208564675534347771891131156416586010219079123259429501328539460034674633451635815132923979743100904425295492578594156112689818197487235536655341094962438509062745016279002116111672963231188905838603227300809206839894596989340818290269052758750631645909400843340325414067833015671784494538320972418067167941561643207227127787450879989385188843896879166867652598050182714160082609627108955051365828649748554194272833935451245693176568167070260574602411453374029017985728694178650376858311032064778058918769968290761820003591592731923816618069792058675193075846588680142392902277277866477569235321318976449758372576205306019821713347464874291162334695686818640371113844394863453865946597897913498296253228335011931781224804429778705170926389190826085238689981865958182631286463271067662188079757671531836130224124966380448021233961205390324572676705862833181018800479876365306424166486740318073910388299177876413689665772279963903070572569118535002659362900101140337424961952499236769122737213810982518436388124082837978764615048980196766115749559990374218953071586568374467522556326432246107675172913339959652032165296660609818241993428928857106962728979670244483704906557471402493076325011742222262422410301186621596149318380171253606672314971155688251435308053691767920888592671316200048257028845705775794268229542711836994028604387112986442396483346125112863796666388979923085329587369587145351652793633422959462153202203622738525568701648580373969288355652364978472747939184235941720624982222175783608376083240480945765178793654524036198196016382310984689698730844399953115006858527603417839765365322961001631964990479360405999620356136432467479635041089435715347774984137286291467950171011568981766720233580722690104846991718822594178330030600150123950377042407984353248061591971249780364886604766852943891925219159941395869186194127208981291453997950071878905857613454044689937430125048896501798171607860797334946303894888252299724825953017825639461027262033400702903972405410199341530004817973095880199843956828507884808809398090302286563526026585687436878946797069231385487661890786097919688124065605971191501459933250729888376502526835608363810456268536104207523668145656339426707242609612431538248693516059627735315408920199539721709)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [538822172090913,8113419456593764877274853830435364,28042438110221288940070,138852424307416091686548127681707782687872734077479,3367348039703904180576147087913,30830530399284500837716260341850666,16949617269124158080184798002314577151917990447,295012731618618168333967920,58588048203174784410162,138851130853304876067664985190708998649013546689078,218839925304464713175933495,19798008891289753899614156170076730,37783526016220892439101,20771713129243689511078347604140609,3545602941995106187784695784007,29045609021056702072276827889771081,1949307559597129923700308479763719740760655,2535609508272337536990337213010,93547479530501412491968509804481596828722589377114,862029465199195,1388518230497081077013788591812261649785437,259947093583189098347962975,30830530399284500837716260341850721,3773352469772257303688146199139,85639799410,3545613823950796195718042428020,204716771243082480899962564120666579575,312671580014142419527693055303006974947969259472032604801087447687,20771713065170178295593236398023318,3723869935315031414004725883544,2931641501136716885981953991321,408123298721685424106582447016430591824385516081215739390350107395,3585360887933799914052468941702,264782796933714012693472135,25151445798276433112624144624100232,124238924657035037933445530778989215924212600546191,20771693254502477122755375505089431,1399409259918265692885807814021342661616537,92450862571773994210866135141348891605734812984226,1882540570798067468330113553870038845352266803097573656036295060602153153357030377,91354067310532817338011567221285623628526181327852,1904777180582553169324979595021325106202002488212705351476107559647212982497846265,2505892902848324621792047932413,4129908215306549972306515076095]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 99623420579467824517661342677267499900136414816031618562978522390893119982340355332147678579352126461206540456317489322473336229484269204152855862987320086532625329873431769917614779294746783700565715604172393538795397056977215971653368508200813455316956359357158874350428927875538984727039502411339227414091578567278739812739221871524060700045783326781920216895408411108383406948008710201680884413699369866028684595827874222910766962004882037601056828608509769703768124591530654936693440817617623739488694616994432351909319962160863357376693363572260523658453049817197800053681169549125858635423861601305472177787439476386937218611526397275079997643767902349369086452018752301577705036814075826103369259736137418741130588154188918316608193612002673268242175174866671165992559648463242519450880214023518562884739651298109456973660512174698858073704691182012354152304701757006689895534756787682278638933440799712488333491086497168624318329031837262977266710948860195107128876704491794635772347912861412766655607442590190053076733560427019857381121998964537286060433711652734842443852093056139820074911912064877306994020265900020957156600729091843047681804151011167665013787325448317973474891798861608360903855468104560207324601235966838213712179103622571573871032707482661309220215934098209502434550622370800018350957135602147398648031934772144659972997366682759826621613890557712399459602935476453390978729874348037818365836726804328012641945160366901920178911474773911612050482073843058516410658258449050517036657679013644715445277066224576058854609704620372612688068444531604995407728790916690874491429125432221086712279997331304830123909894747861571465199869889275779223477479256640881991082906491599765879813853760989101369200803387688918984852826154138327455735591434087420698261314290380740767934566569856187641992891280118491778868863506204266343617237471111286995520877559237029592399902945073143295704522864234087723155749691377589477225737189231390335043598497277464858851158692963352376960886925935139289695901114386676838628956413340178962362402885609242804321211694704263382485404807732610157412251684055210050682189280850843625378824855838916954657685790072176365736741093471720613951766727026473837178660811192000695315058285587969537148156519216927484166467324328589527777807979955636966937144288153866045975337302823555074597965262886749652997459250843391201188193440632622563137331946792154670935197596197144631840530712862741044567314871282971199799432473252218449471603164131562665393688888083707484567416782932022127939983076159360283604214631228724744726134432006208217012576408315705350870314160908608337197457815228177360722875868264350051017460134950678027183240515363990947276888838757298630202826298012809934910703285914169202040785664358779148120018839449244806195058482203141708511904982773563376252281335051634368036300727313319058547574803785495669357271345768856755723941000645356)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37931063907024174621740,170161711170597271531782439770377954349,101210367056,696978715322273226391857163640258417697875,149813552919054237663275061709567453638979065521241,1393964742534258963756700154739577395618911,3545738344195912428440079606881,543216461096034,28052040499419979279191993979663235624913214138746257037047578197716870285,20284826341901952054494927677727886,170161792607284714860612410375059285135,670714441966798,99599295697,37045061771524626392286,295011255230437561359017186,6228819237004922286980162634146305267814758002038137398605,4090355797825615492788354884943,3451289535868586853426425521167347692287500365635735937238887314662754,28052107994738165388397825564907857068409007923406708623734590290675869031,295012731618618159744034152,111409931626,389273023882611,4161697735454434690,228897690545994552807665196574205118772823205640292853232875694196803272353171,126335463112061522661350931786294388734538246097237580846636506073404884175268166375286271]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 8018764599886510627270219375034056054238566636164739002243914257065246860208208091779472666083581995642888442769058626924475065386423319764188170298949036242947054051658644460607598603550090140706948085774802884955629965925151413001332072455731176083512050261030790013287971059715877312385965938899419830311404647996675410235887706301658054341611772839016841385967106885173877793932877691494584742036087180389143959893600361528527678196056956752623762973372426154059000478060693908333537662735472406696817724399317095236511612213215140777375461093747392430173056869001890191452314827700449529292786837546222493101563259191748942916750085711147535026414184161408378710871541153696546349472022438358823436535614092448822198558655332456631120383782157681428184502924951295437065281424384134169204999973824842356629790467055976856612720016040295551710562172890569540615125369943726054794042376567639407947986185842646871136743320809103051432184695356969890987855447096602252908677211265752500846768108772373668485230561577188978083503693132402648369609776724810532557448202635537380622449153410112285642510269726461980277662843773347923968977045562447849603037064327478988719606934041741798552045072264273180641535085461671810973168131712603335320463894269775755291251622659012475445760478417250697267447622306071344549226341264972412275150701335650954460811689387132917903819317319573067697442921200703005019796773873155049727441158704946337266438690584760181746337790264255353637713443954663132435852439872182378586999516789279603977308662296600007315035882984648239892541010930466050813720221715954227433225172782718056968142703718516732968723975530726692663454257387883733015266303963266113220058621357821493388362704781086638776166593340982755981943704935586422042106893398137683897942239183269627106460665062207605651453532085064392555122887304964977449435426033604270604299511458071684836202100648015400630282256251707060766300474592252176644936876993332202351348037389688450267128590610860142571739853580576425768235199109497783979665793779872763243727368011698419210314625314272132290176896264902347718715936179964674490069497264339461054577599364096971489888831361858909403911575579375689479199020522849425843947551189471255741264881289354769577441631467409468271019841157217668856488046126580493485997978559464476392194115893469498234624196508443941591505666809132055382481443923076385354232780655245558696069188132002555778236483400633463765159692815761046523712021248272752387970726874090148464823268361460373114418330802033800802687981134982438247566604565692034057466067956697595488933269161587514484377375265911092760279480585177387777275230957449576924729091211975141149768627221967721125408334632077384999527240682946536147813097891604797924906664266560954683908684502347899558763238636783934047768860800281079167833752800377215342415149161975084045439490570678540455935285334975590584864331089671006546377242348464790040259723645)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309522350535418326652200455,408123298721685430318276643334120087461798374430656363456333850168,112486950457,9087470327435567746765828206798399,259947536413133266758608449,5709671416650001083388925663251722262526174833,9087579295179885899371973786412690,33798272643169490904781,4017683700298622670,3733781919438559667069225150159,696981374102832885620882680437318565537491,418007977298199821697609557922181338640593472555997793071234000683,308304569197718433746855725,115708176174,3369068596664084278,30830500685095894923902849618716471,408123298721685424106582447016430591824385516081612058358193039209,308312391085650408263985009,6253225404560679703650301512803351613381608577030679046042,224370917776280091856803241555450186549795275024143476162093516997813972117476,2525699943328902299274969950181,297430878405752606573144038,4341991255739344871,525614076340200,15482480809525819585015214874697800308727160362636136166432143668553687432408445757439]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 869240559121390776872682203577125893124719994584455881828635852036801615412017360992358392911965515829313182265061817044068498304416315071236777612849475690689374538878560560691923013121310797745978678534825601114766044436813114028764653470102635859077760061932567435600493469818672547788437158386740931295877260339840865840703399955491730252355430528377615214174003678579830815246102466940027562633964595901196039995188756943718516490024007275958118722238907978006781674341317997241190228666843460752954594235313535208565537419129527959666914295993101679796963537023987849619078096925032595090350272131088817780421476139895271971221794028113142838124928762293228064998393951778933733110602100026696769862996688367016037113993566803114065882329226144654258827451964838806039348309731638941122869301191218782432050748631974638025779494539624703205374408400503250616606929788108415618810294680953928611272036826567747781568655864856238179932045034032755586114667478302017876350042056043400307625612871275283657615798525789193076286592159052491450718348544615979179357764347457668172369346466501518605613647578375720797621827595779416082941255309534055593530716750310741515374033499048277502493004301769111244335823236344772432406823889540803553092771237758637369956945208570113296529552329075038179962365022165016851203785830736220912640929854053053479379881598492203998668085039223627012696660781399039148641884059880656296370227205174034082011160528971903922284080126050788178385521987921865131768543442545460886241254903291279842060992270905987671089700532252678596711549888784599226030930417788603067588638669991862528919944350484422293996768140697492204072537718550315315950741738615218378581559350275032116886364303439381244015842827643607171289772889123923976903809110079613889984017236477454057397303842587128695237110250804978034220110435832034842456933188184096382255655265180879209524760564052588707490507019485389985149543984852169401730594760955158403457857468390435597105299670040722887038132929962094962929608373426621464397535169066584092535299443102739328946970827279000954723751014925904987816951777758813473271287684841244746545845524792775663261246893433096545632522066664350487063123161358695228245906122623463990087379162969020829946758120396639854065939458657056824460028033264213026474373740883769660970758766950486785252212708423185017795097196697818448684923518654183429151157267398413833036315857167895356141009263620729698340618516398542142530929320921379124928323895461458211614617157029076594452067411786006118675006782147479101422080855664182295276861112720238167033889275613192480450732579971200146153946308373258879355443723558905966620581299225222495118234020554213837264492730526940882547382121186383224710097858206930617377640708986575454255045015426188027374412169204523483031041263484024871990329806123788691571709)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [408123299604411850457473620134200657313018877514691736733211142157,31436801094388406167566,233350725533635270912190479,3477185776999671824,3733767402735228284338795849775,309522645611279106643568689,49819738613486990247385552614310374978562685068507780687308871,525611391985736,309522645611279106643830859,143572851294920413806687008161421502541,295005647204097173703239758,309513052259448690256652368,280497946928769688545798235,297428516934245611226212458,163514516882745764719829533313758603373,32765291012639431534703,28042438072833595484272,35126762484450406377586,766340219020627838779371312368039256464538836830955658,18094068563609456720312966654601381,280497946748621297888274604,393668919437485,2535609513438380640742497036462,305890849899091750149597359,2436546502197433750092363540656,297428516934113639766010033,2756530658900355252,3050464403865959064571037165752,170161467781682027711737359003116611780,32765309057829366868166,170161711170597271531782446370132568276,26861305980577678797013,163513056390783463904783859103946287319,2535609513438380640747329661149,297430878405752597983209696,243023460274142208930818274,757337734087038664512026762175663042334327471917148401,3332778084201670900,309513495017344050518042869,1393964742534258963756700154748376978827511,1393966071762383539171636484377970086586618,37487819673485448161545,309513052259431098070608150,83493562647,3080135061992547499192058259736,4485992062123256090,24339961183164980600140794237692187,170159115022168004117679893565305268582,4558164037853129063,6204290328519632932955803539062151700224216027197822904680,4485992089235237225,116070899829985414233401709,406215605402774638870767983,112487016816,102820981105,30992779768966032055338205408340338,1377629190455334077610461852280385768302964,4288364540335078647493602978165,3783299521305050705862248573303,3763492480381408776066027923832,302259940099654083967003001,25962752021863695313050303571732859,696976717179873870962226688604103273818493,309521907741557939702278526,279289906697023172663093631,763345969905319180997004626877776125535399675288496520,302263924956694953518246281,2466271570397493978259209202061,3945494161643088270,2738375498203310479,2476109802223759500195539691920,166172161171846009017239628406928255378,477228047837589,5174273840196140836223299506832253498824468890,3260977809441565083,2476175090564203125058901191069,35340352041504714226983179095634289339981628474162246164269227491795446174,268413411801764535808567712,3260977809441565089,3801394362704341410,3260977809441565091,305894244460654364786043302,3723878398533872666537954617767,37783490022612003596712,51428221616809125088535399980713563862908149147009539380259243,93547390213184413856322139632371200182717992839601,93547167260164314977869343948278128226771839920562,308313423688932379935320502,36750238127716932397496,29045668442178144994629058490051034,28272963881133704721837267145872147198846751313735189339887005922621303289,170161467781682027711737359003116939770,20528264790460132092257594886072831]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4358010282544215248805885053644706679976506922207878828955597141463513562067593015173697400448732103632740094068040442313800995583281797831783745087251599353575239849776689722441927523263005744589856617194549217074404291659527362253238171247270278672639250781409783606378941172148281535993038136400300104327529222163667575330428967884471400535507541019046606547657759764162621635304424268277258577721048464976437969689861317972377798872678133511715342294634658225184077085646353249389781116117887138874580852566912364294652640690533511974088239410137558491402337381093303006975894631874454531498608283677508383501554757965466720680779361680190017321837349580191309555405162839810762982646223271823487968698938807018847239030903655699413637877562447729071402301023708480063889924478905775545403260069800230458535611013369820022906209157820064442321279144163901497453843774337684030441398876355226177427685386667227679356030969263757769452234850013983977398151602710233708092964001433342977675193991993990683833051706268551830817643271165851540491298456390225671896876822334801541989290426855945263227987779582591371294726775203770844423183898972111949633885953020396027087285479979131290703201697895177341591738521506247072711776718315839859268329554230298324599998923235228963848697080904863662203127219909478387934928064585364010776109522796975856767878952467955645973796205578548339707037368692331278369522731340181311246160933517439464708508756585210014695614591575532465021726032916970852294269904602852633238989030345920287302488700657469359830166332217579754690995817609009836908970344539598730176789152631040203823484802779529225405082102305834934848810678852145231961047706884477220532515013879528008290635695565213967879273699609159799416428098556345704205932745188913779749629678013892178142590371245954832647045315868370263155916652189501847035160674959720699137660134694768430383545798793168726509700363207549383776506118102653823540818048346086215671331275546143724265334318470181098057197378320015154521124968895093030920422802756454989756241194585730144813553400609575282690939288036978377537162839441338303329023964073123654630350723432685581498789356362178965682645260899403093261116779512938578419101930708536212474804737741639748891275280632778862225647463968748691732959656702144658707738314717446566998682563239445312823621633389936003464146373113778230880977465736134723326030625415230685756416856702569752536228231435879691778214453692090589060550974173354160087157868613994821293868862103600356094253433622450284497881124889350309334996662145519280992549192506095249105070171173207860215428432238396533390442414814219250260440967313907057420413391218100513152919395781941970253965480593344974394117239321143855862167792044987441978031435467510792014273296343684329677744630638707098390207425803813640632968813823066864952023463378758210092537132017354415966357696708686632300594373022345411102529602716825133152246434508777387562902448636152618780839187867970086105113044663782775108210261971283659021930627960244468794634051468684936118670205189090730465599516441935430300168279963421848324343136570427322629729107724013589690539816515738534909)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4486062439456844294,36749823435862002280968,309521760131561170314996234,547623095970315,1328608593064991703392811674775628544551483,279293596153924303213865532,506866831876548261703355815408214967721146838678301013555018639937,2416744297272200191594118556226,3477185772704246345,163513299779702334502341846748961090409,766340219020627812853177629956027328642822194972240763,166173459780900311410013872328320658301,27941639586944657483649517851607673222537262033117395579722162345790581636,280504883805369090887068549,287758586387105641174182791,2416686261896018120990119832456,416351425041932101480932256406609673518222802470508506526251920273,20528175640647991043404181793942418,255111390304730586752527254,19797810805165366242174784928131991,11330139849847424168029233195932877995197541279,476331826300078344664853461,3410796948673763551611625790234298861310485213785493073903961267678171,50825399090030519938332353962429110795843655244649534449429483,1290496966103637104383592736926210720443380,2129499888817248675023968480246,295010370129103371549584376,89161056416842912440032169386933530720605177162747,1377620552988627896838178787577609325784063]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 509238101165354519961846136601671339037616561966794940663870444634971706088996097415725995013475867897413376011473338063308339548668629698421978150217236024076475243049710579449387647907812673856637022637079623495915146860167002623192525289387494724114977423639415574582907879763890221594912976199076273074813870309955286738432555513960517993756728904188663480219490094406975735720108426484079219832310449095034653940855637365309655599859851254391421371764144273116256561679214410084197881882284408064387770624438695069718440326113914411223884482694175808049501454765570570751241880325741364878941783351804844902350826738289908358439402032397599210630005627330410685374199550980427643943461728987473574172408784934751688478949486167639619374722036787967175079394076207240670887126961993678126767141756496227284767437731819478901507141304693843930003314781153521277085591418696938826493147380212755067300118898943667665090323596452041621244942091354198102311366903978613366129124082203127180993266726880496850618459964970090802474604891556413925317849201477705563345080143672949919246815360545188513331133429019364380496210459510689884704934961828552619549704632716156959440778472827456781456291617169972909746712982657353833418435033726498020414848406784944963525627903082826594681572568773914948101609289181356412470672591690587488699254021831166014092951063647181440311517390877188413972934266554485876044805053986300589974239490208016209758192969609907254000743441343246801632122319602634134247056463506122974414729758064892450632348248080410138159866464458746539949168414704235860948289751357101625854812080045519168183633168684157840870745446344355577771018034670571551178598599132716698113785633202562209025813145960983089055955851217273243544353444265169061002806583901725999542965354441108631638110238991678948962504500951229141129096949322237204595370409891383921990767196525671494450809370670112908177639371266739300919691177847314916259676489702416851165417013984767539564360041464946673707407878775168156914817155594799018207980364028427968191188554117702110033952417495500046200395063813548336488066789844954847503454564301739225366857401116389748194265618200074406552511987697764655100945465304042757562288811947562208800378119214662930774408595601201215824860625466802400237588629729574907483138699243981878690198110983646037477841631109960443221249457345126814676373553563892803818429347079505746615593316668581250753593457870950025162586408829881132696089692452174435705926116056435594349692113509370766405532294604018953410123943402256923309296330597266110458534522602227047106934904023614633741495503477108796045976515340312053425637823631397075824814857541340223909725777807698124901227658399012156453825740684738060492077405586786942125880887065155905484657020745239695531403582347660562358928703050633243842296827883644955994956072227168840355034937235561746930686)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2416686262338794028551747283981,20284539115630631654817051710467089,285334240503034159461444674,297430878297534249156422818,757338830302387975713491960898389738020774063285120165,50825031312053896660625107242017371664717364297018288464899288,556418653629658,6228810256079591262602577222299411855252805479567363157279,757338830302300863427560200651743114121271530622987613,3367337155682124784364033813854,416361669884977436859714593858615331767473931465915975124829252983,27941558679123846453287168642059144538301573128323479391843893214354255348,15361034345608229657181232412377865467682172719635395667810796615415499218833275530743,228897690802127210182054844272610823243561289212063994725292183999146348424703]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 188710104594511671050563828932717979210915882207136836150805833189583862723620303046945794058346010390489397639697821603444737956576433794412388122889868316111273634700464710591373199425050641729426561411058627347514231285718084218233441496241705806040464988597503950505063456532619152591420183889189739020998990318104713805732290159919277141173324362029616580150955426633358671651416362958294182999419191259278230379430070445942075259021750119714535238990220150795001798040240498178574748432694858045156716018639358277852118714523011437184868521110726599992457188532848144743449919521978683887858366161568167300058617879935955320045381678790735621083372578366796786227137590924954055237813462145103353616364127792801745489930811879051467227272442747201028916137917761974898157890928373664642184378937976801288176215851169932770590361324995809724438084880896554480853660718758533713110714266593999346731049908076378275184172910239205138514906726915392238858513941323163206269767069081307963017568526634329255120193487525211744417012098004335051835581680646075820929887794689244408580763994284990179907347238985397482684659323503972232196691565273598356398633462796788847007869061713869468842274250509320166620054113549764856542126039611014732578123127492714839668286560558530680895348353686421308782690028637644362449601050497215018334013371112646233435402129092339560513184084252577428859763984866212275008799276815102896575918464260841493909467640290125605512375354896127347850239328190911529495830678058189365184019114684399954116924025432006176846961235711177701497799711301661839406266896192079113137878618807869366768751898625040657809388318234781421424153712812394704790218233072947150631698704569055848122908516589518521856836629547710774796940430671265678929335049878515898778919840932874869846990000558929290759293217370007405833909339643408107716449313905548908639965899163528452361536311964989312201204656492042104670680312135918478795017429825466207883274380176253051981451530964544934837115441925920970532652606848392684493890200775657140800276792272577782086421072883691368777034513434707159702040431391540226037638207062292699164955113307895331056727165921470440214838849230918397227683201137013682110834811371912849344697835751839583799228110127142182192211122332761139073566452717331108920322694693366360976754618295822761720306234288547099222538846320666915234773258948539933050893504582453656550783007532050076932894416421096121074782621455032016977529810014610403644589218784223295981826093773816109463144616077266641147048242786997878794045545092287788563479111637974906820565830684221357024320174328636602026556783242713188717083439555416210698201531945544943923253418459722410602854952878945221214274140204324784023615473520334303396744)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [33264409639737692442810086757543551,92448587683383674004116380872736833452633880440514,24989077512599129068293972283928259,3070215826380587320551079718597,23041718632864447039367595415973574,4485992062660521672,757358560574595388744216597312333778432826648145342153,20528264785630332366657131203669708,20771653705707346338470061759672014,24989077542822864908519858592722639,102285094608,270832001112411450280685267,267202713473161289217781463,270831999689199201240919771,3981659311526522588,3981615318176509661,4414013658962210526,3981454773641162465,4269898481625083618,4630221644776746723,4053725682061684453,3981632903651667687,3981659298641620712,3981646104502087401,538793986895595,270832001112411451891298030,180151495297674999057133297,223669134248026608568676086,223669134248022210522164987,310729355677684741332578047,228505427822291087000514308,223669134248026611790425865,23762252784846697705229,3404994012746755856,393640733716241,3404862071351422740,551988125052693,229714207040803217268780823,302259497341730101502029593,3404994012746493722,302259202013680962824384283,393664624668444,4630186451814723357,4630221636186812190,290177175409486957804695329,199496669594750504970530596,309521907705524744099868453,309521907705456574378946342,309521907705489559727779623,309521317409670403855232808,309521317409705596817256233,309521317409637418506399530,37783111678449780797227,309521317409705588227321644,309521316328595364502581039,309521907309106805178380081,223660869926533203548221238,23319405004415965114168,261155133526670053709983545,297428516826132819005353786,297427631382417280946876219,32765309020433084526396,297428516934219210062245693,2684468656881676095,2684468648290824001,2684468656880758595,2684468648290824005,464033369698118,2792555049549377351,538793986371401,538787543920458,93544579883668813094762278726445389067920174133069,309521907705524752689803086,302267467199971058545209167,499230627213136,499205662715730,499222037278547,499222037344084,499230627278677,4197854075820388182,4089706112112340823,33501971603159333482330,4197854075283451739,4197854083873386332,18418309811444052360123961214021476,19798008888871312018718887296773990,297431763849446150641561447,268413411711419864377470824,302264220284761723036839785,302264220104600132871073642,268414002007485336626474859,33060546916242464485228,23319477062019666849646,4017696893364416367,2864630251074170736,2864630235773349746,32911783980348633689972,2900667821904899958,2864621438606454648,2864621430015537018,2864621438605471612,4053730089504812925,4053593750060937086,4053593750059626367,4053730089503502208,35420937519715295997827,24647768764706844880774,35422054412444897750921,35420937519720664706956,35422054412439528910734,25238064575066624405393,24647768764706845339540,4269788524017233813,4269801719767379862,3080820601482784664,3080809606366506905,3080829409655304091,2436495720376169349639012364189,748375440760740980000421572127345326786243304405381022,302259497341483809823371167,302259497341747719458074528,302259497161586142177210273,4629977527157010339,4629977526081433508,543192570933157,4630230415368400807,4630230415368269737,4630230415366434731,4630195230994345901,543192569819055,4630195230996180913,20771663609228988823114350293954483,4053730080645263285,551988664086455,4630195230996311993,551988662972347,4053730080645132221,309521907309106805176217535,543192570343361,543192568770498,309521317301597208548683715,302267762383909433500446660,3675247393647800261,19797553283410211893474991456006086,246650385541165439238451143,3675383749735198664,3621327334833532874,4269845698623713227,3549265342749093837,3549129003307249615,295012731618479604097101777,4630230413755822035,4630230414831398869,4341991236141723606,4341982445419245528,4341982440048570330,4341982445417279452,4341991242586009566,4341982445419311072,4341982440587407330,295012731510465797989478371,295012731618552189046370276,285340734657738405886177253,3008628865952395240,3008752011254706155,3008763006370983917,3333031001673379822,3008752024140066801,3008752024139608051,3008763034288730101,3008763019256344567,4197792503169232888,4197744124655579129,3188915817355161594,3603181003516719099,229723652944902799149248508,309513052187373504032681981,309513052259448694551621630,280497946928765282983096319]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 14301421208656298221002958388433711214773108715254116850433419100425459231630190945019726047574077959333261677070934814213695022023194111397763889637276120463130545543992351423800332935275068603914595121415788579855105832152146127063035028052351784748739795343246780123527118666046414832438343556899842849888222401279315063445895403116504498950472600993466268752121490430412079871287279114595995009434880338552955043572124466316395651836395422971740628906100314751425507271261853253950700126951731496248487165110638927688187369031662321181754274911470792788909550567516158723819801025642563767030149838183896001666136398088225816094939844756237627953803863671415177686883802568468814075768098330096929343385724381025034891041183324576318478239635443720185010647659764184922325159202944570973294191316362508311509693264798102760908829775244588401616952240761135018851302447236823268852721512366467076816284834662168846125862830800776979964483728279428227142280420011349296057350506989943791639005504373093581615004797260587845659759058029111547720490988183573040780450486987831212452880285307411856633616277095966718276441131232137696803719734333264922537450294857807083809737964272770192698524555262251455687226067144399292050425247892888865830964430892477000929499330999793205418594295654088171916781504988875950602100264329046700051526258984403379134009811658499433103489040952396351290545540635069403373930415464935945352822882459176214120444980166356975142132333106080836116367611192576839622620890979751754494651418692264095785944598547805421299009731445538548785147392452059090482091962500081963431433286223407357198194912918233298413150073706884663370469895808549272475503081626727518221609662741047272590244431594276313202385037845835845448920816555540832980825857752914426826186700527788071192878642978618356830374264643642442560014422031244178613669089013095550930248248908932545185291735449326232043987082992994885426951315947149112683725099209167548506291249703433919208151981215505544994913335178555188622607953691016169002514752696157047064603796523780401865978127081494027349953856267151161993393185835065249465844087551338479043004696243387040791290757195370861840625254236705359469571211014924303640510927905672197288172453815104033763926467302118784051859020913144588952095836872621609545992787473080881941151626357294811680679220605222779953214177246752529356117390912568690694172844019568453454161911933860480428736368724019356194027360650227669423815988641432871305470972261031784763053703216612288447222532024296046269875525811759541689898799320715268642353155216509492863391427112081890356177664045862693902789061643124301750854214021287703310297869640238332787308121214995619436277815289767753286206305311821824839349443354307409972418238667167362531826697041401608743226447471441652529582746023739731623235793349547197352001315922726421064441499211768880387017110366004648703666661528323180229499481602935670799407358694904789473900628306402253648429124774589261475659062678915616990158181782072940649321280183901061444797109903745117557411865865110203298766755262454162368785491706066858263820496032526895047067364043848258915150793874886411310166430248406916091047255500440173784139457193542492822015109169615510309832817338544856453258578684387337983566435762626812655224210059597521327689975654274965574598504043674703212370470858049640213989394616769311359949804162425200165789527614020013293012938535529391128971980027715412125435240)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [280496766157000580476973056,3909313615106945026,137392037979594937616959302094109279056584875225091,159525696020654420055709371525732937734,3603317359604117511,4341995649760178185,4341995641169457163,4341995649759391757,4305878894226124814,4305788723266793489,4630226043360194578,297423793991231611942416403,297422908439403290253013012,37044485240390422310933,37044485240386127343638,297423793991231607647449111,28042366006442390663192,222468326815498380091076633,551988126101531,551978998247453,229723652836627264711307295,3981632903651864609,3981632894524862499,464018068877349,4053725682061881383,4053725672934879273,4053730070981455915,4017560536474136620,2545494895878692849612030160946,4017487968706703413,3603181003517243446,4053593724558258232,3332927624226025531,4630116081994838076,4630116079847354429,4341859285082583103,3332804472480739393,20771673447461848502621154183950403,3332804476238835782,3188895999033880649,3404862071351160908,538792911581262,538793985323088,3332927621542064209,538783247904851,2684330109825724502,538787542872152,3332804475701964891,3332927621004275806,3332782485469409377,2972595670350049379,3332927621004800100,3332804475702489191,3404994011135881322,3404862069740548205,3404848875601014896,28632319499235529207922,2684437870556098676,3333026603089932405,3405128177592971382,4269685152475918457,2972595670350180476,3188924613448315005,3188895999034011775,1862074615119720486289987219587,2972668251002515589,4269863273359618183,2972734221700182153,2972595668202565771,4630252435397292172,4630195229383733390,4630195230459310224,4630177654647828625,4630243633935429778,163510459875816336738876555599126671508,2720363305428070551,3332927621541671066,543190958157979,3332927624226484382,543181831352480,3332782482248183971,393639659974820,3332804476239753383,3332782485469933738,393664624537771,2720497445846659245,2720497454437576879,393640733782193,543186126319795,3332804476239360181,297423793883118828311490742,3332995813542211767,3332995816763437240,2900650252535869625,2720497454436593851,180151495297745374243893438,180151495297745367801311425,538793987551427,538792913154245,36159041524852363833542,538792912629959,286533720220344644468388040,166173459780838644827983340874799657164,2684437861965246670,3224940212033040591,4053716875229278417,4053716884894986451,4053716884894920917,4053716884892954839,4053716875766149337,4053716875768115419,393668919505116,393668919636189,3333057389415510238,464016995135711,464033369764064,464046254665953,464046254600418,1399404606646546504401513669888231539945719,464018068943097,3801475731665137914,464046254797051,4630243638230397180,4630243625345495293,543186127368446,543190959730944,543190959206657,2972734221700444419,2972734221700051205,4017674914942890246,4017648513778921735,33060582938434899652873,33059466045701002932491,42414354700,3909388382434504975,3909566512447041809,3909388382436471058,3909313615106945301,3621331733416980758,310729357425085795874418969,2468265076630237467,2684437870555181341,2972668251002384671,2972668251002777889,3585294140304994594,3621331758381478179,3621331758382002468,4197796888597246246,4197618762344837417,4197618762881708331,4630212847609852204,4197832090420261165,4197796888599212335,4197796888599277873,4197796883767374131,3405128181887938868,2297817413343613631101566398774,297429992853889096216686903,297430878297604634275164472,297430878405691025332056377,3188915809838969146,3909388381897634107,3909478559299416380,3909531335857549629,3332927617783050559,3909566512445010241,3909566512446976323,3405128180814590276,4197618762883674438,3332927621541146953,3332927624225501516,3332927624226419023,4630212839019917648,551988125053265,273241440297825318705836372,19797929655872503819723293088952662,229720405705209957886210393,229720405705258337472033116,1361292982525214571979941085162141840453982,1361291652729142953475165527324097362211170,162184964378309493100609975650167304549,11151407182622625507667116490458268369085706602,309521907309106805177266539,309513052259184775252423021,229723062036479717364347248,302259497341694917129941362,34388766627288317178228,33501971603159334400375,229718043981523373639610747,302259496729007455714554238,229722176953126935613747584,138851130853298890241783402906520887787431871197570,20771069284356492705409569872195975,204716445486435249313616542980981272969,1949307559190887412803837288074380292960651,199491208944292283245277580,31141076592101200376207,309521021757150937992016274,20284826277819141734241495777161622,38168432382731340696321244065537182404898056909305619875082648,19473411058685072660197194968871323,138851130853265659298470146950051468388777293951389,297429107121780425292919200,2476177507677305785915333554596,3909388382434505126,16949600894359447324470237212420590438741619113,29074987313809031049642,309521906732505308943036845,312683632588900814602571580439439047838474081976541033957901971887,229718043369047018457149875,229718044089622958836429239,309521316436785116633444793,309513051142424025704903101,37782354875775055507904,19798008891289753016787680509964737,309521316436767524447400387,19798008888867769306870518056890822,229723062036479717364347336,162184964378315537728825239904514781644,19797721643255554434837840154341839,229719225113589240474907091,2535530914958052987860703392216,20771623929859685746513995701563868,37045061771507175993821,297427630301395024597430751,35339502799885855038829566172649085169225006438717330442808019728456266209,69427974070478388523192391576195626870872843661795,568768215902641047935849111763803985456832373450519012,2416739454631288429971166147046,143572851294895023707945573820360569321,2535603468217977882749517640170,229723062540843293210849773,166173459780896675629354792026816262640,163513056341202993319565113273650819571,2476175087464789762311795192309,1328608593064961979528224339439700778168823,1393962747637560176325302601899714329522682,287758586296978642708410876,309521021180690185688592895]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 124544320911367323285402476037594497269894234071568091552142694094620162686941676719944402152895445012701491692999531678465767095518907186785798102761442260914851568254989320399744321451456586110146145639157810010431832727785840512040122471628354152718054563151355243383189519073535113144613003302476494762398479035833396750527346410315027923041442937842560143175897347542500687049106919770686009557032786946621067935252809442856926283809519126721935635007617855989534664128564501365314159287868071993399858584091900085903929242468532294864019738453577223425237497716004580588491620349663540665300025918449035174570422708213956972698621178962163870832593134931065460542324123474312349335080381364566808024580647783891525788877704930867480937079399982382196891510522233683272750419423164636885943589451850701097662698531175057979856826613981229431404827292487803949988807259803661784923175744573057480655692152191481529344269489700708513889646301859783856542695212068577133290941864694074618927863852352320561929761396064271775126378783224783235515833246107923507370302581814614479739300885721559382785382233866684188206791431631912418744668657699276753769306795141006382847652145630416809629841754065479885968736649375147199134390539337837091265745221421583437407371421183171259996671070329050130107360096058279237502726041081121052259229647833822552618628741462096281951150809314645720161495683431316826253557323483263582065430495482753732078139072348876498804691774163804774015558987344242373067496788117352903499537077295719988435152683599506073105950082416937642900601041315354434542168223019823154448032545312735036249872109006887189676362809318616161658672938355763927026524750949906780663382980657008988976221321919555340221909247400958522882115187591842779680131945438087088411378805048972454691947753386786429831650679166092469867173975914536384107200733005131144173709625447559096888730297589277008295744422806333692993912073998603952365897224216746163625449514287460284057645999830598456871734689977120436389420246421176255452414784163114239381711554953935871971620327443073027191658402626773471777797763235219309417884255597708550436243716480805954961850408484030667320621412951993213069858631802889618861121061011761857297197842237076874287556288493222294345127399889179993352517907682602610726491984465430492386066488701840233699641944920475685827625511762740251637475448230373808366365013742791528214477099223920869632300408380425192909897554565794212979116266716458631663304054049098962605755726938014794296422580546434603757339825619087960410450799152227936065252386132323304087806825234534988051482255771756766858152819343504750950907981132067485568640290315858730123368627839478220725726550294527207176756653031352611029880664454995144284917297738456552761699651292332343804197198642289861629700797697119252490862490238273377747418605443336687078504666655932631555244650018533385129362251914791717888380670733833324406709398392892516488655359456363987509708419283568149083200358006405500369454152843008275105003194655162290889216230297474461696245089070424871596091303334136488132363079520013786361342546387620157898725155437349459301259610613646926920271257926393677738492021213247878837095956782906390836424571484134688423982623718122675277260997133748244850759150864423045859823718177823637844200594616146145261221596421869257041633213184461985299872288736527471537567984851488336855732524052197928366758522096477600958623616713267848045055239222104038065864964278917078378537933903277966033624183626575419953917885275168325378436231775819294259620912633298213954246777837390423526809623294301134165597195249844619013100200677242354599188695916812863405051089345623374171734526)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [229710959819300719997760004,506866831067300806484062067618031860244815180043345726998028661253,3801394362704409094,280504145485138401050702344,163514516793612871341950770053024264714,32025709556336937316875,267202861029015902468354572,297423793991231611942416909,2972595670350049807,2476109802223597368404826993169,2535603468217977922333815288339,163513299244845741739687085286634598935,2972595670350049817,302259497017237831866266140,255111390304446878120161823,19797810801536521937337894925251105,295010369786550493846975012,2416686261894558690796652212775,204716446080646468170599048541060772399,229723062180555324095410742,309517774661832786191266362,13827855963235447167829853820093166147714363973,35421658194631855845959,739378801967325958034978551370474104362084034801480264,3370348800547600098603712590870259239571322396159503068733680615600753,28272923413228274347891864614056568212665896577312584251275451284071559848,295012730393372962642342571,1263277034962425999964769902309172545761974,253233267966490977113818319961642545853,30830530399284500837703066202321598,126291589216062616503136240227219976896,2198842667266157769249843262161,3603317360409424594,2476109800747425380368759010003,1742368682610666580389324516650974104793898,19960307738673581325814809746879344,2416681425305836516741895041985,51628402224531740388942490020437795327282997038953959059796991]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 148718532079705486994933898820055488697670659471458735720862284849942174247505668671531415807548567805735050651576035431907678333813447850582213820082866383901332262935569370028393333831745308340434939250103590736772923591763392425977882257662454985941888518666582397579204310933452609320539304853867759187194369176869017879166836323772820607276970118254544870427433198845167961307202688916534218750321508575560593826750192300616755359912836956317020631821986465751697617447053036178725415102348070845549123763452121010369070126761771749615025669556163578414581948640595743265922469451864073529805542916267537780892308454170997386006443752455086427878098991932071195077122642368911967970539813635774848377706634462409346608589382968516063038977830567050081448200586529631612981112821906855266919147080753732915532123355168210989087116704170473870863357045841789309944446684219748414109455604216863118087082175563964612995887598831853952801234694545999375103436629959432375295191224215193912702138697974058355051141629221816070397839772934136597004303996220596353986703506782544864425009932226909850723603801383292736744838601070011976681875633900530598608547754443967429238072815305892525471489399390941615075086413305975650715306199459255968158017140485480948315947174298269839950802544319305686270124581876747488478353105549652102560131638881610242757605900954026476831974047981480585788887628500014201659855454375715063727365487976514408848455963501221525957606645481998708744122906914005670616345002007030769740512342712713922612854436758147576067270965960892432155542278908922634538614133810204992752315864010266723453852817849586539483306945905355798882432388693588868512614564324004426457630177530724237377440287124737237097667227341003861665287373808135938758534522072848947384775463669188288334929214287263280713105400464623494218975181963079086478866100112607804194687955473474097128089569821409081105451090538249411109065845837694664512013523305292785086458034296063887809429842515513048862853458276088493374340831631123888457563392511348806064223481103391438173989290757535705029074022637699132483542615369186878673510916565716359249050681118990702634305767732892954553832095062499652055607426478263983708679440876104534149402592227889266066865688924091355003559971775747135781622193041248187417263177212504625614424076785800602456620496601872059261345720871403884183402798836612039059410290516585433464046556359095855337858136964472961557178973284248218695194842663532242000971134722880579327854192836967931798966386461223817716847114184433088421536075181076987780210293007422487192846471376760879994806093623677280221081877258801623871539922594243164104149802154704734000173085266734716773329970598902239053593741803604655876196680136135192848559225364272628180893979242338745901074929726245592204746089179650127632454947932295952282297795199839448112685697729022)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6302295193422991043551163250587543160554356108509708203008,17710874126709763060769,147561832791904500308347641017731363881,281709234346018479101195306,696981374102783336587683127520878750479457,3763492480381408725488492262501,170824945994332724951062966655589430447,295012140674153098612192432,295009779274642124650591415,6302295193422991114334548273865316940205032867024589468914,268413409549692043239634163,163513056440308322277167155123652867320,2436495719489068078540102841594,19959772912304406451080841213392127,24498825486919315240240,229719371534620325544867121,658847813743574403891619203296090447820084,1176148798294557864703131131659648003487031,2992909549216212769595091195674292581404116038060600195386597639337284,6302295193422991043551163250587514146039465394636124501346,31878676196247619712355,229722176664830570510562660,3464723423422956670735656984676340944490213601129173803453665436939775]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 362994443839824563541497347565302281109731639155444949825579535771633548667100571215452513606322850131381574869303188233817640881616004028187890798116195693284808572709050677047040870009935440611292855862957524786390826244058264975398717788067676059467826504184789580608387426715727797143045106448193167427797477435676997344425472940811368985540904902721555257233735573246196139874235306692755702554230244538973275375552122166431922760462280701980954508027879588408079934808177484553173297812085212728715758260796347570513779444509937440164358256626410176124195852108341454182622004871238483442731243914015839930817794498627108740897492168649058877474993681441780670152214760953790529196045423106677116111792578476061423997624639994090289961937787708020946169943227793695774870623003502439675772503447534274722722628157320522628680684964401654088362978609979001573993081587989797887929908424289051683655602519595316910841946132555565082555533134687552960323701843398874850468605106364399359244025527240805928941521895952559774241077732727712521785693122421121897479388706137439376858277572739025172942775394664862764353593111055171007820149118425280935067475321882216664497741678488790238415068079442308811101519085442785477677278183087682973626553123510062300610008104851761185569040430865780445997928664532536831713746467585147317619262060138135652683490593991328425382342141213227733838906969752208717698895785335447159138970254071286452867203550900107515414674786222384755926213131888888471302754357330605877493058335265231608448704561869415590476726401099588983572808068211313610292425801434865080922094006120840172700083636628322841795089356793330698045943937804889299644546795797656943625621762936321205828667486577225674106612376161396161739374704615935079989692434611360506654288786701237555680931155994405738548961615910040699445110475973056543518926763831162757876434543478155444552128879925522862617697059236278849998278365635379093092446363387918065110275554133271831753548565414229754311663811850286284666533334531974386547039142224160393336135781441898158824839275937566706477075978889736239189388776296130000106937903321989565300469692014788395168674508058934524383430013820823605177204345861518404316769137861000564083252641383196822708909889117209561028692319708062627327238294786804527417897980081821413049790215368832863862784569886528347434650945591176787824754290254327648614690281427868787944513580110960226084525118344381595239474161541558566342479742844065979617571824532360676477403447229546377645441022657370007366453991184353568631605871964287784505288490043043509646617555914786000799363084315626621506225426520108298484002234027425781715578789340231751068662519142548426264977797624014192946838699493161342186258865500259369826733950550645093388299102174753035448253029842048785327575265530538687224997097204049042521156)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [35339502735706959066416422025277767665262388708631625949668391415012308493,769323143728392461370991607737733660405203774104057458,163510459935306366953174599948062439028,2436534410724475250495827162741,4129922732009881355036944905847,696981374102832845722641212280020828731000,249914254756056245860970384532396357241,3763492480381300652298286806651,7847305094166175437166934367721691134232312930348850296447,5709671415983358795048725462124263838873237152,3763492480381300652291574904522,2436534410724421066549924411120,18012919142322848644386268525573877,6302295193422991147010960662202901231786844252400618747701,422939871023307147315307999323072169303928124533964343698648905597,78433863403456934176259075675624454016,115168032641,287758586296901676894467970,287757699772188087848482691,46773717448180925662173800094382320834625592244119,49017397436229979414192669685394038068347298065249881069074354,31141526850896518723507,422939871023307149143255481756230286969327879906405239620851644354,7410101434113599076601464938877292694010303673944029799570850486065147659250368100211967365101558,401550522347967921612043149021481049829390429294508101278435653631]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 29767319622994584368553034308372010605011764246969655305716584581138852608924416547980751744470713782285653857243515365525270732542078050071164531012234051050606496887864693975357526960298372061744539890240695725150215226796508831393559788791589293041472585992237367431373304951430164954124010487201575116890774290497608345539655806583174244019530588406383265934676709751769209691016652243065246842517370380759559068980905768838309720368435835019359751964569931028969500073582424972223795513230337542108482146237306566465360280960557785447206867277834842137490539460804853587828774320031027998282840769819286378807040432256895546702080805482565173106624417963759421413803404874505259259027477047154630616458468062064778901737325492397789945120575214081895866838249803570936606064100605195026866148512227135563982072272636329246273824625680317705161323220447427577867875244006492614840163598857655531682028280055016562237520725701898240142674259425999775799909325288958046110723998453369198272692328571562410118085225922306129171450151907550035987235821095893626416910069015755329939112331066151523294343670505904785078776507580477020744535574070464359649523869552363093353349410069425144841679663971449833988435403163696012201501289906171903302934649402604370902223238258341888027703136328358958009580964560790013851551669350787603205575933206487078320794719502880095928048909636874704598757358017715015709469363377342173235948176920496614766015545535917981880866715151744161184335351031611528767380900783371554979951977120728265235484384287841887732154900517582010635597669683898042064877821108422229877509936219569688216444005786879793271817738290116484590736813822572399255695042835795684075475581246188197084971966845538331604043420489862758187995648716450201406895042811496629376270110983323058348355642043498127186639800222822010867871297108969032967558249997927903517632013396418694128934118953997359667738366905034756328602309630864361136807394404290029654245556108091177324527548959230516013431053462781839196849783882258312934713756773868066493489010327289748839850811369960610288901178167094955117080452880908546890057899446245756531583107645187908712178594099924833319837421436259972457518068801245568052707954139623996119255926271458100761921996843243951234256623189135373328814495036239877498928428280844136447608176487194955451868250045494044841291711905158266277975855502247962222953130211488846520073748646072891218454215516976741208038824585912455021885535057635502472222923885436519705478715920505169321246922094212672204445025745184907324080092085039564671834885598839905612867198426366002739576269513760712732118054567998416301425035928002402566656971208000032072391493036213017253595341752331543072846390265059781481104230214439794301968686920506086826663355672306649058353723314068656738770525036698986726601933188)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4583717551119922013173420222034510652563243127231463209957604075386938,9902707016945891212864453712127305926802356284,81122975490773580520330283494225369205333985736789,302263924560206647998691415,927968051762046518825544611312100973184228161343797396,30830530399284500837703066202323094,510168282777976669737678575592614057744405408187876824057100646581,19797810808792143773177408672905443,2198847505330727555587858118888,2426592200061399793344328710391,166168915966497547089565319849223993596,268414001088504703246743818,6646319050536228479513018669963964136284928267,11151701209187929106446626628516005522747210058,769323143728392470676155535229532758254275700385036635,82582113374351973674560231767874371920240508320118,25070326071847426437350425349241211,2436561007091750057628170205564,769323143728392461370991607737737202216107917496465846,255111390070404836789860794,76740364944891704875199877772013595594881570566053606526204356,2436495710929778837135500786118,289504077254299064080976049453294639696388633395236430993310832928689221679572,20643228680535184256537274537571515159166382711702895389561045311712600649389245905378,6349165769773167845141529342558840571720189000379791728963818481094737223219226850809538841064960272037263867,10883994267475782835185873586677102166864116223]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 13654644050578534419039532371843733041646153638512391205720523234727814257122313983940977928106657881938731945299048884268041142905887316265687140571677539125201658815275658738287422322882679064060499658699708617706375363747127427378141228188537583047529061766156226861288578048004655728903342815146629507205786937750309516766118732929635046630742785584954595101606930948666773194872030683225073634530211011769622130483156553007651790540016348891920630230419337404162155649348324473298930488936331381815784711775061822820342290317953485726662482500065502985534638444783261835767044152661588131796858440185431330099487312904750386091445787240665401370287166507307099045845908138242035165066346117433549646866035370932267736584190673406000943720258576442781566884061110211159480206183910730775946802061659683679669778239448045451745148643436773481238575459251577261430325681643838502149503748672688923695434858184784132007323920076086860407396056898981412008631656332160733907282740245933384592664665418297079315857290427060376974476886128649015910655204890187999090237817183398242221867996539185662242521333374946296657068056557463226499842483781787709895895692346998976888381163470252348290284629428703034706604296448263666465752428477617770203867892655249246874989587462089227312873321503286525233591293645734010310045944359869167872685803761958773569222458151324887648413637786989761448089110651016736750571493100403114778156017624912867260107157753908688238359730435647117834822445869210075094484352925070654476460533103112078730235449913884368461875222344895832518311985342656963551972290021663780175226617494847025143647005980428950095409273278428207045027663180229081373258882493428518848013281039541710295295708212339958339370423660085327237202653243435673417903809193647144069328710020912288224698631080759151574380150733843494733860410940921465961239226004290122787531598401262999525715654525058820626929502220574364215427935167712772631102399263492188813892514504836241855121218556705675885234666276360703426890804277263219503480432239125254121934305068255250139300486354245173324939487481563326674058099652290801542515411045793308915317712569662571842912382660940465498246856949896685995841871933112443654914724083033186286911788833587509003069796605710678943886278123601857581161850223402849578566839127544949926763752053088310548949992288068475238398462686623729195630727984757846227200972478865122635338842104760263733450501517843878899038792398246425447658148076802888004961569484034066617052864208271306225700298869553406803167189326548554948742563512981240998300833081453378044420732693762660922228435195453192587715963628905046786586130590275628944161541795393015043554406019873334413579418877692159626461187606576398318372903486856315772310292184624644082012995294915238289254485232441611710916070825404004945455625932450615527501802555396619497770720340)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [24517968930605049157488085356116201084465043760158311609367675049140468377,93911516568407282882201123991422565967426195733189,3050483746679072898637832469190,921981742036880834194885165482206610022229408094960329,37782823236945384192714,3675370541366033107,2476148492572659843178085300950,20771663543941534219578954991090399,37783453952021460957921,111412493075,84414659633743161154322140174488386330,16949595447847491206862208153594855487972490012,2436534410725159797631402851106,19797969284462345914264404980546363,84369764954135090942715893564080286830845552159497879404067746,10299043564001229284164347224277999709314070260617021668259,35420937537307482045348,5661959082822487185594209735034861044281546856720518104372075987647464,19428912387314274517907759128911042737230105725199830548474547762566255407219203521535]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1749857889069786484080119927663992703169317337921010911731600757790851697374491823858086900903965295406398353359588602882375507439909840444984287298983905137154148250216626970698551232793596419797998456834522342549837833959079791585896274410524527749875702907643710827265822001107267976065563054267118139052925415392846723065923906522366945420186593830658567038919680971059163006746371697343195364990849091862094097495398854442485603768270122273639859498012354992234903336615026470565725683335250017171649887548661494313731596679465981523103497620584686377062779539254041123441168114623933258184085679676729038256553325613833696059355182232205158787754489566371342527406321113552788291572207765545117704185794562121634637039897246458337614783283628164727925096133532573898627194779392850002191692162918259839008053935719697841424470585775826650236441923215313591091032017973384619179995644101771877652942093378117995489970140257137123706687947173234067620597819151777299872376622991247864622113199844469201915173778697081683207550428345983866439876906335574168387650255541281715108611550746628259732745469422395764244286299959441957240997925218460704731387876765533738650653792750825298689696887252034777695512458985528322979315289834704129646398639357146573637073879340188622903659705674548337992307989282037189978067474641833582048451074528719757728645247845512180544266265843296533049072495479193894140147199180981060747091991769437812051011694465028542874492235794023014266428560129270024879477728729241232735949891644789671731022730466037181659997758405715605037411728342222891391623469449517854270274992615657751304502565955694058514956209649656765899705676585714838738255050004751058435142601017737046860067462648329170943508831654088190047449605851495020945831596485479951331632831999149160282197521184766985735175302264624382571162015860168952556405728338174034057370983335467910374235508840677791677908087504262656724336661256582759128642590137293342916945463733923904210691571534091239674136499160173457632286275589500526961020879435148104758805087041003411057608983413517020910674841760398010421849081975759598661429715036329664526204982677855393345927140859336798993872947743230899489037083052244581369455727491056586102851021797054897795137737602977213010448676328059837825611554237100316219313595506118983146306540453043586091925104211008116852436063944599731271626673591358464156270932092536554951800022946891541465415747233665538151970597400232342196150956253127021583493426728210643392254493092843447866504229926972427003441672737474685818701045853828445238082577014589598727006130860363526606025672664619137337308636651866981628650140834742660959140594277990564147756944527057985282896178076144387700826413924926173905422632569553232553295175802833132203208881543480149454399809912234333645173235687162954305)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [25962128096456822802563102191664177,2416686261895963906239368543334,673529382456150551737331092906579982149640634923662526,2198835402051006174304541556042,3060342529211794655077980978507,370283123322952607931397702718716579203321953713741280986916633953,272041074794264021135146383,229722176736945350964362709,3545662186444177354273383464408,673529382456150543096781163307238820752474437806112233,170161468217475607461584790270959762923,739395976262217248465328598313544956156810748102622710,163513056400674890975383109014775578105,5068871521937309070135506320699783252926240931118413138255977903701503]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1680930519509795271424669257476645554625915427327389031982977867050539629894647985116806018046742159197875226316691255120364234668369248165905058242278888198089184726199467419497640484142363520315979337789693426942878498181311105731389530099260430056208080474548056799937074103033151989090061624598118073773082508811017623473074088164903446393219670815626731180360764975989963680015315618827358564416511784374830193002413267722065403856198717972232503944129188536809413544049634971709190367845142721734781833447084749488364327661405448789982327406980620959061248981095339792657020403877202570826921019257030637460852899652811590533095552325363164727270327867432912800831612341249994911846577535817645271503988066270967227242841623245402280365178492572431365964904929870684286231067448431581017463507904654941557194640030570747929491511811149654538534946493188205703302546463628879733412180933552605013837190668733479715618261608566131641972047650573841271840048241257629206267494631484903473010581858663622555774912727821389546363208632759193606658574174392464167281566193539768290600786250396660144668017168952810689011355178518561545820081136351830914455933696119746334752806502439317122713546284725864619897590501938441835578136884494942199758363110697831058732322404563113323653490857855276041078271113493460075733503649298974993034127854239945559197029745563039248046770299083882201283216121830426982655294563635497333033316373035418107377410164101928064488678441721235508273649293206760618914554972510793295953670115671043212792117042205375801883061489039598003241790206253800069558561796865883762409194919886196853585248381011495257266984715758292479024477258050670484539116323825877944919119343349927704441235852362824833233520880154329576350057931503773289403079203304390019804970219106880242886965462399541661150020475793179202612184796249084605036540012160121705233494662148565098750109910655039909505377604039909307822412925800727105150310540481158445185094354460632188267847096379751922662361889132628920817043489662073166234596942342319695890864597854724660762058865854558693626021368756438323828025686612338768967419131713199043175978724319763592129016095584436612808427692433689063791928526246045770435119394412515193500958412840479877792154430527174037675837033633734441210858274562643233677191382553859299453896181217508224403499884433672906943180038151225388700902935634486952801073169880926019439892044904391817396378873789028554627646103604080798280019053865867626378205478784870216469759263165181800663765990306792891093746952213622604086054580048740389621712095646493487890223947355937579991677360516613842172870472097355144964361447127325608128919630234092885911960388604409655555112199648164981305960828030420677941439328239097276201861678393503761640093962156707537412226698392209913332892048)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [91354825508645648797527482381847883878072331451919,33205760817673542581837,9817587571284296297120094225219152,82217942194354314342868794349028176361379865738833,2535569613867810075644411985491,3733769819996553682239638683221,10201218300473376920909326763647431034658673347777375387224,5517630538101521495046529812124206218886091872958396939871,748371056255616649763857498930001807144005902149795426,3060342538067312797524101578353,84416120086063570990229068343508221633,297429992853818712708562785,17039108837282380971061574783131665621480357731,9367540713824520818099693546549743730491072566711944953700,39847255166376565751752,27260796579135541762663286320316361,152334099139443677098622923,82217942194343015336947625176120971585460234010573,23319477073014783131598,126290453282272892108191535454583963602,2436538038387323625975507009491,2377073388531291331207519059924,404839320892743938701380989604131453539992494547022233645609828312,5517552701080874452029625412345112076101041367057607606235,82217942194355643570864579264901080168440146083806,30506398122813768730704140189876193,3585227905355520340315737505763,187008472876674170129689887218862735737935178614405356824188635108606076433020650334765038,61632969000742514889777295874514265347107379857392602444443936037922713927397022003291186054823836518240914161663]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 250467148444822901798260238154398752416304445942694892134056519410314714431805454548692825719614224040020146533754585777804207767521310189276106644154285642799017549981200036605494241405234633519999977995817172949619628500916288923946560374263474587190269652121952299321556582657860444469547227204138090900755855716579641809666333792423725967107988783216666013669675384635277275916892461926270417254264989441133956923861594451545486551480655894510128391422683677059174703084913287786338315311785683459144374468852901608042300485226137327338339485900834093471482744407604212004389049602203156494712078257174180567074135145888844524415593802643212090241218040460214177103673309515170145764512756788244255194593143233543718814530440086015487427952908824714745073257748834787697037160602694243624982455038012975452310816369076281525697350993249268020313704524217168200235706313609928175390393231597032366573481483154265642348834760607195044635864375171454501619864182086254895046826660627919964883803340124262010859273043759297663429108258296340151618177937507573847977730019231179963043754180995593994811684926959278801301406984341590860728198751048236492697325032241712100836642549510974249331845387901676830137142244507363152204318828931703642061879761509359722509828847578485949733438982764314747689180050537496170885177715689544667148197028787350603375565028577148239763122163454871575741441929724217295156844901081640332418967946666671528471432249943348044661425552672620675046097693744559561720717165743457552628467667389474765764338924548882843075299971004707534031516457837865763192301492782464944905199591605944810275970044839569936452782138360943805022265423524111651487649730810124166305062231868213180852090370405791818477979587917029922449247441347925092708625776786438058496246215072165823353542480215241888754340714334027265991276310142163103102546596798138456808695284417641613515490448298108188045006424181486382255897797964749682287963515969115306477346138640432739795319603145049198126184950703635078760199405269959305084656319466009399093976125011722050835997922763538361856115467871233751979722458877395843923293783628218697263912169157948916338161884821842792668018541320654188380851722506594446351342534077306858518607671784243251322843732960305682992801455903238793260553469144485855314377533229651600833082317236534394229492710421561517058838454311682866189677423059550438326626371041573383693606807962510603622941545462626384569599828296031967646187288187369468984892046341274719920184939133992117169058016452585296527036392544550072292839586949040834571250053679178028755106956696232158855506128668946293067740808142236037554363431898492000497657363176968619166997451193314159186301548112367784545667758489632800367620735147227708394292487244261538650485065102445781141742193702281799456173942574439031207322756522407689565735212157378527585901857900677141901965600226196987581517)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [309521316905196859664515114,7449309215213538405120782502068241189533696044,459410555597603895490003150,957922261156701426131118185571023944499441613318963412,20771069330304235193670305037631701,309513050025386169696141528,30506398122813768730704140727697626,309516889110017669915689276,10304702164986902995967419068760387,33502890555191722131782,82217942390373573039276660752343247830331859845572,15416453692805814288304268227953096,82217942194352320500875116975218820650789445222907,19960258221071419885235932112896508,2377073388531435446395594916349,2535598629415538247682958770687]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 33037536059209977671011948504653046473072380253450901645046499751901423380539739567274016181135139319628051032442099990960390336549568201463031762907630484360744155811561762429526233168732015463580175973044318474432805969237553018813200385526404155099494128515295359141527107936711334204060641702374687407524446472387147391690868270366135485406405248655679061973927665061119188083818329736367961607193217022333698973771232541257300148338863719935304418226505100662040907314165955632138508612963331594607958976959562937425524337536621018898740024301172303925508188377802998341787996401400616207558704328927720320583718465264151375980269219876505499981273362994833156170382037629840205670659899621245188018413027786458336412118544710590174727474779584112558094638746252921851523949174570128196632359066550661882738842071937984729142770439209539007931858533623509362066339785017410510325150625786043756095688459722800614446902589234837780362358742459108630734613887804795481876825908762162260470494643954004020930103265606555318901883131818448543244095713372684118232764887152914536053370699910125848111363567558790733339577986757497877473842546449522457919123873272073069650103398161296746777579038963618744323312139714638121226837484251705857332898066349628460312358355148911138898912695191945787864885201357341343037704104163787916964164215871320430869906583510868722446071328872825771507389156839800730308031596977825849421915636927199076101517594949245053456568212984876638191222472625329467101653265824008984497774703945887265134036745977790105822477920422361999457753632177822355895626750927221496006297697115054508509361587933949005635356515600619536208834119481927174091539043327246063198453857019704226778574563996961431954330165351246513651475409919262928624016836956797491440162690547573642115918074584180099272685044221422904788253549334343010519551848124841917684606574410337736512102676759313902448663903705245747797542150618468680026448917607030817135584044707793535914676947211314997234605681139036684447688742847372420357517776190696558665590908713161170182700250577436555356806536116151053401614761457546870490641611591671749537732190576643670210398398102540776542125745989243461347002399057260206480744285612016787763226071721665660801904944602921549989017476414439924542758806802197429873554183424486258800478164352593445385912643265267468625188181866617920618425154159844363229426061973886073196440667304001682196345234812052446772093070477297201977089705137623117577094434667157123865496244011373169418599364069670107289772035354825510624262617725280473809702211966811558430388485333764802355356883709827562768178074193038667930930803133263006507849281681776877057833674874934632438765401259176652828091708231690574455618917789457727906259940081931668319960665575023823084058256781172175791073424386506017695107677970736090492)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [10036369896770387614373489401381954532529848836,4139851638437093706482266489350,265995560072432510936171015,309521316905056104458371592,696978715322273208257674667461449457385995,309513051052341033745334798,37782246776193080771089,3070244840600149985260215157266,160190797806619864639910665812220527191,28272114476593019743802060767916566208499722420855773765859235306830348947,378154524733231619587855130098145815260216356421643835254009244172584177255074,20983802934515516630271115179085451132031486327497208042139820452953768639,48213928641605137900318534152413998940572176473684094053434055,20983317619274206790432745871620120017155782565588981233164060711640285907,687859073392646856961473439553038048265188489892196101240231215832,76335834772791388443617980065283333380855294402987098763084518,5419472999619998211579852769078339122382761992090393953050,1408166608491104465403993534997198912968384199787603812423086930715244525903594273,85080734143412217483360249268320093003,37782354875778276868950,31141076592100663509848,16771194958691391695587539958399477018539115353,568758349294739866614674925734626683785160263119717211,2535530923518062814002314625950,2416681413794419696400793355189,24407136522390505012693773128096983383013624707895140684509548736223658939,229708598239742521187779516,69427974065033870652457376160781633151964552283069,85080734143412213646149181190763692991,1881891328335020603547405009858,2416686261895963906239368545219,20852614950425801941496534542271432,44396322705123201496209046702788085789012393110635592576582602,295012731510395413407613899,229723060883421873315267557,363694675600387230704632001043811192845538418144027640494306542578,28272680702950368529549508497025690096538149347916588473204341385854731253,34014367494720048390666876987068264598086774268709010715233999883080745977,13417965203542322072559743031355252856258563038827183990443621929167651029855146623999]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2851589229919438448003367172317263459497912260576081999759290995244949046333102712688123497912364841210698492833592252647916255325216216849591324519018449534176838204845261907148073354284631226767535589017351342458521096143820739265418521196905933826598566792743501757606023507911177624721699043672600653740224044317188072109351384766224009468563991286276560052609577421892997504796544951834090381346031154811932481133862431492653387901132315345971065890262852799668973777899640014701015799042798650062396417852386884108520689630116142391439611071284094601886450397377663168990959346538563799347543658617803594393998683677655510963744826684188938317657451052003502026499742426022060159527024594135203303608903930665657873243203564371660204482500890800402690170195661017148940020752704173769272635435053968150606506747068202881665973002611892281324108297649875764387400225691658076508883287385725817995340271952937456839054954509280207166256725863017658374010819301208922611128704369938528801625968808088027375921909441124774403941027869956356174071650465266470809521826508798980995829443516817876306910021364140430466736670082519453345196537330787692142292088034401513294900867814305595346503196294013872333395546626505576110114581821335826245685232771658971202517289794360206285241569444912262634192696551556772722802404036059811063652186230523912195888171353511994425104164386262616350629930050937491239657681096141125607012204611497779682327321428524849055853301743210743699347286308645235641794215065157247367591478503684598765576816970101731773192175156396820734580021523619058757377971834221536132977737863262478841221369253354929472132266419648405522655733202288195884519562705602936917347973428369311392311783756711955899354276571219034678518573715059153542864853888584321182617725815181091616482672212947822676275843338377033777766961131674172423550745641197604186482521055115684505738788846866030752777090919311229961539622216308597211596905718494565972962531746142900118728068620185057393332986271997729162955471402045326736047953453015677179819877371503372251583745180577293757778159778933928218267131042839627412152153253156867859689293550774219260304393356200385484403047909816412342608507795931770277269446783678350335190769453280695720542924656762139083382944794828906050317678619237252858831224023306231157589409849700403130595048481529910458094112659443229519720634416191458032647331717082761146071764560355781666944912077967166941736025753332074176176014494953106127263474500835958265892796323967334510076685540938097821106837263792410539715976717012562658800609793083476713888617975337546636602347737020996873606548380759120482372914062463813024033645164484005164835775000080541174459818784443625398280904128213742611750215897876744321167565939326085247824139173124961014799537525203004988225900963596920378222516671425101213618164275668874770670437483052855713478476354088009772595114143297499340054673456425748)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20771663611648906497642487428891682,5397411960608316209544642996008855171534308436,5709671415985549354707040990286425612628935768,51626979951917391921700685353445245452420577356039244611208284,2535530923518062800807100433547,3773421386808621145112125719752,285340734657668019961119954,3451269778162886968416112763896730729041744950751932884933173402420443,166173459562975708271173596099074934023,166168915926854448217300275784241005834,661556761043119452837244372111381378606146464380798255,38168432382731340696321244067159814789689594912935176066483659,3289508461895466727415863622825878078488942957681352442199627717854683,38168432382731340696321244065537182404897909731671997504341470,12549836522655574045167371643448901543130274967328377994670376498723340135986048382906557300229631]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 50797535299705020153860411540575581384000198047870664142058774653426555004075167767409649075224200300815120691979340567759857730362637404144975785417986081711120539433134738775919510565687396534696661838857251101094980097697185230811205887831568141117550221565602558645633952895965568539641634691691396889633900485124602338994645748038058643759284209073407062507394612759450785220419316233249645112192151984603471163286992636213134625022377023214563998045585108060357258481936094885329334005325363869041105383756962686430457044889923544881725019421632232387644319599718390359646252605241407004326910497700475540749548346191509180234034406510867211754771356888324058018787071028364388527514892832953442810891994047893212879556120182851063254053581904450969392142629650826161213873201668021627892003578681404483658273158456553162038080013662574612169241212351312620984858305133012286560400035513807176715474098074496901439511333590855326788678110111577359417013084045897351994957161351083675965358233652615456615991937158555912595186110687897374043715261703026106152300896033907672714113794344021785456293244942322713277792817985382099610343388879023851181513393519758490882039129547620311680643210520912727934173510675388447669334189627731868162929176688714761514251077616176039352674644752303131011361563686018143340225606776921312515057941858079443010363691857713344809075601922680310156606765940778309480829951312006989899382848565074495061052360214037108704874305826130621101743558029600227567302147095198947033632818374586976914298524867049898903191251352337031441960589939913495815274061127028649210433903925629468658429529918624963151666349341888029525455651540436235777357368193880730042872852731912573432194912858414008251885622838281830847640191998431963562740671877441596801529002284983351888472870019202142860081274473154623517295772604670577276250071401519581172257133912670089139869871189603664265307592272607253747342445936182630457069805710344597162330624117754572141520378531107525026298453168185759995255237303715665005888675016206077935789378791863121009527096305501372695348171592301985769687003463842039918492397288406244182519542799918485356100113047616875439799611837186349105925866688672166579274643692336844550196002071821750594374453940034517817203957090056272249174216538401329068801986439862678480191534900519102896734456010252293863908986985937150643460367311219901224514085106474066003039095596007261015563424208399337519683457833116440940601192996538113284941794689800649691820358489251484956898396525583930511968242893277135518997428998794306077490282071099685183283934191618923032432277524903322987074543426442783158706431592331791672753648421895693521762289384144483789806534521799796948352488573638840782695865489532648250017390486932686360060088146145379374102041228314479741886877834099506142494934499058639296468684077)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2416681425305836529936034580013,232515309722357648571426842830623979704023374104985833323167001018561173833271,114094818872,166172323431078098971824816510219339326,1361292980740095095535101652621376889767488,85080409565415667355714291141016503941,84416120135572709342965149794418214596,811318243473601251715947983647439057766118,437658513032965,2436527156284744351122767693574,35568889702121206859530,2535562356475411121396685489941,568753963451554487590808332942980265690355141987714851,2535530923518801615474279860004,2535530924109403459474570299201,285340733216375397418682227,285340734387447644272871317,19148892462711585267278837415954330,138851130853265659298470146950052008825132236359598,171895337950574275360800374077645486122575539951105727471156321068914810963912,309513052187263525489166301,2535530914957656657898281125876,568753963451554487590808332967159372414493478276220926,312675798226496621640185435232102434875901159747853463199127750655]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 63028507913063213722165071646166710445372140661618548318835881492709668606494066101954242219738881943686650851365337086177948806189348507683201562834709254741771874100120148287245331497949663812050517793742508880290039224085432763172154733622645616169045806421786845950527663028279358811143783980192422635077387399366016214947561969936800846495485179504939437253930371812170631135377952381313545437953693393671516349653766251906515110309140443308509144726306193325719863044975612204994180787757918340798688352086579728797899463687308651937179872128603580429914045889289082255723281257356004810251326334124131233145718972483728101353469609793753196348152497544281243669010604665164673280279927252178468272200981967797747022084570703183542773102279285552004498455187166653481676547006375093071434929794022784201785210238015867904175128987091490420257197942101654219032764028243276489438914322362692459737080581141195091905065827707645678412427757737849368151424108958958885276151244247541317880263750928467936719999496909172267205088470278953346570269685623543547240599246419584594367714803204953627455609433189632261699518452247312832670043606001910565381011776919981653798613396332316595039730303004184483954663068350975220090918033097692544120476589860499853618844290670557956871513209077089806969282731010463877780275395422785440284788823860697095208814245714462560950833178204161170018378341890393443608064255341946538798261602579958016410929496387189261272274649799719502866964869177724647991354277434997661249261399001595379361263261873182063834708061816016786113880590304132159392441578609646896235086351463340067690460782041397479301706808781275240985821257599013643374237355431552801981267669696181632932131157305449884183460508504807377026342089932686489932661142349279508512523339796858483112588968379738599873045767354735928635583376811258749537296448607412803980035056432537470345069180039632684031728046829939127447302104141380148773944658294243801529939548653799026915593996562702970785735329085398326482146318289970903612109426276109590137898154078383771243073521538326370871733728704618811109311960270080276097402185020404980632107888193070967434045395982242652762493383944570109366872437234226985816768602948396042303933708400778750380397349555265741191262361676634263964774222712072617154601525541743949791456241041796622946860867155629317697099848251613394372285520964215305789228636044560952331944249196502962007532213519563228314226209550887070998799072244873623886577453452267790429806755162183308333139849164873881245224078995798922128181469574242254390428069347865213034021909954437539762020421211703699203928454626066764758705174548893600779533114042191331907947913598926146437334097997169434371956794287066940434088543224549502165289777842754867398901938893708856920740145745885300951325289690036823926256735089256364588198424393102904770790170400924573392327676284)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [12089762203377662924859053091604489,69427974054144834910987345329953645714147969517626,51628770023450951334263064216596869309735727039080867228993602,709450902278085370997135825128643138356006444266866757,718429272211618429050384690808058078622629378552416326,718431830285721915248160014199879448004822873314084935,340166209787909843646885758127767190208762376813721165764585122233826398750792,697479742366707933895123521494691156937195795826788425,3289442632472642561633517553858754943304861079820061806345642404923467,5468605646570802327477595033217391154867591884942961723469,5419514905621820831670023635824536514076555247310101989454,5468512847062570635730832400482374935783338604891227473999,5419514905621820733664049258921199632002292308772528244819,394959263145937983092296248179088186668359475289375018201258051671,45400806225092076043149011935887697437575061004131907635431515,401551324934176819594837735429464135463055188410684008156596455517,568753963451554487590808332938144267245946261101004901,568753963451554487590808332938144267245977047426582630,568753963451554487590808332938144267245972649380071527,568753963451554487590808332938144267245922071576627304,568753963808464426046839183574386092939439895126919273,568753963808475315082580653605216920926877711709685866,769310353760279485779919322534964563047933600366250091,568767118215132196834787062032474935505785313865517164,568767118215132196834787062032474935505807304366671982,769328989734941784982664422477065115869134747698382959,568767118215132196834787062032474935505838090692249712,6302340090753289946904090008665946860587214363740047591541,6302340090753289957793125750135977691415201801556630358138,309517774661832793707595899,28041753415712228657276,229723062540984050027022461,28041753415712228657278,229713616150456134024317055,38169315183976344907375274927203869063004615247077315078572160,38169315183976344907375274927203869063004615463274286716733569,38169315183976344907375274927203869063004320099172135725746306,6277670503601022124030801398922462515575073547296676169859,37782246776188785281156,37782823236932497721477,48213536358671849808891498401091783050086091335508735319525511,48212947802545309025347445597647040797303870357221742669121676,618747881985177160394406929559893696533098218902024399863147317389,454574999821002981101979790,432814187241785500032518287,229718634817915230876289170,411053227052551430178752659,618747881985177160394406929557899448821904129859278945719675701396,461828554846783757162072213,2089870091524101065322899196054,459410703171490512589703319,2416744287382799546939186923672,268413410792685548447942809,48213928725413487791421831093886101987854709952833889797851291,302267466461288337593026717,295012730969827117337168033,229722176160273475784427682,3050500671640547503446545811620,2297882708473485950775833807013,3070244846207960183667919669414,3050387024349290319090063165607,143566928108255184853322785361549314216,3545613821884706816270802405545,38168432400696850509908010047402217149981778052411018332391594,38168432382731340696321247390392271502735090029320046484703403,2545485223440379283344898869420,19148892549756606345514295965272237,20284846142890571671777046179760302,3235575402516034322859204745816525172919884026738147987912871493159090,20983317620918907756132180245715461333715307406469739605815949936571402419,84416120105892372283584253660419344564,166173459711564787401826440767565613237,20983317620918907805198977413104825336004998203804915440236935445811742902,84414659633743162039783881108589168823,170824621624359677418255067632196339896,85080409585209414523171599816181041337,10883972486082852280463296035518638619420838074,1361269052039596652557357858184139780704443,226182598275284542172966667392245767101865297279181332902468974150478310852796,16949600934236530676075526726183762425562450109,112546599326177628046681643148717228979767884728510,1143498622293032326428185247381558152072130437067786431,17039108837282381347396556389648739557519083712,870825558231233,60212190480347674462402,4199240119621819168552352565443,111410464964,855432395442373,105507113158,106580199623,890616767531209,899412860553419,309513051106388636179581137,31878135707108065429717,28041825482103433349334,27155408843908717103319,2297889948449870373936321186012,618747881985168180928436371471164127874858063889496775315178834142,3763492480380850224157237889247,312675798177456764332476991767958481334165896760920947091305318625,6302331111287230180382737530563827440774309710999323592936,85080733836329334115085561462459615467,312675798177459762603888868282638983604592081684453438748575451373,20983317620918907756132180245715461333715469685557236963236186524983675119,85080409585204574687245937664542951664,625329900214461984928402215620854580422466843034064992437426637041,6646319050535741454086060692060425415499204850,28383216518842486397864282383111424460384504670636367255467868254381197556,20284846151353052409079450402703618,166173459780877334734936629973856962828,122356330415309007863922308658878794506666909296682955477398002923125813627468310989392218,163514841411156997637947267737940412764,295006827435302360934664561,568753962827095507083055365781768200943955464829061505,124239058483287623425694902891930217694114993555874,312675798226454714907388961787281912867353356968862499151335442911,14936075479288222291808177300540005055814675530947946043973548857945118275321408932351]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 5664899965080233784813980734517379174096146248581303412995165781629449796494276064163893764563915855028475939900375643284707038227704541636005117882872016742714752445145901004994104149830010733257673446550634233347333370877637820923065123949168094983476575566760235898203244507101825141217565134667149493689943334452481280683575829074442093476937597625601067549593104128721121941266662033414898425272831362858076365249270522563505255537123582225836337457569948102510731983619376096864440202762237773375577021802016161786131390788517302451607093138475032392839125261041294142311501658619967704750630472318581663732898075866774151933583205775293988714675766019875540456290401134027594803985845992691539082561320859268662827835305934065626837871597114394740579066871948527029046682400986579399836299475254517352429265771213219143030808887282900915721204995725883870945392831997104463044256821720667904251680076089932286401108426898045903476752569236649869390257066728065162205199238093421176301250403372510754813156166635171344793225707200654712137741252355979060544650093382152211116560092526359625096822032976351437199090808588318193464654790712388036642472201100490974873201952734082929608440613672685037612854427338681106800327500297653849993746101335782569641471653220672945772197992219874239180982199239893928287430282079326728774577544282103919350463274086014507259769039024687124972216473655912611459263666655988503310042474429815860155020729367628863381371913129606308766792269277572663042792456418633812133144340109144439685455436214018296202461450214484221432006388065354681345054854377572449990811622035150563788363582647353435150078502712445304647571500927287967303461294264501237863867424529401078455995206551892167793160348197356332890293344530770601911933329917509305255198083087658973527947765014979749323942145449940234842007776850065724858976178055103773045514096197025558540029677002342317412037993043626999806127630643833454372222821023413275636019279027166281803768862874293750909504676592067719572474539361869899646331095274362123132182735010159645495113617843485740916822484268611966912177297359740144706579196059344583347845372155936864229708656439223297658628140421667208478718148717135163161885927473219751326915455478396497676393902282008741525062861544817178610197205653913007507568609488260955600387125984338846642196189176681063652839950377253171075597287728198517473566548798123417310548249789193300796165794938171607595799672208649564240423710225084210527767581616158125847361133319909870625694802774923339683955867993062196434777679080339880038082385435799749140767727742938325777981624146760586867667683151506599650814948587623782706954707806883329850601604923283797728301664807686195466653889709461278093260695568116340030560845728486146398645129054328080832441401892838509062620406988197931992367186902981127808681927515363793068508849575939970356399731211606511856705202915746603282068533305199915464031911942901652725215098928359493031997602554274463873530573595843820346755279173514083277179154035408700949408201340557563419940944399061301938741650060894206431859106524167515710308069651455446622544672891737691453976219113377597631867490634255545985443638285676916253739735002899029845418226092970783871975238124337614884758735566115390804475637506842617)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [19960268175372817058301346541947441,27168509196370175445043843789796022580296136564030012226315237507061434931,394959262557354926923993636168081426741572884028618109561485576762,3585227905798224174874593937980,295012140457883555179678336,3050424501049680358190332299906,24989077512599129068293976579426947,3050356800613450082211859155665,295009779274642124652563282,375994821654145085757934419,696982703574168054883624878086969122573144,89893234744567835771048044759817388200389831347034,696981374102783328121069743014836098222941,1143464271741007439859285828610995689452111400773864286,8475094479726187990353336420383575566822853487,2561499381654750683062532824839260446205648866761680492040057638538112,231611126073956650961930754277032771463813454120178666207067885366988870962051,2925466889184070926320382927950605521322724308937274981679751836257164,357112658253885689685591008828322638747749097896297000244681296785,3451185856425269045893791268912851439207797844312311498279760553757624,28272465023369999768939178311114544362158826323270776387495667031457319889,1556482493177944683020201463067697331701278590289398653716917243593527663751457607761292708823,3451228640548978458201020564313216395515805347285859964592320498551807]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 54807835918548845747804915553058108911563823251010606107451531667550332086328451812451489343502777959273351178148013388924486971175066710113429006044368447661018578064375428885212398816054259425880022628553362151150056977624063132885835107500843071810344015948974153173440770585345985658522568348761122313179240866473083181524819039403104879969323839061835556368757007730603489136875795098833821665607994743879973196443672884767662068141747301209297342084224733879209954100290339617793988840882673142098440726588324295470152730884615283690986241668975116363554311354229757086640817792725933314936646683156764826914626090527957513558773358699272239440013177224144775153494017235782720330528595235062199178758745543526413432751803588248195261006356269982551807251928583396788725924959669048104885253980171562473814100604323903645194106061285725395138600623173315442989550980309213271456202848821121043621700671007636962017841228195128339263815666340451039710752756025758048023192809707066659278447164587545051222483223850603656106010286781670443016912529983382373110762930476903532345882876059805965561598320507939947294819581274504226266056743086344212945024708445497752873970760374312925472183206282536961563048695981781746908389942292638429478618404753568710269284142151184061161670446173092852990479952339531794051070083856245061196055246862443500744613807711934192898324888068954747292581328905256794177444638231313115257304810917880243472873292343157673366616328826753595391341058347619882293889693751566603674127800361550709545702337927147391042383358686305808541537885047780297606486766388104276139450474857672604867678436171860432394728707628486059061283388135422475202351798504164347641422833907314660577312852554087101243274662378841315159345746545757796670509453650675933301859731865976885562734667590707073119620221616179518847349156423483528057491258771016482035150351868086249469723034565299200703593087832744213470014877690322017728757320689005859110528822248850921539017058415015130355789173604700471863131707079613089487977281981115846383671021793515727677131881848180898608926884593711471046042271291127418676430668958614037300240452102441842974844016748642138648417853726330526010176954634246693741205932580777603656901390645293553665650908202447325134796828664229483122049450943972369982326060548195460712616266740834877819066840063792205864538034451380534691493363620597960453596110571308603664097871038243511833323871485473806174570015071868955366649438880658633868219473234035622782420959930165750176839260058267234188634729202017623297157904024327418908335350627162226029214902532952166417378770996154455089526364740158273992716743861980627289016276596498336254255157637325347505363676318806230410186631877581554043641896633902501244753777654008799979252470581130163723048134068307631855928281163083391472220300856596994338463419176)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [33501575310587557202967,309521022117447692461952054,506853572087326164945839844228435092764872830187345598086942477479,3451284597346708204148785891702506963810411003810983373175457074564303,4659340232419255024393465732614889476349327352491064348056,38168432400696850509908010047402217119758337360121103607844291,312682829119896650251871986891649012740966472976370166532775267789,17039032610039638915186134967606432390694522319,508499076644653362414269289108858037046327432484112099987025743325,23854996814647259909698992659114821333524931493908025198486932928204819967]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 34260987777227724129897346485255497190480527477228720250173713295822469797191291937807519833664583165515103626517105035469419993916847343635498306342500365667101927766774364053928984992743009786903701221719943563486182298287416470078574949910155241321557198601102153934204508358720825989007154806176695716913687325164962515380999710324410635587801709789682251013692223926089064713810099936680834351917835880043961687365284165055942496097909217048588405779381465651738864795712469837394949736401007067185906171244459832074674434575498170874211564387062109938831462418154565777502766509992840301418875690283806632126981400133401403053915364910057919137116327223658699573844724104791370998608240942500114174536265176053019970420114038054318639353528851589103540105110527330567766008208439253147296796781973163360019459992766559782044394118792546096193906869102970130646531639444194657313701063340085389267026781378847463290269618916468315104638908482201925432905668302942803443247467962180878747270595108188213875941414670632951081403523796692354330187897619548139731250060379158366287084177781722939730018926083550191896852089890940208798776846162729094162035850951955925282208522039791578119018787643139987277565574348444092102619828285609934012517746359938589884836945423932604160360887687602274708979868167471792951015706316097176829037106333463619314713231071555586987871469373827712029940547193584043617765393500368385542876815120269061616856936704000212494143001861390776102680949403605771896810587202926731376094945914117166479784444894876472557589168334799084726791955097421886076289682792703718889142996012194256491311638562822935040097998322652079713746902938552585066408902188506809627262086916984409454444578743029409912111167921742481465455300519213336204308419032936511650242367490265342992264301130082453069284883285302511178502738969795118450412473429986034315819809062469249079174024784073783152495668369822635154217800499280454247247598444501753887501959161571056138733180146057121780803654276195444087201252074557997401984890941641074272983785877870028492880482669939371436928092042127341990554809786698160700999691633840014942254064709663574541264797535992705274565315534155279987039529311058900926899109236043146914272005417720226911502830615511548921610664556194974930939853105242927298595414786293661548919754847451685845747138912585341842689236046433221391832098251707292769475194760618819256412760816668108283898586896080620611622452187102170770578504909209081951507712485899385764260548895720334364051562045677703984971188423540534254719675072767749080797420960869165110720619807426300107762460478093804761051077607669638342437392217094876487604692704093005029452706233935277089177738625150141111726509039032159205681350016871833887054277706285278784381335786126516990)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2925466889184070926320382927950605521322724308937274981730329639702144,38169290664048787759239029481531847911486395917558987627613870,568753963719163429973175810636572886481697802153807651,38168800265476806801032354317305545716276276558942357819412264,14328858068838818390059204664651696587861273184936648351080873627581791673963279994677,1881851425813349385793595952951,44798817456705819432991339868779939539608392319287006031957818,295012731132145826366574396,2535598632219443346883050491709,231611347037748649334863482442965963490277810602671949990328129034596031319873,23041728512206244876067418248204098,696981374102832885623539588053488385707872,20983317620919711347753953010124340983429402438883232754232207696089501595,4659232463479566394024389231945880776300383684406341980080,2476169044754063022817587908540,6277670489350310724284968476525736846115746548820164399040,38960802558747720437697,178059690278551740977043032655383514982272313511023906833295184548931974947014678644805575,166173459305469665462752720999245565899,35422054438827807985612,58325578658512653816634005467690671477389454634046046135491737776946133134357828135700334776416031492782645235694,12549970996872927837855904406481887791769051020270914914540247327244662487776386008547931678756863]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1498735446866095832297095019594561743531656643922554746779704426530209821644474654062406254599288818809846441400398959569759887044436960772830987274872362214464184041808674409638983536601053625200945640949969598669932408527306616163251053927364713039848927016220623465347982755191092324777627445505842860805728151375190314602014054068587054389417580701057818522249009693945899777499148182017186560052901724357268501790632810762113337371804122087362703521647603414307977855491344364902631816539159755893413049030768211100544153225422820237082683224854862115943949049990779081625276809343890433340823586256171843246370496736021653043926434360959811298705655646283803842015052941332424195400818970088509113456339770672695106296862917257806288301822319491662991919223916536389253108683261785635163096583740116712995273847497601508315748056928773629077772053526799805017761570040992827331784612320011689405387640614570467721711378140592577866824354200949444312924392557760485078517768512366681886756822808913000592996862328757355037479231520075438568506669310431802139457851536799039437086959710746468859129334207072002454504165334938728922888271457895190035242774300497175397832481634140174066970607617319690812821706079273757844347812110090637855354838924914798832425769074569741584425968092882819125009505664958444292541251728316331629032748582210612235030353111611887229619829099071521949809372831172350778390756629896550720374514029818344083423481270020116809563930135597709256396803412098627240843007939195790382969271965216945310470322978778372554567080719579547219278696852212907539736826147498880070645279147766083490666913006344914539304945582922608662119373055666249177851708299727427167092654566575308306291795096014836878947036806581329741881053309761622019645393096576117614358550043313374593058791976162307373873832751699833581563422797834453466917269000307171138798106539602434450232169530334871743952148479390425371532657546128786163616123527861737503318820248889448942126746204776029847945943414922542793231899583986906297707542547691672044699698010100576242915280591846632034810618025857526561396556842893599008856208850468000299472888948731200992986162636310589811000144854975944310084578445511641030985389374736306733550643066134577518569691106858083816986179020924392775285414027775536014955600650337769765745467868577476121258828629683102496561895969450984887352362961321470309439755345757184914896714138510744263372117748602360240632905048154236254797938591049954139830947069372893009764389497769142804247476890503755946397645626551256595087570914034993916483121198927726198431992367096534966634566917033452709055394692215088928623709962626866096711141803675964913562514437982645847448116026438749636475695782274341887146350562518095146789874828450954309326517328179960279873330899758541996449356134608298497375625551072953911448884822300801614219652541)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20771663611641675337846611345297493,568753962827095507083055326165268649450723830202814630,166173459780896679909233674676799885481,568753963629960449179053318070430013391104356129886572,312675797956735501176717216514383405092771944026433234937851072885,568753962827106399442597209898067085607168800457675220,4659352205039775971227281536716567783902649284730429559256,3127666489187676201853826274900542818612324361784087852575573490455039]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 41055513440420800828590012897187798098106584644227631611386530372421033826978921762315265516431946274553649277001884498787150586379633058722972885970893488649080119871521767018982796944317871906754231045762461407879031921499707481733261888428473927856988224848898088935837004622907576458434978551824621369194622207866843132003584819440720459014751192946587974845643638728667245169879687569370655380213114966102377787522257646689980205906757232463260548368012702182489031807875030733355522214415699023010575157603426168291193827228578724830307775323934846960408315822284588245764126599869565928853782162784421391795018530348861758971676900603060693613275178895744208307690414151911361743237097037930938391162478316480282295491936984928625253758766600859468144393014227648829736902999907727746930391007566773169179632215683769302720863540173821092965000707155722678614398433584994678687803440873964543240394489748229642497785509270540583301306781781522199615055213198514195403770155353490060997536375692954711943363339960794762303342026007738713633093410998214311093584649626036180237558564958707982427552642232515671469558408301467137270882654391640310795962890519657650701452463388143618590211336493116438358544150683501265038271464770218755161405007235974729147971493983686038494510312093116393022639918839292773548792148851155346300709762180482283384536590036480173686336662431253586266073205005855600692577093720515751619768059538409780228921437316811778441964711921316777391074685998902895506740099746357401544572663624966557985963208941654342904044278518362511540552166335217439280513990247746655296043072343387329292155726656230998830574808400851229027624060443413138263379625774559345169014164727785865124089788487862753564807501551050098106100518089246646633686123117636853227325459389779373013738632383607080162977034405297507770561860310175763542791642415794777633779158581443796540598109424250385290297244318846803544320731289826196411479978313791675026439597570510175771976341366214400840573399917796070056599308689727903303679043249852305111271937097630925732367488791708631570529660960566563812970429768066923249007731748532798326659262381971534691239674573242803995278441409445271970371261641449898761556642705310207607838740727886547033912394905916355682225497385389057911651340503921854062691370864222721448139234460955730966226075099532011385479451429490856279501463632590717836585952931051743530452845939824120693854523457748236502202015473848565784240687951382565037967102292499376893659282553283301760997790853925869730496509968315084764391669443506330816539460620803150378495685041569501978550520215215114554233510528558840131365833559792831974830860206351418134851708494885618323375415748964740962698269805186710802208421368702901758698247730412293818235261767693977968503664534456767916)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [33507709420880832193175630598722067,69427973977916932016974527119783770660710602691121,269615104894183317574472243,2535598624249405080715551986285,5419493953534347957839813890895437811368922521323592143605,3763492480381300687475947524892,5689192201657630996713774973114885833859915495814084875163,152333951475410298781782950,64284878132125694623790311290448459452470107187444932682929065,47611228753374244722409530251719054936049449384718037653836755,2561440139272474744484603586661972182559825280816502259363748550464473,2436495720375610742757595501530,26064121871970356414904963224945648903215184681755275843523652104471106535,38168432394709077677304320283768713587243812795391145180845042,3181655509180212696933063588986825065191862482503014795425235950556159]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 80082011264682487842017604393151573331586635122691900111729041347136696736681317338189142035551481687499742465814710443130628579868035273114051096429176682083994761161354936521059022939562136883504659349687435798611400018103033217761792085809130528654727532410996757666599952843908286575327373443250058409380407992615402980702064181244782359669174927979643830728790370305826636188809891007979122570083113559172342393045670568337217810415937081773035153844160388213327606808773379366728178705059010443173952053098658613511571520712953758858309234142516170575977288248726682783994200462562486899741639484357828348265467067053352557058174214119720814821131840606761559326474245092925764535931628577369461619621458083853915785257313915992554814245420738393123311277162599306560325548330659074535624358951764353948096127686011446002536681081881867552696210700689513706963512443430133313642170063588748003147636580713380464230295757833905285630827279767927008591341775101141113838860743984317636252078215815281137953041045619756643598004236115307653960567244777724563859643406143494860098926007342302890874175304618797347023348529687568807238882646435114094363192433163027395937017881199803669931852398250854763113939685413859425570851227315016442176567257866178146091527004058598015796563753907163623625762059910675631415348374855008410688619169992510230671749850696034641819766642820728166803567164955824414815762434634262943938904903238592355821458786884054245918544761408647638822009907522313752409526260696678955349490598559553383147137538042695524274696124790405178898074114377413939628736539161649078770027675076803366700528453559729153731253490246950499785252642001659116404413248751201059371341952643234673150813882462782998905558270846580177342605306783282606404272594181477849145266176010786038534420582787423680933300960041990764989930872644898018665037703501378064743039624054123968625903836431622380618516064409544705085557356023544184340502258418793085195645051687888918373205170380894161427200625503708015438722295547329928281173474926103561026773988257961554892979272790548022864432226893318321750793198796166615325586320901017495612650498240991842788644389131600381736384574708597884880024006989580677596435364198072013413197899392546550691573552674683432770810157636688817828110909321446819311520108499580423666834347051889932388367797076296515472478713887103144967151402392154157897347899776119554472761847211853176719263051389051808304504373869939919035053852690736360520107026830639217617113402846408064592717669470108575488040734647996208444939499306959605239928916654457634439352015678773089404695481005195229660659797039486741203437501900936223316726741048833983128726613552415401458858180582849567029737296252205999174207671230580638809939861723900490648602290774734658626955419638096902306956)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [5689192201657809478903266112112836329185693902799908033665,39575508572347326795811158602953458718996921249391749867951238,29156171635199197015445683025359148293408204417332894423645656159248897181,5689192201657898681884060234605402472058784496245931955435,20983317620918907559972751014881687463846887931227745513108363284747048186,411425557334394944180975817652633581696501199521460105286786143490,19392192295843258204047840553751826,421299388147374250617808624036541799896575690758127072026957894938,694481469928910033778536984022813212141078773589005679,11151712107529240201722459277768788300621632886,51627715666518835558121578758910208598533350712648377459201399,3060839067589790048858456678091552386053258917146583779271617881789129915286607241,27610301848987996240516602931394360496266751076209029937881728460188997006,2436561009452933268272908621200,166168915708933474808785111692478797281,47410361497841870893359850075244428312247323471477358222824959]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1333451642084638590539381251055723869445789710377778532388037783783278711701525326467430592301929325858873006056543448631751338534429866931896259102251932508156777632668944422647138609658113909009428366551851077352712073808694840854170516740347238197985384815945793315741907650145293447051190349737032794656704300874338334146088241591761045107135335361314152068021475680776135505438381935239432007701832653950587975262959925380254889877386302784213184595253628439752023238287162564421156794559503798087551859827985322866062922540461635465709776679319210614421920520355165678130008407851620936119585621561949199793547858800479451568829712914168683964563137731083153279101312833250204173099464173959548253833938270185061524705017452270391292770816126004827359288779044168682220679730565352872166411263939329598418058858431568060126968424314881952487916062305317191179449306290477833815839245217827307658966140944059749464466651051369833941790628000907365144841648350508122003024160310968870868342018371062841787616030663492518796556309708002695631509744341689417565227198057159088494732094771703137974012028953583487503437606007118641090774441595816099275147794648638236010658597648807890626624266818883728461024629481721377762245962721715686122137600484764484682682068761354961329946834059761209025269085128000413601311223653489751843170625490711737187839691119244913686705997368544781379873957717731249692922380198245217209035286056604589360728442999806287466064133856567053432214099505947193533850317685033531592862887618421987225080476595525655127007542381212166797276078127449507606113844008346997847528674172274872326841572768926932504607887535196014642645162962599789544808103725742852225360103074426970027800728520943202250205152981870807124269406520339234946627107021857531477641197196128109537771898085516956852924997010705591681207271840966865987195709285712361247757590385086587311405766968109463950838264141583775533189618742407850520396959796715213190843494370135660789576685133849754580901699128372201773216773937783875525018670471514553450774987173297629055661369127025728670406366945080272483431212294550871026891104252645790608716194332285953286063266430008310962638188090614861411426559079843107694170106404169231503135729765322148331695088420232928215101454074571709054411180109636946284501615108231880996407026305577815075831134190888862381974943181782270989718086153549986489292026855628219420094707601731446847264862373368308473306084459692556262659697329922544290490885055200340758467901615246284907301664390243646566176534433525283996283896093419950583074773134274128104779560113673917265557481558559916049525409118206178725175202072976103157055510068580313167522397720483127583600977901027896693024807060734946541803331336921141210978662939303927641152548345625558916591617626940169)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [568753963585429742167015349590152742395263424050157119,19960307789447874679248118713341506,295012139304887271432148547,2416686261009475355587760117316,205407611060431015372533000202566370284816484461087228716749364416671442922144302665324106,4313904150577558544451997936918467533236050465182879411267917883168369,493689535628705632967594778051976109233863002271082924865395545925,309512165590534122772387798,568753963719256000070231958100369869403224010671445977,8544950484255786099528488141024609906202482107956427132267764339955398313260112013071944237340671]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 705508201747192021226658111674353987712582163975156646825371260115479999386930426411711272846812369933287083056050745696238338200552564735274949839747417476201782972846404842921215785078262013738199255589811663101446368527818109766855887114720515953855295642400367239255755694227427397349276574495651716362605876060880741498830981510084247601801590060916866769196223871432802329123807162264359101232944817513010346244704093500706732518652444870845680500928294785747108895899236667734628170621433620350694732613167459227631240737558820273284621148168667658464646864879320009236919984718430298225891732087339738576394651338928342886472890789234059134197853258698806827673978117052805263372790851267280965011095907355188477653065325159583301173881570124545093807976421647285632067140619956857164699844800040508825150980680867720306290540008340716902055889147103961056713827132039642846942946714983001056515763572863324078187846039437999803263720637681356393750107999087714100323987258933851732906380917162203260756316706550353201713683624544668797485614818415825908101145017412514964185068074088449484664319730357440319168243418142699609829702626344599561536672130328452522208794587065327383369156601559909849986159503000505430963452828500191672507243945293240432359941225561620450894549275880155859688709884634001433983908496503560991251503295216048239490681432102593765480393521875662618453279599081418323584851866082697054011430444001084715210995580602040449020561500018113789167191290340959698324264170758715609936040682752549493297413694926502117530461544702480201484109363005193237639020400179491588868750925411932336310434810290250844344004651010210752389382165460931269692978455597957691577736915739753183504967491134685218376181217461411855560745289840649176709633228023844761552332171069971483475932963917085926767715520996177611604053806233698958726384089216676355510399052457394452578120431633902660522184562422672978266374420157809849365429983548541273843292485577829056809808546481952070025291753730022316662706953592210950266142352981393744620752928535128275637578722762776008195230432827793803033904475176383662716407364155921581436719977630534258814571003615131639535552590545267112789370856107033291445023188496915498348773364791781487314095255536610406038660211730228974373626479995960846636782201185946580232723917668356897809524329180747696893823450483009906820460363404425459708455292771106750490358713914814223806213636621269128498246039259261066698459071226592348314781003083390359982687105998523047058713040792066852136893674498165631981380985080705871332136147573202282401688282688457351632637116021326320366611421072855342492134547226561875911040285476362830449883848003375091933858591628720656675490590314316829323150108841745918862965207278429270619067601005198811382948)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [69427974070487029073121990916766692186919120328789,61871773936437893865681220828350434868900903766901496285386840,135406923749274460909164841,766317198406993129496213765905068541129514649929046316,2535598632218290350599304927533,401549718731730420220188845478048733599489984758186108955497781552,295012141214675230493137210,4659232468229758953011176133878356628952399315592557812061,6302340090753289957795784206127547523161009415677191051614,568753962827095507083055326165268944652698593363155295,568753962827095507083055326165268944652648015559711072,568753962827095507083055326165268944400446436426963297,568753962827095507083055326165268944616643408065124706,568753962827095507083055326165268944616619218540747107,568753963808475317741036645175048666734491832270379364,568753962827095507083055326165267763880907502577965413,69427973977916932016974527119783374319753869711718,568753962827095507083055326165267763916936299596929383,568753963094742564414318362673572774739457288929466728,751351421640653900228784755418886710119576571185387881,568753963719163429973175810640199959142520850884778346,69427973977916932179322967064192193343222587513195,64282181002830763783906156675616809636641280087853672944294252,64282181002830763783906156675616789827182504590519648780212589,568753963719163429973175810640199959142503258698733934,64282181002830763783906156675616809636641280087888857316383087,2561440139071558437119377677486340942151337435788903537756909777901936,20983317620918304933665270228573486456358785199958300309391045591609071985,4659352205040578836169377534708472945266697760443506547058,2371702442529674928353830167622516497435287880555216049727424691173344653861280115,510144581201974563340856289971902756067914317034918836124886194548,2561440139071558431131970532513307049375979051948760564366040573598069,1881861097515036255182099536287,57050959803657634348133682657136596034506058226207595665447331,4659232468229758953011176134125947054956280519408594377183,89893234744567838773161697232283942940420135934441,38168432400695023008402365911001455740841971857160674787383807]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 3520787044582893626206568362432356627996642784995841730229254572638058069477001773341792771919590005349709945491055280047269393047809910404754651049203671012294640535985364963229884860527263111813724897017692221920082745978617748503673930439376609185910929624980787732328435222084235073620833405420950325318537365050764844462605047820681289318846024365855732722573011734925422319416639669577826449867420244110727510991851216588716244202918061812608206796192160706927362830651050335121983374521320868771023867318617489719950283252400126685789397864406547778605669610475763678747862301271732785555900461729903476777447236459042015908089062335231582137491576016467285547441240669203248627513076863520304347220492539125438078074202698718150839109665758305521226917710468533309167011317022619062655716315462458391831119321745703068894862871144692127013738659866644739290675853274377652201315742197608942473372748640973442465905381981431464543860920649593514727092161975105427267698363296066950003752172499513776569252816162414615144422667860403730007537985619452032994098887568210065636830271097479557661609566378710806625515176506313453247657493464350828990922016591533810471937197686228444135371174210644552865197307414316404994783912825491336771058535602815831130477237138541032527972939779885488750232423539628144917630290765218539227145950607936332390465777705606370531877779540577798058119551689491834560833743308724322820407342264638511531396653733028159573685449140247534329274243904317420597834445549848696343150307818881569026207621099592523650620586823597591742055307309934642901529128964337899484244301136170907006906214381739953660719584639010852848286191312555077179808627235983293440262186305493741130012518013942818461326988912062116388561492601255349941435896789810882477225657541981167019382401334875277777912777280389446121715553926367028491746446834392612608108071539387814498515645243364984429325147185095978279601196374326844975157853098961228008593386116314128241372144347914992754778978529216425272380440525564856198618470405516239630594724779679143774677533104285337247439846985501184807967676673391037460638715673505115493674377923850290324500639325671794363437094165886123140601887405992493988656276503108306637947345331314844440872552003332985661081845722220639260441748984744552848976692815418699523981807839426376413727646173262543180230028916539276443234373691183842930633018942752979931290741925933432349416133210432132867040569819935727158142171984411392543157114650770637376609289050863340768971437104470760175671262070887179286760536452777641224923970511305154775525802422289312386474540080899677065094891050875863790561630786096778836938039854272142404164367521015379591480737755041428885141272755201020559633099695986563006450595950062678609452510512143583260067140470148610928236751244925589845645035864949361725779985317516794650054295876859655752079475187125033260259470600249353224889849)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [152333951475410299587090945,20983317620919912313089198902976413435391014718501404564203471556351678983,1267801729386496369806012996195,297428516826132801823431364,8475094488366737919952676991448891613099514575,38169290664050248681018870273758538696941082531929922162580290,38168432403690735989521384167589706317128176857904238553914212,38168432403690005238702718716130604474711818716394410587642787,38169143544478325555688467872443932267259455132974192536771568,3289495295850556377599453985289641465834240209045043880714398096874481,761581572136797258982328921511037341828524765409228919181973423051172372175061741242969192468069049064440,220754292437902728658270441929010255709510059916465116026701077306450132261886,26947545463611172637681627864890032059717361519728813850727502698880359423]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 47005504619258863699818320006596933394472657406406457647867502437077692033240271377008111938560840836153920835658688283403176773271536327001991819198801640625545016271919198121897465460674265213422352554711225737482424744127719151591385409558403181290247932827256671700061286529619623296329901406844467380396084497105463124203089263036312339691422523240159457359092255150749112341646615848449615763245089128592363807126396942593424990246279927665321128507158981330014992522764999163847058902014788396444171677253257901366737604575642158039968706156873382820908174694057331689910978376947462227946927088060978045509151943397597327006064543238707877749279238610141241537956867320658694994602760832927785846325741828922208827092255289892715770248859352012842827267628958480774477591011016870014076209502400458249992174322699106842800435377780655818884102838222948976554488914989489928029677383377930800918394556149433316774917355621196477652098602920493835263258953276094349270084017644083325434993470393682748590498231581559170953298657113671953777033713108193141009371418408972485279895050600559013563943406970388246389246207472190463865062855873469488280660877878366585383846040983270599272506269753812509293851627312188505113945654255784335801768526470332574284275924240230050399963777403994932499121938253125275452872317091080408109366363828477786501705060338489415243604788149499902913268739859552583835242488992015410112331539773808489263835935049903380969207938143300640206394005886452295054182080761735784772389461225437868315525653900819757119507210596968497248508420745984557970264735340986252652826104863715831448844686393611188251684451983821875385786477880351708237804336760571596922324838110074955250184878348769939125900303807817151211170562588429479113305830463706607355116263469856708992839310005954108565741408578119106646845495246298187664009466531911392121005833877335674928573784742685163334224503839954684206705224272828656328276352711794889954787837814773591390405032416021469874818866169174810744151808418824820954243799317596786042666992368549392587771973251528415839146772592522845320321341102308247038072780342425787288364177492840775614433001685977451460453428115919853960401369273646318987451298511574921963842019683600323422198400380364308517732461419712935367931613808684016887218423974003371499137030498861414166637156173656788694236815405918982991408031559531703087794706992088139054090202045333128005170565693714478043954970934469476397381277960740363055844189188041105872435897522507854934350223857641416263920504604129334746635805653487680344257614330196913618893003910701198246445390803781447469420110300400259465100809020231361003800589676214442219133396339038334960531484690532161297250115886152275806930562603111673851094000892709161289058586277035217121363479159762394296093518748835017776363898532249596159348)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [526599626775189623860204250469794021502280970996651451202285657177,2535530914958052974665489210462,3370394880701271914941780590639987123956030267669480056199690578746678,20284291479260575588730234048699705,5082262622556146575938293587086720068217907697037817016761030613228896,8475094479726187990353339519436579950027529702,568753963674659945550491517238212225691745639254121959,411421539989284297436840630019402406998134361987477156282418257391,373631396247397310400431822824402673436380301807763623965663195625207932673521,568753963808469872558551912267175316288869393838824953,45400659027692632076248420927711352706651068771388742939106813,2476175092040032538211197804031]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 853506744406887420116973306892340121999523067280434539942310329663202379388136317524256731675543813329351763266243668616958791923064478653534479150428209745719523549572594405703297743598895051932115314111723753500909229420814067756840976418555676333730314188317613446016377646511336598335084775862877033289343232052977801610266490012269488605228892073928096402778892232543869800092121185976730858870747551972880470404533885208645709524905286909143761035685290638340525784818217758161279009008660139205525959782340736485416157233600766818851884162200297167704402269432490303689369298438409704361503632598138401504221287939589847419900105987045334590190513044053425690965384298069797682630237394368637866932355737466081691110245155599913203479695957841871560274668882803353820637210945572263864325647593457976410911403312484987653527465215629261807979239097126944332209764479058988950167782702126930598412821563969422686143126923761890172847821679494953003152131041474699675325900816720577776753576230047726062420614469370797471092002088102891353848006115415519582531313544623234332051566226606241273864549865135172133897239981838513935836442791749509917346813683467543093566730313998719383792139308539489505116175052352315115138232812547038818482261302499646460015411081526717553818715054805546473175999530222217536439992374422069025238244947872557345170292869844263860597862826216098167907271532862268948723072716215977076585892693554155167513569027480438294236716240853472094734550604430135036110516092648743005372376992173311588596130252494148171367762240053823815221444556760442926993090555886459756908707104762805182073756885355849423527378923837904588999675140916485120190141496557010952939344906747042795377231124775239621434633143056428784000710469800251195900887588798720954033291325306260347806539170181181824349263658135220010647687605191773389417154802315961533271228412306085201230078157931304700942282841171379994329422592686611891373881673928496940401883457340457961461150449114808828338145379265457746499607227125378911950363169545518595027371298370221485656806437302418881759689442996042904027200199268711512575067390902159954178887351903110895112112867522521944514868200894613471387741283992917388482678436043531844805592188590797127293502514450230426403499783684024382797898023074272005485826029643755164278636512326821355525170145431582499949362308784812169035176301210855052386424848368131593729865197862071413487104119768287420838902382947101143632908705633079984875707535770627139394088065363984665027521494252593645052920110533994400723163893415750544416277060875032327381794450109804694029100151344980267686766280969233635326238219925962335352205089858908370730442998909488906271934669561824581367146804778732131359424266723991450444800112084220145502907256936890514852612000213726938080260755473116)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [229708598131656130131418954,8475094491025193911522508737256505733660204932,8475094486372895926275303182093181022678998918,8475094494348263900984798419516023384361066376,340166872436478473678860112907361973189352830397868615647746011438033593491354,568753963674561939576114564353501449900370083099631528,138852513510370959371979300311702087634954073595837,568753962827095507083055326165268354086621679211798513,312675798226496624928876356887984390304304646968477457568104243199]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1287264684522665591177227627708865256625110690545261274400912719464807989939113982527788392531375392019702203063652541651653006202038008618042915325523196931900425000764021588691505783283503057758533498393319988802590738876382882787821707559810269896785134275734832477368466171687479100649009166711727562641109818535673627250020394835460318053709647113619985116202108671653810402155625983101616508455809549024286983454203050444111936448262517753401958426690860857067267430936730173483882823129418708112762157977420656964107448678917321974865127612662912367409676541031206163103216150472872180253370321561048612219421608023134859582502088307041262334738155736575561775033063160440943498762998274295072165294371478591204851536576171814772807012166535741835024078536686780933377642961313449983324084818065260406714038944240469850455812540676006134352959087451997805868508949514772742860950454478422398229362308328501987759008483735398549190015749974409409852603765835845072982030760126209335195660542329121036155981005628559760596734584628542658591409986029164048046356708357198576723735647121944450664224793903669817736641969136008311970906049830410407861638956344231314535307301239091411125735754201773248517426442931117076738301547152424679109259708131437977203449682633169216681410389002915956495479192227719026781512867475507959300812473545826316959201747705136212854302378231783255117121225021358746109364638966599989650174312033808411680878360433997990082420939417099231056427765667522847368864216672919930330222276160800001034648415631831922661133512753387281298156764528550060224004575598696023291911889498793920547196540815450771869046078901042924800391465855564018268525141681076809914130617460969925225355852676577573136909459305440801096726025877952992668122303950732272107731418452010748228095876186628262306326714485170455122795174252266961098873124696537486509255900411134690394254810185570441529995452051401162252509101178458428554172131282469136749835100469600220156193540113347792157385860907050476561259978526529043336243700927709878726038073288139659538367634012779466171113694530823022263606302411819354950875424300483445253606400569752098964093814962002207376146010832713977446797095015217732127417323766195450581876940733754655184796280656401577450929528984777859804806130748058977287862379287996333439826606606850671491571085138450468969297752927379691111567924862516953718018590675114868263257459067039480271942508806298085540753183402890979788143911260766408634185397181393830766778544126364234511399864352816551228351851158979588412550050804035290160523319589366797690347976672170481699945836382617054048781644359717068908438612651597761905182405929638477319650650211041068152544971917868723529432702273755665970201460735869259417239387754452299803685401104294429)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1034557431607200682416178690191854838669631]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 320 s40 24576 (Replay.Compact.unpack 320 24576 25140803826707135993442242815585509112474892917739554481876254289394381336184952189674312739611574545150814122673488153462337323179289266664106102846204817259729479287713411845204275857486760783674034469597941899229187491835110626818131627641511360931807343464839608516549605991633719853832469553093253374654257363119633223215220273389538396211648665918725299674214976550944771988970818029269426944356700397128022472777115394592449479788770997129329277592340318107614340530769695498613621564175251278950756359509339178161828589535271435398494179395686581141158284720914971739204639032484657857382190722156435974201713888605879441347614316424779219446344613847408950042546880186555536431793840690843425818948175985288263540654659108043636229847373341221627213404352445115550434356562166564449142864600276546339683683013378858908580520328251045806053223686851613012969823282875106339915267628414642780285822022023109287569823441748838750811198253564261491513611568089771129606598650274864352878317257114444417493821756723047341233165336429674743407603218702293588858198973917894694308241860720438556139662008458202683923581600325601228829613340270736166249077980582031983248368171603747871545696263657341739114417642988735275141380502199708016428769476076832089849499894102058500322814824985316843984652047713533348405604979827164885618291140655208137591501259117859176840683702976565957245751950329148462707173575234871037714408435984769806234643612758848042393993329609322766300763484630517749622516467862373866279216593489300074890180640240168079868432410111549116867929356114274742459266505697219662679439093191663599226576477999037160046307514271321702194792138514778421414617648729535226223419223247823101230362995082637347160019237105865003864099011657240)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1569275433847383814805300499309064628962935058705235836928 := by
  have h := step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))) 24895
  rw [show get s41 24895 = 1569275433847383814805300499309064628962935058705235836928 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have bit2 : assign z 43 = false := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 47 = true := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 53 = true := by
    have eq : assign z 53 = true ↔ Seen z 52 0 := cell (x:=52) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 95 = false := by
    have eq : assign z 95 = true ↔ Seen z 30 1 := cell (x:=30) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (1569275433847383814805300499309064628962935058705235836928 : Nat).testBit i → i=29 ∨ i=30 ∨ i=58 ∨ i=60 ∨ i=86 ∨ i=95 ∨ i=100 ∨ i=107 ∨ i=149 ∨ i=190 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1569275433847383814805300499309064628962935058705235836928 : Nat) < 2^k := lt_of_lt_of_le (show (1569275433847383814805300499309064628962935058705235836928 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1569275433847383814805300499309064628962935058705235836928 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=58 ∨ i.val=60 ∨ i.val=86 ∨ i.val=95 ∨ i.val=100 ∨ i.val=107 ∨ i.val=149 ∨ i.val=190 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
