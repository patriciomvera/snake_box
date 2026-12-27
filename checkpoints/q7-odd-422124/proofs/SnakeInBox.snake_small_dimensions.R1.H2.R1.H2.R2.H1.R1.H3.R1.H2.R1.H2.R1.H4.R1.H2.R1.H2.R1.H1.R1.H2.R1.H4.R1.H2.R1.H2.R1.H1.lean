import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2076022 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 15906250925) (lf 14698569875) (lf 3416479)) (node (lf 7674638256168252833928) (lf 7010591510958326464662) (lf 139103053652125) (lf 3252619)) (node (lf 88520954929301) (lf 9298010295745849426076) (lf 132506789159081) (lf 100067638165556)) (node (lf 106113677910173) (lf 40136939708425) (lf 2023639) (lf 106113677910173))) (node (node (lf 1105927) (lf 16040583343) (lf 9076770979996205891734) (lf 3260715)) (node (lf 3557007381) (lf 3825639465) (lf 15101321423) (lf 105562780467216)) (node (lf 87421711769747) (lf 12819325087) (lf 16175194287) (lf 109964048269376)) (node (lf 7084274890716363292816) (lf 1794253) (lf 2056379) (lf 7084274890716363292816))) (node (node (lf 40133852274697) (lf 106114751733905) (lf 5973286937) (lf 3522881)) (node (lf 30238650343447) (lf 106115288604825) (lf 123710025212065) (lf 126454038577176)) (node (lf 6936696433977169445004) (lf 106115557171361) (lf 9445818463007429755056) (lf 131955757547606)) (node (lf 96218610196615) (lf 6376005711) (lf 1153058960071049406) (lf 96218610196615))) (node (node (lf 15944059559941) (lf 11363464596172608667668) (lf 9224371956933029675162) (lf 3490133)) (node (lf 118208171532435) (lf 106115557187765) (lf 131407143297191) (lf 105563719991326)) (node (lf 1318945) (lf 47834058006599) (lf 2056419) (lf 1318945)) (node (lf 128105521160357) (lf 132505178595529) (lf 17249050849) (lf 128105521160357)))) (node (node (node (lf 9798992004) (lf 12684992653) (lf 1531272257321074708) (lf 3375385)) (node (lf 12013707411) (lf 9076653869361651826838) (lf 1135030266232406172) (lf 3391869)) (node (lf 119307280507017) (lf 35738356146207) (lf 1639371844329504812) (lf 1474612)) (node (lf 123705863954577) (lf 57729259970569) (lf 16577650871) (lf 123705863954577))) (node (node (lf 11208302727) (lf 35737416622121) (lf 5973401673) (lf 3424565)) (node (lf 99516339626131) (lf 4362543129) (lf 14967070879) (lf 126453501706256)) (node (lf 120409073885339) (lf 7084410014100092207262) (lf 1080995317645164718) (lf 126456722931776)) (node (lf 1315075283132653572) (lf 7315529805) (lf 14020102025499227553884) (lf 1315075283132653572))) (node (node (lf 110512261111943) (lf 8855301943827497320592) (lf 123709622395033) (lf 3260741)) (node (lf 47830836371463) (lf 12819341499) (lf 141302345375905) (lf 92369446043676)) (node (lf 1302559) (lf 7121298999747529801888) (lf 1007699) (lf 138553498501216)) (node (lf 127004935774343) (lf 16040730831) (lf 1126035162746568894) (lf 127004935774343))) (node (node (lf 95117487743109) (lf 9002857885867424759972) (lf 6510321741) (lf 3490135)) (node (lf 118209782145159) (lf 139100906021045) (lf 9076870068535266164902) (lf 126454441230366)) (node (lf 53328528793629) (lf 118211393167559) (lf 1859763) (lf 53328528793629)) (node (lf 8560081976655523119240) (lf 114912724066449) (lf 17248821441) (lf 8560081976655523119240)))) (node (node (node (lf 10000343173) (lf 1433647) (lf 103367511405016791359471638) (lf 3490077)) (node (lf 1220629) (lf 31339772813337) (lf 53332690001951) (lf 3539325)) (node (lf 6789122479188201341064) (lf 12953575611) (lf 139104127393965) (lf 105565330604086)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 64878166081592) (lf 123705863938201))) (node (node (lf 11208417415) (lf 106114751783081) (lf 53332287348761) (lf 3408183)) (node (lf 99516339626117) (lf 101717107974313) (lf 14966972575) (lf 92369177608216)) (node (lf 981886983952629915) (lf 96718788228421268288241696) (lf 132507192107185) (lf 123158724870216)) (node (lf 99517413499013) (lf 15906513101) (lf 9445872513900345131196) (lf 99517413499013))) (node (node (lf 92919001325701) (lf 12148170899) (lf 123159866572952) (lf 3162443)) (node (lf 118207768879251) (lf 1548349) (lf 9445746397715736690848) (lf 109961632350236)) (node (lf 86441664369572614550765582) (lf 9445602264933327044768) (lf 2023669) (lf 131956831289446)) (node (lf 1035923583082487942) (lf 13893165199) (lf 8658067521) (lf 1035923583082487942))) (node (node (lf 918828891648401540) (lf 1499191) (lf 8389369885) (lf 3318163)) (node (lf 7896026205551489900678) (lf 139101174472885) (lf 7047274569) (lf 100066832859176)) (node (lf 53328528793617) (lf 127007083520135) (lf 16913440948) (lf 53328528793617)) (node (lf 163831125229612) (lf 132506252353681) (lf 141303419248833) (lf 163831125229612)))) (node (node (node (lf 11074183301) (lf 16040468655) (lf 122609976533143) (lf 3309861)) (node (lf 1946361877) (lf 3825655849) (lf 15101321435) (lf 86871082516496)) (node (lf 7969822190145161576584) (lf 106115691307167) (lf 16175194343) (lf 1490998)) (node (lf 106113677861009) (lf 8560262142083443769480) (lf 2072827) (lf 106113677861009))) (node (node (lf 1122313) (lf 106114751766697) (lf 6510288921) (lf 3277113)) (node (lf 810733705035423876) (lf 101717107875993) (lf 106390194929471084095537232) (lf 109961363914776)) (node (lf 85837127663781805736230924) (lf 106115691421857) (lf 9445818464107210014896) (lf 138551887888456)) (node (lf 1368103) (lf 15906611405) (lf 17248936127) (lf 1368103))) (node (node (lf 110511187435657) (lf 1482805) (lf 14832853147) (lf 3293515)) (node (lf 100615582834823) (lf 68723839311925) (lf 108203214755541699262988326) (lf 131951865233436)) (node (lf 105014166282391) (lf 112713432342661) (lf 2007219) (lf 105014166282391)) (node (lf 57728186064937) (lf 1712209) (lf 8657969217) (lf 57728186064937))) (node (node (lf 927837191354310790) (lf 105015777091735) (lf 139103053766813) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 103915996946589) (lf 7047028777) (lf 1376296)) (node (lf 53328528777233) (lf 963883583378350214) (lf 7986798679) (lf 53328528777233)) (node (lf 12483674284) (lf 8855446076609772716176) (lf 3195139) (lf 12483674284))))) (node (node (node (node (lf 1106053) (lf 12684992677) (lf 6241853461) (lf 3449251)) (node (lf 1812127763) (lf 9076653869361651925158) (lf 1008927827197264028) (lf 3449251)) (node (lf 119307280507029) (lf 1564735) (lf 131957033582792) (lf 105565196386356)) (node (lf 88521357598865) (lf 57729796874311) (lf 2023607) (lf 88521357598865))) (node (node (lf 4764917767) (lf 16040452239) (lf 9076798002144061472918) (lf 3309867)) (node (lf 3556941829) (lf 3825639449) (lf 123710025097375) (lf 109960827043856)) (node (lf 102815008792731) (lf 12819292335) (lf 16040911055) (lf 117660629778496)) (node (lf 8264866511433774596240) (lf 1794255) (lf 16846119099) (lf 8264866511433774596240))) (node (node (lf 110510650499207) (lf 132504104607913) (lf 123709622509769) (lf 3547567)) (node (lf 47830836387863) (lf 864792845495992488) (lf 123710025179297) (lf 131951596797976)) (node (lf 8117288054694580748428) (lf 106115557105825) (lf 1007735) (lf 1835104)) (node (lf 127005338443943) (lf 6375989319) (lf 1153058960070918334) (lf 127005338443943))) (node (node (lf 24740957921293) (lf 101716973625493) (lf 1810525) (lf 3539285)) (node (lf 118209782145171) (lf 106115557187741) (lf 9076870068535266394310) (lf 109961766567966)) (node (lf 18144022470681) (lf 56630687899719) (lf 2056403) (lf 18144022470681)) (node (lf 128105521160329) (lf 132506252353743) (lf 17249050817) (lf 128105521160329)))) (node (node (node (lf 1089541) (lf 15906349229) (lf 1761367) (lf 3408153)) (node (lf 10403111059) (lf 9076653868811560468630) (lf 1826911) (lf 3416479)) (node (lf 88520954912905) (lf 11732417495893935505438) (lf 139104396091597) (lf 126455917625396)) (node (lf 123708011454623) (lf 114912455614661) (lf 70376663875672) (lf 123708011454623))) (node (node (lf 13355786375) (lf 35737416605737) (lf 729175) (lf 3506485)) (node (lf 86321931657349) (lf 3825541145) (lf 14967038159) (lf 138548129792016)) (node (lf 120409073901723) (lf 1581121) (lf 1974385) (lf 131954281152576)) (node (lf 99517413531813) (lf 6241755205) (lf 14020102025499227422780) (lf 99517413531813))) (node (node (lf 84122371432581) (lf 3691421747) (lf 123159866687688) (lf 3293509)) (node (lf 47832447049751) (lf 12685107355) (lf 9445746397716005191888) (lf 98966515908636)) (node (lf 52231030448159) (lf 9445602264933595545776) (lf 1007667) (lf 1884262)) (node (lf 100617059360903) (lf 14027448463) (lf 2105473) (lf 100617059360903))) (node (node (lf 112710479093893) (lf 9002857885867424759956) (lf 8389402717) (lf 3539287)) (node (lf 6715326495144419672198) (lf 139100906021021) (lf 9076870067985174806694) (lf 131951999451166)) (node (lf 35736342749209) (lf 127007486189767) (lf 1728691) (lf 35736342749209)) (node (lf 8560118005452542083208) (lf 132506252353741) (lf 141304224686305) (lf 8560118005452542083208)))) (node (node (node (lf 11074084997) (lf 4228243495) (lf 119311441748167) (lf 3522845)) (node (lf 1677893651) (lf 3825655861) (lf 52232909938719) (lf 3383707)) (node (lf 7969714099905612644488) (lf 106115691372719) (lf 138554573168812) (lf 109963377180726)) (node (lf 106113677893777) (lf 7969930299079227113608) (lf 70375724220472) (lf 106113677893777))) (node (node (lf 13355901063) (lf 132503030849705) (lf 5973401673) (lf 3506487)) (node (lf 702645114753925252) (lf 101717107974297) (lf 8265145767599913156766) (lf 98966247473176)) (node (lf 981886983952621714) (lf 96718788228421268019740704) (lf 132507057856721) (lf 1638472)) (node (lf 94569275629700) (lf 14832738501) (lf 9445872513900345000124) (lf 94569275629700))) (node (node (lf 110511187370117) (lf 12550856883) (lf 6376104027) (lf 3195211)) (node (lf 87421443301511) (lf 68723839311931) (lf 9445746396616225063072) (lf 123155772080156)) (node (lf 88521357615255) (lf 9445602263833815416992) (lf 2056437) (lf 138553901154406)) (node (lf 1035927981531652230) (lf 16040845519) (lf 70926889525313) (lf 1035927981531652230))) (node (node (lf 17043571204103) (lf 93696104730989123407855654) (lf 105181121531399715726917660) (lf 3375457)) (node (lf 7896026205551422750854) (lf 106115557073053) (lf 7047274537) (lf 105564391079976)) (node (lf 53330676293663) (lf 127008023109831) (lf 974951) (lf 53330676293663)) (node (lf 1433773) (lf 8265082710607389065360) (lf 1157563658807279808) (lf 1433773)))) (node (node (node (lf 13221666949) (lf 12819226791) (lf 9076798002144061571270) (lf 3326245)) (node (lf 1677893637) (lf 3825655833) (lf 123710025162959) (lf 92368640737296)) (node (lf 7969822190145161560200) (lf 12953575599) (lf 132507192058063) (lf 126456051843126)) (node (lf 123705863905425) (lf 8560262142083443753096) (lf 16980599003) (lf 123705863905425))) (node (node (lf 22541666164743) (lf 132503030833321) (lf 729161) (lf 3277119)) (node (lf 1237015) (lf 106115288703145) (lf 106389051217826615441096736) (lf 117657945423896)) (node (lf 88521223397525) (lf 141300197744829) (lf 8892402629997261095088) (lf 123159664394326)) (node (lf 56628540153895) (lf 14832738445) (lf 17248805055) (lf 56628540153895))) (node (node (lf 110512261177481) (lf 11363464596172608782372) (lf 14967070931) (lf 3375445)) (node (lf 118207768879239) (lf 68723839311917) (lf 131407277777095) (lf 138548935098396)) (node (lf 122606352326807) (lf 13423386756) (lf 2056439) (lf 122606352326807)) (node (lf 97318121824421) (lf 53331750363153) (lf 8657838145) (lf 97318121824421))) (node (node (lf 6493974569610265067656) (lf 101717107859607) (lf 139103322218701) (lf 3359079)) (node (lf 84628054252196339615170568) (lf 139100905971885) (lf 132506789404873) (lf 126455112319016)) (node (lf 53328528744465) (lf 1035941177416278150) (lf 7986798647) (lf 53328528744465)) (node (lf 4094009381) (lf 712787) (lf 3227907) (lf 4094009381))))) (node (node (node (node (lf 1204357) (lf 11611185293) (lf 1531274456747098180) (lf 3514795)) (node (lf 10134659219) (lf 9076653869361651925142) (lf 1135030266232520860) (lf 3187075)) (node (lf 101715631349911) (lf 35738356244511) (lf 128108541313192) (lf 109963242962996)) (node (lf 106113677910169) (lf 57729259986953) (lf 16577781975) (lf 106113677910169))) (node (node (lf 4765048839) (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 3375413)) (node (lf 86321931657363) (lf 35737953443865) (lf 15101321375) (lf 123154966773776)) (node (lf 102814874558611) (lf 12819292319) (lf 16040911023) (lf 123158187999296)) (node (lf 8265006124671624773776) (lf 14631420108) (lf 2072701) (lf 8265006124671624773776))) (node (node (lf 92919001325703) (lf 132503030800529) (lf 123709622509721) (lf 3178821)) (node (lf 47832447000599) (lf 833265998702641304) (lf 123710025113761) (lf 138548666662936)) (node (lf 8117414157133615939732) (lf 141300197728433) (lf 974931) (lf 126458870415456)) (node (lf 100616656707719) (lf 14027448519) (lf 1153058959534047422) (lf 100616656707719))) (node (node (lf 42333143965709) (lf 103915996881045) (lf 6510321755) (lf 3359063)) (node (lf 100615985488007) (lf 139101174472891) (lf 9076870068535266394278) (lf 123155906297886)) (node (lf 18144022470673) (lf 56630687948871) (lf 2056371) (lf 18144022470673)) (node (lf 6789194545579406164104) (lf 123709085556937) (lf 17248952545) (lf 6789194545579406164104)))) (node (node (node (lf 4630585349) (lf 15906218125) (lf 103367511432038939215151174) (lf 3490073)) (node (lf 12013723795) (lf 1515577) (lf 53332690034719) (lf 3441021)) (node (lf 119307817394325) (lf 106115691405495) (lf 139104396091565) (lf 131953475846196)) (node (lf 88521223381137) (lf 119311039013063) (lf 70376663875640) (lf 88521223381137))) (node (node (lf 10134610055) (lf 35737416572945) (lf 5973401625) (lf 3522869)) (node (lf 99516339658901) (lf 94298575369917379513745432) (lf 122609976598687) (lf 85772107743256)) (node (lf 837756402579759250) (lf 70922862583869) (lf 132507192107241) (lf 138551351017536)) (node (lf 95119098552453) (lf 14027432133) (lf 14020088513050138345532) (lf 95119098552453))) (node (node (lf 92918464454789) (lf 12282405043) (lf 123159866687640) (lf 3342661)) (node (lf 87421443301523) (lf 12819325083) (lf 9445746397716005191840) (lf 100066027552796)) (node (lf 34636696870935) (lf 9445602264933595545760) (lf 811091) (lf 1966192)) (node (lf 127005875364007) (lf 14966972615) (lf 8658067569) (lf 127005875364007))) (node (node (lf 774704907479523460) (lf 9002839869819446395028) (lf 6510321693) (lf 3178845)) (node (lf 7895918115861830975622) (lf 106115557138605) (lf 1908841) (lf 138549069316126)) (node (lf 53328528793625) (lf 127008023060679) (lf 9224480056518695862450) (lf 53328528793625)) (node (lf 8560118009301034123400) (lf 132506252353737) (lf 141304224686273) (lf 8560118009301034123400)))) (node (node (node (lf 13221568645) (lf 11879702695) (lf 122610110881991) (lf 3522847)) (node (lf 3556941843) (lf 35737953558553) (lf 52232641437727) (lf 3211649)) (node (lf 7969822190145161576596) (lf 106115691372703) (lf 131957301805228) (lf 117659958689846)) (node (lf 123705863938193) (lf 8560226109437932765320) (lf 2056315) (lf 123705863938193))) (node (node (lf 13356032135) (lf 106114751783057) (lf 5973401625) (lf 3522871)) (node (lf 810733705035423890) (lf 106115288719529) (lf 1843297) (lf 100065759117336)) (node (lf 1286173) (lf 96718788228420168508112928) (lf 132507057660081) (lf 126457259802696)) (node (lf 98967322140804) (lf 15906480325) (lf 9445872513899808129212) (lf 98967322140804))) (node (node (lf 110512261111941) (lf 12282388627) (lf 6376087635) (lf 3244363)) (node (lf 100615985504407) (lf 35738221977645) (lf 1884387) (lf 1277980)) (node (lf 88521357615247) (lf 1613893) (lf 2007267) (lf 138554572243056)) (node (lf 1384489) (lf 14966972559) (lf 70926889394241) (lf 1384489))) (node (node (lf 87420906365063) (lf 93696104730989123407855638) (lf 139103322218715) (lf 3408225)) (node (lf 1253401) (lf 139101174472877) (lf 7584161865) (lf 109962437656616)) (node (lf 35736342732825) (lf 118211393151111) (lf 974935) (lf 35736342732825)) (node (lf 1532077) (lf 8855378520966094717072) (lf 3162371) (lf 1532077)))) (node (node (node (lf 13221798021) (lf 11745419407) (lf 8191327264458147414166) (lf 3309863)) (node (lf 3556974613) (lf 35737953542169) (lf 15101321431) (lf 98965710602256)) (node (lf 32437673631771) (lf 12953575583) (lf 132507192058031) (lf 131953610063926)) (node (lf 123708011454617) (lf 181425459019852) (lf 16980598971) (lf 123708011454617))) (node (node (lf 22541666164741) (lf 106114751766673) (lf 729113) (lf 3350935)) (node (lf 17044108140563) (lf 106115288703129) (lf 106390194929471084095537184) (lf 123155503644696)) (node (lf 103914654638235) (lf 106115691389089) (lf 9445818464107209818288) (lf 1753174)) (node (lf 10847144907794660253702) (lf 15906480269) (lf 16040845503) (lf 10847144907794660253702))) (node (node (lf 110512261243017) (lf 11363464596172608782356) (lf 14967070875) (lf 3391829)) (node (lf 118209782161559) (lf 68723839311901) (lf 131407277777063) (lf 98966650126366)) (node (lf 8191210140627843104910) (lf 13691822212) (lf 2023635) (lf 8191210140627843104910)) (node (lf 97318121808009) (lf 62128917192721) (lf 14167680481138104336448) (lf 97318121808009))) (node (node (lf 7674638247921714299016) (lf 105015642841239) (lf 123709890863261) (lf 3309933)) (node (lf 84628054252200188107210760) (lf 139100905971869) (lf 132506789404841) (lf 131952670539816)) (node (lf 53330676293657) (lf 1035945575865442438) (lf 7986667575) (lf 53330676293657)) (node (lf 11879686309) (lf 14698602707) (lf 3252619) (lf 11879686309))))) (node (node (node (node (lf 1204359) (lf 15906218149) (lf 1531274456747098132) (lf 3547567)) (node (lf 10403094675) (lf 9076626847213796245654) (lf 1135028616763637916) (lf 3219847)) (node (lf 119307817394327) (lf 35738356211743) (lf 1941613) (lf 123157382692916)) (node (lf 123705863954585) (lf 57729796874309) (lf 16577781943) (lf 123705863954585))) (node (node (lf 10134560903) (lf 1450033) (lf 1777753) (lf 3391797)) (node (lf 99516071190675) (lf 4362543145) (lf 14967070935) (lf 1179664)) (node (lf 120407060603027) (lf 12819226783) (lf 16040714415) (lf 1572928)) (node (lf 1351717) (lf 5436448837) (lf 70926889361469) (lf 1351717))) (node (node (lf 110511187370119) (lf 132504104607889) (lf 119311441666201) (lf 3227973)) (node (lf 47830836371475) (lf 4228358203) (lf 123709890961569) (lf 86871887822876)) (node (lf 8117414157133615890572) (lf 141300197728417) (lf 974899) (lf 131956428636256)) (node (lf 127005875314855) (lf 14966989007) (lf 1153056760510791870) (lf 127005875314855))) (node (node (lf 86321394720901) (lf 6936804533563976614036) (lf 6241869853) (lf 3408215)) (node (lf 118209782210711) (lf 103916399665309) (lf 9076843046387410583718) (lf 1294366)) (node (lf 35736342749213) (lf 12027736546106405347334) (lf 1859795) (lf 35736342749213)) (node (lf 8560118009301034123428) (lf 132505178579145) (lf 17248952513) (lf 8560118009301034123428)))) (node (node (node (lf 4630814725) (lf 8707709976289488437388) (lf 103367511432038939215151126) (lf 3522841)) (node (lf 7748434236364146507923) (lf 35737953558581) (lf 53332690001999) (lf 3506557)) (node (lf 119307817394313) (lf 106115691405471) (lf 132507057627309) (lf 138550545711156)) (node (lf 106113677893785) (lf 114912455614601) (lf 70376663744568) (lf 106113677893785))) (node (node (lf 11208351879) (lf 62126769446953) (lf 6510288983) (lf 3359031)) (node (lf 99516071190661) (lf 106115288719541) (lf 14967038111) (lf 86871619387416)) (node (lf 981871590655615122) (lf 96718788228421268288241712) (lf 132507192107217) (lf 117661166649416)) (node (lf 99517145063557) (lf 14832771277) (lf 9445872513900345131228) (lf 99517145063557))) (node (node (lf 110510650499205) (lf 12550840499) (lf 119311374549144) (lf 3293511)) (node (lf 100615582834835) (lf 9224227824150620029082) (lf 9445746397716005126304) (lf 105563585773596)) (node (lf 52231030431767) (lf 9445602264933595480224) (lf 679987) (lf 2064508)) (node (lf 819750800968704134) (lf 16040714439) (lf 8658067553) (lf 819750800968704134))) (node (node (lf 918820095555379332) (lf 9002857885867424645268) (lf 6241755165) (lf 3277149)) (node (lf 7896026205551489900690) (lf 106115557138589) (lf 7584161895) (lf 98967321215016)) (node (lf 35736342749201) (lf 118210990497927) (lf 16980549813) (lf 35736342749201)) (node (lf 8560118009301034107016) (lf 132505178546321) (lf 141304224555201) (lf 8560118009301034107016)))) (node (node (node (lf 11074117765) (lf 12819243183) (lf 122610110881943) (lf 3227941)) (node (lf 29139004497941) (lf 4362543159) (lf 123710025195735) (lf 85771570872336)) (node (lf 7969822186296669536392) (lf 12953575607) (lf 138554371571884) (lf 123157516910646)) (node (lf 123708011454621) (lf 8560262138234951729288) (lf 8389615675) (lf 123708011454621))) (node (node (lf 7305658333200028598407) (lf 132504104607919) (lf 794713) (lf 3211577)) (node (lf 810733704834072708) (lf 106115288719513) (lf 70925010329693) (lf 105563317338136)) (node (lf 85837127663781805736280084) (lf 106115691421873) (lf 9445818464107210014928) (lf 131954818023496)) (node (lf 98967590576260) (lf 13758931085) (lf 9445872510601273245884) (lf 98967590576260))) (node (node (lf 92919001391241) (lf 12550824083) (lf 14967087323) (lf 3260747)) (node (lf 118208171548823) (lf 35738221977629) (lf 57731273252903) (lf 126454307012636)) (node (lf 105014166282395) (lf 1459208065542299652) (lf 2007251) (lf 105014166282395)) (node (lf 57727649128485) (lf 16040714383) (lf 8657969249) (lf 57727649128485))) (node (node (lf 927837190414786694) (lf 93696104703966975552176150) (lf 123709890977949) (lf 3514795)) (node (lf 84628054144109948558278664) (lf 139101174472861) (lf 7584161833) (lf 123156577386536)) (node (lf 53328528777241) (lf 127008023044231) (lf 974903) (lf 53328528777241)) (node (lf 1532079) (lf 8855446076609906933904) (lf 3187075) (lf 1532079)))) (node (node (node (lf 7231862348606289805445) (lf 16040452263) (lf 9076798002144061571222) (lf 3244331)) (node (lf 1946329093) (lf 4362543157) (lf 123710025162911) (lf 100065222246416)) (node (lf 50029859676187) (lf 12819325111) (lf 16175194319) (lf 138550679928886)) (node (lf 123708011454609) (lf 1695949) (lf 2056411) (lf 123708011454609))) (node (node (lf 22541666230281) (lf 132504104607917) (lf 6510288921) (lf 3408193)) (node (lf 17044108140551) (lf 101716973658265) (lf 106390194929469984315408416) (lf 1245208)) (node (lf 121506840682645) (lf 141300197744817) (lf 9445818464106941382832) (lf 126458199326806)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 1153058960071049438) (lf 100617059377319))) (node (node (lf 7379382255801213173892) (lf 11363446580124630417428) (lf 16846119067) (lf 3424597)) (node (lf 100615985488019) (lf 68723570810909) (lf 131407143526599) (lf 100066161770526)) (node (lf 8191210140627843072142) (lf 1630279) (lf 2023603) (lf 8191210140627843072142)) (node (lf 128104984289445) (lf 123709085573321) (lf 17249050865) (lf 128104984289445))) (node (node (lf 7674638256168252850312) (lf 105015642742935) (lf 139103322218653) (lf 3285391)) (node (lf 84628054252200188107194376) (lf 139100905906333) (lf 128108608430249) (lf 138549740404776)) (node (lf 88521357631641) (lf 1646665) (lf 2023655) (lf 88521357631641)) (node (lf 12685025453) (lf 14430134419) (lf 3260675) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123e1b2848f0819 0x1d5e21b842b0e75 0xa223acc04b0011 0x9ba140c2810abe) (w 0xbe4133c2670ab2 0xa12144c0b10362 0x6bc133475b849a 0xfec207475d8162)) (q (w 0x80c10281408ebf 0x16a42a484048ec3 0xc4418d81f88b53 0x16dc2a985b48ec7) (w 0x92c04e825c8b6b 0x1604255841a8b6f 0x1d9e34986648ecb 0x1824317c6930c5d))) (q (q (w 0x27412580f904ea 0x1dae34586888ed3 0x87c145476d8cea 0xbfc0fc83230b82) (w 0x1da3b7c5b505d6 0x15a427240778446 0x10b407c47718abe 0x158c2df4773818a)) (q (w 0x21c09647758aba 0xb2c09940878276 0x182209dc143028e 0x12641d241438ece) (w 0x9d23bcc4a10eef 0x107a3bdc0cb0496 0x1dfe06b877d8b02 0x107620e855d0845)))) (q (q (q (w 0x1bca211c1870231 0x7e23c0c2bf057a 0x16ca187c30f0632 0x196a18cc5990bc6) (w 0x18fa3c1c6650d26 0x61437247858d16 0x16642d94787833a 0xbc42b783188f13)) (q (w 0x1e3634986728f17 0x1e3e20687830811 0x13323c8c3fb0856 0xbec2d947938bd2) (w 0x18a23cac5e10b32 0x18bc31247978d06 0xa123cdc2730f33 0x19723cec583064a))) (q (q (w 0x1e7e33a865d8d16 0x1e8637982b90e21 0x1e8415b82c10de1 0x1ac415a86b68f43) (w 0x19923d1c7a10d6a 0xa4c12f46658f1a 0x1e163c286268f1b 0x10823d2c79d0e21)) (q (w 0x1a0c32f47a786da 0x1ea624f841e8d07 0x1eae39084490e49 0x10723d6c5990b61) (w 0x15d43c847af86de 0x1ebe24e87ae8f23 0x1b1a3d8c5e10f11 0x6ac0fc47b3831e))))) (q (q (q (q (w 0x1ede2af826a8f6b 0x1b223dcc23903f1 0xd4a3ddc6cf0582 0xfb426947bd8486) (w 0x1e36125878c8f7f 0x1f062ac85650b61 0x1bba308c6050c21 0x1e063c087030582)) (q (w 0xe7431186710cb1 0x90c1a5462383e2 0x1f161b780088f87 0x16ca3e3c1ab04cd) (w 0x16643e4c56f05e2 0x61418e83508f97 0x63c05687028f9b 0xa4c3cd878c8f9f))) (q (q (w 0x1b2c3e586da8f37 0x1e6a3e5c7cf0d9e 0xa123cdc24b0aee 0x71414047cf8b06) (w 0x163a3e9c3150fa3 0xd2a3eac5770526 0x1f5e17881ab0ec6 0xd323ecc1c5006d)) (q (w 0x15bc2d947db862e 0x14340fc47dd85fa 0x7e23efc31f0646 0x12bc3bf47e18b3a) (w 0x1bbc15c87008eff 0xafc15986f08fc7 0xeb41cc47e38fc6 0x7f40fc47e5872e)))) (q (q (q (w 0x1a2e34586268fcf 0x12043f4c50b0b69 0x1fb633b862a8fd7 0x95400447ef8cc2) (w 0x1fce14f858e8fe3 0xa023fac2fd04d5 0xc7c0fc47f7837e 0x1fee33b86608ff3)) (q (w 0x1ff6383819d0e05 0x1c923ffc24303dd 0x163a400c191031e 0x1a4c33d48038856) (w 0x15742b582868cf7 0x20162cd84608d27 0x132a401c5751005 0x160c143480788f6))) (q (q (w 0x13fc0e481ec9013 0x1f7623f87dc9017 0x161c1b887f1050d 0xecc1d247f1838e) (w 0x134426983cd08ae 0x1dbc2ac85ae8767 0x100409384608edf 0x8e40d581ee824f)) (q (w 0x203612183508803 0x203e286823b0a81 0x189c13a86010c61 0x15dc3c682930496) (w 0x204e2c482869023 0x1fd6126856f0fe9 0x205606c80cf0011 0x205e280824303d9)))))) (q (q (q (q (q (w 0x20660c782f706a5 0x16ac3cbc7970d19 0x20762a185aa9037 0x15b240fc0ab0235) (w 0x206c12d45a38b46 0x206e0b986ae84b7 0x17ea410c5990b7d 0x208e000861f0d02)) (q (w 0x209617482fb03f1 0x209e30086890b55 0x19523b6c76d0b55 0x92c13948298d02) (w 0xbac17f81f884e7 0x20ae129856c85d7 0x1fd2334c6770cd1 0x94c0fc482d8152))) (q (q (w 0x2c605887f4905f 0x101a418c59b0ad9 0xd32419c46d0142 0x1e7c25e4835861a) (w 0x20e62be840c906f 0x20e241dc2d1069d 0x1e14198483987f6 0x143c1d2478584ba)) (q (w 0x20f629f8539078a 0x14da3b6c76d0979 0x1dea41fc53f0402 0x2106148877b8afa) (w 0x210e29b883f0a2d 0x183a422c5a103f1 0x264365460f8c0e 0x1a0e341868c908f)))) (q (q (q (w 0x19842d58549080d 0x18ac30186050d1a 0x17ec00046058c52 0x197c20345fb8bfa) (w 0x974346854f0c06 0xd2a2fec6050b56 0x145a301c21b042a 0x18a629c853f0762)) (q (w 0x17f22d1c3fd0b45 0x934134465f85b2 0x27414e865e8cc3 0x18d630386348cbf) (w 0x97a346c1c303f1 0x212604e82910496 0x7c2303c6070c59 0x181412e462d9046))) (q (q (w 0xb64411c54b0c0b 0xa7604e865f053a 0xe7230fc61f03e1 0xb840fc46558caa) (w 0xbe417381f88cbf 0xbe6101826a85cf 0x211a425c09d04bd 0x19743054847813a)) (q (w 0x17dc2fa8000909b 0x1dcc0a184108beb 0x17de1fd857d018a 0x213e203884d01f1) (w 0xb3a428c84d080d 0x16642e0485384a6 0x9742a585aa90ab 0x180630086270d12))))) (q (q (q (q (w 0x972313c3030f09 0x1bca344c60d0fda 0x18123c2c711038e 0x46a302c2df0142) (w 0xbb432f47ed80ba 0x1e663cc825c8cbf 0x14e2302c4710c09 0x1e242bc53f0762)) (q (w 0x10b42fb4859843a 0xd3411a865e8bef 0x264366485b86a2 0x15940fe826890bb) (w 0x101a42fc2010b62 0x47c311486188e2 0x14b4107411d823a 0xc0764863847e))) (q (q (w 0x14940fc4865800a 0xff424b841a90cf 0xd4c0fe826690d3 0xc5c24e85c290d7) (w 0x1e0c203486d8b12 0xbcc0fc486f8ebe 0x122c2e1487185c6 0x21d625285c290e7)) (q (w 0x1b82428c85101ed 0x21de05d80c30f4a 0x7d412781b304d1 0x21ee0cb835290f3) (w 0x21f60198035050d 0xa1443e821b03a1 0x21fe06e8421050e 0xd423c1c7830821)))) (q (q (q (w 0xc4c4384881846e 0x20d2441c35106a6 0x8fc11b81f910e2 0x1a0c2d648359106) (w 0xf8c24d84d0910b 0x125c23b84cc910f 0x46400881149113 0x223610a83509117)) (q (w 0x1d8c32f823d06a5 0x9aa42dc85b0636 0x8041a9488f8aca 0xee426388918a2a) (w 0x162a449c5b10b66 0xc340fc48958856 0x160c18b8282912f 0x226e43e80089133))) (q (q (w 0x46008801304cd 0x1d6a436c5e910d9 0xaac35f489d8b06 0xa342f4834c913f) (w 0x85432f48a1833a 0x67414685e906a2 0x13cc39a48a19142 0xc40e7473589f2)) (q (w 0x1d8a13fc21b04fe 0x162c2e6871d047e 0x8fc44948a38aea 0x1c7c1a987630b32) (w 0x13e42f483531146 0x111422487150e26 0x197c0148119084e 0x9fc10d819d039e))))))) (q (q (q (q (q (q (w 0x228414c831703aa 0x93444c4029851a 0x1f9a014c28d0052 0x9bc12787e7842e) (w 0x2252137c35304d6 0x8642e048938aea 0x22863b18351112b 0x4dc09c80630239)) (q (w 0x127420e411d82ca 0x228e14c871882cb 0x2236189888d0505 0x1f6a014c0291145) (w 0xa42a8888d0cbe 0xa340ce88a3049a 0x1f6e27b874c8053 0x1baa014c5e90051))) (q (q (w 0x1fa452c71d0196 0x14640e8407580ea 0x160c2e082830a42 0x1fe619187f8914f) (w 0x1704454c21f0505 0x22ae2c185990646 0x9343ad821b050d 0x22be1f1853e915b)) (q (w 0xa4458c2a70e4d 0xbe617c826c8053 0x3ca3bec49d0ef9 0x1c42079c0050006) (w 0x1902459c2a70532 0x1fe43ad46418c86 0xc5c44e48b58b06 0xa6014889e913b)))) (q (q (q (w 0x227e12688ab1049 0x3ba45bc8450b81 0xd42077c0f1000e 0x2ca078c18b061e) (w 0x2182059c0070006 0x2152187c42b07f6 0xa8438448b98b06 0x122c26640298052)) (q (w 0xbd417281f89177 0x22fe0508860917b 0x23060f981f70601 0x230e45e821910a9) (w 0x21ba462c5650b81 0x190c30a486f87f6 0x170c29088448c2b 0x167c1d248c78b8e))) (q (q (w 0x1d4c16e86d69193 0xe7441486469197 0x17643aa464786ae 0x13dc39b48298ba2) (w 0x3543ce48cd89f2 0x32c38f48cf849a 0x8fc1a948d18dda 0xc842e148d385da)) (q (w 0xd32190c84503f2 0x171a137c2f104de 0x1c6a2e2c5c50ab6 0x16ca2e3c6e90196) (w 0x8140d948d58fc2 0xf5c03b48d7802e 0xbe017885880ef 0x233a42cc2af1139))))) (q (q (q (q (w 0xa442db489d8566 0x1e562b787948b6f 0x1f4a3d7c4430f5d 0x12440547d381ca) (w 0x100615d84009017 0x217a247c579091d 0x31443b485f85f6 0x1da6148876890ef)) (q (w 0x1dba461c3451185 0x17e4000476f8b32 0x62ff80008bf3 0xe720f8c62103e1) (w 0x194c1ce45ff8ca2 0x194632b839c8c43 0x18321cec6590739 0x190c309460d8cee))) (q (q (w 0x17fe34285fe8c27 0x18822fcc6870bf1 0x1a0430b46218d0e 0x190e33f86488c2f) (w 0x7c2000c67f0001 0x19fc32841f18cfe 0x192e338864a8c93 0xe72327c6710c9d)) (q (w 0x18f430d439d8ce2 0x18f615a87d28c37 0x230a328c56f10bd 0xaec3eb4337866e) (w 0x195e2c4887e8ca7 0x1cca32cc5830edd 0x180431f467189f2 0xb5c23885d3066a)))) (q (q (q (w 0x32c13a45d38142 0x161c2734601860e 0x18d413a4677838e 0x145410585b28cff) (w 0x92610b82488d03 0x202c0f581fd036d 0x1632342c1c909fe 0x1fe43e746878526)) (q (w 0x1f4e2e688928edf 0xe623ebc29f0b21 0x1c02405c3ed0a02 0x14e242fc297053e) (w 0xca243fc4fd0a32 0x166441085c30442 0x1c7412586009187 0x36400446018e1a))) (q (q (w 0x9340d7826c919f 0x13d439948d98ade 0x15d4215875e91b7 0x237e0e2800891bb) (w 0x1f9a340c6810b5d 0x7b40f58283063e 0x160c28c84fd0ee2 0x1e643bd48e1838e)) (q (w 0x1dee183828f0496 0x22f419b831b06a1 0x8d411e8896866f 0xd423ccc353069a) (w 0x22f411a88978626 0xcdc1a647998f32 0x238e00c8268866f 0x51a43cc879049e)))))) (q (q (q (q (q (w 0x145246bc26711ae 0x9a4472c3b9040e 0x156c2af85b10b66 0x16cc10087e091cf) (w 0x208c2fe47e18b6a 0x208e2cc85c28bfb 0x21e6127887904d5 0x8d611e823503f1)) (q (w 0x23a246c48d0979 0x48412883ff01c2 0x12bc41140a98152 0x160441140e18b02) (w 0xc5c18e86de8243 0x1196232848c91d3 0x24e04980bd01f1 0x145205ec2af0cc1))) (q (q (w 0x151413a448d8772 0x197431784070a9e 0x30407c860b0c12 0x12bc18e81208c13) (w 0xee42d948eb8bc6 0x19c027808091db 0x23be2f1882280cf 0xd3a021c04300e9)) (q (w 0xabc1424075863a 0xec05f80fc91e3 0x13dc2eb85928077 0x7c431d40bf887e) (w 0xd3a07ec2c70616 0x12b420e41f18606 0x12b62cb85aa8617 0x4822cbc5e30f59)))) (q (q (q (w 0x17b42cb850d0ec6 0x23ce28687628c77 0x9aa03ac5e700e9 0x208247ac24d055e) (w 0xc9441148f78bbe 0x18ee31d871c91f3 0x231a47dc5df0241 0xabc18b834b05da)) (q (w 0x38c00448fd8bce 0x12b2480c0e911ff 0x60403a44ad85a6 0xf404d80fe9207) (w 0xbc417786da807b 0x15bc17888f48137 0x241628c853e91eb 0x115c1dc84ab0749))) (q (q (w 0xbc418c87ad0c76 0x18ee38f87110ade 0x1c72483c3170695 0x242638f87110bda) (w 0x242e2ef85e30e55 0x242c3aa85e70e59 0x243628c85c49217 0x146427d836d09c5)) (q (w 0x244619286ec921f 0x23c2489c4af0dbd 0x7400448f1849a 0xb4c1828330922b) (w 0x6ce28681b285a7 0x10fc182c5db0b25 0x24662bb8590922f 0x164a48dc01d06b9))))) (q (q (q (q (w 0x129c1d2491d887e 0x215441183d3123f 0x1eb4285850d0ec6 0x1d3c2b782f10b02) (w 0x1c9c48e85cb0b9e 0x2fe05f874d122e 0x170c2e485190be5 0x23c62c488f08be7)) (q (w 0x245e2c0851909d1 0x24762ed85cf0e59 0x1eb2490c51f1041 0x248e2b782fb0a1a) (w 0x1e262b785df0f11 0xea61d383a90b51 0x604463823f069d 0x14222d4c5e7063a))) (q (q (w 0x221cec39d0cfa 0x10e1f780670086 0xf401d80930c59 0x8a4320860f05a6) (w 0xf0431140678456 0x12f423284ad0752 0x198c33c8691097e 0x11ac115822900ce)) (q (w 0x172413f842480cf 0x19c37384af0453 0x177c2b085670e9e 0x245c28c853f09c6) (w 0xfbc113858503aa 0x1f6c033c22d0d4e 0x1d2c1b687270bb6 0x10fc276867109e6)))) (q (q (q (w 0xc2416d862c8457 0xb4c01e803b0126 0x19043078333066a 0xee23584bd0cf2) (w 0x1e2442a821b1049 0x1b9c01d874f0bbe 0x159c114848b095e 0x245c28c84e30ac2)) (q (w 0x10fc115858503aa 0x1d2c1b687db09da 0x1c9c2ed867109e6 0x10fc033403d817e) (w 0x1d2c1b687db09da 0x19e2ed867109e6 0xccc2ef83030b81 0x19e401d86410e9e))) (q (q (w 0x122c25784bd0dce 0x138c2b085670452 0x16140ea89170a32 0x176c01e846300ce) (w 0x1f6c276843f0e4e 0x19c4279874b06da 0x247c114403b817e 0x215c2b0856707c2)) (q (w 0x245c28c84e30a7e 0xf61b685850bce 0x8fc2b087630b81 0x179c28c803d09c6) (w 0xec0ea836d0b0a 0x13cc3a587db09da 0x10a01dc0bf0ce2 0x1b9c35380a9048e)))))))) (q (q (q (q (q (q (q (w 0x5b40bd86d50e4e 0xec0b0817702fa 0xee05f87db0ce2 0xf628e81cd09c9) (w 0x231a021c5df1245 0x160c18b88fd047e 0xec39e40678bce 0x24e3fc85c28077)) (q (w 0x2a62cc85df1246 0x2fe2f38763118d 0x8fc11b8763116d 0x88419042298bce) (w 0x8ae49181211042 0x1e72169c327118d 0xbbc1a542db81ce 0x8fc11b81f88613))) (q (q (w 0xf0649187628753 0x139a232c56504d9 0xe92256c4250ace 0xd641cd450986d2) (w 0x18b61b6841c8c47 0x19063f2835d072d 0xe461cc80150721 0x19e625e879f080d)) (q (w 0x14a233ec8e304d5 0x48441086918442 0xd641f48392916f 0xffc00448e3809e) (w 0x245e1ae839291fb 0x210a16dc24d05b5 0x14842e048438a3e 0x19f40d98268923f)))) (q (q (q (w 0x6ce2ad855f0b62 0x156e11d823303f1 0x106a491c1bf0505 0x16044874925894e) (w 0x249e2a2858a921f 0x24a63b685430b15 0x136e26d83cf06f5 0x121624483a10909)) (q (w 0x122625183df09a1 0xb61ea802d00f1 0xf5602980af0235 0x17a43b182ed10d5) (w 0x9be2b7826e8947 0x21ae1a882190cbd 0xcde18b8583066d 0x2072495c19d0bde))) (q (q (w 0x20763fd858b0d1e 0x8a2496c43b0b15 0x1ea2114c57f0a32 0x103a3d4c44501ae) (w 0x107a332c4bd0cca 0x14c42cb492f81ba 0x215429088bd0696 0xcde2f183368a63)) (q (w 0x1082498c5e310a9 0x21c2349c0dd0d26 0x22450c2f31142 0x1d8c1a64933814e) (w 0x239a49bc8d3126b 0x9c08d41b38366 0x19141ab4939822a 0x1dc2e445f58bea))))) (q (q (q (q (w 0x191618b828480ef 0xbdc0c785e30699 0x24ee37f86c9062e 0x1bf203bc56500ed) (w 0x884454493d89ea 0x3b4013807c9153 0x56c20b81a3005a 0x24fe1e08530805b)) (q (w 0x73429288c51131 0x250601881d0839b 0x21124a1c2010695 0x1fe42e285c31152) (w 0x251e10a81d0928b 0x1e624a4c3ed0a81 0xfb42684799833e 0x1154203494b8886))) (q (q (w 0x314208445388a6 0x1ef615d87bc88ab 0x97240fc051103d 0x28441987ef8fde) (w 0x14842e2494d886e 0x12440b48664929f 0x132a4a9c0cb12a3 0x138a4aac3ed0886)) (q (w 0xdae2bf852306d6 0x255e2bf85190b7d 0x1712035c06b0275 0x97209dc51f0942) (w 0x90c40c49598142 0x257612187cc92b7 0x257e16081850229 0x1e9a4b0c05d022d)))) (q (q (q (w 0x154418c47a78b0a 0x19fe33f866a92c7 0x259620f83cd0841 0x60e0c180570221) (w 0x107a4b3c22d0665 0x170a4b4c41b0066 0x7b2348c5bf0d22 0x16424b5c0450582)) (q (w 0x92c12e496d89f2 0x44c15e80b692df 0xffc04741138232 0x25c606880a704a2) (w 0x14f24b9c49d0995 0x10ac2c84975842e 0x201624b880492ef 0x25e61e383c90b89))) (q (q (w 0x13624bdc3fd12d1 0xffc3d344d98cf6 0x25f621c829c8cf7 0x8aa4bfc3e10a7d) (w 0x754282422b8bbe 0x26061bd841a8a0b 0x21b24c1c3fd083d 0xfb41cd49858b32)) (q (w 0x26260e381ea930f 0xa024c5c0470231 0x71c143498d862e 0x5400d8116931f) (w 0x264616485b4802b 0x4624a1c9430f59 0x1284490499380ba 0x160c192828a9243)))))) (q (q (q (q (q (w 0x265e158826a932b 0x210a092c125059d 0x210e2f2839f07c6 0x107420f837711f9) (w 0x8c43dc48fd8b0a 0x70c11981ec8f73 0x266e2c382829333 0x11b44198169106d)) (q (w 0x26762bf84e2906f 0x13a2415c5871055 0x267e28c84e98afe 0x206a4d0c2fd0d9d) (w 0x62c03a417d82fa 0x206e14f859280eb 0xff440249a389ea 0x178443a480588ea))) (q (q (w 0xe924d2c5630aba 0x22e24d3c3df07ca 0xa8c2c848b98ff2 0x82c16481f89353) (w 0x24924d5c5b30b5e 0x112a492c58107fa 0x26b6088811500b2 0x26be06e84450839)) (q (w 0x88e11183d70a51 0x21c445085651119 0xadc18b85e9069a 0x118c437488d8b06) (w 0xc4c49148a18122 0x26c624e89ae9247 0x236615880af11b1 0x26ce0e2808b01d9)))) (q (q (q (w 0x3fa198c1670661 0x15ac136403f807e 0x11ec28a85b081ff 0x26de0c2834c936b) (w 0x14644dcc57f10a9 0x15b426f84249377 0x26f60d581e689bf 0x26fe2e485630849)) (q (w 0x170a4e0c2ed0ec5 0x1d8c44049c38afe 0x220649b88d30cbe 0x442406c3171019) (w 0x25fa49bc0d9008a 0xdc4273497f8a3e 0x6b40f749c58392 0x173427b858c938f))) (q (q (w 0x272e14985909393 0x94c14149cd8856 0x1efe22487be939f 0x51c1de820d0a29) (w 0x11243f649d18b6a 0x44402e844a8fdb 0x11fc2d949d3822a 0x26de16089b693ab)) (q (w 0x275e21785db0b1d 0x134a4ecc5211179 0xc5c49843c7878e 0x11ac2fe49db8b06) (w 0xb04028811a93bb 0x19ee068867a93bf 0x208a3d3c4470f4d 0xfc426849e18606))))) (q (q (q (q (w 0x1faa4f2c19b13c7 0x15dc2c749e785ee 0x26ee2ef89ba93d3 0x279a33dc4470cf5) (w 0x15d44bb49e78bda 0x266627e899892ef 0x1a4a49bc2b9126d 0x15f422a46938b12)) (q (w 0x268e2ec89a288ab 0x194a4ebc57513ad 0xc34246538bc6 0x1a1e2bb86868d0b) (w 0x18ea473c55111cd 0x160c054463b9212 0x22de2c088b68153 0x21ba0d9c5510365))) (q (q (w 0x179c44049098aea 0xf062f383c09103 0x1e620e6c5870399 0x63c44647998bde) (w 0x27ae2ba858e911b 0x137a4a2c5831289 0x15fc2f944df8b0a 0x24fe2f3893e8be7)) (q (w 0xb2298c5e30a61 0xe7c1fb402d8986 0x1405c43f787f2 0xa9c37c40b5816a) (w 0xfe602486848173 0x732342c42b1211 0x160411541cd8646 0x24262e789288457)))) (q (q (q (w 0xb2494c56f127d 0x6c320402d820e 0x13cc3a5401b872e 0x9f4439875e927f) (w 0x208213ec5650176 0x11fc36748738bc2 0x133c1f6844e93db 0x160c47c49ef899a)) (q (w 0x3e40a1875e91f3 0x16ac34188608287 0x270a341c54b0a9e 0x15b24e1c5990bc6) (w 0x16d24f8c5990b06 0xe924f9c50d05f6 0x27de23a89f588f6 0x148410589ab118d))) (q (q (w 0x142c1d284991042 0x24844fb87b10b5e 0x11144f247b18b32 0x227437649e5893a) (w 0x27e638786c50e3e 0x27ee02281c503d5 0x27f62c083fd0849 0x27fe06880a70229)) (q (w 0x1d32500c21f03c9 0x15dc38a48db91b6 0x3340044a038aea 0x173c2eb8754940b) (w 0x1a640bc86c6940f 0x5a40b886968d33 0xf1c26646978d32 0x160424e8424878f))))))) (q (q (q (q (q (q (w 0xc5415a82808d33 0xad40e38898862b 0x265e12689969413 0x282e013802b0839) (w 0x21a62c2836d10d1 0xa3401489930df1 0x178447c4a0d8892 0x283e27a859291f3)) (q (w 0x1aaa508c771050d 0x14ea509c73907b6 0x50a29dc20703fa 0x14da50ac57d018a) (w 0xe9250bc50b07ce 0x21ea240c48108f2 0xa844b6487b90e2 0x64e0c9834e92db))) (q (q (w 0xffc2c480e3083d 0x272e2bb89ca9433 0x24c250dc5db1035 0x4c0f349d993b2) (w 0x13fc2724a1d83da 0x51a50fc5690abe 0x13a2510c20d0416 0xacc4564a238d1a)) (q (w 0x37415b8284915b 0x1d7a512c56b0aba 0x1a403d4a27885a 0xf5203dc04b046a) (w 0x30c0a14a29857a 0xac43304a2b82d6 0x7241bb84e6945b 0x6fc4174a2f8b0a)))) (q (q (q (w 0x1722518c2810ede 0xb5c4ac4a338ff2 0x17642e6872c92b3 0x10ac21d872e946b) (w 0x263e2c3898e946f 0x15f414880c504e9 0xac1bc4a398496 0x28ee06e82868057)) (q (w 0x46a51ec5cf1125 0x224a51fc119010a 0x183c07d4a418bae 0xa0c4a082849487) (w 0x29162bf85c09283 0x24c2523c0ab0221 0xa437c4a498afe 0x293606e81189497))) (q (q (w 0x7aa527c24d0505 0xa0a528c051035e 0x1641cc4a538ab2 0x295e4b4898094ab) (w 0x187a52ac44714a9 0x37414046178c2e 0x296606b841c8c3f 0x25f252dc03506f5)) (q (w 0x222c47e497d88d6 0x1fa52ec18701ae 0x111c4b0405980b2 0x2586223899280ff) (w 0x164247cc4a511f1 0x17844114a5f8aea 0x17ac17e89d494c3 0x15bc2c187b093ab))))) (q (q (q (q (w 0x1ec638c87430e9e 0x1926324866f08e5 0xe5c1ca83ed0899 0x268617889a0889b) (w 0x298e36688590d9d 0x2742532c47d0749 0x65c2f7847f13de 0x270e18e89c294cf)) (q (w 0x1d3a47ac8f50e31 0x1e2c38f4a698ade 0x1b3403386d894d7 0x29be155897694db) (w 0xf0c00683810c8d 0x289c229841101f6 0xfec20384090756 0xe0653786f881f7))) (q (q (w 0x1c1a229c79d0db9 0x1c0436e870f11f2 0x289e17b8a668c8f 0x16a62d482f3118d) (w 0x22d2533c09d0e11 0xbbc46b4a6f8566 0x1fd246bc2bd015a 0x2022538c0ad0566)) (q (w 0x17bc1a948098566 0x27041a84a7385e2 0x29c438849c186a6 0x235a538c72d0d9e) (w 0xadc32248d7831e 0x235c3c586da8c8b 0x29c653886b691af 0x235e53888d70d7d)))) (q (q (q (w 0x1cb439580431169 0x1c7253ac28d1166 0x6ce0d988591252 0x6ca53bc8590e3d) (w 0xa3453a8a7705e2 0x118c1c088d68367 0xa643a1846d08d6 0x235e4bb80290172)) (q (w 0xc4e186831303f1 0x235c3844a75850a 0x2ec0d9870891af 0x1a142e585cf0bae) (w 0xa643a188d71126 0x6ce4bb80290172 0x1c7c46bc24d1011 0x29c43814a798ba2))) (q (q (w 0x29ee1f583a494e3 0x160c3224a7d87c6 0x190c1b0835694ff 0x11cc336866f0bfe) (w 0xa844bb44738756 0x190e0c887be8bff 0x1d3a336c2b70229 0x27b4392466f8ba2)) (q (w 0x1b5444687268f7f 0x27b638c87430d7e 0x1c0c38888d70d6d 0x25dc014874291af) (w 0x2a0e05c89d69503 0x1c22542c78b0e11 0x298c3654a87857a 0x1d3c47a87089513)))))) (q (q (q (q (q (w 0x224c2e788f58e4e 0x24454189770532 0x6ce54085ff0366 0x190a545c2bd04cd) (w 0x674393464388fe 0x1c7444686d8951b 0x2a3e36187470e56 0x2a462c1831711dd)) (q (w 0x1b6a549c7190e4e 0x1b1438f8749111a 0x17843924a958e5a 0x14645224a978bc6) (w 0x160c18b85c29533 0x1c5c39285e71537 0x1af44f786c2953b 0xd5c3258618953f))) (q (q (w 0x40442c86de8c33 0x1c24178834d030a 0x1c9c47a86bf11d2 0xa3405c88930b96) (w 0x2a0424889f912ee 0x6ce2ff81b30702 0x1c0438185991535 0x1adc44e86e08bff)) (q (w 0x1c0c2f185fe8c97 0x674251834c8bff 0x148c1d248f5857a 0x2a8e2bf88731543) (w 0x1b7438189c30e15 0x1b8412687a48e17 0x270e2e7858a8f4b 0x15d44bb82990366)))) (q (q (q (w 0x6ce54081d50856 0xaf40ce886b11e9 0x192c388486b8bd2 0x1c5c03387468c97) (w 0x63c0ce86d29503 0x128c43585c48da7 0x1c1c540872490d7 0x1b0c2f28a9e9503)) (q (w 0x1c2e385870e954b 0x14522ffc5ff0e1d 0x132c2d783ed07ca 0x15bc2f085990f2a) (w 0x28cc4548824954f 0x160c2cc82f904d6 0x15bc38b824d0566 0x1e542c180929467))) (q (q (w 0x1b1435a85e10b32 0x2512049c6b30d7a 0x2aa612685e10f2a 0xe043584aab8566) (w 0x28f436243818366 0x2474033871e8d63 0x15d42c585cf140e 0x148432f491d8856)) (q (w 0x2abe17087b8955b 0x2ac62f485e70e8d 0x6ac17685530179 0x2f612689451536) (w 0x145a4a2c2bb0e3a 0x15041ca8401076a 0x2ace12183ed0a02 0x2ad617781970f79))))) (q (q (q (q (w 0x10434f819f13c5 0xd7c5598713089e 0x196c01c87670822 0x2640b1840710a2) (w 0x25140338ab514da 0xfec2058a811562 0x30c12c842b0aea 0x2f615d80bc889f)) (q (w 0x1ee24f1c4fd133d 0x2a6c1a88a6d8b42 0x1c0c4d486b69567 0x2ae61188870956f) (w 0xc5c2f48351069a 0x2af60cb8abb856a 0xc743e68aaf136d 0x257438649b78dd6))) (q (q (w 0x160c1904aaf8dba 0x90c11c86eb0e3a 0x273447483510462 0x6cc37c8575155e) (w 0x90c46980f0957f 0x2ab41a540f18be2 0x140420087630c52 0x24d2469c24300ba)) (q (w 0x270411882390cbe 0x2ab618b8ab29383 0x15d438689cd0e3a 0x17428089869567) (w 0x1c440e288d69583 0x235e07a871101b2 0x1b144bb829b1239 0x270248ec48b147a)))) (q (q (q (w 0x17342c54ac38bd2 0x62c05e86de958b 0x113c15d88e906a2 0xa6c54089450486) (w 0x1d3a227c2590d7e 0x113e2e5844f0b9a 0x25da474c1bf0cbd 0x122c48e8893089e)) (q (w 0x1484438444f8702 0x179c12185c51206 0x8e43b14903863a 0x1afa48ec34d06a6) (w 0x26a4384494594ce 0x10ac2ba844f0d7e 0x2a060d986f8889f 0x1d0a563c4910dcd))) (q (q (w 0xb044408ac9833a 0x17a40ce886a9597 0x21ac520874290d7 0x21ae24582c10122) (w 0x90c56587cd158d 0xb04435874d0bce 0x2b1e51e875490d7 0x63c5638ab11565)) (q (w 0x122c38680a10db2 0x270c3764ac78582 0x1f3421585750922 0x28436949c38582) (w 0x21c436a4acb8ffa 0xd4438480a10636 0x90c4e18acb06a6 0x21ac1608ac70bce))))))))) (q (q (q (q (q (q (q (q (w 0x224e1c44f1502 0x29044e14ac780a2 0x15d4562870e9597 0x272c54a4acd8856) (w 0x28407a842b0fa6 0x21ac4e18acb159a 0x1bb2435c44f1502 0x124451e8a0712ba)) (q (w 0x27024e1c5cb0582 0x2b262e582c11592 0xe742d64acb8e12 0x1a942ca806500c6) (w 0xb7c09c84950926 0x1e1c0cc8747153a 0x122c0b0819d0da6 0xe7618b871880c7))) (q (q (w 0xb04559824306a2 0x67403187488d4b 0x198c30985cb0d4a 0x273456487fb0d1e) (w 0x122c44989c31596 0x15d41fd842b080e 0x1c7c0ce8aac80c7 0x273403185cd0e92)) (q (w 0x122c2ba89c31596 0x21ac44985cb0582 0x28c2031c44f1502 0x231a227c0d5064a) (w 0x57a347c5830ff2 0xc943ce818300ee 0x1de2c1893701aa 0x211a031c0630e4d)))) (q (q (q (w 0x3560488707144e 0x60e35f829b0e31 0x16642f18a9b12ee 0x1ee2352c0630916) (w 0x99c1358653049e 0x1ee2329c56f05e2 0x6143e6891d05ca 0xb042f186dd0da7)) (q (w 0x21ae1e087c28f0f 0x26de2f182f1136e 0x2afc4e681850dbd 0x1d8c3dc83509387) (w 0x247417a82e5144f 0x178c4354a9d8bc6 0x13740f2486b85e2 0x8e40d584010a52))) (q (q (w 0x239c28a85bf03e6 0x42c24183a310d6 0x2b448e83b9033a 0xbc43c586530b2e) (w 0xb042f185990ade 0xb043fe8a9c8217 0x1ff60ce8a9c89bb 0x26da473c9cd0e2e)) (q (w 0x1eca4e6c2c11482 0xb0454e87b3830a 0x224c2eb89c29483 0x2a0416089cd0f0e) (w 0x2a6c35285750922 0x122c03185e30b32 0x42c47384dc9387 0x2a6c4e18a810582))))) (q (q (q (q (w 0x122c2ba85990bc6 0x26d2031c6a500c6 0x19443dc87e10b3a 0xbc453987bd0462) (w 0xc343dc44dd8ade 0x225a328c353069a 0x194417288bd0f72 0x18e03187268d4b)) (q (w 0x1ef64128327129d 0x1f862b7889f132d 0x225e2af824f1185 0x1544439852f13a1) (w 0x133c2cc85b30b6a 0xe941d885ae91cf 0x40c4c78528936b 0x13342da83c90a5e))) (q (q (w 0x15443db44cf899e 0xa0c0a989b28f6f 0x28c40fc8253059e 0x27435f49b38b06) (w 0x27362ed88929387 0x274615982b10701 0x224a539c5db0b15 0x162a337c0630cde)) (q (w 0x10ac2ba8aad8ba2 0x24173875c9567 0xa0c07280df037e 0x9342c183250f3a) (w 0x112402e880a81bf 0x18c154897681cb 0x1124560475d8d7e 0x202e14b89768f3b)))) (q (q (q (w 0x1f8255fc0630e32 0x28ce1388a330bc2 0x1f62560c0a90e8d 0x11406c887d0446) (w 0x11ec55180090152 0x20845608aab08ea 0x29c44985cb0bb2 0x274412685831466)) (q (w 0x27343ecca8111b2 0x18c245875d157e 0x274386466f8cde 0x284359475d8d86) (w 0x1b5243ec8470d5a 0x2a8e3848a338142 0x15d435982a90b21 0xa7c4bb4abf8856))) (q (q (w 0x18c33787091583 0x19be17588e680c7 0x15d421584b70b15 0xa5c35a44b780c6) (w 0x1ef43c448e78552 0x37c36d47bd8bbe 0x71414140df8dda 0x28b40d587f90012)) (q (w 0x93417e882d0162 0x25da058c56f0b06 0x239c4bb42fd8536 0x28b60cb89c0905b) (w 0x1c44564c2bb0bd2 0x2b2e1c08717105a 0x239c566c5d10b1d 0x2a92567c1970d6e)))))) (q (q (q (q (q (w 0xbf435e8acf158a 0x10ac2ba840b1596 0x2a9603184630916 0x2a9436682fd0d59) (w 0xbf43624aa58e9e 0x18c55284710e3e 0x1e2c4168710954b 0x20b60318463154a)) (q (w 0x20b417ec2fd0d7d 0x12dc3a1482d896e 0x2b164058a8c954b 0x202c15f8ac30e4d) (w 0x2a9438c8a81158a 0x205445a482d905a 0x297a562c1ab035e 0x17a405e4a5f8552))) (q (q (w 0x20b45408727017b 0x1f1a565c48b154a 0x1f1e19187f905ce 0x10ac2ba8aad1595) (w 0x20260e28808955b 0x6cc37f8aab0701 0x2f452f872c9597 0x9c421580931552)) (q (w 0x1d3a049cacb13a2 0x2a9455680931556 0x122c0318463096e 0x289a049c709105a) (w 0x17a448e82e305e6 0x133c2f0866e817b 0x26ac2ac887305d6 0x17842cc85c30646)))) (q (q (q (w 0x1f42171c2b90b06 0x31407d44b781b2 0x1b82267c42b0aea 0x1bb20bfc7b302fe) (w 0x1b82337c6ff00ee 0x19bc19b86f300ee 0x2203bc7a102fe 0x1bfc376872d0c7a)) (q (w 0x2419284b68c7b 0x18f419b86f30dc2 0x1dc0bf80a50156 0x290436740778f42) (w 0x1de03b86c90db6 0x1ada25bcabb0e4d 0x18f635686b5157a 0x24c21585751351))) (q (q (w 0x62c36f466f8d7e 0x1b1454886b68ddb 0x2f438847b38d6a 0x1bca3e8c6f10d9a) (w 0x1f42416c6c9111a 0x1e8425a86cd1002 0x6740c886ce9003 0x1eac4c98720911b)) (q (w 0x200425b882c8f57 0x211225bc88d0366 0xd4446089938472 0x17a418b86511536) (w 0x169425b86cf144f 0x122c3d0809304b2 0x22340d98801105a 0x1b3a25bcaa50cde))))) (q (q (q (q (w 0x12dc54a8a9105c6 0x6cc400882d111a 0x12d403184630916 0x2b0433780f5154a) (w 0x2a4c39644b78126 0x18c25b84710916 0x1f5c3378aa5033a 0x2906049842b0aea)) (q (w 0x297e3888a9d0e3d 0x1bfc3788a910de5 0x289e513872c9553 0x1e845548a5f1526) (w 0x2a9412c848b0366 0x11c404981350cde 0x1f5c5208063096e 0x272c049842b0aea))) (q (q (w 0x1c7a031c42b0126 0x265c388409381be 0x2a2206fc56f0ca6 0x172c05d85b3027e) (w 0x37c04888930d0a 0x24c2cc856f1342 0x4fe05d86848127 0x1ac43968a770132)) (q (w 0x2164435871c896f 0x19bc3d287108cdf 0x224c34285d70176 0xe0404984b70132) (w 0x14a2049ca3d0d7e 0x7cc25bc1c70a62 0xa1451883150ab2 0x160c18b815b1262)))) (q (q (q (w 0x2adc36e870f0962 0x15d404985ff0e02 0x24e51e83810856 0xa164e882bb0e21) (w 0xa1438082b5156d 0xc561c0842b0aea 0x281c3e3809b0f85 0x172c38f86db0e5a)) (q (w 0x26c4d080de8137 0xc5c17b87c28137 0x2adc38788470e1a 0x24404c809b0e02) (w 0x224c34285cb0bae 0x1afc18a80930186 0x28f41c0842b0aea 0x24e215857514e6))) (q (q (w 0x24454e88770d09 0x224a06fc9a101be 0x14c63968881140e 0x37e52f824d01be) (w 0x2ec358c85910ed 0x93406f80990d0a 0x2a7438740df94be 0x1afc06f8ab70f4b)) (q (w 0xe042158575062a 0x15d45398a3d0126 0x2c436740938856 0x26a058c78b0e22) (w 0x71444980ed010a 0x93442c81811132 0x2c438f872d0db6 0x11ac23183810816))))))) (q (q (q (q (q (q (w 0x282429440df88da 0x15641188243062b 0x24c418c834b07a6 0x160c18b85e305ee) (w 0x1c04381870f0d96 0x118c1c080df0bfe 0x37e049846b08da 0xa1438082b50e05)) (q (w 0x118c0588530850b 0x1c0a058c46d08d6 0xa1406f80b10f4a 0x29cc049846b0702) (w 0x24e031842b0aea 0xd2c11882391365 0x4fc51840b1862e 0x2c417b82f510fa))) (q (q (w 0x1b1418b85990bc6 0x1b1454e840b0d6a 0x2adc51e89a90f46 0xe040d9842b0aea) (w 0xbdc05840df84b2 0x1ab42cc83370bc6 0x26a435a86b70d8a 0xe0421585750816)) (q (w 0x24c06f846d08d6 0xa344bb40df80c6 0x10ac0498a1b01be 0x256c365409385fa) (w 0x29c404d870f0e1a 0x26e2eb85cb01ea 0x37e07a89b70c95 0x27e406f87870e05)))) (q (q (q (w 0x234c50940df81ea 0x4fe2e5870f140e 0xc5c12189d90695 0x1c0438683198b06) (w 0x172c0cc813f0ca6 0x1f84381413f8bae 0x1e92298c72d0e22 0x12ec09f864b9382)) (q (w 0x26c06f853102d2 0x175c3b380910ce6 0x224c3af86850b96 0x6cc3d1842b0aea) (w 0x1e1e51e8a8101ea 0x431c82ad12ed 0x1e8c048809b013e 0x224c51e8a810366))) (q (q (w 0x29dc387400181ea 0x160c0448644813f 0x27c3378701016e 0x14c209fc5d7027e) (w 0x18e646b87031266 0x5840c7813f0975 0x2c31c809f153a 0x25dc15686370bf2)) (q (w 0x4203865d0cea 0x175c06f80c9018e 0x1e1c05d88930b96 0x1e8c21583fb147a) (w 0x654080f50366 0x172c04d87cb0c95 0x11b444980f514e2 0x2a04000846308d6))))) (q (q (q (q (w 0x607a81b30f46 0x1b3436d83190db1 0x297c41a8a068017 0x172c005818f153a) (w 0x2782005c5d70b9e 0x1cc1be8151079a 0x23841ca85f50042 0xf6c390805d0a02)) (q (w 0x12ec35083d9074e 0x1e8c0b0817f031a 0x160c367835501ea 0xbfc3f540218e22) (w 0x12a4258844f074a 0x3d43d180770dc2 0x1ce36787110e5a 0x1de08a881f1029))) (q (q (w 0xf3404dc3cf0b7d 0x5c4350409f86fa 0xe541ec83ef0976 0x17428088e1013e) (w 0x24dc03980770896 0x1cac2cc85830042 0x2c39687110d9e 0x1974339840506aa)) (q (w 0x28405180950c2a 0x19ac33387670122 0x1be42e585cf0bae 0x102c449875f0d0a) (w 0x12d4215857507f6 0x8607a81b30f46 0xd2c0f782031461 0x90c280831700ba)))) (q (q (q (w 0x172c503871f1426 0xed448d40738b9e 0x14041ca81ef0a82 0x90c1ed871300ba) (w 0x1de1ec871d0d3e 0x15641e9821f096d 0x2a4432289310502 0x1cc03b8583062e)) (q (w 0x172c0b081990976 0x203450340738bae 0xd7c0398a9d14be 0x19743b38675081a) (w 0xfec00588330cb6 0x173c2e5842b0aea 0x1de3fc8a3080e7 0x2a0444980730e4d))) (q (q (w 0x6cc3d180210176 0x24ec379402181ea 0x1ce07a87a30de2 0x10ac2ba800b0b15) (w 0x6cc03980f50f46 0x84235846d0e4e 0x173c3a740018002 0xd4270837c8017)) (q (w 0x25fc40b83950a7e 0xf6c382805d0a02 0x66425d869d07b2 0x1c3454e824302c2) (w 0x10141aa800b0ca6 0x1d9c048865d0ce6 0x1d7c34282930cce 0x15d41fd840b12ee)))))) (q (q (q (q (q (w 0x224c2eb85cb0856 0x2574468400b8582 0x173c2e582c1140e 0x26dc4e58aae8043) (w 0x175c00580cb0042 0x9c421588930b96 0x63c4e0400b8582 0x8616086db0e1e)) (q (w 0x1e2c365818f1539 0x25da010c2c10042 0x224c2e580210526 0x2c231846b08da) (w 0x2a0403180930002 0x148429e40018e4e 0xebc17488250ab6 0x166428585af0b62))) (q (q (w 0x2734000400b8ade 0x1c440cb87d08003 0x1caa010c1350e2e 0xd63a3875d145a) (w 0x1c0a049c63d0d79 0x217435a4095957a 0xd2c47488988147 0x1b64063c3170486)) (q (w 0xc22064c24d0d9e 0x1c1c39287c70486 0x25455a872681bf 0x244010803501be) (w 0x1adc06386c2806b 0x28c12680c90132 0x40d9803510fa 0x172c3428381050a)))) (q (q (q (w 0x1d2201ac0631126 0x8455e87070fea 0x21f432986da8147 0x1afc29880990146) (w 0x172c04880350b9a 0x18c0d988930d0a 0xd61c082850002 0x28e05d824d0d61)) (q (w 0x28c04ac0950e0d 0x24e09a80210126 0x1c0456180c30dd9 0x31e38b86b50e22) (w 0x2ec42c80a30d6d 0x1b742b288748147 0x1c1c061831708a6 0x172c05186b30e06))) (q (q (w 0x2ec06385831126 0xe041428001006a 0x2c4536834a806b 0x1c9c18b82ef0ca2) (w 0xa1401085cb0816 0x8404a81b30702 0x861c082850366 0x1b34380847114d5)) (q (w 0xd2a04ac4630e22 0x270432f80b11326 0x93418b8899037e 0x15bc44f85b28193) (w 0x1b3c238872d0b32 0x27a064c4630192 0x73403b83930066 0x10445e82f50e0a))))) (q (q (q (q (w 0x1a7426284c30072 0x1e6454e80f70162 0x1c3c1aa81630b32 0xc3c20486470bfe) (w 0x1c0c43e86cb0e0e 0x2542c180c90d66 0x199c307865d0042 0x224c3af85cb0cd6)) (q (w 0x10ac2ba83fb0816 0x191a010c381050a 0x28c23886b30186 0x2ec04980c71512) (w 0x6cc14280350042 0xbf41c0800100c6 0x1d0c0ce8ac28043 0x2a040d987810e4e))) (q (q (w 0x8638480010042 0x239c04887e10d89 0xe044bb86850552 0x1b0c0218076806b) (w 0x25dc15488e70d8a 0x17442ec80350176 0x841c088930b96 0x227c3c4403580c6)) (q (w 0xaa447386c50d86 0x172c2e885d912ee 0x8401a84631126 0x1c6201ac021157e) (w 0xbf401a870913a2 0x1061268808806b 0x1c5a049c4490845 0xa5c2e580910fc2)))) (q (q (q (w 0x1bdc4bb88930d0a 0xbec13440958366 0xafc12688b5158a 0x202c38b409f8ade) (w 0xafc04a80bb013e 0x2560d986f70e92 0x27e38c87e10e9d 0x2e414b85cb0122)) (q (w 0x25dc4498685051a 0x128424c89f48147 0x1bfc45a87d90f2a 0xbe205cc1b30de2) (w 0x1c6412688b514d2 0x24843bb40c78176 0x2c38d857f12ae 0x1c4c38e859906c6))) (q (q (w 0x1f8c06340c98e3e 0x39406440c78366 0xa1a064c35f0e3a 0x3242c1824d11be) (w 0x172c2ec8767081a 0x2bc20388930cb6 0x2e40638091014e 0x10ac2ba83fb0fc6)) (q (w 0x202c05180bb0366 0x8401a8ab3012a 0x25638480630002 0x28e1f685010a7d) (w 0x6cc3f1809f1501 0x1c7a04fc8930b96 0x15bc4da40b9919e 0x134c24c80b90b32)))))))) (q (q (q (q (q (q (q (w 0x2bc08183c7099a 0x172c04f8101014e 0x237c53c40b99126 0x1dc38c40c78e3e) (w 0x29c05780c70f2a 0x2a0444980b9013e 0x1d0c23181b30fc6 0x8401a8ab3012a)) (q (w 0x1c24010880b0002 0xd600087428043 0x79204ac2f50695 0x219407681b7004e) (w 0x6fc455807704aa 0x2c445e82f50686 0x1b142528599153a 0x1ad432e88bf0f66))) (q (q (w 0x172c33386b70c7a 0x224c3af828d0546 0x15d41fd840b12ee 0x27e1c082590856) (w 0xe9435c8359077d 0x128424c84c106c6 0x1b041058209098a 0xd2c1a88a9b0012)) (q (w 0x159412a81c5038e 0x1dc3e782810472 0x1adc35a85e9062e 0x2ec4bb828d0546) (w 0xd41c08063013e 0x8e404a40b98042 0xc5c45f80770d8a 0x172c35b863d0d6a)))) (q (q (q (w 0x25dc2c589a9051a 0x2e420686670cba 0x15d41fd809f0176 0xd401080630856) (w 0x1ee41a740958702 0x25204fc8710246 0x2b04010842b1396 0x3d44f640958042)) (q (w 0x2a3c40687268173 0x28400080b8818f 0x10ac4e580950042 0x9544c740b98042) (w 0x33c03588148193 0x1964510807681bf 0x128424c83a501be 0x23e43df86cf05c6))) (q (q (w 0x200454a8337152e 0x223407a80730f42 0x172c2e680c681bf 0x22343d080f51126) (w 0x31e0d98801105a 0x3de394878513c5 0x17a418b823906a1 0xd8407287208207)) (q (w 0x20c08f85fb0caa 0x1a84370806500c2 0x61c09c81370e56 0xd7c0b0819d0336) (w 0x82c43f40238046 0xd8c1a8871b0ec6 0x247438e87130486 0x184081807680c3))))) (q (q (q (q (w 0x1cac1b180f680c3 0x8c50680610f56 0x10344bb835f0df2 0x172c30987670176) (w 0x224c331865b0d0a 0x22fc23882df0fa6 0x15d41fd87a1018e 0x403181b30856)) (q (w 0x2e404a80350042 0x8e010842b1396 0xe9432c851100ed 0x2ac2508499102a) (w 0x2a5c3df86cf05c6 0x37c0398a95066e 0x1e8407a888d1002 0x1bc449586fe80c3))) (q (q (w 0x2a82031c7a10de6 0xc542e0407388f6 0xc0442284a104a6 0x20340818a271182) (w 0x160c19b891d062e 0x224c2e5872714be 0x2a340d980630f42 0x272c0d98061026a)) (q (w 0x964000842b0046 0x604a80350042 0x13f428c823b0a71 0x8456080008047) (w 0x86126898e8003 0x13fc4c785690ced 0x18610981bc806b 0x133a031c1c71335)))) (q (q (q (w 0x1bb438b40838536 0x2e62f784dc812b 0x1f22063c0d50d65 0x3562b782f1111e) (w 0x44206fc5f11569 0x79207bc04501a6 0x24a081c1c1008a 0x6dc0f3409380ba)) (q (w 0x1fc401a4115943a 0x48e0fd81a8823f 0x220a09ac3a9069d 0x221209fc6511572) (w 0x54645f847105be 0x19220bfc9230cbd 0x9340bf418d8756 0x1024426877282ff))) (q (q (w 0x5cc33241b387f6 0x19a407d41bd8922 0x18c4319865d0c1a 0x8260ce80b88383) (w 0xa1627f83710035 0x17843ce800b06b9 0x2b41738266855b 0xb9e2be895285c7)) (q (w 0x6ca174ca430cd5 0xa5604c829502ea 0x9ac133824f0f69 0xc06235884e85fb) (w 0xc26248816d0cc9 0xbaa18ac3e50d01 0xb4c19043198442 0x4fe0cb813e85a7)))))) (q (q (q (q (q (w 0x21ca00ac0f30029 0x120a079c5230afe 0xcde1dc832188ae 0xbc4329810d1239) (w 0xd8e290862886c3 0xe0612e84030b55 0x3ea1bcc52306f1 0x18ac3b3860d0ff6)) (q (w 0x3142db80fb8c4a 0xe9e10a81d28727 0x1e721dac2b51319 0xece1f680e50766) (w 0x12e21e3c5d512f9 0x213a1e6c4070f3e 0xf9c2a0416382c6 0x4fe15a813e87b7))) (q (q (w 0x210204fc09f02b9 0x213c331814b0c6a 0x2741fd840710de 0x314427415d8186) (w 0xe4e04e839287cb 0x100e0b583070ed1 0x247205ec1970179 0xd42202c18f10e2)) (q (w 0x63c202831b0462 0x84c0fd80fc880b 0xd543c740fd84ee 0x219c3b8442386be) (w 0x6a2227c99b04a6 0xb5612e825f05aa 0x101c208800f08e5 0x19a44ac825f0812)))) (q (q (q (w 0x18c4319868b0cba 0x97e12583fb04ea 0x101a208c67f0ebd 0x26220c6c409031a) (w 0xc1c12f445389fe 0x97e147857d0926 0x2c222bc3031075 0x2c615a86a50b32)) (q (w 0xd3c1118231013d 0x17140c082f71206 0x27e18e88ef0afe 0x5de2368177109d) (w 0x1d7a01fc17b007d 0x180c4a0417b85d2 0x8043b141818506 0x63c40c87ad069a))) (q (q (w 0xd741ca420185ee 0xd763ef89ba85d3 0x135c1a681610bed 0x28e413b82d10606) (w 0xa440e080fb04ba 0xa4604e80c50496 0x9be0c780ad04dd 0x14644dd88f30a71)) (q (w 0xf6440744738452 0x12de33886f487b3 0x1be225cc2f70da9 0x233437a44c18fb6) (w 0x133e3dc81ec8987 0x130426ec4ed08e5 0x14c62928a488a23 0x2294206835f0069))))) (q (q (q (q (w 0x196c34287670176 0x28423688330922 0x15d41fd86d90dd6 0x1b542488836806b) (w 0xfec01a85d70dce 0x2a740ce874311b6 0xd616086d3080a 0x103616087fd0e8d)) (q (w 0xd627684730069 0x14422adc52509c9 0xf6403b4035806a 0x2ec2e384bb0ea2) (w 0x20dc34286750bae 0x11b441984910cba 0x67437480a10e8a 0x2a7436986d702c2))) (q (q (w 0x24fc37d82c1080a 0x13b41fd86bf006a 0x24fc37d40358002 0xcdc3d640778a22) (w 0x824137878b0216 0x42e16087090ade 0x1a34382805d03d9 0xbd417282f10f72)) (q (w 0x1dc160874b0216 0x427680350d7e 0x1d2c26e88da806b 0xd6000803506fe) (w 0xd2085c68d099d 0x17408540358bc6 0x69c3cd410b8582 0x133c0f780a10372)))) (q (q (q (w 0xc4402e87090e32 0x1ccc36a83c1062e 0x90c40c834b0606 0x1afc37c874d0582) (w 0x13bc485800109da 0xd42d2800109e6 0x9be3dd86ac8413 0x133c10f80a30e85)) (q (w 0xb0437c40a380ba 0x20e42458a9f066f 0x177434a862106ca 0x163c231846f08ce) (w 0x18ac3b387fb080e 0x2844a6825d0c4a 0xd043d1826f0496 0x16941fd840b051a))) (q (q (w 0x82417b82d10af2 0xd400084ef09e6 0x69c3c6871884df 0xd9626781ef037e) (w 0x1b8c09c80650239 0x15c02e86970d46 0x184c3b3848f06ca 0x20cc331865b0c0e)) (q (w 0x427683fb08da 0x1cc2032c2110142 0x1b4c03280a30ffa 0x13cc27683a90df2) (w 0x229434240658002 0x1bac23681bf0922 0x174369840d099e 0x22f403287370dfa))))))) (q (q (q (q (q (q (w 0x13b417b82e505a2 0x28400084ef09e6 0x82413786bf0972 0x8241788709006a) (w 0x169400084ef1216 0x13c40004065806a 0x14c201ac03500ca 0x19645e82f50ec6)) (q (w 0x1fdc0b080bb0285 0x144449f40a38d4a 0xe9208ec00103aa 0x30c04a41398a16) (w 0x5840f84095818a 0x3141258a150822 0x1c6438489450536 0x15d407a840b0162))) (q (q (w 0xaec43541438486 0x50e37c814303e3 0xaec3c588a10ca5 0x50e0a1874c8413) (w 0x1c2442481230b6d 0xeac1ab864d0c36 0x5ec3428409001a 0x199c303865d14ce)) (q (w 0xa6c06288dd0cd6 0x1c62006c57507f6 0x1dc00681238162 0x50c27780f50816) (w 0x82437c400d8002 0x1be20a1c575018a 0x102c00681430246 0x31a006c11d01ea)))) (q (q (q (w 0x163a063c0f5013a 0x8262ba81438536 0x2aa454882c50521 0x3d42d280770dde) (w 0x122c08e80010aea 0x1b52108c035001a 0x1b9c04f884702ee 0x3424583fb0922)) (q (w 0xd4062829b0422 0xeac0a581b2813f 0x5740e086211472 0x1b9c38484950926) (w 0x1d0c2ee80750d2a 0x15d42d2852b0486 0x824062829b0422 0x34245809f018e))) (q (q (w 0x28e203ac0350816 0x7041c9884901fa 0x31414d857501f6 0x3f638580fb8496) (w 0xc0c23189630b85 0x52e2cc8a3902ba 0x16940e080fd0e12 0x31414d848b0aea)) (q (w 0x52c07d40fd806a 0x3f4277870d0382 0x31404f80c700ea 0x42ba840b0536) (w 0x48c01a800d0916 0x84401a80f50816 0x24414d83e4801b 0x194c38c846302c2))))) (q (q (q (q (w 0xaec058878b153a 0x3d41fd840b0df2 0x3601a811d001a 0x1c6415a81bf0229) (w 0x27e1c9870880eb 0x28e15a83130145 0x1d9c30687fb0105 0x20e2db86250c56)) (q (w 0xbc42ba829b013d 0x148437e40b185a2 0x1dc37884ef1172 0x28c2458a9080ef) (w 0x1d2051c5750546 0x22f405880770f72 0xbd408e800109da 0xd400682f105ca))) (q (q (w 0x1d34277874a801b 0x362f1800c80eb 0x5ec1c483850f21 0x3f4062829b0002) (w 0x13c4384809d0aea 0x169400084f51216 0x102c0918035001a 0x242c37c803501ea)) (q (w 0x3427a84f90b4a 0x27404140778002 0x20c05187188107 0x1dc16882f5117a) (w 0x1be401a8709013a 0x13d427c85a51216 0x1d3201ac001001a 0x1be401a82bb10d6)))) (q (q (q (w 0x3400084f909ea 0xa4c4b7400d8e4e 0x8e2868022806b 0x15fc0fc868d0ab5) (w 0x28e024828480ef 0x22e2058c5871421 0x31e17582ff0a42 0x1a0207dc65d0319)) (q (w 0x4ca07ec5af0762 0x110c434411588ba 0x48e25389fc823b 0x27ea010c2b10041) (w 0x1784490414b8572 0x5de2f289e482bb 0x27520bdc2bf14a1 0x17ac321418d8ade))) (q (q (w 0x82615d86528367 0x8aa01ec5870079 0x16142564211895e 0x5fe15d817e8457) (w 0x2702137c2bb1585 0xaec05c42858576 0x2e2ef800a8173 0xeca148c2c10809)) (q (w 0x179c23942e58892 0x42e27f810a85ef 0x1a0a063c5df018d 0x10b450a42ff88e2) (w 0xd9624f8a5c86af 0x225a1c2c5e911e9 0xaec0784389849a 0x8062f1820081e3)))))) (q (q (q (q (q (w 0x28aa060c0c10805 0xc742d44393885a 0xd8616083608757 0x1042180c4390601) (w 0x10c418443b38afa 0x9f62af827c8613 0xd9203dc19900f5 0x62c0784365888a)) (q (w 0xeae2f383aa81e3 0xc221b0c5e306c1 0x61c24443098186 0xf9644885b087b3) (w 0xfec07284230f39 0x32c14783b281cb 0x1eb2147c24b060e 0x543ce430791da))) (q (q (w 0xbf200ac2bf055a 0x24fc37c42ad904a 0x1bdc279874485fb 0x100e27c86f88767) (w 0x130a202c6710df1 0x32206c8cd127a 0x1dda208c42b1506 0x285c208874302ba)) (q (w 0x177c28c89570afe 0x12dc17e84ed0b32 0x426080010806 0x26ec01187f88807) (w 0x104642f80238bbe 0x200c211c5db0e85 0x10ac00684030822 0xfac28585368863)))) (q (q (q (w 0x255c2bf815d0eee 0x172c21885990a32 0x10ac00684111006 0x1046201800109da) (w 0x3438485750fe5 0x3421184318856 0xcb413a44238856 0x274062809f0382)) (q (w 0x61c172409f8496 0x1ccc04f86bf065b 0x23e43a5871909e2 0xa7c2ef84030aea) (w 0x3400084110e12 0x27e21884230856 0x2a8c07283930d7d 0x11ec28585b505d6))) (q (q (w 0x14842458499074a 0x203c3fc88b9118e 0x1b9c278873307da 0x15d42c1815d0e96) (w 0xa7c2ef840309da 0x3400084110e12 0x39604f84230856 0x1afc12f81b31545)) (q (w 0x32c060828f0e66 0x1d2c373871909e2 0x108c25a809f01ca 0x15d42d284110e12) (w 0x27e215800d0002 0x22e41e9845b0749 0x10c2ef80a90016 0x93401184d513e2))))) (q (q (q (q (w 0xa5c2c740238ade 0x10ac2ed85750183 0x6ce2b782ac81cb 0x1d0c12fc0e50e31) (w 0x100c215800d0046 0x16943d84023813e 0x8c2f584b5013e 0x209446a42ad84e2)) (q (w 0x13c43a542eb8ade 0x2c3bc43938e66 0x27c201859912ae 0x682005c0230bd6) (w 0x27bc22687bd00b6 0xd54245835f08c6 0xa541ab85f7109e 0x16643ee86d502ea))) (q (q (w 0xcac27683fb0816 0x8c2f5809f0806 0xe4c215800d11ce 0x1afc1568719018a) (w 0x6320bac0010016 0x5d404c86d50b32 0x5d6011809f0d7e 0x14744cc802b1445)) (q (w 0xcb400a402b83ee 0xe4a00ac5eb0892 0xab40ba80150016 0x27c20180010816) (w 0x17644f5400b8046 0x2c35f82a90e9a 0x16ca00ac42b001a 0x275a011c5610aaa)))) (q (q (w 0x924411409f853e 0xe6c0cd84c50992 0x27c3a184490fda 0x1c240db8019003a) (w 0x161c215800d0656 0x13b44c481ed03fa 0x1d40e388db00ba 0x400a82b90016)) (w 0x1d8806 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,852055),(5,16980516951),(6,139094127206464),(8,846777897163235461),(10,16979787863),(13,8560262138234951344264),(14,139100503310423),(16,1040432131384615062),(17,1153060608063275196),(20,15099961385),(21,40047699464041621140919992578110488745),(22,37056632180424777868648959363538632844),(23,113260906135695),(26,1387141674270367764),(29,6678158251129471049753),(30,8892375605650314944687),(31,693275741697817789794676277265),(32,6752323575429251383431),(33,139104395632813),(44,62871559003799853940744334),(48,10847144917140509089798),(49,8523251547150365376681),(50,139103724642493),(51,1085489568940482741),(53,4462669916623847844076646281920645),(57,9335128988616668979418),(58,16108011625),(59,8560329705972452130985),(61,58337533764408135539343493),(63,64987179224159199817810068),(65,391846156621488153),(67,837758051981418645),(73,68009493773195773157253270),(74,58337386136381010359820311),(77,9445859000900963131591),(81,8523368650085586083975),(84,1139543211775549621),(88,71939646596753318401589398),(89,85772108734599),(90,98966516727957),(92,9335065917328211648672),(94,1013416031379857565),(95,1108018014384038060),(96,576525629395574839),(99,1139543209560957085),(100,8523224525001905586323),(106,77380587498735597457416340),(111,8892344059559182409885),(112,1153060607257723039),(114,53332152950839),(119,963870386419859607),(120,8892344059559182409887),(121,1139537714419056847),(123,55616823422433217687486599),(125,8458071842870029822140399101378580),(126,77380587633871627583455441),(127,9002961468658854166676),(129,55617081744409742328144007),(133,69822882543159460287029401),(137,4381478367606713826228097866858628),(138,1004404982089474194),(142,1040455223679312073),(143,69822882502625414171771012),(144,1153060607727689918),(145,120410953269398),(146,75564874335441879278264467),(147,9224371956933029240979),(154,77380144655278989490208928),(156,1139543212782469326),(157,1153054010859184318),(159,9445746381770603176093),(161,576525629395492889),(165,8560113501852780404871),(168,37783433354948290611159069),(174,1139545961830031567),(177,1866199585767913382995215960424468),(178,1013428677844189334),(187,1085491219684073617),(189,8560104494653659881605),(190,711652310518341665),(191,9076667382909313130665),(192,42540285907390561996526975170991505576),(193,12215058489),(201,77378373754336014173970577),(217,9334881263145949929620),(222,21270041497080061025804663766386991126),(224,770034370994203963476374896660),(230,9445773403368434622639),(248,1139543209829376169),(256,9335151485721332916377),(260,1139516820744904852),(264,1139543211305771167),(273,131957436235919),(276,132506654875825),(277,70126220933327874010955926),(282,106115355779217),(301,2596457951152867128736492856688676),(303,100062068400193),(307,846777897163456660),(311,1013416031178530976),(313,93696104730989123407880230),(318,846828364875970002630224838743),(319,105014636109975),(320,855785096552431766),(322,1153027619627016352),(324,828761848849604741),(327,28413003779749663887237151),(328,1153027618821611673),(334,38690238328066109570719769),(361,9445840983753674293407),(362,6247705134554767995448544769245188),(365,968375087236817055),(369,6789217066326187810969),(370,77380144799400223604736153),(371,2596388617443576047990273743249437),(372,70125372302027993497272452),(373,9445872497403442348204),(379,1139543212447031489),(380,9002839869819446468756),(382,15436415081),(383,38690238310036316958728212),(384,309514329297988970743630839828),(386,468427693466591288),(387,9445872513900344877244),(388,316948316947818711234459721753),(389,7969961827575153287318),(391,1531292598621413396),(393,106115691372716),(394,5192923331761572848959509359108297),(396,1139542110183596189),(400,1008928926910218396),(408,792320313167227029817275965469),(411,106115288473640),(430,1139543212782575799),(432,9335029888531192684697),(433,77380550699844482152915116),(434,8523409190179820527769),(437,1044962122311262409),(444,8818584116408255832198),(448,63144577098891862167748125993671761970),(450,8301904131263621701780),(452,77380587507742246755000478),(456,8560262142083443769477),(457,15436677225),(462,12953575478),(467,1035927981732978822),(468,132504104681649),(469,9076883573834039681181),(473,1035951070872674400),(474,869295344739205270),(480,1139543209829458101),(483,563003284097769497),(486,316941969976585270538791419924),(490,65289410679069454651039877),(492,77379554463060768935108761),(493,77380144848956864352297136),(498,42540427933790804778581710232823988384),(507,1080987069898621072),(508,8523301086746065051783),(512,8560158544446727987336),(513,16979918935),(514,13423149161),(518,131954818482281),(526,999917878962077846),(529,139103254773847),(551,70126220789195642498285734),(553,69822882502625414171885704),(554,103366404595866019574505497),(555,9445602257235134111805),(562,9261364504478491115668),(576,139103053660317),(578,138553499295900),(582,131957301944492),(593,68009198656824039009681556),(608,16107503721),(615,70124818818631641123307656),(620,124825944775242850415198246),(621,1076488417469587590),(623,5071206587893929989214439466221718),(628,1071984270166769830),(642,128108541313065),(644,981902929958609095),(669,8892402627796626940069),(715,1139544861982597308),(721,74357940935341591244529842),(730,1153060608667254972),(738,140753462083774),(745,309519164374078142300620587037),(761,76171551048213166906933438),(766,316950432383517566854758834196),(768,51512453065634946791621401689153011743),(769,9445602263833815408807),(770,38690238310034118069862429),(772,1866199579723284393010110813904916),(776,3514653),(779,161082346160172),(780,1319596477093814276),(783,7932955736791659626649),(785,70125667467949770584162437),(787,3874257166594784538581587953188884),(788,77380550699847784445903020),(790,8523395679932774949014),(791,3383607),(797,64986478234348858208944182),(800,8560262138234951237764),(807,3318087),(811,4665489063924366747346849066451097),(814,3416405),(815,106115557138606),(816,9002857885867559002276),(818,21270041497080665636292930020198055958),(822,65289115526649130328965268),(824,13422633001),(828,316941969976585270538791026708),(829,1040449724912705683),(830,9002857885867424759941),(832,77380587633871627583455436),(835,70375723950133),(836,10367340416192292995092),(837,3416373),(839,1153054010657661100),(840,77380476935390587122335950),(841,65289927250955564112724121),(843,711654512695975969),(844,1013428127752831126),(922,126457259827241),(939,15034138713),(940,689131017068421254),(941,9076653869361651949718),(944,6383316631413488566420),(945,12953575596),(946,972895731106570438),(947,3383639),(948,292180447927025258976732454934),(949,3416445),(950,2596457951153051749319410840993824),(951,828762948696899734),(952,1071984270166614182),(954,140753462083795),(957,26296534923593984560586772),(958,1013428677844287638),(959,972895731106177177),(961,103065279950113134065795094),(965,139102986444981),(968,423386198426812436),(969,8302034753247350628512),(971,3121461),(977,833201119059836952),(979,8523364151435908554902),(980,9076811512392851906713),(982,1153060609204256956),(983,1013428127148458119),(987,1112492474403037332),(988,106115355779241),(992,1153060608666992819),(993,77380144655278989490192553),(994,968384434159108228),(996,9445872513898734166197),(998,9445602261634255151257),(999,855785096552530070),(1002,70374650208309),(1005,16106987561),(1010,8560262140434176327816),(1011,105015844151461),(1012,9445872508950931939516),(1013,9445872508949925167261),(1014,68009493773195773224362132),(1015,12580949705037439189012),(1017,576525629395574837),(1020,12819292332),(1021,3514709),(1023,72846340790327503502999688),(1025,8590647352),(1026,1139534415481462938),(1027,77380587521269540660576461),(1032,2287643992258964013076),(1033,7932928714643804045462),(1034,100615582834820),(1035,72845197092194933510815880),(1037,576517932814180405),(1038,103065649051637140989607996),(1039,65288783422205409042309253),(1040,1153060609338491102),(1042,139100905971886),(1043,15385161086953734242364),(1044,138554572283969),(1045,75566866777478066511241399),(1047,100617327853740),(1048,76473634987712128990462130),(1049,12544222867670365020189),(1050,77380144655275690619568285),(1051,316941969976567252839800496157),(1054,633898146676441616215547707565),(1055,9445818464106941382829),(1057,1135039612819611855),(1058,16845750444),(1059,98966515687445),(1060,1387138925356941337),(1061,11363446580124630417433),(1062,2793753),(1063,227807566622059739684645552148),(1064,227807566621951649445096620040),(1065,9224227824150620070042),(1066,1153060609338491070),(1067,9445818464106941358256),(1068,106115154485398),(1069,9445602261634590703761),(1072,12544348968459931197460),(1073,596759340850327303037004316812),(1078,1126023616330735799),(1080,106115557081245),(1081,1139545961628704990),(1084,9002857887516893552808),(1085,77379554359465331444269213),(1086,98966516727829),(1088,1085473625417883808),(1091,77380144799408473029337248),(1092,77379554476576516559077533),(1093,7969822190145161576581),(1098,9445859000898815402159),(1100,869295895434641574),(1101,74356280539203979342659716),(1102,100617461948569),(1105,12214280233),(1107,5192915901399261541960311993860230),(1108,9076874545743393079471),(1110,9076622342514455814294),(1111,77380144857964064949264560),(1112,12885368873),(1113,105565330546729),(1114,828762948898226326),(1115,77380587588827933520355534),(1117,9445746396616224669791),(1119,12544348968459931394077),(1120,1135011022027219100),(1121,633901773749003314991627419806),(1122,1153056760510529715),(1124,16846012620),(1125,9298194926832661831741),(1132,9334876759545986883717),(1133,16107765865),(1134,188022797295638),(1137,7969916788280344584325),(1138,131957301944485),(1141,139102650900639),(1144,7932969250889076744342),(1147,1139545961830138078),(1148,139103321907359),(1149,1139543211775811774),(1150,8523395679932774531204),(1151,968374535333134468),(1152,118209782145156),(1154,9445818460808339390640),(1155,9445602263833815474352),(1156,309516445471746788331390205984),(1157,141295566585920),(1158,1153054011261960382),(1159,1085494518957662409),(1160,1135012121739755550),(1161,1004420926617862174),(1162,108312969494662),(1163,65289669023569476798447748),(1164,57180510683191),(1167,9445859000902238060719),(1170,120411020517574),(1171,70375724220499),(1172,9335160519309470924981),(1174,70376663875657),(1175,74357129233564152391721113),(1178,9445602263833815384224),(1180,7969822190145161560199),(1183,15435898921),(1184,609136019573626447386241253544),(1185,633901773675085733208218075309),(1186,12080840725),(1187,1035925232349929606),(1188,77380144848956865694474416),(1189,77380144799411771564171424),(1191,1153054010657718447),(1192,21270041497080061025804663764105273366),(1194,77380144799411771899830473),(1195,1153058959735447774),(1196,11363487114170745634845),(1199,65289115463598185789964436),(1200,64987179224159200287596694),(1202,9076770979996205965462),(1203,792320313167227027617246085137),(1204,9076798002144061571207),(1205,70124818773587398310961287),(1206,531473139440721961),(1208,968373436022988947),(1209,9445746396616225120464),(1210,77380144857966262831538351),(1212,140751515803838),(1213,9076798003793396162695),(1215,9445818460806728720560),(1216,4990042282019735149658621567631494),(1217,9076798003793396162710),(1218,1139534415212847287),(1219,72846340934460285912645768),(1221,65289410679057909309161607),(1223,8523224525002509721750),(1224,9445872506202152755387),(1226,824256599485046934),(1228,8892371076208741654664),(1229,8523251547150365376678),(1230,1071984270166999238),(1231,1085495069048881318),(1233,508955141303967797),(1234,1139534414944387231),(1235,123709689569481),(1236,531481936540377113),(1237,77380587633871626241040558),(1238,554661821920322225003855773841),(1239,8302034750497363517593),(1240,1013428126947401881),(1244,1153060608801562814),(1245,139104396042430),(1246,70124486754715918436475046),(1247,74357719556396108056346774),(1249,10200981525),(1250,74357498236005667703169159),(1251,70124486732196270763475077),(1252,563014832191111209),(1253,57180510674997),(1255,9076653871010986516646),(1257,554661821920362761248994148500),(1259,53332152950840),(1260,9335160519309470974141),(1261,139104194404535),(1262,316950432567985007591854350356),(1263,65289115463598735545761925),(1267,1139543210634780829),(1268,70374650216503),(1273,9445872508950931742893),(1274,1139534415615705294),(1275,139103322218702),(1279,65289927187903518518485139),(1280,72240106916522971331068040),(1281,14362787959),(1282,716156463525970052),(1283,138554572284001),(1285,999917878961578119),(1287,576522880616570936),(1292,999917878961954963),(1295,8781690621112601616550),(1298,7933050317332106633369),(1300,65289410719601851297374341),(1303,8560329705974398263431),(1305,10469416981),(1306,138551351058545),(1307,14362935385),(1308,11437373172956055117849),(1309,74356870835014338048475289),(1311,7969822190145161552008),(1314,1153058959534121150),(1315,55616491367525793297137797),(1317,15100870713),(1318,65289927187904618030112904),(1319,9076653869361651949734),(1321,9076901570639759335590),(1322,70125630574459423940616337),(1323,609136020754362200886062203080),(1324,8191327264457341788313),(1325,1035941177416278183),(1328,1139545960756265150),(1329,6678423998692394975260),(1330,1013431426824650909),(1335,824258249155092630),(1338,74356059178275094828253334),(1341,1085491219885859022),(1342,132506252427473),(1343,869295345343078550),(1346,139102986444852),(1347,106115288473652),(1349,7121289988698641997972),(1352,139103120662711),(1353,139103119605814),(1356,1153058959735447742),(1357,1153058958460068023),(1358,1139516820946231456),(1363,76472860125378542650859701),(1368,141300197097568),(1374,1013416031312748701),(1379,761192459464155270),(1380,1013416031178530973),(1382,563014830513463352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076022,get4 s2076022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7401088d91029 0x400580750806 0x10ac3f9401d802a 0x27dc266409f8aea) (w 0x11240c384a507b2 0x18c416b80fa82eb 0xa3c3bd84950926 0x17640ba86eb0c02)) (q (w 0x3943a1809f0b96 0x15d41fd85a50e12 0x1c6414b801511b6 0x34000800b003a) (w 0x7412f409f8856 0x1b9a072c42b001a 0x236c05d80cb0126 0x118c18a839a8127))) (q (q (w 0x32e204840706aa 0x122c07989f7154d 0x32c32d8767081e 0x24c40185cb0b32) (w 0xafc07287430892 0x1c6414b809f0ade 0x342ba83fb003a 0x17403a84ed0856)) (q (w 0x2c00088db002a 0x94c03b401d8806 0x71c3fc899b0ad2 0xae40f581ed03fa) (w 0x17403a84ed038e 0xa3a049c00111b6 0x1bac23f81911176 0x172c2ec81750db2)))) (q (q (q (w 0x1c6421184490b1e 0x1c2414f80a10126 0x100c215800d0aea 0x54000800b11b6) (w 0x172c4dc4093803a 0x266c38c82971006 0x7b43f38219143e 0x6cc0fb81c303d6)) (q (w 0x740488093057e 0x236c03a801500ba 0x4276842b001a 0x7e2005c00b0806) (w 0x31c3f5400d842e 0xe7c1d084b2802b 0xae406780c8803b 0xeb41e483a48127))) (q (q (w 0x32616080f6813f 0x205a065c4f31351 0xd2a072c2c100ba 0xa0a07bc2430582) (w 0xd2a07dc55d0ad6 0x9a20bac2430576 0x27620c3c2bb0356 0xca20c6c2f50ec6)) (q (w 0x26aa0d9c1f303ea 0x255a0dbc599064e 0x10d406541c38932 0x7de1ef84ca8197) (w 0xbaa079c4a101e5 0x674172421793e6 0x97e327861c8493 0xa3e38e84f50e25))))) (q (q (q (q (w 0x6de2f081b71349 0xe9214ac2d70661 0x214a156c3e107ce 0x161c52742d7861a) (w 0x1e9a172c1c70562 0x110c20d431581ba 0x20f40fc4327893a 0x167c2d0803d09c6)) (q (w 0x14641148a450ac2 0xc9a196c3170bce 0xcc62c4886d0ac6 0x8ae11585bd09d1) (w 0x106a152c2a50075 0xb3c1d443558aae 0x37414543578696 0x9743cb85ac875b))) (q (q (w 0x97616f80a108e2 0xf6605087ef117d 0x4b21f0c5e1116d 0x54c04582cb027a) (w 0x81c043801e8807 0xe3c00481f5041a 0x106c4b485150716 0x100c2d985b50aa2)) (q (w 0x3f200fc08b02a6 0x166c23a84cb07da 0x296c11281f8810f 0xe8c4c1841d0b0a) (w 0xfd429a852f0e7a 0x54c0ab8155010e 0x2c1d083a30256 0x82c26584cd0312)))) (q (q (q (w 0x166c23a85af0b66 0x21c0db8460810f 0x1cf2043c4750b36 0x155c2308153083e) (w 0x166c00580870aa2 0x260a043c475099a 0x155c230873d003e 0x2c1d086810aa2)) (q (w 0x133426583ed0b36 0x2c39e401f88ea 0x16d40fa851481fb 0x4ae0458403025a) (w 0x54e15182930d69 0x4b420e800706f5 0xdea0aac2cb0806 0x154452b415792d2))) (q (q (w 0x255c0aac1550b66 0x64404383fd100a 0x132c266819b07ea 0xe8423a859b0746) (w 0x626005873d003e 0x3ac1bd803d03f1 0x14cc4c1841b12d2 0x16cc2da85510a1a)) (q (w 0x2014094813d0046 0x132c26683a307fa 0x11d42cd8127010e 0x21c26681a101fa) (w 0x132c1f88189003e 0x10ec35c403d88ea 0x9ec2724127887a 0x14d4299852f0696)))))) (q (q (q (q (q (w 0x4b401185b5061a 0x25a4045840301d6 0x20140aa85851306 0x132c2cd83a307fa) (w 0x11d42668197010e 0x624005803d0e7a 0xaa45074023803e 0x1aec3a0872f0bb2)) (q (w 0xf6093800b0e46 0x5542c2812b1305 0x65401e83fd100a 0x62401183f5033e) (w 0x166c1d083a3003e 0x21c23a84cd0996 0x143417a85b4803f 0xf62a88a528047))) (q (q (w 0x7da043c4991535 0x261407e41298936 0x106c2b384ea8257 0x159c20d412d8b0a) (w 0x5562c08872827b 0xe9424d84d10792 0x11ec222819d0bde 0x1274266418988ea)) (q (w 0x17bc222819d0312 0x65624b801e8313 0xc9a0cdc55106a9 0x10f42c841b78b02) (w 0x148c1b9899c83ef 0x160424e8a60844b 0xb2e2a2858e84f7 0x3b2193c2530751)))) (q (q (q (w 0x52c5634085810a 0x24c15c81c703d6 0x12743ba81b681db 0xd5622284d08297) (w 0x26fa0aac49d02a9 0x57c2c083d107ae 0xe2e279859082bf 0x158c28f837b0849)) (q (w 0xe3e2c085c30b8a 0xd521e8c927080d 0x26521aac5e9093a 0x110450740e781ce) (w 0xee155803a87af 0xd361a687e706a5 0x21f8c4f70001 0x6743c9440389da))) (q (q (w 0x10462f0801e881f 0xabc42c80311131 0x364020441f849a 0xf6616f83d88083) (w 0x1072211c82f14e9 0x5d21e9c3cf07a6 0x94c03144318be2 0x10d615a81c7099e)) (q (w 0x25e04b82df04c1 0x277a099c4590265 0x125c4c142618032 0x152c2a781508883) (w 0xf642a4825c82a3 0x54621e82a302a2 0x6600c80890011 0x2412044c16f12cd))))) (q (q (q (q (w 0x143c1ed416f8bca 0xf66068842084bb 0x1ae1d0847d00d5 0x13421edc22103f1) (w 0x82c1ed444d82b2 0x82e16485410a7e 0xd2a1edc4af0755 0x150c4134327864e)) (q (w 0x25ec1bd445b8c7e 0x1624497445d924a 0x255a233c44708c3 0x1dd43b2446f8bce) (w 0xf421e2c3c9078a 0x12741f043c9903a 0xf862c088f687a3 0xf820c9c2470325))) (q (q (w 0x106a123c51f0956 0x15021f0c425020e 0x160405f44738bce 0x9540718286817f) (w 0x161c19640e38b12 0x11ac1fd8308865b 0x12262cf86908613 0x2082247c5e71219)) (q (w 0x16642e189ab0442 0x14055806a8927 0x210c1be406b8322 0x274a24ac3ed0732) (w 0x1ae224bc2c1030a 0x127e38286d1015a 0x1741b684ff0c81 0x12962e789e88943)))) (q (q (q (w 0x3616481ff0019 0x106c0b283ff01d5 0x20c20ffc581093a 0x20a439544ad87fa) (w 0xbe43b744b3946a 0x28417f44b7849a 0x94c3f342ff8c0a 0x263c14081ed0973)) (q (w 0x13fc07682b900ba 0x97c03044bb838e 0xa8c2c7406186ce 0x15842d0807684bf) (w 0x130e1bd842086cf 0x1ea208c4990821 0xbb40c3407b83ea 0x3260c280c8830f))) (q (q (w 0xd52124c5f10491 0x167c0434355833a 0x4a62218128810f 0xf621d6c5890759) (w 0x12ac1e243d987fe 0x32e2be80ca878b 0x57a1c5c5730715 0x34105415f8962)) (q (w 0xbfe16f82fe8417 0xaa012c02500c1 0x15ec2c8402b83e6 0x70621681c080c3) (w 0x5ec00480d90041 0x13b40e380930e12 0x1afa010c7190726 0xa5c01080938552))))))) (q (q (q (q (q (q (w 0xa5c38c4021853e 0x20540bd8708885b 0x5ee27684bb038e 0x1c2403a80410929) (w 0x17414f84ed02f6 0x292c010842d0892 0x1afc20580010016 0x1ee44de40218552)) (q (w 0x71c172830d0626 0x1c7c2388a628083 0x2c14d809510a2 0x1afc0b0842b07f6) (w 0x3bc13380390122 0xc7419c81ab0802 0xc5c564826f0ec6 0x102c0108727096a))) (q (q (w 0x292c146800109da 0x2561f6816e8073 0x1d4218858302fd 0x1c9c01c81830082) (w 0x292c146800109da 0x9f41da40398042 0x18e18b81c700c6 0xe435f82a30e11)) (q (w 0x8601087268073 0x3b607682930e31 0x241ea82610e12 0x1fb403a8a3f0146) (w 0x674124805d0892 0x3be525828d09da 0x7e4384820301d9 0xb241f1802b0cbe)))) (q (q (q (w 0x90c1a883530416 0x3bc1c988db0be2 0x292c14684ed033a 0x420580390042) (w 0xae05e80b68043 0x1b541af8783117d 0x2ac3a787090036 0x28fc08d80bb0056)) (q (w 0x15d402e82c10232 0x13b421583fb0016 0x13040ce84490002 0x1304000402b8002) (w 0x1d405180088073 0xe402e87ed147e 0x67401582bd1452 0x213a015c0010892))) (q (q (w 0x1b540b0809908e2 0x1c640628ac904de 0x1afc3a780750082 0x13b421583fb0016) (w 0xaec01580210002 0xac05e80b48073 0x8440140a38072 0x1c7401a870c816f)) (q (w 0x185a05ec5cd0b4e 0x9dc0d48213058e 0x7040fd8275001e 0x314041824b1092) (w 0x101c05e870f0e3e 0x15d4345865d0812 0x3b621583fb0016 0x2374012c3c30049))))) (q (q (q (q (w 0x92c51c827708aa 0x1d5438f84ef018a 0x2c00085750e1e 0x199c318842b07f6) (w 0x237426b802481df 0x92c51c827708aa 0x173438e870d018a 0x15d4318866701de)) (q (w 0x9621583fb0002 0xad435f80b701da 0xdfc01080910146 0x28e01c81d50056) (w 0x1a2c00580bd0e9d 0x10ac1fd865d080e 0x15d401c80210b1e 0xe401589450856))) (q (q (w 0x3b655e887c817b 0x65c09f833b0289 0x24045808d1336 0xfe408f81c70daa) (w 0xad43a78075061e 0x2f4076840708c6 0x2c01580390146 0x10ac1fd865d0002)) (q (w 0x10d40d683128147 0x28c02a807508a6 0x427680bd056a 0xad403180748147) (w 0x163c2e586670002 0x10ac01085750146 0x1b142e686c280c7 0x28c2c78063004a)))) (q (q (q (w 0x2c2ba81d50072 0xac1bf80210856 0x163a012c0010982 0x15d400580250966) (w 0x1d3a012c42b0042 0x167c0e1402b8016 0x30c0b140398bca 0x28e3fc89ce80c7)) (q (w 0x1c2407880630dcd 0xfec238809902a2 0x2c3a780210856 0x150428382490d7e) (w 0x13b42f882fd0486 0x18e000802507da 0x20c0e0845704e9 0x251438480c50496))) (q (q (w 0x65c09f80df0e32 0x90c35f80630daa 0x842ba85f10492 0x18e00082fd004a) (w 0x18c041cacd0e4d 0x10ac00585750e9e 0x8a439340638042 0x13b43a785d102de)) (q (w 0x8a40b740bd87da 0x2c05e80b68187 0x9603180250002 0x1584422821509c9) (w 0x29f441f40638afe 0x179427685190072 0xe4c00040b78726 0x8a404140bd804a)))))) (q (q (q (q (q (w 0x2f428c874f0c52 0x13b4215800b0aea 0x9405b85e50042 0x13d43aa40218002) (w 0x8446d40838e72 0x1012010c0250002 0x163a05ec8db0486 0xf8c1d240c5886e)) (q (w 0xabc189828281bf 0x3be05789de81db 0x22078c43b05fd 0x2bc545411f81b6) (w 0x51621d8590827f 0x5462c0849d12d1 0x18b20abc1570335 0x58e25780d7088e))) (q (q (w 0x170a0bdc055138d 0x24120c1c59f0952 0xdb452a41a98bce 0x70e50385928383) (w 0x226a0fdc9a70721 0x82e12680af014e 0x3fa109c55308c9 0x111c4c540ff8aae)) (q (w 0x934409421581b6 0x8544ff80088493 0x98622382bd1452 0x344137c3ff0ef9) (w 0xbd44a14275888a 0x8341de851684fb 0xb1e4548940841b 0x188a0abc55702ad)))) (q (q (q (w 0x126c4d742e580aa 0xdb411542f586e6 0xbf62f480868457 0xc360fc88451055) (w 0x119a09ac5ed0269 0x179c148430f944a 0x35c18e815e8523 0xed61d1848882bf)) (q (w 0xbc42b788790751 0xaf444043bd8486 0xb7c01a42bd8e12 0x197c38440358142) (w 0xfb427d80c28143 0xf0e17887088187 0x170a1eac29b13d1 0x201a1f1c57f0b3e))) (q (q (w 0xacc25b43f98bd6 0x8439e442d8aae 0x10d62ba873c8863 0x101a224c4a70769) (w 0x2744ee445388d6 0x86e10d81d288ab 0x115e2c084a71305 0x6bc24b80c91409)) (q (w 0x10fc1ea44659516 0x1d8c42282ce8913 0x34403f449583f2 0x10dc2c5449b814e) (w 0x1e2c47282668953 0x20da258c2f10b2e 0x195a259c4370596 0x2412a867b07fe))))) (q (q (q (q (w 0x111c10a89611116 0x10403a421581ba 0x10615784ed0982 0x9ba25bc2af0e11) (w 0x1ebc004426f8886 0x145a137c90104de 0x14044a482e502f6 0xa34525817b8486)) (q (w 0x5ea172c3ed0be2 0xfb42f8812b056a 0x12ee24e868e82f7 0xe420c0c3270301) (w 0x4a2193c4fb06da 0x15941634129890e 0xc5c24e886d0b8a 0xc9c0bd85f10b12))) (q (q (w 0x1ab2163c3ed0886 0x10f43624391887a 0x221c53284d2898b 0x13262f881971112) (w 0x4a61cf83a30251 0x1b5c36483910715 0x25e305868b012e 0x25c423843d01f1)) (q (w 0x164204bc6bf0e12 0x25c3a984c50ae6 0x13b443180bb034e 0xd0412e83bb0efa) (w 0xe942b1823f02c2 0x171425d894b0996 0xc5c24e808710da 0xabc15b84c90252)))) (q (q (q (w 0xb940bd8327058e 0xfb42f8812b0886 0x15d42b9873e810f 0x4ae11f825c812f) (w 0x1aea043c0870861 0x21c3a64025804a 0x13cc2b981f6810f 0xb1e010873e82f7)) (q (w 0x10c2172c0670e11 0x21e399808704de 0x251a09fc1b1027d 0x5d61a581750452) (w 0x1f400e804f11fd 0xfbc29e820d0a2e 0x374000873a809f 0x8741d9804f0346))) (q (q (w 0x5fc1a18521039a 0x5d417782ed0cbe 0x216420f889902b6 0xc5c558888100ce) (w 0x5fe12682af0b06 0x173c3ab846b0ed9 0x6c60b0874f01ba 0x16540d8804f0345)) (q (w 0x2164453848b02b6 0xabc2f3888100ce 0xc4c17782d1049a 0x6fc17083a905da) (w 0x197c10f821d0396 0x934157889902fe 0x107c0ba8898809f 0x1d3402783170bce)))))))) (q (q (q (q (q (q (q (w 0x9341578733010e 0xef4483404f8e12 0xabc02785ed05e2 0xf8a027c74d0e12) (w 0x59c2e940678932 0x59e18b827c82b7 0x5020bfc2a50e11 0xf1c0bf41338266)) (q (w 0x13a404f839882ff 0x47c47e409f872e 0x6c406888fc8363 0x72e06b830a8363) (w 0x27e0138031013d 0x73629184ab1041 0x5541e2844d07a5 0x55a10ec49d07a2))) (q (q (w 0x26e2a9819b0136 0x132c2688191090d 0xed20abc3a3073e 0xbbc384421f8b02) (w 0x9f621784a484df 0x1c2209cc4a70271 0xda40e542a58cfa 0x25627d80948397)) (q (w 0xfe2157c5d107a9 0x1702177c3a507d6 0xb4a178c52112ea 0x2b438442d3895e) (w 0xc2e16c85fc815b 0xc4e1d184a708b9 0x8a128c2510e11 0x17a41e240238bda)))) (q (q (q (w 0x98c0f6432786aa 0x6ac384426383d2 0x9a613487088357 0x1c22136c26d0e11) (w 0x1d6c38442898512 0x9ae13587088683 0x1c22170c2e10e11 0x99c38442ed85da)) (q (w 0x29e053870884cf 0x1c22057c0af0e11 0x9642b843918ade 0xaee15d87088767) (w 0x1c2215fc2bf0e11 0xac438441af835e 0xace15987088563 0x1c22126c24d0e11))) (q (q (w 0x964162424f849e 0xb0e12c82c2858b 0x1c220dac2590369 0xbec384426584ca) (w 0xef6200870885f7 0x1c221e2c6610e11 0x4438443d390b2 0xf5644e87088023)) (q (w 0x1c2217cc2f90e11 0x22d43844401904a 0x113612c88c0885f 0x1c2222ec63b0e11) (w 0x2a4384449991e2 0x10e02187088153 0x1c22108c2110e11 0x24a438444a38946))))) (q (q (q (q (w 0x13264408708894b 0x1c221e0c3c10e11 0x1f2438442db85b6 0x133e4b88708899b) (w 0x2d2269c9ff0e11 0x22b438440b584b2 0x1376537870889af 0x1c221c2c3850e11)) (q (w 0x96443e43898712 0xa16142870884b3 0x1c2205cc0b90e11 0x1edc38440d581aa) (w 0x826104870889d3 0x1c220f8c1f10e11 0xb8c384436186c2 0xbae175870885c7))) (q (q (w 0x1c220c3c1870e11 0x2a2c3844217842e 0xee01d870889e3 0x1c2220fc41f0e11) (w 0x3bc38440ed81da 0x926124870881df 0x1c22109c2130e11 0x82c38440ff81fe)) (q (w 0x119623287088417 0x1c22130c2610e11 0x10b438440418082 0x4fe09f8708885b) (w 0x1c220bac1750e11 0x12c4384449b8936 0x13d642d87088963 0xc4a131c2630e11)))) (q (q (q (w 0x1d8c1a74507888a 0x144605d83d2869f 0x2441e4c4710791 0xc505891688e3) (w 0xe7c10e849d03fe 0x110c1e883cf07be 0x7fe13d81550bc2 0x8762d0824f0ad9)) (q (w 0x87a1e7c8a90a51 0x13444a589a7023a 0x12bc52c421f893a 0x4b413f85c887a3) (w 0x10741b5852309fe 0x161420d85670ac6 0x11ec284412d86da 0x66415e427f88ea))) (q (q (w 0x167c25385be86d7 0x37421643df8b02 0x157c136441b88c2 0x33c3ac426d8aa2) (w 0x10b64d6811b1272 0xf341c383830f21 0x173c000842907f6 0x1a6a1c1c02b08d6)) (q (w 0x19940b88009103e 0x24e421680bb019e 0x1244205818f0cda 0x20dc288895082e3) (w 0x173c2ba842907f6 0xe1e015846b0922 0x15d436a81710d7d 0x2441c3840b0896)))))) (q (q (q (q (q (w 0x124423587a30706 0xfec19585cf0612 0x842ba84290056 0x1d0c00084f906fe) (w 0x51a0b8c7190042 0x4ce0fa82f30266 0x3e20a3c5e302cd 0x53413941678d12)) (q (w 0x103a0a6c24b04ee 0x92e24e8355075e 0xf4a00bc01700e1 0x8dc1a54071902a) (w 0x3429c42378bce 0x3dc0c0427390aa 0x1d8c3e140f7856e 0x179c48f41818bce))) (q (q (w 0x4ee2f2813a84ef 0x1182179c9a70995 0xc642da4309888a 0x11fc2f0815504f6) (w 0x13542d189f48633 0xe2428c88c30926 0x55405482110722 0xe0e24e858102ba)) (q (w 0x12742f0841105e5 0x11ec3f442f38886 0x55403981fe870f 0xfe41d2407385e6) (w 0x65403983ed048e 0x17bc0c48443093a 0x3f2039c27101fa 0x146c45743cd8312)))) (q (q (q (w 0x13b41c988db017a 0xf4e03988da817b 0xe4c1e984ed05ed 0x49c2c842f780e6) (w 0xbdc2bb829300e6 0xa6c48c42f7879a 0xfe617b8a8487a7 0xa6e35f829b03ed)) (q (w 0x103e15d81af04cd 0x2f4208c3d30d7d 0x6541fc847b074a 0x1cc1e681270bde) (w 0x13b42bb829a817b 0xbac02f860303da 0x16740c382a50f72 0x35426680b30aca))) (q (q (w 0xaec0cb819f098e 0xe441e185ef0172 0x2f403983cd05ee 0x49c52589188173) (w 0x1cc05c8405079a 0x66402c407381fa 0x16c424685b280b3 0x2f62e8858c8173)) (q (w 0x1dc1b382570249 0xb043ff40778ec6 0x11ac23686da81ab 0x13941bc84e6824b) (w 0xf740bc84be830f 0x1c5c010871482f3 0x6de1b681b684af 0x120a14dc57704bd))))) (q (q (q (q (w 0x12c2160c39f0746 0x1be2175c391094a 0x128c2e142f783de 0x84c136849d0bd2) (w 0x674222811b0026 0x1cf454380af0e86 0x67426980088237 0x9aa136c445150e)) (q (w 0x1d0a1b3c3910786 0x46e39e811b04da 0x160405f83e30769 0x2a141dc859684db) (w 0x9aa1bcc3910786 0x282a1d1c5550ad2 0x6742228119093a 0x2a1c08d80db0e86))) (q (q (w 0x9bc278411b8e7a 0xc5c24c43b5815a 0xf3638c83b981ba 0x31209fc2ed027d) (w 0x15dc37c82990b9e 0x162c2a28452818b 0xf762e786750cba 0x15dc2b980710e35)) (q (w 0xf8e2bb858a80e3 0x1c621fcc29913d1 0x3141e6440581ba 0x6c2062c11b0e7a) (w 0xbac1f2813f021a 0xc8422481210ec6 0xde410082c1074a 0x12942f18a850b32)))) (q (q (q (w 0x1d3c1c883c30b02 0x12d439e8a87018a 0xc844c140c58236 0x80408082c1074a) (w 0x2a741b08a8506f2 0x160454383910412 0x444045811e821b 0x77412785a1059e)) (q (w 0x6ac3b183490f72 0x9bc0c783b5081e 0x1722045ca87015a 0x105c05083451402) (w 0x277c20787630426 0x2409f81af00a2 0x160454380d101b6 0x149c1bd411f850a))) (q (q (w 0x16042e484250a4a 0x12bc34b89088403 0x57c1d242098916 0x824100845f0262) (w 0xcec0368513077e 0xb4417682e10142 0xffc25a83f70e9e 0x98446d8009099e)) (q (w 0x7743b1834880db 0xd6c03682670356 0x444022805100ae 0x11ac2428a87023e) (w 0xa14086874f0116 0x15e25a8261086e 0x160410e84df09a9 0xda036c5a1049e))))))) (q (q (q (q (q (q (w 0x159c2098a2f0446 0x16842c085c900da 0x12bc253812e806f 0x76c0ef803680db) (w 0x14a201bc24f04d2 0x155c212837506ee 0xb3c03685c9006e 0x1ee4118824f0b42)) (q (w 0x140a01bc5810692 0x6ac1de81e50392 0x40a036c763067e 0xdc0508265068a) (w 0x36c022811300da 0x15c05780a70012 0x22c5438261050a 0x15e1ee84bc806f))) (q (q (w 0x107403a848b086e 0x45c04887c50942 0x15dc38c406d950e 0x22e21b88db0b16) (w 0x13c4036c10100d9 0x1d8c19c81ab027e 0x174223849b02c2 0x281c23580370116)) (q (w 0x12d41dc810d0e9e 0x2bc0364101950e 0x111c543849b02c2 0x28042e0406d80ba) (w 0x84c05083470686 0x36c00481af081e 0x174080806d00fe 0x11ac01b808b0936)))) (q (q (q (w 0x2a1c086874f140e 0xde1dc8581096a 0x3540d787c50c81 0x126c223805d0a02) (w 0x26641c9406d950e 0x11ac16880a10412 0xdac1488181017e 0x7c43a78a870356)) (q (w 0x1fe01b806d086e 0x13b427e80710b15 0x1d3c2e7807f01aa 0x1cf401b843703e2) (w 0x2a62038c11b018a 0x4c41bd83110b42 0x43c1ec845712ca 0xffc26782bd0522))) (q (q (w 0x1c4022800901a2 0x2a1c12187cd0b02 0x46c01b806d0bce 0x822036c73d018a) (w 0x354168846b09da 0x103c1b58291017e 0x2bc09f81af00a2 0x7c43a7843700da)) (q (w 0x46c062873d006e 0x1b623686d0806f 0x4c02980ff0985 0x4e0578003022e) (w 0x1c601b840b08c9 0x1fe2a9856504d5 0x1c6409282e70dcd 0x402087430daa))))) (q (q (q (q (w 0x22e205875707f6 0x103c03b89c50011 0x1d446d84c10356 0x63c15e800109da) (w 0x2a1c27883a309d2 0x5c40274077806e 0x61437382e70e32 0x1d3436a83fb057a)) (q (w 0x1d3c01b81250b9e 0xdc20587570e86 0x403884c0818b 0x31429585cd0116) (w 0x1d3c1c2803700ee 0xd2a03bca8706ce 0x3563b181f9112a 0x1d0c38c829904f9))) (q (q (w 0xaf40c780c481ff 0x2a1c274852b094a 0x3fc37c4101870a 0x169404540ff8356) (w 0x40407f80d50b96 0x93c01b8385049a 0x13a403f84f100ee 0x8d400b4103950e)) (q (w 0x4541a481410ec2 0x5e1a685bb003a 0x17243b182050265 0xdc205818f002e) (w 0xe14543807f09d2 0x1dc128824f09e2 0x404258874f0206 0x5e54380770ab2)))) (q (q (q (w 0xdc00ec7db0001 0x4041c280710df2 0x40a00bc01700e3 0x178c1a4874f031e) (w 0x13a40fc80d50432 0x1dc1278a8700fe 0x1d3a00bc071002e 0x5c038c2eb01fe)) (q (w 0xe1454384e9006e 0x5e03b824d09e2 0x93400b80710ec5 0x13a401b838500ee) (w 0xda00bc4f1150e 0xd8c46d40718042 0xf0c01b800109da 0xd0c050801705da))) (q (q (w 0xfca03bc017050a 0x148442b853f12f2 0x13b4206836b0752 0x1dc00087630142) (w 0x5c17082ed006e 0x1d4000407780e2 0xb8417680370216 0x1fc1f886f880ff)) (q (w 0x28203fc0370e9a 0x13b41e180ff86c6 0x1fc00083a905da 0x5c170803700ee) (w 0xdc2f3808a80ef 0x1c400b83c304de 0x281203fc0770b96 0x1dc1a3895f01de)))))) (q (q (q (q (q (w 0x22e03f80c9002e 0x42400481af03dd 0x2a1c0458403019a 0x32400b8077068a) (w 0xdc205807f092e 0x179c3ed401780e2 0x400b86f900ee 0x2c0624017806e)) (q (w 0x1c400b80ad006e 0xdc277800080e3 0x19d40bc407180e2 0x98c0e4874a80ef) (w 0x11403880170486 0x13e400486f911b6 0x5c05380af06fe 0x1dc353407f89da))) (q (q (w 0x11b443082410cba 0x72436a874312d6 0xfec00b80ad0122 0xac2e6842b0042) (w 0x1d2c01b83f10df2 0x29c05780090e9a 0x1de2768071002e 0xb9c37481850579)) (q (w 0x1b5c38d846b0b9e 0x1c400b80ad0e8a 0x13c21583fb0056 0x1c601b80210a56) (w 0x163a045c1c901c9 0x15d401585cf1146 0x22c3a186f90856 0xdc010852b009e)))) (q (q (q (w 0x1c603f807700e2 0xa64022c0450df1 0x614069858f0232 0x1c4c2e782e70dc6) (w 0x112c24f873100da 0x102c54380f500e2 0xac1fd8017015a 0x14ac027842b0aea)) (q (w 0xdc010807f00ee 0x5c05380af0012 0x4da00bc0370002 0x1e201bc611029a) (w 0x8f403d80810796 0x12e025819903e6 0x1894315862f006d 0x1b60f586f8806f))) (q (q (w 0x4f2038c3af0a79 0x1de2bf890f06da 0xe9203dc2b70c3d 0x37426e407f8fca) (w 0x22e11f820e8103 0xc9a053c5e7069d 0x2641e440af888a 0x1b940b586bc8133)) (q (w 0x4e43d640c582fa 0x91c3fc85df11f6 0xe1a064c3910086 0x166418340cd8bd6) (w 0x3962f2897281a7 0x1afa077c5010df1 0x111c0e54101802e 0x4262c084488207))))) (q (q (q (q (w 0xc4a085c57f0399 0x12ac096410d8b02 0x446221821e821f 0x8da089c4450495) (w 0xc6c13b41158636 0x3b612680ec8237 0x12ea08fc2b30415 0x1604283412d8bca)) (q (w 0x4ce2c082d28263 0x2b32025c0030095 0x10e422a4137853e 0x4f6155817a8273) (w 0x61a04dc5510135 0x1d8c136413f8afe 0x5362ef82728283 0x70a0afc5e10705))) (q (q (w 0x8e437c4171887e 0x5f611d86f882f3 0x1be20c0c1ad0df1 0x90c37c41858356) (w 0x66627e86f8830f 0x1be20d5c4ff0df1 0xaec37c41ad856a 0x72612286f88387)) (q (w 0x1be20e5c2330df1 0x17437c405b80b6 0x14602886f880bb 0x1be2026c04d0df1) (w 0x6bc37c40498092 0x73615c86f8835f 0x1be20edc2b10df1 0x78437c41dd83c6)))) (q (q (q (w 0x6fe0df86f883bf 0x1be20e3c1c70df1 0x71437c405580aa 0x78615f86f8838b) (w 0x1be20f1c1e70df1 0x7b437c41e583ca 0x7a60f486f883cf 0x7420e7c1d5039d)) (q (w 0x7540da41d183aa 0x7ae0ea82c4836b 0x15a0eac1d50585 0x61c0f340578b9e) (w 0x7be0e384e683db 0xe5a0f8c1c50011 0x3da100c05d01de 0x231414140f7862e))) (q (q (w 0x161c0f742058b06 0x7b60d681ec83df 0x8260e6805d00d9 0x1b2105c22b0515) (w 0x8ac3fc82790302 0x73451d420f80aa 0x13844d742138b12 0x8662c385f30b92)) (q (w 0x138c27581cf0331 0x73e4ab85190ac2 0x7e210ec1c30695 0x1a4a10fc17d0396) (w 0x3bc1cc4223838a 0x177c00a422b80ba 0x71c0d68898802b 0x71407482808463))))))))) (q (q (q (q (q (q (q (q (w 0x8d621d86d08467 0x20d211bc43b0e41 0xc8c0e84239856e 0x19ec12a80e30f9e) (w 0x14c02e80470012 0x1fa023c0dd022e 0x84a029c10f124a 0xedc03e407f838e)) (q (w 0x7240f3839b005e 0xbe1f4839f01de 0x88a087c1c905ed 0xffc3e241c98f8a) (w 0xbdc1d3806c8447 0xa1c25c81e68477 0x6fc0fc423d8502 0x1dbc3fc82530502))) (q (q (w 0x90e0be82f68483 0x9160e3819903cd 0x29fa025c0690095 0x2c2034c0cf04aa) (w 0x92e0cc8519038e 0x1b2051c5830145 0x93e0e28049047a 0x36141800d03c5)) (q (w 0xe52026c04d021d 0x632087c39b082a 0x16041ed42518b02 0x107c0ba828284c3) (w 0x98e18b84b7049a 0x28c211803103a1 0x4540c383a9047e 0x3b2051c3170696)))) (q (q (q (w 0x3b617680a1037e 0x16bc20083af05e1 0xe442cc850b01a6 0xe2426a856c84cb) (w 0x9941d283fd094e 0xe9429083de84d3 0x91c2c082650802 0x9b6150838a84d7)) (q (w 0xdec22880d10245 0x6b4051410d821a 0x26c1f084508147 0x16041a583530b7a) (w 0x1f40d180a68137 0xcdc0ef81dd0116 0x146407784db0136 0x26e0c3853d0a82))) (q (q (w 0x26ec21b826d0e95 0xde40da808b0ec6 0x26c28585b50776 0x34c2da83af0776) (w 0x241ff850b13ce 0x166408d807904a2 0x91c39388eb0b02 0x1843b486c0814f)) (q (w 0x58438c82a10aee 0x7ac04783530176 0xfbc02c8437016a 0x6d449f808b00de) (w 0xe340914059847e 0x204438c406188ae 0x18405d80d104b2 0xfbc037808b034e))))) (q (q (q (q (w 0x43402c80ef0a82 0x143423c84590f82 0xc0c1e08023047e 0x48423780bf1536) (w 0x1e405383a5094e 0x1c9c475811b04a2 0x16042cc800907fe 0x1540874059848e)) (q (w 0xeec04d406181de 0x165c2da8557075e 0x1be285825113ce 0x182047c4371395) (w 0x24fc1c982ad06b2 0x91c25383a5011e 0x2fc0c081e880c3 0xe4c393818700aa))) (q (q (w 0x86c04784ed127e 0x1ba030c0610242 0x16042cc811b00f2 0x18402c406f848e) (w 0x1d0c2ed800b0e7a 0x48a030c7190b96 0xff423380dd06f6 0x129c549408f894e)) (q (w 0x238c282409b84e2 0x15040d1802d0832 0xeec1d481350516 0x1f0416b81d1075e) (w 0x3dc037812f0b6a 0x46c1288a91062e 0x142c00a872711d6 0x1664030809b074a)))) (q (q (q (w 0x16400282470b02 0x1d0c2ed800b0e7a 0x2fc1c440058b96 0x9941d284a7095a) (w 0x1410883910086 0x1cf4123858109aa 0x16d2002c5cb0016 0x1c9c128822900e2)) (q (w 0x14641ef83a50a16 0x1cf41238005005b 0x172c3a185db0016 0xb6123802c800b) (w 0x16f402cc9cb1525 0x13b40ef843706ae 0x8fc0da853d0a82 0xebc1dd84950116))) (q (q (w 0x279c2da87c1025e 0x23ac1d0850b04ca 0x9442c085990236 0x111c1c9805880c3) (w 0xa4c0b486090d7e 0x1b9c5498a330daa 0x109c18188eb005a 0x4841e0858112f6)) (q (w 0x2fc011847908c6 0x91c03083a5094e 0x1cf40028003000e 0x172c3a185db0016) (w 0x163a185db0e4e 0x1d3a011c1850ec5 0x163a185cf000a 0xe94091802705d1)))))) (q (q (q (q (q (w 0x14b400380030f8a 0x141442b40038a5e 0xc5c0d68232800f 0x3bc0e281ec804f) (w 0x6fc102402d8092 0x113408a40598a42 0x1be083824080c3 0x1d0c00285d70e99)) (q (w 0x1c62ec874c800b 0xca40d982c90171 0x26e21e89a88117 0x1d2c14f85730289) (w 0x55429082170726 0x27dc4aa859912ae 0x14123849d0b96 0x2554399800b0e7a))) (q (q (w 0x172c24e824713ee 0x1c4005873d000a 0x29e08f841a80e3 0x127439380731525) (w 0x14005873d00e2 0x230c1d889908017 0xc240ca84cb074a 0x9ec22281890f52)) (q (w 0x42c4fb84930aae 0x22a038c49d0b02 0x8842cc80af1362 0x12740cd815513ee) (w 0x9fc221816502b2 0x1ce088827b05e6 0x1c9c2e8800b0e9d 0x12740a889808117)))) (q (q (q (w 0x41411d40b58b02 0xd64243808f1306 0xdbc3e28987122a 0x1274077822b00ba) (w 0x9d41f684430b02 0x147c0a5408f8322 0x11f423b83a50a12 0x20fc03140b992aa)) (q (w 0x34e28c816f00c7 0x3de08481130749 0x1d32082c4310009 0x41e005874f0b9a) (w 0x4263a9813d0d89 0x12a085c19f09e9 0xfd40338141063a 0xd5408981b1074a))) (q (q (w 0x12e24e80af088a 0x1c62033c0af01ed 0x2d421380f79396 0x12742c085c30ac6) (w 0x14083813b0b96 0x2d61c980050862 0x2be05781310749 0x2bc07bc12701ed)) (q (w 0x22c05a8763016e 0x3da057c005020e 0x1d8c05b80af0226 0x14083808b016a) (w 0x9b438d40af820a 0x4ec46485c2816b 0x1ab205bc581093a 0x1b141d4803510f6))))) (q (q (q (q (w 0x22c00580050b96 0x253c050821c806b 0x794008805e81ef 0x21ec13380b303a6) (w 0xc6c0c282ed0216 0x5c00285cb0ec6 0x22c0e18107030e 0x172c0c380f7015e)) (q (w 0x127404580af020e 0xe2c38d4011800a 0x2bc00b81270052 0x246400280110116) (w 0x22c0578017024e 0x4439a80050052 0x37a008c0050862 0x6640c381a910ae))) (q (q (w 0x10c202fc5190072 0x41c008848f093a 0x1a62057c0050116 0x15fc0e784eb0062) (w 0x255c2b085190eea 0x143c29e4031893a 0xc41b983a507d6 0xc6c11f81050063)) (q (w 0x22c2e580af0ec6 0x4428c80050072 0x25b40c34011820e 0xd541a88097146e) (w 0x21c2e582b7033a 0x4ec1d283eb0a56 0x22c00882fd062e 0x1642057c107000a)))) (q (q (q (w 0xa8c04e81670a8e 0x9c1c780bb0d7e 0x2bc09385cb093a 0x4408383170726) (w 0x584168808b000a 0x6b41a583510862 0x1400883170b96 0x141423940af8116)) (q (w 0xe941f5812d0a1e 0x10c417e83170276 0x140458011015e 0x4b421840af820e) (w 0x22c00880af047e 0x1a057c005020e 0x3b405083a90a42 0x2bc2c1826305c2))) (q (q (w 0xc5c09d83a50b96 0x14045801105fa 0x10cc2c84007820e 0x13e424e873d0aea) (w 0x1c02f848f0052 0x172c0088087062e 0x41c295808b000a 0x172c0888430800f)) (q (w 0x95a008c005000e 0xf3a050c2c70196 0x21b42e2836d0aca 0x127418b8331035a) (w 0xcf40f140af8b02 0x81c00180b703a6 0x30c24e80bf0256 0x14fc290897f1292))))))) (q (q (q (q (q (q (w 0x2ce07783ed030e 0x41c29580870862 0x44003837f0b96 0x2d205bc0050116) (w 0x440ce86b5087a 0x14ac04380c3016e 0x1c1bf8005020e 0x6ec01b40b58116)) (q (w 0x1b0401a825905be 0xa40cb86af0d5a 0xdfc295808703d6 0x6740848577000e) (w 0x584002808b0316 0x7da01ac00b0022 0x3aa01bc4ed0aee 0xecc26a856d011a))) (q (q (w 0x121c2cf83fd0882 0x4ac41f89490006 0x118c05a8035006e 0x4a407281f5047e) (w 0x12742c08443017e 0xfb4014818b0b96 0x21c0f580610186 0x674003837f0a56)) (q (w 0x140088197016e 0xe083800b0116 0xc39e80a10049 0x41c29580c3010e) (w 0x674003837f096a 0x2dc002808b0022 0x1ad40bd871a8007 0x22c00181008017)))) (q (q (q (w 0x1dc1e9800a8023 0x14ac0438443093a 0xa4003837f020e 0xc00b80b7000a) (w 0x1dc49f80110116 0x1c0838443093a 0x4421e80b7000a 0x22001c0050862)) (q (w 0x162a002c04500a2 0x10dc3a140078006 0x8f40c081f08017 0x962b9858a8023) (w 0xf1201ac00b0006 0x15cc3a54037830a 0x1461518592808b 0x164a030c2a30d7d))) (q (q (w 0x236030808b8006 0x76c0e280e90491 0x76c17d80368143 0x439e40378722) (w 0x2de0008714816b 0x1ca2061c0930b25 0xc4f440cb804a 0x61417140df8526)) (q (w 0x177c108826881cb 0x16042cc82470722 0x114001892c81d7 0x27a2022c3930e66) (w 0x2c00180ed852e 0x4160ed82da81ef 0x2932083c0fd0e9d 0x15cc2c64109839a))))) (q (q (q (q (w 0xa7c001858c8217 0xc6414a86ac821b 0x23e428683030d5e 0x43e09686c504f6) (w 0x91c28689f70b69 0xb34402411b8bca 0x46c29083a503f2 0x9ec0aa8247019a)) (q (w 0x46e0af871e819b 0x124a090c2970b19 0x5e449a412393ee 0x240028a468257) (w 0xcdc013806901ba 0x2c06f412f831e 0x90400882f68263 0x9bc09583528023))) (q (q (w 0x4ae0e185e9032e 0x32a09ac00307c5 0x72400440cb8006 0x73402380a50156) (w 0x206c06540a5888e 0x16e43e740ab8006 0xf9c12e80190a76 0x6c0be850905ee)) (q (w 0x11c120845700ea 0x1c640e680dd049e 0x1742c080ab09da 0xc3ea8045088e) (w 0x1a3a046c08d0033 0xe942da84a70a1a 0x31c2ef82470902 0x186416a4015802a)))) (q (q (q (w 0x101c2048469001e 0x2ae00187f2801f 0x31e3a980150dad 0x2ac2a3857312b2) (w 0x15cc41980c68197 0x18ac3fd825f0a8a 0x15cc3f940c78006 0xf1c06380ca827b)) (q (w 0x1c6403080750d7e 0x4f439240c78e4e 0xc04680c70e8a 0x2c00187d50032) (w 0x1ce2f08072811b 0x23a063c29f0115 0x1344115836904fe 0x1d41f685e512aa))) (q (q (w 0x234221849d018e 0x91c4fb40cb808a 0x17944aa874f027b 0xa7435f4141893a) (w 0x255423180030282 0x31c03a849d0bca 0x31e022808d0196 0x15cc00c80610b1d)) (q (w 0x6600180c70e52 0xa7c001810b0ea5 0x15cc05e406180e6 0x1f3a063c29f0e36) (w 0x151c0b080910c4e 0x43408480470ad6 0xc0e680dd0612 0x17414f8443093a)))))) (q (q (q (q (q (w 0x32c34380c68197 0x1d4001806105b2 0x23a030c43d0d7e 0x110c1f684d102ae) (w 0x12742f28955027a 0x23403086bf011f 0x1c9c00c843d008a 0x18603a80b48033)) (q (w 0x6404b87570155 0x6639380190862 0xa0c15281bf0801 0xdc3b787f91202) (w 0xe442c0824d03b6 0x23616e8098806f 0x1b5a04cc00b000d 0x29402388cb08e2))) (q (q (w 0x30c3a98003088e 0x15cc38d81db006e 0x6402280030132 0x6bc00440998016) (w 0x78406d80d10476 0x11c08f801a814b 0x76c2c0805d088e 0x2ae0c282428037)) (q (w 0x88a04cc0990e4d 0x35c1e8877f0026 0x4e22385810206 0x26604c800b0269) (w 0x111c0f080a50231 0x26405a40c780ba 0x1cc01b81fe8133 0x29c4d84037808a)))) (q (q (q (w 0x160435f871900e7 0x1ca053c443093a 0x1c64039c49d0b02 0x29c00181208197) (w 0x29e00c8099008a 0x15dc38d80730d81 0x110c00c80a70ae6 0x23204cc0450132)) (q (w 0x164a046c43d0006 0x26421e80030552 0x3ac01b40998e4e 0x179405c40a78032) (w 0x13400440b9893a 0x76c50c81a1030a 0x12740508105025a 0x23604686d4809b))) (q (q (w 0x1d404cc0990169 0x2b4052811681a3 0x17422381e10036 0x11404c84ed0d7e) (w 0x142411540ad8032 0x115c0d283ef005e 0x4c00d80c7014a 0x1afc02e844703c2)) (q (w 0x34404c84ed015a 0x163a009c019008a 0x1d2c15480030ae6 0x4e39380130016) (w 0x1d3c38c843d055d 0x2e4088804d0d7e 0x6403a808f0bca 0x114221809909da))))) (q (q (q (q (w 0x4e3938013014e 0x6e00180ed0e31 0x394217402f8016 0x1360ed858309ae) (w 0x6bc17181cb05ed 0x13406c80cf0012 0x163a026c1db00ba 0xbc026808f8126)) (q (w 0x13b400c80450006 0x2c00980970132 0xfec0de402f81a2 0x2ac12080bb0e7a) (w 0xc02e83d50dce 0x23c0ed809709da 0x3f400d8743024a 0x11400180d1005e))) (q (q (w 0x4c04b80990032 0x4c21887270016 0x1d2c03a80348027 0x84033873c8033) (w 0x6600980190bd2 0x26a00dc4ed0169 0xbe38d86b50ae6 0xbc01ac5770b19)) (q (w 0xc00c815300ea 0x15142a684d88033 0x15c33c86730ea6 0x1d0c0018125097a) (w 0x244294835f13b6 0x6fc21081610916 0xc3c02389650372 0x289403d80dd042a)))) (q (q (q (w 0x160c022812f088e 0x2c00981ad062e 0x1b042b984a8805f 0x1d400180510006) (w 0x2c03a802f0e86 0xda4057402f8032 0x11401785e90662 0x1d405a80190026)) (q (w 0x15cc2bb871a8033 0x4042448718805f 0x1d0c00180130032 0xc012874a808f) (w 0x6400580470082 0x10f435f40258026 0xbc03a858b0083 0x4ac01b8129015e))) (q (q (w 0x11400180250bd2 0x1840098019002e 0x9609887188033 0xbdc0f1804903a5) (w 0xde0c380ef022a 0x4cc0c1825d0749 0x16042f3897f063a 0x1a406e8010808f)) (q (w 0x1afc0d6858300ba 0x802008c18701de 0xbdc48a820300de 0xb4077805d00d2) (w 0x61c2f3831706a2 0x441be86bf035a 0x11401680ef12fe 0x61c2f385830146)))))))) (q (q (q (q (q (q (q (w 0x4600980250032 0x16c03e820d0a81 0x11c03c81a307de 0x179c077818712fe) (w 0x11c04b825e808f 0x634438801101ea 0xb4051805906a2 0x942c18317035a)) (q (w 0x61c02280030016 0x4600980190bce 0x10c404380b30221 0x14ac022837f0022) (w 0x4600980190bce 0x61c10e8023006d 0x14ac02781c30bce 0x179c07f402386fe))) (q (q (w 0x61c01182ed0786 0x4c00c801101de 0xa3c05b4011808a 0x6646d80b48027) (w 0xa7c00188db0b25 0xb61e381068047 0x1cca01bc5e100e1 0x8e39380230876)) (q (w 0x6ac02e844700a5 0x1f5438c404586da 0x1362bf820a808f 0x1a2c32e800f1095) (w 0x1d0c30585470a8a 0x13405d80f90b1e 0x39c06286bf013a 0x940e381ef0ad2)))) (q (q (q (w 0x6ac1bf8003053e 0x1c9c022836d0016 0x1fca007c0110046 0x3c00580031406) (w 0x7f43fc844e804b 0x1740e6820903ce 0x1afc026c1c70356 0x960088023004a)) (q (w 0x3c012802d0e85 0x27c004400f8e4e 0x6dc0b281fb07fe 0x96221811d06da) (w 0x4401181ab0e7a 0x84a007c00f0042 0xc02381c70ee2 0x2c00881990a32))) (q (q (w 0x1eb2011c00f0d7e 0x15fc2ef835d029a 0x15543a7802d8a32 0x15fc38c81c709ca) (w 0xc14d81990a32 0xf1c3a140478016 0x440078023008e 0x87c12240238e4e)) (q (w 0x266c067831f000a 0x71c3b881cd0162 0x1c644e185190332 0x44001846b0616) (w 0x37c14f81070016 0x8c005800f0e86 0x89453d40058e4e 0x12744ab856101a6))))) (q (q (q (q (w 0x10c4011c0390bca 0x440078199000a 0x1940a380d4800b 0x1b12007c57f0bc6) (w 0x94c007808300a2 0x8c403d803d0aca 0x1c6418b81ad038e 0x2c00280110006)) (q (w 0x1afc1518170801f 0x78a023c5a509da 0x149418681790302 0x15a400480470ee2) (w 0x38c03d803d01f6 0x6b40e38231004e 0x140088719062e 0xa8c1eb400f801e))) (q (q (w 0xc5c0e3807b0d7a 0x3c3a387310e2e 0x1f5400280110006 0x7ba007c00b0006) (w 0x1c64013c2310ad2 0x1400781ab06da 0x2c00187d50022 0x9c019813e801f)) (q (w 0x6b40e383170502 0x4c00d82310ad2 0x79a009c0050022 0x24186805502f2) (w 0x9543b883710a4a 0x9c01e80fb0ad2 0xc5c0d681c70462 0x4400981ab0e32)))) (q (q (q (w 0x2c06f800f000a 0x6641968718801f 0x1f540028011001e 0x12a007c0030016) (w 0x4e2f4805f008a 0x1c64118856510d9 0x44002800f0862 0x960d580248037)) (q (w 0x49c00187d50035 0x3c2188013004a 0x1fa002c011000a 0x4e38c800f849a) (w 0x236c00180c30e4d 0x2c00280110026 0x266c10780088027 0x76c0e380e30142))) (q (q (w 0x4c0d58719049a 0xf12009c0050022 0x242aa81af001a 0x71c07180a109ca) (w 0x66438c824d03b6 0x442bf80130a32 0xc0604013800a 0x4c07b87268037)) (q (w 0x212013c1070027 0x3403682670092 0x266c3fc8325030a 0x76c0e3804d050e) (w 0x360d5857f049a 0x280c38c801b0e4d 0x140088019001a 0x1b9a006c0130016)))))) (q (q (q (q (q (w 0x92c1ea80bb037a 0xc2ba83fb0e32 0x14235873d03c2 0x21417c40198022) (w 0x1fe419280330aaa 0x92c4cd899f09ca 0x1c6412681db038e 0x1464002857f0032)) (q (w 0x4c00580110332 0x1c9c07b8027001a 0x934118400d8e86 0x15dc0a186be8027) (w 0x5c00580030e32 0x44002800d0026 0xe440798122801b 0x1d3c24e857f0bc2))) (q (q (w 0x660088005001a 0x1afc144808d0e4d 0x3c4cd80090ff2 0x76c0e380e30142) (w 0x9446d8719049a 0x64008800d000a 0x9446d80068013 0xa5c05e40078aee)) (q (w 0x236c003843b0e42 0x9400c80090aee 0x8439e800d0022 0x8c39e4007801a) (w 0x4400381990013 0x1c62003c00d0042 0x9446d81270822 0x4c2f4843100be)))) (q (q (q (w 0x140068007002e 0x13dc2c940058022 0xa84006c003000f 0x461f8873c801f) (w 0xc0854013800a 0x1d2c00284f70542 0x15cc279858c8033 0xa8400180190ea2)) (q (w 0x2c0074019800a 0x12a00dc74d000a 0x962f4819d0222 0xdb439c843b1345) (w 0xd438f40279362 0xa84001872d004e 0x8641d6402789ee 0xf6150808a8067))) (q (q (w 0xe94035815b0469 0x26c406e836d08ae 0x8bc007871905ea 0x9c0a484450542) (w 0x1ac3674045800a 0x115c11b83a505fe 0xbd44d880dd06da 0xa8400180450e22)) (q (w 0x140138149088a 0x11e2bb89c8808b 0x141508027008a 0x7541b286de804f) (w 0x1ac07886c6808b 0xe9401983250dc6 0xdb422b85630ad6 0xbd44d880dd0612))))) (q (q (q (q (w 0xce222849d0006 0x1d3c01980470089 0x11140d88025004e 0x127400c82a1006e) (w 0x164a00cc0050036 0x104007401b898a 0x3e3a68019000a 0x743a040138026)) (q (w 0x1400780130033 0x5c4588004801f 0x1c0024013801e 0x1e00180130016) (w 0x1afc205803b0e85 0x1e0028007001e 0x4e00182a70b25 0x3c00384450195))) (q (q (w 0xa40018034801f 0xc01a800e803b 0x14003802909ee 0x104014800c801f) (w 0x1d340078007000a 0x362228072800f 0x42007c4f30039 0x1c00c8005000e)) (q (w 0xc2c74007800a 0x1d0a008c005054e 0x14153800b060a 0x1d244dd87448033) (w 0x460058010803b 0x9600282a70609 0x1c49f89bb0e9d 0x740128027800a)))) (q (q (q (w 0xc0c00380110ae6 0x5438c40118016 0x12cc3a780070daa 0xa84001802b0e7a) (w 0xf4002401d800a 0x9c019c00b004b 0x10c04040378606 0x1cf401d874f0d7e)) (q (w 0x10600280070056 0x1043a4826b0191 0x242c015873d08ba 0xdc020c0070a56) (w 0x116c19a40118022 0xc0b9846b026e 0x275c39e403785b2 0x243c2b383148087))) (q (q (w 0x24fc022c6710d7e 0x12023c005000e 0x5fc02340138026 0x1420580190e32) (w 0xa9c02140478022 0x11e3a18047000a 0x1b5c2f3818f0471 0x1c9a024c7290d82)) (q (w 0x53c33c404b865a 0xb2c0b6846b0602 0x13cc0258049013a 0xbfc38c803d09da) (w 0x1c00280030542 0x22cc00b86b4807b 0x5841688908802f 0xb9426481750916))))))) (q (q (q (w 0x37407486b70bce 0x5c12683410506 0x1c002828d0556 0xc00bc5930b02) (w 0x1ca2028c46b009b 0x13e438c804f0096 0x144029c4ed09e6 0x1c2958005007a)) (q (w 0xeac366403d8606 0x160438886df1226 0x1ca413086d680a3 0x13b4279804b0dd2) (w 0xa8417f80510066 0xf400380050006 0xce0058011008e 0x1401980530099))) (w 0x2c18180070a56 0x46008846b008e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,852055),(1,129),(2,40),(3,240),(4,1085495069049102422),(5,1835097),(6,1013428125940523060),(7,123701970788393),(8,1008924520541052982),(9,6980042817),(10,1139543211305787549),(11,292674407313364916043369179853181986193460),(12,15033237569),(13,9297843630670040858680),(14,4575229431124494557215),(15,9445872500154973249752),(16,1843287),(17,1085495069049102551),(18,6980042805),(19,12751700073),(20,15099961385),(21,1015895),(22,9335151512112833814711),(23,15436529783),(24,348489191548199489154535333897286492471469),(26,70375723958327),(27,309514329519390445220810588191),(28,132506655138011),(29,436896446344929305),(31,693275741697817789794676277265),(32,1008874490547322932),(33,117654254264376),(34,72846303995917993834258456),(35,123149664903222),(36,72846266958270125366804504),(37,1085495069048758336),(39,869295340913229876),(49,633901169101698146527235145905),(59,8892371097102214422729),(68,792320313167227027617246076945),(69,6980042808),(74,1085494518890438832),(75,15436791927),(84,1139543211775549492),(92,1085491219684466845),(95,1085489570416959660),(102,1139543211977138364),(112,1153060607257723039),(135,3568447301355510039972035933825525777967783960),(137,1013428127417245849),(141,596755108945871358279897497652),(156,38690238350568713940803609),(157,132506252337342),(174,1139545961830031567),(177,1040449724912754841),(187,1085491219684073617),(201,77380144655278989489971345),(224,70126220901798828529885329),(299,117659958771766),(301,2596457951152867128736492856688676),(317,139103322169534),(355,126458938441830),(375,76473450434700799884591310),(383,4722929481205336678429),(388,8302034750498168823961),(389,316950432383517569603537903636),(448,63144577098891862167748125993671761970),(462,12953575478),(497,70375724220471),(508,70374650208297),(514,118207768879158),(536,1843414),(538,1753207),(553,12544348973408136609812),(601,38689205319387588099039261),(738,140753462083774),(824,13422633001),(837,3416373),(949,3416445),(958,1013428677844287638),(1020,12819292332),(1055,9445818464106941382829),(1062,2793753),(1149,1139543211775811774),(1157,141295566585920),(1159,1085494518957662409),(1160,1135012121739755550),(1161,1004420926617862174),(1183,15435898921),(1196,11363487114170745634845),(1249,10200981525),(1268,70374650216503),(1307,14362935385),(1356,1153058959735447742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x163a019c04f0e4d 0xf62ba80030542 0x13e401e80330e31 0x14008873d0002) (w 0x11c00580070a56 0xa642c740118e86 0x15dc0058003000a 0x1d3a008c0110067)) (q (w 0xa4045403d84f6 0x1360088047800a 0x10f43be84050d7d 0x170c2b1804d084e) (w 0x442f2849d0b02 0x1b02026c303000e 0x42028c71b0612 0x13ec03140538862))) (q (q (w 0x179428c8a99012a 0x134029405587da 0xe940898726809b 0x12742c085c30b3e) (w 0x1d2a029c13b0bca 0x171428c8005001e 0x1794010873d093a 0xc0c008804d000e)) (q (w 0x8e011893e801f 0x1362768007000a 0x13416380550e5d 0x1c00284f309f2) (w 0xc0c0088021001e 0x28dc02a8096801f 0x1c00185930b1a 0x244a008c0050052)))) (q (q (q (w 0x122c0208717003a 0x76003874f11f6 0x1d0c36a84b30dcd 0x384245801d002a) (w 0x104150874f11f6 0x14ac00280031216 0x9400b4015800e 0x2c001874308d6)) (q (w 0xc1f18019002a 0x244438f40158016 0x661ce8726802f 0x4e00a800b0026) (w 0x1cf4001800b07c6 0x5dc08740158002 0x5c044816b0d56 0xcbc16880cd0e3e))) (q (q (w 0xbba00bc0290666 0x16042f2815d003e 0x2e436d401d893a 0x151c4ac801d0e72) (w 0x164c2c684270876 0xf400b863f0d16 0xa400780070006 0x6a00bc005002a)) (q (w 0x5c08d800d0152 0xa40038003093a 0x1cf41958005002a 0x150c1c040178002) (w 0x1dac2c9858d0a8e 0xb64197863f0d16 0x1464028401b8006 0x17942e185c50ac6))))) (q (q (q (q (w 0x1c4a00ec49d0b02 0x1afa00fc02f00ee 0x10f421d801f001a 0x12742c9858d084e) (w 0x5c00d80070006 0x3c00280150052 0x146427d883e801b 0x28dc04b87f907da)) (q (w 0x95c2c9858d0022 0x179425a8003001a 0x1400a8029000e 0x1400a8029006a) (w 0x11c00a400d8006 0x10f402986be801f 0x1c006873d001e 0x62008c0150002))) (q (q (w 0x1ca2006c011001a 0x462b9802f062e 0x5401480350019 0x24fc006c0050006) (w 0x58c3734017800a 0xdc18586711386 0x6623582a70006 0x1d3c48785550059)) (q (w 0x1427680070ce2 0x6401d80448037 0x1c6400b87430036 0x1400680070816) (w 0x10d42c740198016 0x1415380190006 0x213422940198016 0x163c3548545007e)))) (q (q (q (w 0x27409c82d10326 0xa8417f86d70092 0x179c18b804f004e 0x1d0c38c804b0e52) (w 0x13b4003852b0006 0x2c00284f909e6 0x960258718803f 0xfe40068019003d)) (q (w 0x6600280030016 0x640108009002d 0x26003800d09da 0x24fc00080130e79) (w 0x1c62000c033000a 0xac4f4873d0036 0x764000800b0006 0x360028009002a))) (q (q (w 0x702009c2d904b5 0x19c435386bf07de 0x151c2a180130076 0x102c00f822d0b1e) (w 0x400580070006 0x540eb81d909da 0x3423580050012 0x540ec8042801b)) (q (w 0x9400680050012 0x542768001000e 0x764005800313d2 0x1d0c0028009002a) (w 0x2e27680228003 0x179428c80390061 0x5dc35f400d83e6 0x4007843d0d4e)))))) (q (q (w 0x24002822d000e 0x1c00080050016 0x72005c0010862 0xc2c685730022) (w 0x2c39e80050052 0x10f40008021000e 0xa40018035001e 0x2fa001c001000a)) (q (w 0x14642e28317001a 0x89c39385e5093a 0x1c005873d0012 0xa000c0010042) (w 0x28001127e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h50 h63 h106 h114 h124 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have u60 := (R (R (R Z4145 u50 50) u114 114) u124 124)
  have u127 := (R (R (R Z4147 u50 50) u63 63) u114 114)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have good : Claims4 f s2076022 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1106 85),(R u121 Z2109 121),Z3331⟩,⟨Z405,Z1388,Z2375,Z3854⟩,⟨Z592,Z1551,Z2692,Z4034⟩,⟨Z806,Z1822,(R u127 (R u121 Z3037 121) 127),Z806⟩⟩,⟨⟨Z88,(R u85 Z1170 85),Z2220,Z3522⟩,⟨(R u42 Z478 42),(R u60 Z1409 60),(R u127 Z2416 127),Z3903⟩,⟨Z645,(R u127 Z1595 127),(R u127 Z2841 127),Z4067⟩,⟨Z824,(R u101 Z1891 101),(R u127 (R u121 Z3144 121) 127),Z824⟩⟩,⟨⟨Z159,Z1225,(R u60 Z2243 60),Z3619⟩,⟨Z518,Z1437,Z2465,Z3933⟩,⟨Z718,Z1644,Z2911,Z4129⟩,⟨Z968,(R u37 Z1960 37),(R u127 Z3259 127),Z968⟩⟩,⟨⟨Z258,(R Z1314 u58 58),Z2325,Z3713⟩,⟨Z551,Z1527,Z2639,Z3966⟩,⟨Z777,Z1770,(R u121 Z2939 121),Z777⟩,⟨Z1030,Z2043,(R u127 Z3293 127),Z1030⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1110 85),(R (R u42 Z2141 42) u58 58),Z3432⟩,⟨(R u65 Z440 65),Z1392,(R Z2381 u106 106),Z3874⟩,⟨Z600,Z1561,(R (R Z2776 u50 50) u53 53),(R (R Z4042 u50 50) u114 114)⟩,⟨Z812,Z1834,(R u121 Z3041 121),Z812⟩⟩,⟨⟨(R u65 Z117 65),Z1187,(R u42 Z2225 42),Z3566⟩,⟨Z491,(R u60 Z1413 60),(R u127 Z2424 127),Z3911⟩,⟨Z654,Z1600,(R Z2855 u117 117),Z4072⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1908 37),(R Z3179 u58 58),(R (R Z906 u17 17) u50 50)⟩⟩,⟨⟨Z177,Z1232,Z2267,Z3637⟩,⟨Z530,(R u85 Z1475 85),Z2481,Z3943⟩,⟨Z724,Z1653,(R u57 Z2924 57),Z4139⟩,⟨Z972,(R u101 Z1987 101),(R u127 Z3263 127),Z972⟩⟩,⟨⟨Z285,Z1336,(R u42 Z2340 42),Z3722⟩,⟨Z558,Z1533,Z2645,Z3974⟩,⟨Z781,Z1796,(R u121 Z2943 121),Z781⟩,⟨Z1038,Z2050,(R u127 Z3300 127),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1129,Z2194,Z3456⟩,⟨Z459,Z1397,Z2389,Z3879⟩,⟨Z612,(R u127 Z1583 127),Z2799,Z4050⟩,⟨Z816,Z1865,(R (R u60 (R Z3076 u58 58) 60) u188 188),Z816⟩⟩,⟨⟨(R u65 Z128 65),Z1213,Z2230,Z3574⟩,⟨Z502,Z1422,(R u127 Z2428 127),Z3922⟩,⟨(R Z668 u69 69),Z1629,Z2889,Z4105⟩,⟨Z926,(R u101 Z1934 101),Z3206,Z926⟩⟩,⟨⟨Z181,(R u121 Z1271 121),(R (R Z2275 u106 106) u124 124),Z3661⟩,⟨Z542,Z1500,Z2486,Z3949⟩,⟨Z749,Z1657,(R u121 Z2930 121),Z4150⟩,⟨(R Z985 u81 81),(R u101 Z1997 101),(R u60 Z3277 60),(R Z985 u81 81)⟩⟩,⟨⟨(R Z296 u69 69),Z1341,(R u42 Z2348 42),Z3756⟩,⟨Z563,Z1539,(R u60 Z2655 60),Z4018⟩,⟨Z786,Z1801,(R (R (R Z2998 u106 106) u114 114) u124 124),Z786⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2057,Z3310,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1159 85),Z2214,Z3495⟩,⟨(R u42 Z472 42),(R u60 Z1403 60),(R u127 Z2411 127),Z3897⟩,⟨Z616,Z1587,(R u127 Z2837 127),(R (R Z4057 u50 50) u114 114)⟩,⟨Z820,Z1869,(R u127 (R u121 Z3132 121) 127),Z820⟩⟩,⟨⟨Z141,Z1219,(R u42 Z2236 42),Z3585⟩,⟨(R Z511 u106 106),Z1428,Z2456,Z3928⟩,⟨Z697,Z1635,Z2907,Z4112⟩,⟨Z936,(R u101 Z1939 101),(R u127 Z3246 127),Z936⟩⟩,⟨⟨Z185,Z1288,(R u101 Z2311 101),Z3668⟩,⟨Z546,Z1513,Z2618,Z3957⟩,⟨Z756,Z1751,(R u121 Z2934 121),Z756⟩,⟨Z1007,Z2011,(R u60 Z3282 60),Z1007⟩⟩,⟨⟨(R Z352 u69 69),Z1373,Z2365,Z3764⟩,⟨Z588,Z1543,(R u60 Z2667 60),(R (R Z4026 u50 50) u114 114)⟩,⟨Z792,(R Z1813 u97 97),(R u57 Z3013 57),Z792⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2063,Z3319,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),(R u42 Z2130 42),Z3333⟩,⟨(R u1 Z417 1),Z1389,(R Z2377 u106 106),Z3861⟩,⟨Z595,Z1553,(R (R Z2694 u114 114) u124 124),Z4035⟩,⟨Z808,Z1824,(R u127 (R u121 Z3038 121) 127),Z808⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1171 85),Z2221,Z3524⟩,⟨(R u42 Z479 42),(R u60 Z1410 60),Z2417,Z3906⟩,⟨Z647,(R u127 Z1597 127),(R u127 Z2849 127),Z4069⟩,⟨Z825,(R u101 Z1895 101),(R u121 Z3150 121),Z825⟩⟩,⟨⟨Z174,Z1226,Z2254,Z3620⟩,⟨Z519,(R Z1442 u124 124),Z2468,Z3936⟩,⟨Z719,Z1646,(R u57 Z2919 57),(R (R Z4133 u50 50) u114 114)⟩,⟨Z969,(R u37 Z1969 37),(R u127 Z3260 127),Z969⟩⟩,⟨⟨Z261,Z1328,Z2329,Z3715⟩,⟨Z554,Z1529,Z2641,Z3969⟩,⟨Z778,Z1773,(R u121 Z2940 121),Z778⟩,⟨Z1035,Z2045,(R u127 Z3294 127),Z1035⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1111 85),Z2170,Z3433⟩,⟨(R u65 Z443 65),Z1393,Z2382,Z3875⟩,⟨Z602,(R Z1577 u63 63),Z2793,Z4043⟩,⟨Z813,Z1845,(R (R u60 (R Z3073 u58 58) 60) u188 188),Z813⟩⟩,⟨⟨(R u65 Z118 65),Z1193,(R u60 (R u42 Z2226 42) 60),Z3569⟩,⟨Z496,(R u60 Z1414 60),(R u127 Z2425 127),Z3916⟩,⟨Z660,Z1606,Z2859,Z4075⟩,⟨Z920,(R u37 Z1910 37),(R Z3181 u58 58),Z920⟩⟩,⟨⟨Z178,(R u57 Z1239 57),(R (R Z2270 u106 106) u124 124),Z3639⟩,⟨Z531,(R u85 Z1481 85),Z2482,Z3944⟩,⟨Z734,Z1654,(R u57 Z2925 57),(R (R Z4141 u50 50) u114 114)⟩,⟨Z979,(R u101 Z1988 101),Z3264,Z979⟩⟩,⟨⟨Z291,Z1337,(R u42 Z2341 42),Z3724⟩,⟨Z559,Z1536,Z2646,Z3977⟩,⟨Z783,Z1797,(R u121 Z2944 121),Z783⟩,⟨Z1039,Z2051,Z3304,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1140 21),Z2198,Z3458⟩,⟨(R u42 Z463 42),(R u60 Z1398 60),Z2395,Z3881⟩,⟨Z613,Z1584,(R (R Z2801 u114 114) u117 117),Z4053⟩,⟨Z817,Z1866,(R (R u60 (R Z3078 u58 58) 60) u188 188),Z817⟩⟩,⟨⟨(R u65 Z129 65),Z1215,(R u60 Z2231 60),Z3578⟩,⟨(R Z507 u106 106),Z1423,Z2430,Z3923⟩,⟨(R Z670 u69 69),Z1631,Z2897,(R (R Z4106 u50 50) u114 114)⟩,⟨(R (R Z932 u81 81) u114 114),(R u101 Z1936 101),Z3207,(R (R Z932 u81 81) u114 114)⟩⟩,⟨⟨Z182,(R u121 Z1274 121),(R u37 Z2278 37),Z3663⟩,⟨Z543,Z1504,Z2487,Z3952⟩,⟨Z751,Z1658,(R u121 Z2931 121),Z4152⟩,⟨(R Z988 u81 81),(R u101 Z1998 101),Z3279,(R Z988 u81 81)⟩⟩,⟨⟨Z305,Z1363,Z2353,Z3758⟩,⟨Z564,Z1540,(R u60 Z2656 60),Z4019⟩,⟨Z787,Z1808,(R u60 (R u57 Z3001 57) 60),Z787⟩,⟨(R u85 Z1060 85),Z2059,(R Z3316 u124 124),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u85 Z1166 85),Z2217,Z3496⟩,⟨(R u42 Z474 42),(R u60 Z1404 60),Z2413,Z3900⟩,⟨Z617,(R u127 Z1588 127),Z2838,Z4058⟩,⟨Z821,Z1870,(R u121 Z3137 121),Z821⟩⟩,⟨⟨Z149,Z1221,(R u60 (R u42 Z2237 42) 60),Z3610⟩,⟨Z512,Z1431,Z2457,Z3930⟩,⟨Z698,Z1636,Z2908,Z4124⟩,⟨Z945,(R u101 Z1940 101),(R u127 Z3247 127),Z945⟩⟩,⟨⟨Z186,(R Z1310 u58 58),(R u101 Z2313 101),Z3707⟩,⟨Z547,Z1515,Z2626,Z3959⟩,⟨Z757,(R (R (R Z1762 u97 97) u106 106) u114 114),(R u121 Z2935 121),Z757⟩,⟨Z1016,Z2029,(R u60 Z3283 60),Z1016⟩⟩,⟨⟨Z400,Z1375,Z2369,Z3784⟩,⟨Z589,Z1544,Z2679,Z4027⟩,⟨Z795,(R Z1814 u97 97),(R u57 Z3014 57),Z795⟩,⟨(R u21 Z1081 21),(R u57 (R u42 Z2067 42) 57),Z3321,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1108 85),(R (R u42 Z2138 42) u58 58),Z3337⟩,⟨(R u65 Z434 65),Z1390,(R Z2378 u106 106),Z3866⟩,⟨Z597,Z1556,(R (R Z2697 u114 114) u124 124),Z4038⟩,⟨Z809,Z1828,(R u121 Z3039 121),Z809⟩⟩,⟨⟨(R u1 Z104 1),Z1180,Z2222,Z3563⟩,⟨Z486,Z1411,(R u127 Z2418 127),Z3909⟩,⟨Z650,(R u127 Z1598 127),(R u127 Z2850 127),Z4070⟩,⟨Z827,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3158,Z827⟩⟩,⟨⟨Z175,Z1227,Z2256,Z3632⟩,⟨Z522,(R Z1444 u124 124),Z2470,Z3938⟩,⟨Z720,Z1647,(R u57 Z2921 57),Z4134⟩,⟨Z970,(R u101 Z1985 101),(R u127 Z3261 127),Z970⟩⟩,⟨⟨Z262,Z1331,(R u42 Z2330 42),Z3716⟩,⟨Z555,Z1530,Z2642,Z3972⟩,⟨Z779,Z1782,(R u121 Z2941 121),Z779⟩,⟨Z1036,Z2048,(R u127 Z3298 127),Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1112 85),Z2191,Z3437⟩,⟨(R u65 Z446 65),Z1394,Z2386,Z3876⟩,⟨Z604,Z1580,Z2794,Z4046⟩,⟨Z814,Z1849,(R (R u60 (R Z3074 u58 58) 60) u188 188),Z814⟩⟩,⟨⟨(R u65 Z125 65),Z1199,(R u42 Z2227 42),Z3570⟩,⟨Z497,Z1415,Z2426,Z3918⟩,⟨(R Z665 u69 69),Z1610,Z2886,Z4077⟩,⟨Z921,(R u101 Z1932 101),(R Z3183 u58 58),Z921⟩⟩,⟨⟨Z179,(R u121 Z1265 121),(R (R Z2272 u106 106) u124 124),Z3641⟩,⟨Z539,(R u85 Z1487 85),Z2484,Z3945⟩,⟨Z736,Z1655,(R u57 Z2926 57),(R (R Z4144 u50 50) u114 114)⟩,⟨Z980,(R u101 Z1995 101),(R u60 Z3275 60),Z980⟩⟩,⟨⟨(R Z294 u69 69),Z1338,(R u42 Z2342 42),Z3742⟩,⟨Z560,Z1537,Z2647,Z3979⟩,⟨Z784,Z1799,(R u121 Z2945 121),Z784⟩,⟨Z1040,Z2054,Z3305,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1156 85),Z2201,Z3467⟩,⟨(R u42 Z469 42),Z1400,Z2400,Z3888⟩,⟨Z614,Z1585,(R (R Z2802 u114 114) u117 117),Z4055⟩,⟨Z818,Z1867,Z3105,Z818⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R u60 Z2233 60),Z3579⟩,⟨(R Z508 u106 106),Z1425,Z2435,Z3924⟩,⟨Z671,Z1632,Z2901,Z4107⟩,⟨(R (R Z933 u81 81) u114 114),(R u101 Z1937 101),Z3208,(R (R Z933 u81 81) u114 114)⟩⟩,⟨⟨Z183,(R u121 Z1277 121),(R u37 Z2287 37),Z3665⟩,⟨Z544,Z1511,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R (R Z3953 u50 50) u114 114)⟩,⟨Z752,Z1712,(R u121 Z2932 121),Z4163⟩,⟨Z989,(R u101 Z1999 101),Z3280,Z989⟩⟩,⟨⟨Z331,Z1364,Z2358,Z3759⟩,⟨Z565,Z1541,(R u60 Z2664 60),Z4022⟩,⟨Z789,Z1809,(R u60 (R u57 Z3002 57) 60),Z789⟩,⟨(R u85 Z1062 85),Z2060,Z3317,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u85 Z1167 85),Z2218,Z3505⟩,⟨(R u42 Z475 42),Z1406,(R u127 Z2414 127),Z3901⟩,⟨Z621,(R u127 Z1589 127),Z2839,Z4061⟩,⟨Z822,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3138 121),Z822⟩⟩,⟨⟨Z155,Z1222,(R u60 (R u42 Z2239 42) 60),Z3613⟩,⟨Z513,Z1432,Z2458,Z3931⟩,⟨Z700,Z1638,Z2909,(R (R Z4125 u50 50) u114 114)⟩,⟨(R Z959 u17 17),(R u101 Z1941 101),(R u127 Z3257 127),(R Z959 u17 17)⟩⟩,⟨⟨Z187,(R Z1311 u58 58),(R u101 Z2317 101),Z3708⟩,⟨Z548,Z1516,Z2627,Z3964⟩,⟨Z774,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u121 Z2937 121),Z774⟩,⟨Z1027,Z2031,(R Z3288 u63 63),Z1027⟩⟩,⟨⟨Z402,Z1379,Z2370,Z3816⟩,⟨Z590,Z1545,Z2680,Z4030⟩,⟨Z796,(R Z1817 u97 97),(R u57 Z3015 57),Z796⟩,⟨(R u85 Z1103 85),(R u121 Z2102 121),Z3322,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1109 85),(R (R u42 Z2140 42) u58 58),Z3339⟩,⟨(R u65 Z437 65),Z1391,(R Z2380 u106 106),Z3868⟩,⟨Z598,Z1559,Z2753,Z4041⟩,⟨Z810,Z1830,(R u121 Z3040 121),Z810⟩⟩,⟨⟨(R u65 Z116 65),Z1182,Z2223,Z3564⟩,⟨Z488,(R u60 Z1412 60),(R u127 Z2420 127),(R (R Z3910 u50 50) u114 114)⟩,⟨Z651,(R u127 Z1599 127),(R u127 Z2852 127),(R (R Z4071 u50 50) u114 114)⟩,⟨Z883,(R u37 Z1906 37),Z3174,Z883⟩⟩,⟨⟨Z176,Z1228,Z2258,Z3635⟩,⟨Z525,(R u21 Z1449 21),Z2474,Z3940⟩,⟨Z723,Z1648,(R u57 Z2922 57),Z4137⟩,⟨Z971,(R u101 Z1986 101),(R u127 Z3262 127),Z971⟩⟩,⟨⟨Z284,Z1335,(R u42 Z2336 42),Z3718⟩,⟨Z557,Z1532,Z2644,(R (R Z3973 u50 50) u114 114)⟩,⟨Z780,(R Z1788 u33 33),(R u121 Z2942 121),Z780⟩,⟨Z1037,Z2049,(R u127 Z3299 127),Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1128,Z2193,Z3439⟩,⟨Z455,Z1395,Z2387,Z3878⟩,⟨Z609,Z1582,Z2795,Z4048⟩,⟨Z815,Z1851,(R (R u60 (R Z3075 u58 58) 60) u188 188),Z815⟩⟩,⟨⟨(R u65 Z126 65),Z1200,(R u60 Z2229 60),Z3572⟩,⟨Z499,Z1421,(R u127 Z2427 127),Z3919⟩,⟨(R Z666 u69 69),Z1628,Z2888,Z4104⟩,⟨Z923,(R u101 Z1933 101),Z3205,Z923⟩⟩,⟨⟨Z180,(R u121 Z1268 121),(R (R Z2273 u106 106) u124 124),Z3649⟩,⟨Z541,Z1496,Z2485,Z3946⟩,⟨Z743,Z1656,(R u57 Z2928 57),(R (R Z4146 u50 50) u114 114)⟩,⟨(R Z983 u81 81),(R u101 Z1996 101),(R u60 Z3276 60),(R Z983 u81 81)⟩⟩,⟨⟨(R Z295 u69 69),Z1340,(R u42 Z2347 42),Z3746⟩,⟨Z561,Z1538,(R u60 Z2652 60),Z4017⟩,⟨Z785,Z1800,(R u121 Z2979 121),Z785⟩,⟨Z1041,Z2056,Z3306,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1157 85),Z2203,Z3491⟩,⟨Z471,(R u60 Z1401 60),Z2409,Z3896⟩,⟨Z615,(R u127 Z1586 127),(R (R Z2804 u114 114) u117 117),Z4056⟩,⟨Z819,Z1868,(R u57 Z3112 57),Z819⟩⟩,⟨⟨Z139,Z1217,(R u60 (R u42 Z2235 42) 60),Z3582⟩,⟨(R Z510 u106 106),Z1426,Z2438,Z3925⟩,⟨Z694,Z1634,Z2906,Z4110⟩,⟨(R (R Z934 u81 81) u114 114),(R u101 Z1938 101),Z3210,(R (R Z934 u81 81) u114 114)⟩⟩,⟨⟨Z184,(R u121 Z1280 121),(R u101 Z2304 101),Z3666⟩,⟨Z545,Z1512,Z2604,Z3954⟩,⟨Z753,(R (R Z1735 u33 33) u50 50),(R u121 Z2933 121),Z753⟩,⟨Z1002,(R u101 Z2000 101),(R u60 Z3281 60),Z1002⟩⟩,⟨⟨(R Z349 u69 69),Z1365,Z2359,Z3763⟩,⟨Z587,Z1542,(R u60 Z2665 60),Z4025⟩,⟨Z790,Z1811,(R u60 (R u57 Z3003 57) 60),Z790⟩,⟨(R u85 Z1066 85),Z2062,Z3318,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z87,(R u85 Z1168 85),Z2219,Z3521⟩,⟨(R u42 Z477 42),(R u60 Z1407 60),Z2415,Z3902⟩,⟨Z622,(R u127 Z1592 127),(R u127 Z2840 127),Z4063⟩,⟨Z823,(R u101 Z1889 101),(R u127 (R u121 Z3143 121) 127),Z823⟩⟩,⟨⟨Z158,Z1223,(R u60 Z2242 60),Z3615⟩,⟨Z517,Z1434,Z2461,(R (R Z3932 u50 50) u114 114)⟩,⟨Z710,Z1641,Z2910,Z4126⟩,⟨Z967,Z1957,(R u127 Z3258 127),Z967⟩⟩,⟨⟨Z189,(R Z1312 u58 58),(R u101 Z2322 101),Z3710⟩,⟨Z550,Z1519,Z2632,Z3965⟩,⟨Z775,Z1765,(R u121 Z2938 121),Z775⟩,⟨Z1028,Z2042,(R u127 Z3292 127),Z1028⟩⟩,⟨⟨Z404,Z1384,Z2371,Z3823⟩,⟨Z591,Z1546,Z2683,Z4032⟩,⟨Z804,Z1818,(R u127 (R u121 Z3036 121) 127),Z804⟩,⟨(R u85 Z1104 85),(R u121 Z2106 121),Z3323,(R u85 Z1104 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
