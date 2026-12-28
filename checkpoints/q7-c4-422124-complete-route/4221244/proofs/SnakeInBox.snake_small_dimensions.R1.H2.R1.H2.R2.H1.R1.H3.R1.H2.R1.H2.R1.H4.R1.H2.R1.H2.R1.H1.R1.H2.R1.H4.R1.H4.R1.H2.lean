import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2570235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (lf 56628540137479) (lf 8412670172895966150788) (lf 139104396091565)) (node (node (lf 110512261243017) (lf 100066027552796) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 14966989007) (lf 811059)) (node (node (lf 117110136283269) (lf 138549740404776) (lf 117110136283269) (lf 117110136283269)) (lf 1499191) (lf 14967087323) (lf 1139548161054572732)) (node (node (lf 1302559) (lf 15772467302) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 130307766132901) (lf 3440941))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (lf 31339370061863) (lf 40136939708425) (lf 140203907735783)) (node (node (lf 927828394321764486) (lf 100066161770526) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040583343) (lf 14027448465) (lf 8389566517)) (node (node (lf 10268893319) (lf 109963377180726) (lf 10268893319) (lf 10268893319)) (lf 31339772813353) (lf 139103053766869) (lf 3162371)) (node (lf 18144022470673) (lf 12819226783) (lf 1071984270166999206) (lf 3178821))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123428) (lf 1695949) (lf 70926084186161)) (node (node (lf 10134659219) (lf 12214255651) (lf 10134659219) (lf 10134659219)) (lf 16174686381) (lf 14295916691) (lf 16443580601)) (node (node (lf 720660063086346376) (lf 15436636262) (lf 720660063086346376) (lf 720660063086346376)) (lf 12416524441) (lf 1576312102422429726) (lf 3440913)) (node (lf 10805780625) (lf 104465954111648) (lf 16175145191) (lf 3391829))) (node (node (node (lf 22541666164741) (lf 10201096216) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 14832771277) (lf 1085498367919390896)) (node (node (lf 46730922074117) (lf 16107462768) (lf 46730922074117) (lf 46730922074117)) (lf 33538930286629) (lf 1098999269653364932) (lf 17114816699)) (node (node (lf 981886983818403986) (lf 138551887888456) (lf 981886983818403986) (lf 981886983818403986)) (lf 33538661785629) (lf 14899970256) (lf 3522847)) (node (lf 55528894308389) (lf 55530236715013) (lf 1007723) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 13893181639) (lf 139104127393965)) (node (node (lf 15944059559941) (lf 116558702215196) (lf 15944059559941) (lf 15944059559941)) (lf 3154436111) (lf 16040714439) (lf 2007267)) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (lf 93696104703966975552176150) (lf 14967070875) (lf 2089087)) (node (node (lf 86441664369572614550798358) (lf 16107044971) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705591) (lf 9003056068993060733092) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 57728186064937) (lf 99135754491495030974873608) (lf 140203907735727)) (node (node (lf 26939175854089) (lf 116558836432926) (lf 26939175854089) (lf 26939175854089)) (lf 26941189333009) (lf 16174948557) (lf 2072821)) (node (node (lf 10671546503) (lf 12214689846) (lf 10671546503) (lf 10671546503)) (lf 12416639157) (lf 14832803997) (lf 3252619)) (node (lf 10805829789) (lf 140200551833759) (lf 62129454243941) (lf 3408201))) (node (node (node (lf 13355786375) (lf 126453501706256) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 1695939) (lf 111225898279995991998988336)) (node (node (lf 10403111059) (lf 13422362659) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 1744981) (lf 16376463544)) (node (node (lf 828750302635262088) (lf 16107044931) (lf 828750302635262088) (lf 828750302635262088)) (lf 1531963) (lf 1827023) (lf 3408153)) (node (lf 303139) (lf 581699) (lf 16175145189) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 125354526933016) (lf 40134926016521) (lf 40134926016521)) (lf 7315234829) (lf 15906480325) (lf 1007733)) (node (node (lf 46732801122309) (lf 17046986878) (lf 46732801122309) (lf 46732801122309)) (lf 93091568025198314593337364) (lf 9003002017000365523092) (lf 70926889361469)) (node (node (lf 85837127663780156267462668) (lf 14227955796) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12685107381) (lf 14899871904) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 97926681079912863791333380) (lf 2056427) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (lf 127005875298439) (lf 127007083520135) (lf 1957999)) (node (node (lf 95117487743109) (lf 15771861020) (lf 95117487743109) (lf 95117487743109)) (lf 91277957943850287122137102) (lf 16040714383) (lf 2056403)) (node (node (lf 30238650343447) (lf 126455917625396) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 68725718605909) (lf 115457138711704186097745982)) (node (node (lf 105014032031895) (lf 17046683755) (lf 105014032031895) (lf 105014032031895)) (lf 69823216672799) (lf 108203214782563847118798886) (lf 3522869))) (node (node (node (lf 11074183301) (lf 83572547584016) (lf 11074183301) (lf 11074183301)) (lf 89464347826477860678582280) (lf 128107132035271) (lf 9372026984762366017742)) (node (node (lf 6493974569610265067656) (lf 15771877406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695639569) (lf 16174948497) (lf 16980549861)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 12416639129) (lf 139103053717709) (lf 3416479)) (node (lf 10805829777) (lf 12819308705) (lf 62129454243881) (lf 3539273))) (node (node (node (lf 13355901063) (lf 139647641436176) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 1925339) (lf 132507192107185)) (node (node (lf 1220629) (lf 15301640227) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 102762974726248130400632900) (lf 8389615707)) (node (node (lf 50029859676187) (lf 17046683715) (lf 50029859676187) (lf 50029859676187)) (lf 12819341499) (lf 14966972575) (lf 3244315)) (node (lf 1351843) (lf 1630403) (lf 16175145129) (lf 3211615))) (node (node (node (lf 84122371432581) (lf 131951596797976) (lf 84122371432581) (lf 84122371432581)) (lf 11879686285) (lf 8707854109071898083468) (lf 1007735)) (node (node (lf 117108525670547) (lf 13087604776) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447589) (lf 14899888278) (lf 114852675792889672658419772)) (node (node (lf 121506572230805) (lf 139652204838996) (lf 121506572230805) (lf 121506572230805)) (lf 12685058221) (lf 15504023779) (lf 3424553)) (node (lf 8412526037914533249156) (lf 125908377215173) (lf 68727060930637) (lf 3178861)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 8486430125394151096454) (lf 69826572574799)) (node (node (lf 918828892453707908) (lf 10603487262) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 62127843385361) (lf 1126034062429536434)) (node (node (lf 10268893331) (lf 138550545711156) (lf 10268893331) (lf 10268893331)) (lf 855785096552530070) (lf 12839352759550854397980) (lf 140204511707326)) (node (node (lf 8191210140627843104918) (lf 139654889193596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325179) (lf 131407277777063) (lf 3473719))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (lf 128105521160357) (lf 936859236700815496) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 11274616867) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702673) (lf 5704933395) (lf 16443416757)) (node (node (lf 84628054252200188107210772) (lf 14228676692) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639129) (lf 9298154428528259072156) (lf 3547567)) (node (lf 10805813393) (lf 12416589985) (lf 57731139051561) (lf 3293515))) (node (node (node (lf 22541666164743) (lf 10939990040) (lf 22541666164743) (lf 22541666164743)) (lf 1925307) (lf 7315497029) (lf 132507057660081)) (node (node (lf 15944596496389) (lf 1925155) (lf 15944596496389) (lf 15944596496389)) (lf 12550856883) (lf 102762974726246480931749908) (lf 17114833147)) (node (node (lf 120409073885339) (lf 126457259802696) (lf 120409073885339) (lf 120409073885339)) (lf 12550824091) (lf 17114587343) (lf 3522845)) (node (lf 1351717) (lf 46734412161093) (lf 1925227) (lf 3375461))) (node (node (node (lf 110511187370117) (lf 10469269532) (lf 110511187370117) (lf 110511187370117)) (lf 12684992653) (lf 7449731143) (lf 1007715)) (node (node (lf 117108525703317) (lf 126455112319016) (lf 117108525703317) (lf 117108525703317)) (lf 9002857885867424759956) (lf 1794139) (lf 139104664527037)) (node (node (lf 8117288054694580748428) (lf 131956697071716) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16980091053) (lf 107598678076773038304280612) (lf 3162411)) (node (lf 30239321546759) (lf 125908377182341) (lf 110016382146554406048989228) (lf 3408241))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 1630279) (lf 132507057627309)) (node (node (lf 6198790635083801870468) (lf 10469531676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228259887) (lf 16040730831) (lf 679987)) (node (node (lf 6641530511650192507012) (lf 139649252048936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93694038668630720082395158) (lf 16846135515) (lf 1139548160517701820)) (node (node (lf 52231030448159) (lf 131956831289446) (lf 52231030448159) (lf 52231030448159)) (lf 9298010295745849426076) (lf 128108474179749) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 31339370061861) (lf 48933166948361) (lf 132507192058063)) (node (node (lf 927837190414786694) (lf 10603749406) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452239) (lf 14027432137) (lf 7852564565)) (node (node (lf 12282175639) (lf 116560447045686) (lf 12282175639) (lf 12282175639)) (lf 31339772813337) (lf 121510733455517) (lf 3187075)) (node (lf 18144022437905) (lf 17114325167) (lf 1044962122311188646) (lf 3227973))) (node (node (node (lf 9597689991) (lf 109960827043856) (lf 9597689991) (lf 9597689991)) (lf 8560118005452542083208) (lf 1679555) (lf 111225898279995991999184976)) (node (node (lf 10403094675) (lf 12215148598) (lf 10403094675) (lf 10403094675)) (lf 11879653521) (lf 1794259) (lf 1999080)) (node (node (lf 828750302635278484) (lf 1925187) (lf 828750302635278484) (lf 828750302635278484)) (lf 1515689) (lf 1827035) (lf 3457297)) (node (lf 1319065) (lf 103366442483872) (lf 132506789404873) (lf 3424597))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 15906513101) (lf 1085498367650955440)) (node (node (lf 46732801155093) (lf 16912449571) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 990909030104334484) (lf 9372081034554964132026)) (node (node (lf 981886983952621714) (lf 139651399532616) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570810925) (lf 122060556337312) (lf 3178789)) (node (lf 55528088969221) (lf 55531042086981) (lf 1941739) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (lf 100616656707719) (lf 127007486189767) (lf 8855504637150434525356)) (node (node (lf 24740957921293) (lf 125354795368476) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 13893165199) (lf 2007251)) (node (node (lf 17044108140563) (lf 109963242962996) (lf 17044108140563) (lf 17044108140563)) (lf 93696104730989123407757334) (lf 14698569883) (lf 115457138711704186634747998)) (node (node (lf 86441664369572614550765582) (lf 16108052592) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823216705567) (lf 9003074083391570215076) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (lf 89464347826477860678582308) (lf 99135754527523827993837576) (lf 140203773452495)) (node (node (lf 44533509398541) (lf 125354929586206) (lf 44533509398541) (lf 44533509398541)) (lf 62125695688745) (lf 14027432081) (lf 2007269)) (node (node (lf 12282224791) (lf 15772074038) (lf 12282224791) (lf 12282224791)) (lf 101717107974313) (lf 16980353229) (lf 3293443)) (node (lf 88521357598865) (lf 9371806279240076607646) (lf 57731273498697) (lf 3424585))) (node (node (node (lf 10134610055) (lf 15771762704) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 1794255) (lf 111225898279995991730552880)) (node (node (lf 12013723795) (lf 13423108168) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 48933972369429) (lf 1900728)) (node (node (lf 1269787) (lf 16107724912) (lf 1269787) (lf 1269787)) (lf 4228358203) (lf 2089183) (lf 3473689)) (node (lf 319523) (lf 680003) (lf 15638241481) (lf 3391835))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307602444) (lf 15906611405) (lf 958563)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 93091568007182266614972436) (lf 1098999269653250196) (lf 68727329366077)) (node (node (lf 85837127663781805736230924) (lf 15772319828) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685107357) (lf 14765654176) (lf 3309863)) (node (lf 99517145063557) (lf 117111747322053) (lf 1941613) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 15503843527) (lf 69826572574823)) (node (node (lf 112709673787525) (lf 131951865233436) (lf 112709673787525) (lf 112709673787525)) (lf 11879702695) (lf 1712209) (lf 2056371)) (node (node (lf 30238247673863) (lf 12080472116) (lf 30238247673863) (lf 30238247673863)) (lf 105015642841255) (lf 68725718605853) (lf 115457138711701987074490430)) (node (node (lf 122606218076311) (lf 17047576702) (lf 122606218076311) (lf 122606218076311)) (lf 69823216607263) (lf 108203214755541699262988326) (lf 3359031))) (node (node (node (lf 13221666949) (lf 86871082516496) (lf 13221666949) (lf 13221666949)) (lf 89464347826477860678565896) (lf 128106595147913) (lf 8855513644349823500462)) (node (node (lf 7674566190327676371080) (lf 131951999451166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215841098488869093392) (lf 8855378520966094717072) (lf 16980549845)) (node (node (lf 18143619768329) (lf 13422362691) (lf 18143619768329) (lf 18143619768329)) (lf 1515703) (lf 121510330736797) (lf 3449251)) (node (lf 1319071) (lf 12819243169) (lf 57731273269289) (lf 3162443))) (node (node (node (lf 13356032135) (lf 85772107743256) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 1053962173398220994) (lf 132507192074449)) (node (node (lf 29138736029715) (lf 15302156388) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 102762089264516544363790356) (lf 8389615675)) (node (node (lf 10404369013426501148690) (lf 17047249022) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107355) (lf 17114587295) (lf 3391773)) (node (lf 1368227) (lf 1728707) (lf 132506789159081) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 138548666662936) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 1695823) (lf 974947)) (node (node (lf 117110136283283) (lf 109962437656616) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447573) (lf 14094483606) (lf 114852675792889672658288700)) (node (node (lf 121506572181645) (lf 126459138850916) (lf 121506572181645) (lf 121506572181645)) (lf 12685058205) (lf 8634112179769926238370) (lf 3457321)) (node (lf 1368103) (lf 117111478853765) (lf 68727060930605) (lf 3309933)))) (node (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 1646665) (lf 69826572574767)) (node (node (lf 17043571204103) (lf 10940039198) (lf 17043571204103) (lf 17043571204103)) (lf 12819226791) (lf 14027448521) (lf 2007157)) (node (node (lf 100615985504407) (lf 139650057355316) (lf 100615985504407) (lf 100615985504407)) (lf 828762948696850582) (lf 14832853205) (lf 140204511576254)) (node (lf 8191210140627843072142) (lf 12819292335) (lf 128108608413863) (lf 3506487))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (lf 128104984289417) (lf 1044945627757707400) (lf 70926084202605)) (node (node (lf 1543675923) (lf 11275624488) (lf 1543675923) (lf 1543675923)) (lf 16174686383) (lf 6107586579) (lf 8523800679)) (node (node (lf 84628054252196339615170568) (lf 15301640259) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1515701) (lf 1826911) (lf 3383707)) (node (lf 10805813393) (lf 104466222612656) (lf 62129453998121) (lf 3342667))) (node (node (node (lf 40133852209159) (lf 92369177608216) (lf 40133852209159) (lf 40133852209159)) (lf 1053944579064430754) (lf 5167947789) (lf 132506789224625)) (node (node (lf 29139004497941) (lf 1335403) (lf 29139004497941) (lf 29139004497941)) (lf 12282388627) (lf 102762974726248130400518164) (lf 16980599003)) (node (node (lf 837756402579759250) (lf 13422649416) (lf 837756402579759250) (lf 837756402579759250)) (lf 16845856923) (lf 14966972575) (lf 3408159)) (node (lf 29140078370853) (lf 55530505183301) (lf 893035) (lf 3391845))) (node (node (node (lf 110512261111941) (lf 10940022812) (lf 110512261111941) (lf 110512261111941)) (lf 15906349229) (lf 7449862223) (lf 1007699)) (node (node (lf 99516071190661) (lf 11275165736) (lf 99516071190661) (lf 99516071190661)) (lf 9002839869819446395028) (lf 6376104027) (lf 139104127525053)) (node (node (lf 8117414157133615939732) (lf 138553766936676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091037) (lf 107598678058756990325784612) (lf 3244331)) (node (lf 56628540153895) (lf 7822338331541218279556) (lf 110016824881924623630434348) (lf 3441009))))) (node (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 56630151028807) (lf 139104127590605)) (node (node (lf 7379454313395251101828) (lf 13087506460) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 14027448463) (lf 111830139851395718072385586)) (node (node (lf 7822122132367603810436) (lf 100067638165556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93696104730989123407855654) (lf 14832853147) (lf 9335178535360133824700)) (node (node (lf 17044242358287) (lf 138553901154406) (lf 17044242358287) (lf 17044242358287)) (lf 1564735) (lf 9003074085041039229124) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (lf 31338833158153) (lf 99135754527527676485877828) (lf 132507192058031)) (node (node (lf 927837191354310790) (lf 13087522846) (lf 927837191354310790) (lf 927837191354310790)) (lf 8781505959783715618958) (lf 132505178579145) (lf 7852564533)) (node (node (lf 10671546515) (lf 125356540198966) (lf 10671546515) (lf 10671546515)) (lf 31339772715033) (lf 14832804045) (lf 3195139)) (node (lf 18143888220177) (lf 17114325151) (lf 1071983720075411622) (lf 3293509))) (node (node (node (lf 10134560903) (lf 116557896908816) (lf 10134560903) (lf 10134560903)) (lf 483375) (lf 1794253) (lf 111225898279995991999184944)) (node (node (lf 12013707411) (lf 1335363) (lf 12013707411) (lf 12013707411)) (lf 16174686377) (lf 1728659) (lf 16376463544)) (node (node (lf 828746454143238280) (lf 1597547) (lf 828746454143238280) (lf 828746454143238280)) (lf 1515673) (lf 17114587355) (lf 3424531)) (node (lf 1319057) (lf 1597507) (lf 15638257865) (lf 3473749))) (node (node (node (lf 22541666230281) (lf 109961363914776) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 14027432077) (lf 1085497268139327664)) (node (node (lf 29139004465157) (lf 16912769148) (lf 29139004465157) (lf 29139004465157)) (lf 93089501971846011145191444) (lf 1098999269653364884) (lf 2072701)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 14899970208) (lf 3227941)) (node (lf 55528894341157) (lf 55531042021381) (lf 1958123) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 15503794375) (lf 9298240007368015970476)) (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243471) (lf 16040845519) (lf 2007219)) (node (node (lf 30238247673875) (lf 116560312827956) (lf 30238247673875) (lf 30238247673875)) (lf 93696104730988573316399126) (lf 9224371956933029675162) (lf 115457138711704186634747966)) (node (node (lf 88521357615255) (lf 16912449643) (lf 88521357615255) (lf 88521357615255)) (lf 34638307647519) (lf 1892455) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (lf 89464347790445215167578120) (lf 99135754527527676485877768) (lf 140203773452463)) (node (node (lf 82209907429036952849072136) (lf 126454441230366) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941055115281) (lf 16174948553) (lf 2007253)) (node (node (lf 12282159239) (lf 131953610063926) (lf 12282159239) (lf 12282159239)) (lf 12416639157) (lf 14832738461) (lf 3326211)) (node (lf 10805829785) (lf 12819341489) (lf 57731273498665) (lf 3457353))) (node (node (node (lf 13355835527) (lf 131951059927056) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 1925327) (lf 111225898279994892218925104)) (node (node (lf 12013756563) (lf 14227767331) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 51132995624981) (lf 2056315)) (node (node (lf 17044376608787) (lf 16912449603) (lf 17044376608787) (lf 17044376608787)) (lf 4094124083) (lf 1826975) (lf 3490073)) (node (lf 417827) (lf 811075) (lf 15638241449) (lf 3440987))) (node (node (node (lf 92919001325703) (lf 10201423896) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 14832738445) (lf 958547)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 93091568025196665124454420) (lf 14966907031) (lf 68726792364093)) (node (node (lf 103914654638235) (lf 131955623329876) (lf 103914654638235) (lf 103914654638235)) (lf 16980091067) (lf 6913040483) (lf 3375401)) (node (lf 6641602578041397330052) (lf 125907840344261) (lf 68727060930661) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 13893165191) (lf 62129856897103)) (node (node (lf 112710479126669) (lf 138548935098396) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 62127843434569) (lf 1859795)) (node (node (lf 30238650327059) (lf 15772057652) (lf 30238650327059) (lf 30238650327059)) (lf 105015642742935) (lf 68725718556749) (lf 115457101795695841518534718)) (node (node (lf 105014031999119) (lf 138554572243056) (lf 105014031999119) (lf 105014031999119)) (lf 12819325111) (lf 108203214782563847118569510) (lf 3408183))) (node (node (node (lf 13221798021) (lf 9663963152) (lf 13221798021) (lf 13221798021)) (lf 101716705222823) (lf 128107132035209) (lf 9372026984762365821102)) (node (node (lf 7674638256168252850316) (lf 138549069316126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11216124826914795126800) (lf 1728595) (lf 16980549813)) (node (node (lf 84626873552489231146975240) (lf 13423370312) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 101717107875993) (lf 139103053717661) (lf 3482023)) (node (lf 10805813401) (lf 12685090993) (lf 62129454227529) (lf 3195211))) (node (node (node (lf 1122313) (lf 86871619387416) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 1679437) (lf 132507192074417)) (node (node (lf 46730922074131) (lf 15435874339) (lf 46730922074131) (lf 46730922074131)) (lf 12282405043) (lf 102762974726248130400632852) (lf 8523833403)) (node (node (lf 87421711769747) (lf 116561655005256) (lf 87421711769747) (lf 87421711769747)) (lf 16845873339) (lf 17114587355) (lf 3440925)) (node (lf 1466531) (lf 1859779) (lf 15638012073) (lf 3514795))) (node (node (node (lf 110510650499205) (lf 139648178307096) (lf 110510650499205) (lf 110510650499205)) (lf 12684992677) (lf 5436465223) (lf 974931)) (node (node (lf 86321931657349) (lf 116559507521576) (lf 86321931657349) (lf 86321931657349)) (lf 6936804533563976614036) (lf 14899789974) (lf 114852565098911132447113276)) (node (node (lf 121508719730837) (lf 15301697636) (lf 121508719730837) (lf 121508719730837)) (lf 16980091061) (lf 1876069) (lf 3506473)) (node (lf 30239724216359) (lf 125908377247941) (lf 68726792429645) (lf 3342701)))) (node (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 44535120453701) (lf 69826438291535)) (node (node (lf 25840603766799) (lf 92369580261406) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 132505178595529) (lf 8389566565)) (node (node (lf 10671562903) (lf 12214362166) (lf 10671562903) (lf 10671562903)) (lf 855785096552431766) (lf 16980353243) (lf 140203706269886)) (node (lf 1318945) (lf 12819292319) (lf 131407143297191) (lf 3522871))) (node (node (node (lf 2617434119) (lf 100065222246416) (lf 2617434119) (lf 2617434119)) (lf 128105521160329) (lf 1044949476249747592) (lf 62129856946225)) (node (node (lf 5570224147) (lf 12080021539) (lf 5570224147) (lf 5570224147)) (lf 11879686313) (lf 1745107) (lf 8523800631)) (node (node (lf 84628054252200188107210760) (lf 15302418532) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622761) (lf 69825364451359) (lf 3178765)) (node (lf 1319069) (lf 104466222612640) (lf 132506789404901) (lf 3457359))) (node (node (node (lf 40134925950983) (lf 98966247473176) (lf 40134925950983) (lf 40134925950983)) (lf 1417261) (lf 7315496973) (lf 1085498367919587536)) (node (node (lf 46731190542357) (lf 1925283) (lf 46731190542357) (lf 46731190542357)) (lf 6863008549520194945170) (lf 121510330785989) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 15772221512) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 17114587295) (lf 3440927)) (node (lf 55528357437477) (lf 55531042054213) (lf 909419) (lf 3424613))) (node (node (node (lf 92919001391241) (lf 92369446043676) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 100949364644900102929432590) (lf 1007667)) (node (node (lf 117108257235077) (lf 15771959336) (lf 117108257235077) (lf 117108257235077)) (lf 9002857884217955877012) (lf 6241869851) (lf 1139548161054703836)) (node (node (lf 8117414157133615939724) (lf 139653278580836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905971885) (lf 107598678076773038304034852) (lf 3309867)) (node (lf 56627600613383) (lf 8412634141899923931268) (lf 139104396091621) (lf 3457393))))) (node (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 56629748359175) (lf 139104127590573)) (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 14966972615) (lf 2056437)) (node (node (lf 7822230220957683957892) (lf 12080144436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 93696104730989123407855638) (lf 16846151899) (lf 1139544861982818492)) (node (node (lf 52231030431767) (lf 139653412798566) (lf 52231030431767) (lf 52231030431767)) (lf 34638576148511) (lf 9003074085041039229092) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (lf 31339370061833) (lf 99135164195684672269221896) (lf 140203907735759)) (node (node (lf 1187857) (lf 109961766567966) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 114912724066449) (lf 7852433461)) (node (node (lf 12282159251) (lf 126456051843126) (lf 12282159251) (lf 12282159251)) (lf 31339638497305) (lf 16980353237) (lf 3227907)) (node (lf 10805829789) (lf 140200551833775) (lf 1908841) (lf 3375433))) (node (node (node (lf 11208302727) (lf 125353990062096) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 1925325) (lf 111225344864161882050265136)) (node (node (lf 14161191059) (lf 1597603) (lf 14161191059) (lf 14161191059)) (lf 16174686353) (lf 14698569875) (lf 1999032)) (node (node (lf 828750302635278472) (lf 1925315) (lf 828750302635278472) (lf 828750302635278472)) (lf 12416524441) (lf 14967070879) (lf 3375385)) (node (lf 1335331) (lf 565315) (lf 15638257833) (lf 3490133))) (node (node (node (lf 40133852274697) (lf 116558433779736) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 14832738501) (lf 974965)) (node (node (lf 46732801187861) (lf 17046683683) (lf 46732801187861) (lf 46732801187861)) (lf 93091568025198314593337380) (lf 1098995421161226388) (lf 70926889492541)) (node (node (lf 85837127663781805736280084) (lf 126458065109076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570745373) (lf 122060556337312) (lf 3211559)) (node (lf 55528894275589) (lf 97926090784102505085681668) (lf 1925347) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 13490512007) (lf 9298226494919463764140)) (node (node (lf 86321394720901) (lf 10469859356) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 14966972559) (lf 2056419)) (node (node (lf 17044108140551) (lf 125356405981236) (lf 17044108140551) (lf 17044108140551)) (lf 105015777091735) (lf 1810525) (lf 115457138711704186634616894)) (node (node (lf 105014166282391) (lf 16913358972) (lf 105014166282391) (lf 105014166282391)) (lf 69823216672815) (lf 108203214782563847118798918) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (lf 89464347826474012186542088) (lf 99135754527527676485861384) (lf 131407143362735)) (node (node (lf 82209907429036952849055752) (lf 10604077086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672361) (lf 14027399313) (lf 2007221)) (node (node (lf 6715326495144419672198) (lf 138550679928886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416639145) (lf 16980353181) (lf 3350935)) (node (lf 10805829785) (lf 12819308721) (lf 62129454243913) (lf 3490121))) (node (node (node (lf 11208417415) (lf 138548129792016) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 1794243) (lf 132507192107217)) (node (node (lf 14161240211) (lf 14228414548) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 51132995510293) (lf 8523849851)) (node (node (lf 32437673631771) (lf 16913031292) (lf 32437673631771) (lf 32437673631771)) (lf 4228341787) (lf 17114587343) (lf 3522841)) (node (lf 811043) (lf 1614019) (lf 16175145161) (lf 3178845))) (node (node (node (lf 110511187370119) (lf 15771828248) (lf 110511187370119) (lf 110511187370119)) (lf 12685025453) (lf 15906480269) (lf 958515)) (node (node (lf 117108257235091) (lf 11274838056) (lf 117108257235091) (lf 117108257235091)) (lf 93091568025198314593222676) (lf 14899888326) (lf 114852675792889672658419804)) (node (node (lf 121506840682651) (lf 138552693194836) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021045) (lf 106993846205060452603936802) (lf 3408169)) (node (lf 8412490009117514285188) (lf 112713432342661) (lf 62129722662957) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322021408760414342) (lf 15503777927) (lf 62129856897071)) (node (node (lf 112710479093893) (lf 139648446742556) (lf 112710479093893) (lf 112710479093893)) (lf 11879702671) (lf 62127843418185) (lf 1728691)) (node (node (lf 100615582834835) (lf 131953475846196) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552530086) (lf 68725718556701) (lf 140204511707358)) (node (node (lf 8191075032088930599054) (lf 139654083887216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12819325087) (lf 131407277777095) (lf 3424567))) (node (node (node (lf 1105927) (lf 10939924496) (lf 1105927) (lf 1105927)) (lf 128104447402121) (lf 1044949476249747652) (lf 9372022478413690945710)) (node (node (lf 7674638256168252850312) (lf 139648580960286) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702697) (lf 6107603027) (lf 16443547861)) (node (node (lf 84628054144109948558278664) (lf 14227767363) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12416639145) (lf 139103053652125) (lf 3514795)) (node (lf 10805813401) (lf 12685090977) (lf 62129454227497) (lf 3244363))) (node (node (node (lf 40133315338247) (lf 10200834072) (lf 40133315338247) (lf 40133315338247)) (lf 1532067) (lf 5436448837) (lf 132507057856721)) (node (node (lf 46732801122323) (lf 15436374118) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 102762974708232082422267924) (lf 8255135803)) (node (node (lf 120407060603027) (lf 125357748158536) (lf 120407060603027) (lf 120407060603027)) (lf 12819325083) (lf 14967070879) (lf 3490077)) (node (lf 1859747) (lf 1613893) (lf 8855486620552901755048) (lf 3342691))) (node (node (node (lf 92919001325701) (lf 86871887822876) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 7449747535) (lf 974899)) (node (node (lf 99516339658901) (lf 125355600674856) (lf 99516339658901) (lf 99516339658901)) (lf 9002857885867424759972) (lf 48933972287513) (lf 139105067180221)) (node (node (lf 6936696433977169445004) (lf 15772450916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12684992669) (lf 107598678076773038304280644) (lf 3522857)) (node (lf 56628003282983) (lf 117111747289221) (lf 68726792429613) (lf 3375473)))) (node (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (lf 31338833174565) (lf 48933166964805) (lf 69826438291503)) (node (node (lf 43432789811215) (lf 98966650126366) (lf 43432789811215) (lf 43432789811215)) (lf 12819226767) (lf 16174948559) (lf 8389566549)) (node (node (lf 100615582834823) (lf 13087719478) (lf 100615582834823) (lf 100615582834823)) (lf 1515577) (lf 14832853149) (lf 70927023841393)) (node (lf 18144022470681) (lf 17114325175) (lf 1071984270166999238) (lf 3547567))) (node (node (node (lf 4764917767) (lf 9664225296) (lf 4764917767) (lf 4764917767)) (lf 6789194545579406164104) (lf 12175328519692063703106) (lf 70926084202545)) (node (node (lf 82814444134824463330082835) (lf 12080930868) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686289) (lf 14698586323) (lf 7986798647)) (node (node (lf 84628054252200188107194376) (lf 15435874371) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12416622745) (lf 69825364353055) (lf 3244301)) (node (lf 10805780625) (lf 104466222547104) (lf 15638257893) (lf 3375445))) (node (node (node (lf 40133315338245) (lf 100065759117336) (lf 40133315338245) (lf 40133315338245)) (lf 3288703013) (lf 14027432133) (lf 1085498367919587504)) (node (node (lf 29138736029701) (lf 16107044899) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 121510330671253) (lf 17114816731)) (node (node (lf 981886983952629915) (lf 131954818023496) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860085) (lf 14967087265) (lf 3490079)) (node (lf 29139809902597) (lf 46734143692805) (lf 876643) (lf 3457381))) (node (node (node (lf 110511187435657) (lf 98966515908636) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488437388) (lf 14027448519) (lf 811091)) (node (node (lf 117108525670533) (lf 131952670539816) (lf 117108525670533) (lf 117108525670533)) (lf 9002857885867424645268) (lf 104576584825608357357961242) (lf 1139548161054703804)) (node (node (lf 8117414157133615890572) (lf 15435915366) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 130307766132933) (lf 3326251)) (node (lf 56628540203047) (lf 8412670170696942895236) (lf 139104396091597) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd617a868d05fd 0x1c3a17fc2d50631 0x1af41c8899b8d9e 0x1bbc33d84d0933b) (w 0x1ccc39a881d0f8a 0x16d42be87dd0fbe 0x96a39ac5ed07ba 0x1f6a4cfc3990746)) (q (w 0x268e3fc89a19036 0x1c0e38386870e05 0xb3435380e305d1 0x26962ac84ee8e0f) (w 0x1d1c4d3c8270f25 0xb3409c83071353 0x20624d6c0e31357 0x7d418249af9036))) (q (q (w 0x1dec0f48247071e 0x1c9c39187290ec6 0x1d8e35e80030e42 0x1c5a4d8c6130e19) (w 0xcc1fe49b38d22 0x1bf427084e50bfa 0x26d625f86b30db6 0x5fc4dbc35302c5)) (q (w 0x1514229417982f2 0x1a2c27149b98a9e 0x1a4427244e389d6 0x2092275c6b30dfa) (w 0x26f640b89bb904e 0x13d24dfc6f30e1e 0x139a4e0c5490812 0x1fe24e1c10107e6)))) (q (q (q (w 0x190c37789c5935e 0x272606d82e8938f 0x96a4e5c1b31169 0x51a1cbc3970742) (w 0x15b42c743a1835a 0x1d4e40d8752939b 0x1d524e7c6d90e01 0x1b2a4e8c78b1022)) (q (w 0xd0c36549d3868a 0x1ed640a87b493ab 0x201639d88050d09 0x1b0a4ebc6a90d85) (w 0x20443c549d98d5a 0x27761d2871a93b7 0x1b2a4efc9a70f0d 0x23b449089e18baa))) (q (q (w 0x27961d4831893c7 0x1e1a4f3c81b0f81 0x1e2417549e98e76 0x103427949eb8e62) (w 0xd141a1885a93db 0x27c635486c693df 0x13c24f9c8110f85 0xfac27049f58a9a)) (q (w 0xcfc1a388ea93ef 0x27ee36c86fe93f3 0x205a4fec40f09e9 0x173c36549ff904e) (w 0x280e15e825a9403 0xa2614682890609 0x15aa146c7930609 0x19bc1724a05895a))))) (q (q (q (q (w 0x209c3fb42e585de 0x2462337c7e505df 0x1c0a503c6af0d52 0x1cdc3ab4a098bfa) (w 0x282e40d87f88eaf 0x10fc3be87d30f71 0x82c18d4a0d848e 0x283e357890a8417)) (q (w 0x1c02508c67d05d9 0x136a509c6b506ea 0x1dfa269c4d30cda 0x1eec26dc2470e5e) (w 0x1dfe34584f28cdb 0x139250ac4bd09c9 0x10f250bc5350d66 0x96a50cc43b08be))) (q (q (w 0x206c3c44a1b84da 0x1f1c3ea878e943b 0x288626b82eb143f 0x288e3ef87ff0f89) (w 0xc72512c57b09ae 0x1a0c26c42098412 0x1f543e34a2785da 0x28ae19e86c49453)) (q (w 0x28b60e881d30485 0x13d2517c5eb0e05 0x209c3f24a318a9a 0xc6a51ac7d91467) (w 0x1b6c2864a378d2e 0x28ee29585609473 0x91a51ec68309ad 0x150c229477d8efa)))) (q (q (q (w 0x290629689b8947f 0x2092521c50f0ad5 0x291638682ef85de 0x18ca523c4690cb9) (w 0x1b7c38b871b0542 0x126c25184531372 0x131c0ab850c9493 0x131e16283c082af)) (q (w 0x229644d88a5002d 0x292e08e81210232 0x74c0ea831b1185 0x6d41bd83c2949b) (w 0x29464ed881c949f 0x1bca529c8111039 0x295e1728a5594a2 0x51a52cc07f0281))) (q (q (w 0x1fe43264a5b80fe 0x297e4de86f094bb 0x298642e832d10bd 0x298419c833f1209) (w 0x1e2440d876e94c3 0x522532c22b14c7 0x1a0c1744a6781ea 0xcc060801694d3)) (q (w 0x141c27084e509e2 0x1eaa535c4bd0a06 0x1b6438b4a6d9022 0x1e5e408879694df) (w 0x1c3c1828a719056 0x29d6034883094e7 0x1dec53bc80f0e4d 0xdf412d4a798006)))))) (q (q (q (q (q (w 0x1fec408877086fb 0xdbe1b7837c8ee3 0x10fc0018a770f6d 0x29de16682e686fb) (w 0x29ee3e0881b0f51 0x15ea53ec2cd0609 0x1cbc3964a7f83c2 0x1cf440987b28e5b)) (q (w 0x19fc2bb472f887e 0x1f043ed84d10e7b 0x78411547c18e62 0x135a541c5b71503) (w 0x1b6c34c4a858cfe 0x7842dc857a950f 0x2a2e1ca83bc9513 0x24b2546c6ab0d85))) (q (q (w 0x1972547c9250bda 0x1b0a139c66304e6 0x183a548c7190d0e 0x84a139c65d04e6) (w 0x96a11ac293046a 0x1f543d7460f8dc2 0x1d3a549c7750dc3 0xddc1cb474f8e72)) (q (w 0x2a560d383c30782 0x21fa54bc3dd09a1 0x1abc5154a9981ba 0x2a6e4f9881c9457) (w 0x1f1c379867b09a9 0x1e3c3998737103a 0x1c9c00147378f16 0x1cec14647278e52)))) (q (q (q (w 0x1ca634f8736851b 0x1a0c39987c309a9 0x1ca437982e9103a 0x1aac2c247378d3e) (w 0x134c53d84268f17 0x2a763a4813e8f8f 0x2a7e14d82930775 0x257a550c5b90855)) (q (w 0x2a82551c9570bda 0xf744874aa180d6 0xf744904aa59216 0xb5417b4aa7924a) (w 0x2aae16a89149553 0x1e723bbc7390eed 0x2ab6182879d8e72 0x243c2bb85b911d5))) (q (q (w 0x1f7426980e31216 0x1bbc40e87330f86 0xb3417547338d3e 0x1e423e1c0e30646) (w 0xb0c05c47398e72 0xf941ef8956955f 0x29e653c82469563 0x1a7c394c72905d1)) (q (w 0x1dee3bd82469567 0x135255ac6810609 0x19ec3774ab79536 0x1a7c3df881709aa) (w 0x2aee33c85769573 0x10fa55ec5b912f1 0xda412d47b78f6e 0x2afe3ff87fc86d3))))) (q (q (q (q (w 0x2b063c4881b0e91 0x1dba561c9a10f51 0xc417c4ac59342 0x1a9c07182ea958f) (w 0x2b2e3ff87ac9593 0x38c54c4acd8e96 0x2b3e1968aa89533 0x2b4603580671071)) (q (w 0xc2a17fc32d05fd 0x1f1a569c6bd0222 0x279c3a44ad581ba 0x1c8c390800295af) (w 0x1c8e1c88ad28e43 0x1aac50381e112f5 0x1dce3ff877295a7 0xe7c38c4ad98e96))) (q (q (w 0x2b7639c8ac895b7 0x1352307c5e90c1d 0x7345644adf95ae 0x1b6438c4ae18392) (w 0x8d60e9823495c7 0xc0e18586770605 0x8ba185c2cd0611 0xc22572c1e10b72)) (q (w 0x1bca39dc73b0f26 0x2064573c2e90cfa 0x4f2398c7310f12 0xfe42714789959a) (w 0x2a845498ae495d3 0x1c40594a9380d6 0x2bb635686c895d7 0x1e4c577c8270ed9)))) (q (q (q (w 0xd9407387288f27 0x17b437747298d42 0x2bce25e84f095e3 0x2bd61ad83590d31) (w 0x2bde2f983630de1 0x1ed621f87b50fa1 0x19121b4c37106d1 0xaac1b8c70b05de)) (q (w 0xa6c54847d18c36 0xd0c02981d30426 0x1b2c199859d0b36 0xd0c481459d8b36) (w 0x25c41ee84f71526 0x1b0c35586ad12fa 0x10344b184030d96 0x2a4e35786c29523))) (q (q (w 0x7cc43a8a911236 0x2a462cd89d30b3a 0xc8c36286af1235 0x21d44988a91063e) (w 0x16762cd89d30b3a 0x1674548c3330d95 0x15342b1459d8b36 0x1624234858695f3)) (q (w 0x2bf61eb84e295f7 0x139a57fc7770455 0x145c3944b01897a 0x2c0e41387d88e53) (w 0xbac582c6810af1 0x20443c887dd160f 0x1e46411881d0f3e 0x15f434084cf05d5))))))) (q (q (q (q (q (q (w 0x1e1c3ec86ef0af2 0x16dc0f086a1102e 0xd1457644cf8bda 0x15f417086f09613) (w 0x2c2e35087db1032 0x16ec1188ad9027d 0x1ac1184b0d80d6 0x1abc3634b0f8b76)) (q (w 0xc7c589c9051623 0x2c5e1928327162b 0x1c7c522ca450c89 0x173c48b86130bda) (w 0x246c36586bb0d9e 0x243c1c2839f0b5a 0x1abc50383171222 0x2c5c363868d0d56))) (q (q (w 0x13ba58cc327063e 0x20a458dc7150a76 0x20ac58d4b1d8d76 0x87c2c887e91022) (w 0x2c7440d87db0af6 0x2c6e35d856d0b66 0x21c54c837704fd 0x1d043a580af026e)) (q (w 0x1eb40d188110ffe 0x12c4217883b0f56 0x17ac0ec86610926 0xb0427b85770af6) (w 0x15243018a3e810f 0x10bc249866109de 0x21c3ed881b0f52 0x175c1608b1b0c22)))) (q (q (q (w 0x242434d868b0436 0x13dc0358915154a 0x283c2d986ad121a 0x2444355890f0ada) (w 0xc9c50386cf0d5e 0x227c12d891b0d96 0xe741ca839b073e 0x22fc48a8109070a)) (q (w 0x1a34357831b062e 0x21e58c8327063e 0x1fb42bd821f0b25 0x1a8c3d787d50fc2) (w 0x2a94487842b0ada 0x1b1a057c90b0b66 0x19fc2c7427f863e 0x2c4c043827e8e83))) (q (q (w 0x21e1928327063e 0x13523d6c6130e15 0x54450647af8a2e 0x2c0c4124a3f829e) (w 0x2c4e177864a9607 0x4da58cc71f0e16 0x20444154b1b95ae 0x2c7e35686c6963b)) (q (w 0x2c862df85710b45 0x1a3435783171209 0xa6413782c89647 0x10ba592c3c1077a) (w 0x29ec2174b278f52 0x2ca61ce890494f7 0x1a34357831b1209 0x37458d84d69657))))) (q (q (q (q (w 0x294c3ee4b1b833e 0x15f4596c6f114a7 0x2cc62a484ee965f 0xe7c1cd85c10c6a) (w 0x2c8c2d185a5122a 0x9fc344868b0d5e 0xc9c18f8087162a 0x19fc3994087864a)) (q (w 0x96a399cb1b0a2e 0xf041de826f06d6 0x1ccc43f8b33837a 0x17b438f806b09ee) (w 0x171448b8a0f154a 0x74c10d820f0b82 0x2454356890d0d36 0x1b3c35586af121e))) (q (q (w 0x6f41c14733940e 0x2a7c59bc3c1166b 0x85412482530526 0x152c44f891b0e66) (w 0x42402783150256 0x1abc27986cb09de 0x74c10d868b0d52 0xb545638ace862b)) (q (w 0xc7c18a86c68e67 0x13ba043c087064e 0x2b1e26183158a86 0x49c567c4c509e5) (w 0x2cee2a5871a9673 0x1944214b3d873e 0xddc12d4b3f80d6 0x154c38d4b4186d6)))) (q (q (q (w 0x2d162e489169687 0x5dc0bf851f02c5 0x5de0de83c304e2 0x1f925a3c6a309ad) (w 0x17b42c886f113fe 0x2adc37949ff8ada 0x1c7c34f86cf0a2e 0x27fe34e89fe956f)) (q (w 0xbda55bc0dd156d 0xb5e12682d703de 0xc9419380871629 0x9fe357827e810f) (w 0x2c5636386871679 0x2c5c13f8b499236 0x1c6258bc327063e 0x2b3409b4b4b8d0e))) (q (q (w 0xc6a5a7c42d169b 0x15825a8c05100a6 0x122431a4b538a72 0x2d5e561842a96ab) (w 0x2d6630e861f1419 0x184c322866f0b1d 0x245c2b6871f0bda 0x281c2d385cf121e)) (q (w 0x1aec36386cb0d56 0x243427b80ae8cdf 0x242c03586ab0d5a 0x1aec33786c7064e) (w 0x2c5c201831f1222 0x19be193827f010e 0x1bbc249850f0ac1 0x245c38f85ed0c9a)))))) (q (q (q (q (q (w 0x2cac27686cb0b82 0x1b3c355890f0d36 0x166c3654b5b940e 0x2d763378087063e) (w 0x204440e87fb16b5 0x16e427b842b0f56 0x10344858aa500d6 0x1aac356890f121a)) (q (w 0x19bc5ae86c70806 0xc9c18f8b1704fe 0x1b22043c087064a 0x20443fd466f8b8a) (w 0x2c5e3f486450ff7 0xc645adc29b0429 0x16425aec697146e 0x11c0a34b17962e))) (q (q (w 0xc645a88b5a96bf 0x2d6e09184f30636 0x51c0a281b7020d 0x8540068005008e) (w 0x2d8618d83190536 0x1b3c309871f13fd 0x284650886f493ff 0x184c2f6871f162d)) (q (w 0x19f41864b178ada 0x1ffc41587990e2a 0x2d8e3f487eb1022 0x268e2bc89a30c89) (w 0x21c25b2c31f0d95 0xf742f688650b9e 0x2d9e2d3857b0af2 0x39c1b28517144d)))) (q (q (q (w 0xf0c1cd8b40944f 0x2d045454b698782 0x2da416082bb04b6 0x289c42981bd1517) (w 0x21642e7886507ba 0x1c7c3224b6b90de 0x2dac43885ed0c26 0x1ffc3fc87c50f1a)) (q (w 0x2d9c3ed87df1036 0x78442f8b3d10ea 0x219c42e856d0642 0x1ab4357887310d2) (w 0x1a1c34d86a90d56 0x1b1c5b285a7063e 0x128c2b54b67863e 0x16425b6c52b16d7))) (q (q (w 0x54427f4b6396c6 0x2dbe54d86f489ff 0x20443ee4b7189b2 0x1bd4529857896e7) (w 0x2dd634e85f703ba 0x2dde4ae85cf1315 0x13642fa84b716b1 0x1b3c40b87bf0dea)) (q (w 0x1f543f04b798d3a 0x2df6511857696f7 0x1a742f6821f1345 0x184c2b68b170e3e) (w 0x20964f48824843f 0x2c624d1cb1d0fd1 0x1ffc3f549e98d9e 0x2c662a685688fd7))))) (q (q (q (q (w 0x15ec11284290926 0x1f9441387a70fb2 0x15b420d8aa50b26 0x15342774b1d921e) (w 0x2c8a5c0c40316ff 0x1abc0f981fb1652 0x1aec5a489049647 0x2c8c58e4b298d7e)) (q (w 0x1aac34d868b1702 0x2c7618f86c70d5e 0x2de45ac84cb09fd 0xaec160825b0692) (w 0x1b9c43f86110cc2 0xe444ce852d0e2a 0x241448d84530d9e 0x152c2a185490a1e))) (q (q (w 0x15a42b58b5b0a76 0x17d405784290926 0x15dc11281dd0bd6 0x1f643e6882b0af6) (w 0x1fa441388110f4e 0x70c18f821b0fca 0x22f448a8909117e 0x106c5528913120e)) (q (w 0x2412112c90f0ada 0x8942c981fb16b6 0x15b445f831f0436 0xd9c5ba4225921e) (w 0x1f2c40d875a8997 0x12dc0a884ff0312 0xd240d084cb16b2 0xb04163825b1076)))) (q (q (q (w 0x11ac330887f0576 0x15ac308850f0a5a 0xe4422a84a916c6 0x7ec48d84530d9e) (w 0x152c2a185490212 0x13bc27989050a76 0x227c112840316b6 0x244c2b68b29163a)) (q (w 0x242448a88bd120e 0x86c503890f117e 0x1a6c346868b0386 0xc7c36386af0d56) (w 0x220443d8b5a844b 0x1f2e0918a4c89ff 0x15242b447cd96b6 0x24ac2298827893e))) (q (q (w 0x15aa58ec7cd123e 0x1592591c4a90a5a 0x2c745a4c5430a3e 0x1e3451384ff1646) (w 0x2a243ef87ff0f8a 0xc7c10d83dd03c2 0x290a27fc3210386 0x2d6c4924a438926)) (q (w 0xc7c27f8b1d91a6 0xc8410d841b0bae 0x24bc4728b5a89ff 0x2c8e190831f0436) (w 0x2c8c27f856d1639 0x1a2c2d382250642 0x175c354869b0d1a 0xc7c36386ab0836)))))))) (q (q (q (q (q (q (q (w 0x2bbc3f242258436 0x1984246863689ff 0x2d6c49147e58ad2 0x894467890d0642) (w 0x1a343458b650436 0x2d9c36386af0d5a 0x25b2577c31f010e 0x248258ec9550b9e)) (q (w 0x283c465832116b6 0x1a34345821b0b9e 0x24b2591c31f0d8e 0x238448b832116b6) (w 0x1a34345821b1646 0x2c8e18f86c70d5e 0x74c149811f0429 0x10e25adc3170632))) (q (q (w 0x41c1f78b7589da 0x140406081750a72 0x15a42b581470292 0x299a5bcc4af00fe) (w 0xc8448d4b8180f2 0xc844974b839262 0x243a5c2c6a9140e 0x87c5c3c9250642)) (q (w 0x1c645c18b850d76 0x2d6c5bc82c90532 0x86c1e083bd04de 0x1aa434686870386) (w 0x1b1c35786ad0d56 0x87a5adc639063e 0x27451f421f8d76 0x2e2e2a585689713)))) (q (q (q (w 0xc8448489151492 0x39c5084b8d8c72 0x20743c6888106ca 0x143c40887ff0a5a) (w 0x15ac3ee87df1372 0x78452485790ad2 0x2e34482891f1256 0x15b42f6821f1706)) (q (w 0x1aac34d8b85170e 0x18e418f86c70d5e 0x26c04e8a789423 0x6240c5814f029a) (w 0xc043e64a498342 0x70c10d8a11171b 0xc7c363868d0d16 0x248c1cf89709423))) (q (q (w 0x25bc4b28321043e 0x175c5ad8a11121a 0x1abc5778b230c72 0x1b1c35486ab0d5a) (w 0x86c5b285a716ce 0x1bc210fc087063e 0x1f344934a118bda 0x1a3435789110642)) (q (w 0xc7c10d86c70d16 0x87e043821f10d6 0x7cc30884030b49 0x126411686470852) (w 0x290c326422d80d2 0x290e367871f0dde 0x29062b48a410ad5 0x26e4577c6110e2d))))) (q (q (q (q (w 0x290424984ab0c8e 0x8b441e8a431706 0x1f143c68a271102 0x1dbc3d487f9103a) (w 0x1f7c40d88110ffe 0x2a3c2be87db0fba 0x248448f892b154e 0xc840f08923125a)) (q (w 0x165c277422d970e 0x266a323c54b0e2e 0x15941de853b070a 0x1bbc378850f06ba) (w 0x1ff43ff881f105a 0x1b3c35e871f0c9a 0x169c18f86471706 0x153444f47fd920a))) (q (q (w 0x206440d8829133a 0x17b4367871f0dde 0x152c5c149b98a76 0x15a42b5850f1372) (w 0x24142f687fd0926 0x2e145c3822d122e 0x16fc2e085a70386 0x1a2434386cb0b8a)) (q (w 0x1abc356869b0d16 0xc5a116c31f0d8e 0x16661cf87190b32 0x1ff61ee85ed165d) (w 0x1fe4408881d1485 0x2c2c2be881b0fba 0x1b3c0f083dd0bda 0x1e3451347dd8e3e)))) (q (q (q (w 0x287c26c49b98f8a 0x13cc2cd831a9483 0xc6a521c1230b37 0x1932585c1f30212) (w 0x290c1164b2385de 0x1b2c363868b0d1a 0x1ffc3ef422d863e 0x51c0148142965f)) (q (w 0x2d9e28784e296b7 0x16fc5c7c6ab0d91 0x2e4e2e086ca9723 0x1eaa116c22d043d) (w 0x1264217864d0ff6 0xa4c1e047ab80d2 0x1c0434982f88527 0x135c28780d10ff7))) (q (q (w 0x1ffc4dc4b9589a2 0x15f40de87df10a6 0x21d42f687dd07ba 0x17142cc887110ca) (w 0xc8442f85a70b82 0x21cc34d868d0d0e 0x78435688670d52 0x2c4442e86ab10d2)) (q (w 0xb0412d47dd863e 0xef41e183950736 0x1b1c3ee86ca972f 0x21c10f822d063e) (w 0x1f761ca825a843f 0x259a5ccc39f062d 0x286a5cdc96d0c26 0x1242d14a1b852a)))))) (q (q (q (q (q (w 0x2e7e30989e8973b 0x2e8637789c50c99 0x1c625d1c499085d 0x2e964cf83c10532) (w 0xa5d3c4630ad5 0x22c51f472d8e5a 0x2ea60d0816702d6 0xaec1e082a10cc1)) (q (w 0x1b3c38f8ba09757 0x2eb62a584f49743 0x27451f83671751 0x1d740c58189013e) (w 0xef204ec1a10eaa 0xc5a1b3c35d070a 0x2b6a149c39b0526 0x1fe432147558d0e))) (q (q (w 0x10fc40d8619092a 0x15f428a85110fb6 0x1a7c1ee85ed0e6a 0x1f6e28b86f28e6b) (w 0x164251fc29d062d 0x152c2784adb8ada 0x206450586449753 0x20c415888709033)) (q (w 0x282e35d89fe9063 0x2652307c60f0e31 0x25b25d7c84f0562 0x15ea5d8c8450562) (w 0x4dc33f874d16f6 0x2dee0cf86a31636 0x2ece4af82b11085 0x2ed64bc82b1108d)))) (q (q (q (w 0x2ede0d983970781 0x1fa23fec69f0ff9 0xc043e547e99022 0x2ee629384e48f97) (w 0x2eee1bc836d04b5 0x2ef635380e70f5d 0x2efe12482530705 0x2f06367871f0ff9)) (q (w 0x19b23b0c79f0ec1 0x1b3c3fe873506be 0x1a3452187cc8cdb 0xc0436386cb0d16) (w 0x2eea39ac31f0436 0x12bc5bc80b7053e 0x1f361e183c100fe 0x173c48882251215))) (q (q (w 0xc7c13f86cb1726 0x2de62cb87168ffb 0x175c5e086471705 0xac441d87cd1216) (w 0x2e1c48687fd122e 0x1a2c5c286ab0d5a 0x1b2c1ae86c70d0e 0xa9c11182290786)) (q (w 0x86c48a822d0386 0x1ff613f8735063e 0x1b1c11286ad1245 0x2e4c2e789271242) (w 0x89618f83210d96 0x267c4dc83771101 0x2f043ef8b830ffe 0x1f3455389210afa))))) (q (q (q (q (w 0x1ab45c38a8f1246 0x1b1c34d8b850d56 0x89449682b1107a 0x70c1e083c306ba) (w 0x24ac15382230452 0x1cd43fe8321045a 0x13ca112c27f063e 0x2ca408480af0806)) (q (w 0x2a9448884f716f6 0x245c5008b931216 0x20ec43f8a990562 0x6cc0e281bd113e) (w 0x21c1148223044e 0x243c18f8b1f121a 0x2ca44ff40af84fe 0x173c2e289171222))) (q (q (w 0x13cc0298214845b 0x245c0848b931656 0x2a945e084f716f6 0x2a6444f822d1216) (w 0xa4c1ce835d10fe 0x2bc1e083c316d2 0x281c48d86cb121e 0x2c54345868d0d56)) (q (w 0x88458f890d0d8e 0xa9c11382230452 0x24541928087120a 0x89418f821b10ba) (w 0x2cbc544408784fe 0x21ac1ee856d1372 0x2be5008b9310ca 0x7140de883110a6)))) (q (q (q (w 0x1a9c05742278d4e 0x1714505886a815f 0x2bc4388bc110ca 0xf0c5b4835d10a6) (w 0x21cc4348875044e 0x1a1c35486ab167a 0x2c7c43386c70d96 0xa9c11182290442)) (q (w 0xc8410f886f10be 0xc7c1128087064e 0x21643e588c2810f 0x21c45f83270642) (w 0x1c6a043c31f04fe 0x19f43668307070a 0x1bf4347858a815f 0x25841ee897a843f))) (q (q (w 0x85e0e982168443 0x1b8a111c1d505b9 0x179431b42258bd2 0x8a62f28630844f) (w 0x1062116c5e50c65 0xf542b942dd87a2 0x10061e784008833 0xff21fdc3cf07f5)) (q (w 0xf3c1ff43fd879e 0x84e0e9821287ff 0x85210cc1d30431 0x179431a421583a6) (w 0x182e2f1860a8ae7 0x7ba306c5e30c19 0x7440f641ef83a2 0x7c60e881f083db))))))) (q (q (q (q (q (q (w 0x286a318c6a915a5 0x17945aa463383a2 0x17ee2ed85fa8c6b 0x80a2fcc5db0bf1) (w 0x72c10342038396 0x8160e58204840f 0xf9a1f4c3c707d1 0x177c2b743e7878e)) (q (w 0x7a60e481e88adf 0x1f0a31bc3230e0d 0xcb439946e38d4e 0x1cce19d8b108e0f) (w 0x87a39ac6a51511 0x1a7c3d7421f8d62 0x1f0e34f89b88f5f 0xb5a3c8c6a50f21))) (q (q (w 0x1a8451342d784ae 0x1f362d48b168f97 0x2f023efc5a913fd 0x113c4da47fd8b6a) (w 0x26b619189ac936b 0x29aa4dcc6bd14e5 0xac43d549ff889e 0x282e2ee8b588f57)) (q (w 0x5da057c671015d 0x1afc5b14177849a 0x289e35a8b949437 0x19b23b1c1c90ec5) (w 0x1cac001466d8e3e 0xe39280028e57 0x91a05fc745017d 0x1e0413542478ef2)))) (q (q (q (w 0xa463c1829084d7 0x10fa392c7b3087d 0x1eec21f47458f72 0x11f63de847c887f) (w 0x1a122b7c7d70add 0x20243424779900e 0x1e0e40686848f03 0x1de2342c80b0d09)) (q (w 0x1ffc3a147799036 0xa463ff82908e87 0x2fa23ec7ff08f9 0x20443c040bf9022) (w 0x1d363ea874c8f03 0x1d623afc7d50ebd 0x204c12347598f3e 0x1c964098724848f))) (q (q (w 0x1d92001c8150005 0x203c3b44765901e 0x1e7e40787a28ed3 0x1caa3d1c7d30f49) (w 0x1f4c3a2472b8fa6 0x1e964a380168e8b 0x5a224c449002d 0xf3c00b43d387a6)) (q (w 0x1ece4a28016879f 0x5a1e2c3c5002d 0xf5400b43d187a2 0x110e221801687ab) (w 0x5a227c44f002d 0x24f400b47b991e2 0x1ef649a80168f77 0x5a3e9c939002d))))) (q (q (q (q (w 0x254c00b47d5929e 0x1ffe4a580168faf 0x5a403c91f002d 0x218c00b48099282) (w 0x203648480169017 0x5a407c841002d 0x542294017910a 0x20464638452802b)) (q (w 0x114a005c00b08a5 0x237440840118022 0x1e9646e87a488a7 0x1eca20cc1d70831) (w 0x23141e247b391b6 0xf560eb83d4878b 0x15ba383c6af0e0d 0x22ec3dc456f839e))) (q (q (w 0x1eee46987ba8f73 0x1f4a3dec8cb0f79 0x23943ea47d3919e 0x1f5e47487d68fab) (w 0x201a3ffc8e10ffd 0x235c40448079186 0x202e42c880a9013 0x203a406c8bf1019)) (q (w 0x21ec00b480f906e 0x1f3635d87cc802f 0x26d23efc6bb0fbd 0x16ec3d54811888a) (w 0x5de1bb81768f57 0x2c1a336c5b50cd9 0x7842be481383c2 0x13041f983d2902b)))) (q (q (q (w 0x1acc29384e509c6 0xb441678a789037 0xb9417481df106f 0x2dcc58282e69083) (w 0x1bc4411881d0e72 0x1a840f085b70bda 0x221634e8a1090c7 0x230e2a2854f0021)) (q (w 0x231e305827b0e01 0x139427184690d22 0x23c629384eb0d66 0x242607780fd0f71) (w 0x176c13184591419 0x244248fc5790af6 0x258a49ac9170c26 0xbea49cc97d07ba))) (q (q (w 0x231c37e41eb83d6 0x231e24f856085f7 0x27c0c48b890315 0x45c3dc418b8316) (w 0x45c406493d823e 0x1dc43264941823e 0x1e345978578928b 0xb9c4a5c679128f)) (q (w 0x78435285b710c6 0xe8c1e0494f8bda 0xae415f87dc92a7 0x253a3eec3c3077a) (w 0x13ca431c8630cfa 0xc417b494f8212 0x28463d083e6936b 0x26bc2bc86790ddd)))))) (q (q (q (q (q (w 0xdf2535c69d1342 0x134a1bec4b9096e 0x2b5c2694a7381ba 0x28f41744a89827e) (w 0x2aca51eca1d13ce 0x29e239bc7370cfa 0x1c6a559c1f703fa 0x9dc0f74ad38db2)) (q (w 0x1a4c17b82f90062 0x96a582c7030e02 0x1c9a15fc2bf0572 0x7ec2c84b07821a) (w 0x13ca58ac56d0c26 0x36409f4b178d22 0x2ca60fd8ada81b3 0x2cae0e581c90455))) (q (q (w 0x220259ec74f1005 0xc1a5aac83d0372 0xc625acc10d05a6 0x15745694b63873a) (w 0x15dc2f589fa96f7 0xf1c1e6893b12a2 0x1a0c33a8306970b 0x1d1c4f389a709aa)) (q (w 0x2e2608881390e92 0x164a5cac6dd0e01 0x4041e24bc183f6 0x1af458a4bc381e6) (w 0x2f162358700962b 0x27da5e3c4091349 0xf742174bc98a62 0x443eb4bcb80d6)))) (q (q (q (w 0x163a5e6c9930016 0x23425e7c56d0c26 0x2f460e481cf0af2 0xc1a583c113160d) (w 0x4a44fe4bd38222 0x2f562f6857693fb 0xf1c1e6893b129a 0x1784378898c97af)) (q (w 0x1b3c4424bd98bb6 0xefa5edc96f12ca 0x1ae44e14bdd870a 0xa0c142870c9387) (w 0xf2c1e384d097bf 0x1c943f885fa97c3 0x91c3c24be38bb6 0x103427742b5856a))) (q (q (w 0x17ee13185fa97cb 0x2f9e1e483c71541 0x1f525f4c5df0af1 0x8ba5f5c12d024e) (w 0x164a5f6c1cb0392 0xa0456d403f807e 0xf401f4bef850a 0xfe2ae88b4807b)) (q (w 0x26625f8c45707cd 0x15b42bb403f807e 0x2fd6035822e97e7 0xdd417e86930e01) (w 0x136c3fa4bf78d6a 0x1c2a3fac5db0bf6 0x10b25fcc5e10bba 0x176c5f44bfb80d6))))) (q (q (q (q (w 0x17dc13086f097d3 0x2ffe55d86f097fb 0x1352010c021045d 0x1eea05ec0d5017a) (w 0x300600580150022 0x13d2601c4bd13d9 0x14ec27a4c058212 0x2772603c1090806)) (q (w 0xfe4cc88b5007e 0x302642882c7132d 0x302e2ed85df0aed 0xf42606c1110611) (w 0x1fcc2fc4c0f802a 0x83c2d045f98e8a 0x4b427946258c4a 0x19c43884745881e))) (q (q (w 0x1c4e4d187118e26 0x1fce21781110f11 0x8c2608c6bf1651 0x2b2c2174c1389fe) (w 0x19e437a4c158e96 0x267c3074c178af2 0x1c72307c2c10576 0x2b141174c19874a)) (q (w 0x306e2b681fb0af6 0x15da60ec1fb045d 0x11e42c94c1f94a6 0x1afc2b685ad1652) (w 0x100c27a4c2183f6 0x26a43914c238212 0xff2612c111027a 0x309e27284e708ce)))) (q (q (q (w 0x7ba614c00701e6 0xcb43578aa90e0e 0x13bc028812e8e0f 0x30b61968b109857) (w 0x119c617c00b07f9 0x1fba618c4e509ce 0xa343b64c338f3a 0x2fb4562857a851b)) (q (w 0x2f3261ac1c9039e 0x253a5e6c993002a 0x1574453494f8806 0x15744514c3792c6) (w 0x304c2c94c3992a2 0x16b42b686bf03f6 0x30ee3a681349827 0x16ec55e4c3d8f36))) (q (q (w 0xb0415d825a957b 0x7540e882f68583 0x3106088892e987f 0x303e204840f181d) (w 0x262c00a80110ffd 0x3ce07983d09887 0x10ea4e1c4bd1385 0x114a622ca190802)) (q (w 0x311e00b83d10a46 0x168c2cf829d0425 0x304e1588c129893 0x10da625c5e70831) (w 0x10da015c43d0056 0x26d417c4c4d8802 0x313e150822c936b 0x27ea628cad314de))))))))) (q (q (q (q (q (q (q (q (w 0x30ac2784bc5978a 0xfbc25384389857 0x30cc181407580ea 0x2b6c10e864487df) (w 0x13d2253cabf0af2 0xf4a629c40f025a 0x1b3c3854c55898a 0x3166201843c98af)) (q (w 0x1a741ed85f50aed 0x2f865f089368beb 0x1cac58382010611 0x163a62dc77d0ef6) (w 0x24ca23bc47708ea 0x31761e483c7084a 0x316a62fc55509dd 0x18442c84c5b8d7e))) (q (q (w 0x16762ce85a098c3 0xb72631c7090b3e 0x319e2cb8c658912 0x146c060800b07a1) (w 0x14427084e70a4a 0x31ae064816298d3 0x145c636c9f11201 0x31c624d856898df)) (q (w 0x1b3c4e34c738aa2 0x28a4e3c71f0c26 0x65e0cc8197053e 0x5263ac44b0a8e) (w 0x15340cb4c7798e6 0x30c63a8c770882 0x51c037807f0f72 0x23f408e8b5b0286)))) (q (q (q (w 0x53405f4197863e 0xb7c4f88bbe817f 0x1c7c367837098eb 0x1b1a1b8c6bb0c26) (w 0x17b41b889031696 0xa6463a837b1202 0x169c50088ff0592 0xef41e0826f054e)) (q (w 0x172c47b85c511f2 0x1c625a5c53b0d96 0xdc4481854f045a 0x2eec1aa89010bda) (w 0x14ec5a582b9057e 0x280447f88bb11fa 0xf0415385a7077a 0x172c47b85c511f2))) (q (q (w 0x2c08343558d96 0x3045df85270a3a 0xb240a4814702ea 0x12bc24d84a3086a) (w 0x9bc1aa85690aca 0x23f41de86cb0782 0x5d618f82df1402 0xc7c0ba8b1111d5)) (q (w 0x1a2c3468b8c82eb 0x15a22a7c6c706ab 0x1a2c2a584ef0862 0x1b945df83ab0d8e) (w 0xf0c63683510d96 0x1b2c2e282a70a9e 0x1b3c52f870c9697 0x17b448186130e3e))))) (q (q (q (q (w 0x293c5a089010746 0x23f447586a51696 0x172c47b83851176 0x23b435f83c306ba) (w 0x280447f82a70a9e 0x2c4436585c511f2 0xa7c02580a4949f 0x5cc04c404b891e)) (q (w 0x2dc138802d08da 0x5240a3804b0166 0x12bc03f85690ad6 0x1ee40198b748097) (w 0x5240a381210182 0x26635684e680ff 0x9341a882c90785 0xb6c58f8b6082e7))) (q (q (w 0x9c645d8733127a 0x1ee4138854b0755 0x15a403f807900de 0x12c0b986cb0b8a) (w 0x152c38b407f9402 0x123e363868704e3 0x51c24781230755 0x1fc24d8435045a)) (q (w 0x1b2c2e28a0102e6 0x1b3c522404b8096 0x31b403fc5ed0e3e 0xe8c48186bb0c26) (w 0x23e447b8a4f0096 0x1b2c2d385c50b96 0x23fc0cb8175070a 0x522025c31f1402)))) (q (q (q (w 0x1c0207dc07901f6 0x70c02541738abe 0x5d629384e28097 0x27c20cbc5fd0df9) (w 0x166c5c64435863e 0x24f655f864a891f 0x2dc2522c50f0ac9 0x1bd2527c6790cfe)) (q (w 0x28a440f84d90cf6 0x297e2bb87e1165e 0x21f41b28517149e 0x23ac09087b901ea) (w 0x1b1c06880c10d5e 0x70c18f8149028e 0x240447f85ed0d3a 0x23cc47b83dd086a))) (q (q (w 0x28a426c4b4b8096 0x15dc33d87e116c3 0x2dc634e8a4f0dea 0x145c17a80f710f9) (w 0x76417086ef11d6 0xc7c2bb857d0cf2 0x23d207bc35d0d3a 0xc7c5a582f5963e)) (q (w 0x242609089089697 0xc7c5bac6ab0d8d 0x274a5a5cb4b18eb 0x2d2e5a58c778b4e) (w 0x22ec307865513a5 0x319c38b4c7991fa 0x152c63ec4ef18f7 0x304083800518ff)))))) (q (q (q (q (q (w 0x5240a386870d16 0x2d044e986c7163e 0xf041e183a306d2 0xc7c45d88fd18f2) (w 0x31e65a581c30096 0x32061a8811d0755 0x2efc07a81210f71 0xf0463c84351902)) (q (w 0x5240a380c10786 0x1abc091831f0386 0x70c18f81470d8e 0x7fc1008a789903) (w 0x1f2c18684b903ca 0x27cc4ed87970f02 0x21f422a809d1907 0x3d40058391059a))) (q (q (w 0x1ee444e88eb0032 0x4742a488ed0d5e 0x140409186c70242 0x15b41ee853b0a1e) (w 0x23dc2b4856b0d76 0x2e4c2e4865b11f2 0x23ec47788b913a6 0xd2416388390d9e)) (q (w 0x34445d88fd0582 0x23cc34f81090182 0x2d2c21a89010096 0x5246408c791206) (w 0x196e0e1831f028e 0x51c32d890911e9 0x196e0e1831f0292 0x1524484c04905b9)))) (q (q (q (w 0x320a5a5c4f109e6 0x39c160809d0692 0x11ac43e8bab0fca 0x12a42b5850f0a5a) (w 0x23bc45c88fd08aa 0x1c2434f88bb11f6 0x23e42b682cd0d9e 0xc5400547e58722)) (q (w 0x1f9444e431585ba 0x20e4413811d062a 0x4643dc801900e2 0x175c5a58109008a) (w 0x23cc47b83dd11fa 0x26bc07b8884862b 0x27d207bc5ed1342 0x20a44ce47e5823a))) (q (q (w 0x23fc476871f01ee 0x24043678b931486 0xf7434689d3086a 0x12c47986ab11ee) (w 0x1b1c34587e5113a 0xc5447640f7863e 0x240402580f7171a 0x274c32d81c3086a)) (q (w 0x23ac355868d0d16 0xc5618f86c70d5e 0x1ee45c980710965 0x118423f811905ba) (w 0x13bc2b484f100a2 0x31e6363868b0aca 0x3dc18a86bb11f1 0x12c18f8c790a76))))) (q (q (q (q (w 0x21207bc65b0386 0x12c425480110016 0x2e760238b9c862b 0x31e207bcc7701ed) (w 0xc7c07b89030a96 0xbd432d81c30096 0x11c0a2404b863e 0x19444fd40f78636)) (q (w 0x2b8c3148bbb0776 0x48c51b84f285eb 0xddc5d28b408cb7 0x31de2e58b8e974b) (w 0xb7263cc43309e5 0x13cc640c4f1090e 0x10142c74c83898a 0x184c3884c858c2a))) (q (q (w 0x50c0228148990f 0x1c843d083e89913 0x1e863518a9687d3 0x1b1254bc5710b0d) (w 0x15c43c54c8b8b92 0xa8451f4c8d8b7e 0x323e25e84f2947f 0x852539c3dd14e5)) (q (w 0xc6451f8c91809e 0xe7c3aa8b990b32 0x1abc475832311da 0x216c18f86870d1a) (w 0x14d44e74a3f8096 0x1aec3d64c9386f6 0x322e3558c8a8f5b 0x6e60dc82bf0785)))) (q (q (q (w 0x2f562b6869d17a9 0x1eb4177c2ef0c85 0x12f42704c958c26 0x32661f884e0992f) (w 0x4da64dc0671745 0x20e443e806701ba 0x216c0ce81c5037a 0xe543194c9d8096)) (q (w 0x149c38146339552 0x327e25686649553 0x1b3c28b8365137d 0x170447c49bf8d4e) (w 0x18442f58a0b0cbe 0x1bd422e8151029e 0xb040b581670e2a 0x23fc3ac89bb1042))) (q (q (w 0x1c7c3e487bf1452 0x145c1b289bf14e6 0x23bc45c88fd033e 0x1b3c07186a71176) (w 0x29b44154ca189ee 0x12642da899b085e 0x20e447f80670e3e 0x6f41bb81b91516)) (q (w 0x13dc1ee8ca110fa 0xe1418f8b1f11ea 0xe7444e839f1206 0x23f41ca825b04ba) (w 0x23ac19188ed0736 0x22ec025885b04fe 0x6f41538b688373 0x26fc47c887d06e2))))))) (q (q (q (q (q (q (w 0x1c7c2f685a70b8a 0x23cc50088ff0d96 0x23d445d88fd0372 0x240c1c2831f163e) (w 0x23ac19188ed073e 0x6e6025885b04fe 0xc7c0dc8b7511ed 0x1c320dcc31f18da)) (q (w 0x184c5e789bf9346 0x171447f88f90e3e 0x1b3c2d3831f1402 0x1f0464e8a449943) (w 0x1a9c41788290e9e 0xf7427b86cb0b4e 0x9fc4758b1f11ea 0x1f0618f804b10b6))) (q (q (w 0x27cc64e8a4509a5 0x38c411881d0e9e 0x23ac58f88f509ee 0x12c42d831f04fe) (w 0x1c3430d866c948b 0x17b444287c105c2 0x23ec47788b90e3e 0x23f41ca825b04ba)) (q (w 0x13dc36788bb0736 0x2c7c47a83dd148a 0x13bc2018ca111e6 0x27c448086ab11ee) (w 0x13c408483850d96 0x240c18f86c70d16 0x23ac19188ed073e 0x14ec025885b04fe)))) (q (q (q (w 0x6f45a9466d8372 0x112c413849f0f83 0x23fc2e082dd0882 0x4b42018ca10cda) (w 0x240427884ef11ee 0x1b2c4f8868b0d56 0x2c7c0dc853b0d8e 0xe7c4818385063e)) (q (w 0x9fc475832311da 0x135a0dcc04b10b6 0x23cc27b83dd16fa 0x169c2e289010bda) (w 0x1b2c4f888ff11ee 0x1aec47c8b931722 0x240c0dc86730cea 0x23d407186a7073e))) (q (q (w 0xc7c19188ed163e 0x9fc475804b10b6 0x15f41708bfe8373 0x1f145148b2f1042) (w 0x145c599887c85c3 0xf7410782e109a6 0x23f447985d709ee 0x23d407186a71176)) (q (w 0x1a3418b85a7163e 0x240c38f86390372 0x23dc2f686cb147e 0xc8c47686c70d56) (w 0x216c13f88eb063e 0xd7454f42e18096 0x171447c82150fbe 0x240c35588f705c2))))) (q (q (q (q (w 0x13c0f986cb147e 0x1b1c3468319062e 0x9fc475832311da 0x6e418f804b10b6) (w 0x2a7c59a829285c3 0x170410a824904a6 0xc5c02782e111fe 0x1b1c365868d0632)) (q (w 0x23ac19188ed063e 0x6e4025885b04fe 0x6e618f8c6d0dca 0x145c13fc4f714e5) (w 0x19b61ee84d285c3 0x20862b685a90af1 0xc1251fc4ad0ad1 0x2532522c1cb039a))) (q (q (w 0xcc2724a738d9e 0x2cd63568b3389c2 0x2d4e097818d0ac9 0x2d4a636c33b120d) (w 0x142427880c90262 0x15925a9c50b0a0a 0x14142848c9d8386 0x299a282cb5310c2)) (q (w 0x171c16e4a6780ee 0x36c09c4b538baa 0x1abc5e184e49943 0x328e50f82e89787) (w 0x138a652c4ad0ac1 0x228a653c0ff07e6 0x1c6c05783a50222 0x30ba057c6cf12a2)))) (q (q (q (w 0x152c4a84ca987f2 0x25e04b81789957 0x5e60db81af02b9 0x32b600a800b0789) (w 0x12140cd4caf893e 0x39c1744cb18ad2 0x9de13b81ec9967 0x50a65ac37b0e05)) (q (w 0xf245e04cb7835a 0x12a46574bc1879a 0x1acc29a8704995f 0x31360158c4c9973) (w 0x1ac436c83790dfd 0x14c43804cbb8c0e 0x57c0ae801506a6 0x267c569855d0ab2))) (q (q (w 0x231436c8cbb1926 0xf12649c6b71286 0x2ee265ec0c301fe 0x118c6544bb98d66) (w 0x15ac40d81750aa2 0x5840d48cbd0aca 0x1c0437e835302c6 0x23142938b350d22)) (q (w 0x206e1e286a91286 0x29fa654c5c5127d 0x1f8a53fc3cd078e 0x118c0054aff95fe) (w 0x32f62b2856b0aa2 0x32f265fc33b1369 0x1b740b183c51286 0x1c0436e8163034e)))))) (q (q (q (q (q (w 0x14bc1bd86a90e06 0x12842b441a78a0a 0x24ec2fe82c9197b 0xd0c17588ef03c2) (w 0xef41df8739063e 0x13640d985510f92 0xf1c1e586a701ce 0x3306166850f1106)) (q (w 0xbac661c7390fc5 0x330440d8936998b 0x1bfc483846b0016 0xd6c1ab8cbf0e02) (w 0x934129835906a6 0xf140d3816102ba 0x1aa4282891d1286 0x13c424384f2834f))) (q (q (w 0xd140e181429037 0x11ac40d80149983 0x1aa44a187010dfe 0x241a663c0c9019e) (w 0x6ac52c4cc9867e 0x29662e786c28357 0x274617489d102cd 0x332e402878705d1)) (q (w 0x285217cc33b05f1 0x27d40af4ccd8a62 0x1b7406480cf199f 0x334e191830699a3) (w 0x1b1a66ac2cd0222 0x14d450a4cd7868a 0x1e543bc86a7126e 0xf2c66b886119aa)))) (q (q (q (w 0xe4416686a9079a 0x241c66881551146 0x1b644a886bd05f2 0x30c3548cc70d9a) (w 0x171436140cd819a 0x331e28784d882ab 0x1a9c0738a4105d1 0x8ca520c3c70796)) (q (w 0x1aa46664cd18ede 0xd4c1bd8cce999b 0x69c06780c9019a 0x2742066c505123a) (w 0xb34350836501b6 0x139423384e6819f 0x274620989a4834f 0x2f02667c55909e1))) (q (q (w 0x201266cc6bf0b66 0x6d40a14cdb859a 0x252266fc34519bb 0x250c6574ce197ae) (w 0xd6c1ab871a995f 0x31ac0618cde99c7 0x163a0afc16302be 0x1a745eb4ce59346)) (q (w 0xe940af4ce79276 0x1a1c2a5871b19c6 0x1f620afc3450d8e 0x1aac5eb890719b6) (w 0xf341e5869b0d5e 0x1eb2674c6c719b7 0xf2438f861319ca 0x2f02672c6cf079a))))) (q (q (q (q (w 0x1de449f88ef0fce 0x25241668b930ba2 0x1a6c3578cdb120e 0x254435e86cf19ae) (w 0xd144e985a702be 0x141448e83cd0796 0x228a0afc0cd129a 0x1e74675c7230a9a)) (q (w 0x21c5e081fb0fde 0x33b635e85d111de 0x241c16686a10ef1 0xf341e587e70676) (w 0x23ba677c6cf0d7a 0x33ce5e08cf18686 0x1b2c677c6bd19de 0x29fc4774ced99da))) (q (q (w 0xb3440287d90686 0x1abc35589071276 0x17045c986c30d36 0xf341e58ced127e) (w 0x241a676c6cf0d7a 0x21c0678cf59622 0x5bc28788ef1106 0x15a42b085d1033a)) (q (w 0x1b0a67bc14b0d96 0x33c6364cf98b82 0x6740b7850f1106 0xc7c0a585690ac2) (w 0x32bc6768cf7019f 0x25343678ce88297 0x16fc361416f8d7a 0x2f045eb893f19ef)))) (q (q (q (w 0x1de440287e70fb2 0x23bc48382cd0d42 0xf341e583430676 0x1af44a686cf19b6) (w 0x52c4a4816f19f7 0x2534282815f10c2 0x24ea0a5c91d019a 0x33520b7c5b7151a)) (q (w 0x15344518cfd8722 0xb3435087830f3a 0x1b3c35e83cd0796 0x33fc549890699ff) (w 0x1a843424d018b4e 0x1af41e683cb059a 0x32bc06746858d9e 0x23bc0b789489a07))) (q (q (w 0x340436583431a06 0x141448e814b0b4e 0x57c43080cd129a 0x1c6c0c8812e8297) (w 0x1a2c5d4854b0192 0x25440af86c30d0e 0x28d45e0416f8296 0x1b34577419197ae)) (q (w 0xf2451988050b1e 0x2ba282c3cd0796 0x1f9c3ce87790d9a 0x17344778bc10fde) (w 0x1afc28287d917ae 0x152c2d383cd0796 0xb344a686a10646 0x2be48e8861120e)))))))) (q (q (q (q (q (q (q (w 0x220c35685291429 0x34407180db126e 0x2524057893e95df 0x340e2e485bf1a03) (w 0x331653f81e11989 0x23bc2e385d11a01 0x2bbc681893b198a 0x1a84191816f0b4e)) (q (w 0x253448e8907059a 0x25440af8861019a 0x13dc5ab40cd8296 0x25244998bd700d6) (w 0xf1c1e485c10b8a 0x169c4a6869d0aea 0x57e19d86c68297 0x58a066c7330199))) (q (q (w 0xe940b1416f8986 0x338c34884c30e36 0x2ea40948c2a95df 0x334006854b15de) (w 0x1442784aef8262 0x127c0084b5789de 0x33e4a180cf0952 0x1b1c0678cfb1291)) (q (w 0x169c5ab868b0986 0x33ec67440cf929a 0x169c0678ced1292 0x2bbc4a8894d0d9e) (w 0x1592067c91d019a 0x50419f81070a5a 0x10540088179028e 0x2d5c27a84c30092)))) (q (q (q (w 0x484002800d1286 0x1bc18a856a8283 0x14b40a3894900da 0x5740088cef19ca) (w 0x5e42a6854912a2 0x48400689430a96 0x169c18ac5090a76 0x2672577c94d0282)) (q (w 0x25444518c2b8e3e 0x1f644dd854b0a9a 0x24fc2e0894917ae 0x24dc34f85a715de) (w 0x2bbe4a681410a76 0x2bbc2df8315127d 0x5064a685a70282 0x30e42e48ce51291))) (q (q (w 0x57457a81811896 0x440d380f902c2 0x142420b8415127e 0x12f45ab84f30a76) (w 0x218409081410d5a 0x24744a1894d019e 0x33e2d380cd001a 0x5841fa841915e9)) (q (w 0x333429880f909c2 0x13cc20b84150022 0x1424354800d0242 0x58a0a0c4bd16ae) (w 0x3420c8af50a9a 0x1aa425e8b570a12 0x6064a180cd019e 0x1e746498ceb12a1))))) (q (q (q (q (w 0xc945e081fb0fde 0x24fc0c085cd11de 0x2d5c28485a7123a 0x33c0a08861097a) (w 0x182a0a0c943019a 0x14d465c84e108d2 0x574126835306b6 0x16fc279819302c6)) (q (w 0x14240a084170b82 0x33400684bd16ae 0x241a0a0c0cf0d52 0x4ec53f80d105fa) (w 0x1ec43d4874f1342 0xc9403581818856 0x424090886109ee 0x64e35183c70792))) (q (q (w 0xc9403581110301 0x1a8c1e383c909ee 0xb5e19f82d68303 0xc8466280d119bd) (w 0x218416b8907059a 0xd4c0f781930302 0x58c0ae824d06b2 0x14006891d1146)) (q (w 0x33c35485a7019a 0x171449985c711de 0x24dc2df893b0d46 0x7ba0c0c54d0282) (w 0x4a40c98163049a 0x345ab84f50d2e 0x58e49d88ef000a 0x13d40b18129136d)))) (q (q (q (w 0x33c354800d0302 0x171449980cd082e 0x50449b85bf0b8e 0x2d5a0b1c91d0b4e) (w 0x3340b1850b0a12 0x1aa41a986fe82c7 0xbf40b887048303 0x130c0c0816106fe)) (q (w 0x7642f586910d2e 0x15ec2bb8b57120e 0xf1c49d86a314fe 0x1aa42d3800d079a) (w 0x105427a418191de 0x14ac0ae80110252 0x21820aec00d0a5e 0x5e462e819389ee))) (q (q (w 0x5742b085650926 0x130c499800d1286 0x6042e5815d96ae 0xd1443041818b4e) (w 0x2544451872305af 0x152c2a6808713e2 0x2684370818103f6 0x1fbc3f387ed0f3a)) (q (w 0x6062d388ef1782 0x220c19e837f144d 0x135c07180dd120e 0x24cc1e383cb09ee) (w 0x173449d86a30baa 0xd1c36343158f8a 0x1aa418a886106b3 0x1fac5e78caa862b)))))) (q (q (q (q (q (w 0x24ec2d383c9062a 0xc562e889490b9a 0xe043f389a11709 0x184412d81610b1e) (w 0x314438b82a10896 0x254436c8ad319c6 0xf344a188c50792 0x5720b0c93f0d52)) (q (w 0x5845e787ed0dc2 0x24ec4a486a3062a 0x6042e685d50ba2 0x50449b8163127e) (w 0x24741e485a7019e 0x2d5a067c0cd001a 0x14144a84141897a 0x58634586c282bb))) (q (q (w 0x124279416396ae 0x5e436481470d16 0x5e60068121068a 0x24ec07185ad1989) (w 0x1b0c35686ab126e 0x23bc48382cd0d42 0x1b2c18f83430676 0x58c284817910c2)) (q (w 0x58c4eb894c82c7 0x58e06780cd123a 0x420bcc6890d85 0x13cc27a84810986) (w 0x11c027843d1432 0x13c0b084f28303 0x24fc0bc84170b46 0x33e06680cf02c6)))) (q (q (q (w 0x5ba0b0c04f09e5 0x152c0948b5719c6 0x24fc4a88417175a 0x247406786bf0d7a) (w 0x241a066c0cd001a 0x29cc66d40cf8d0a 0x1b2c36385a70d52 0x1aac5ce8c4482c7)) (q (w 0x104436186890d5a 0x15920b7c0050b8a 0x38c26b42a18352 0xc561e383cb0d4e) (w 0x16d42128ac317ad 0xd6e1e383c91276 0x1b0a178c2f10b0d 0x5d627581750afe))) (q (q (w 0xe0638b8c4f0e35 0x64217cc6af05f1 0x24ec4a488ef0d3a 0x169c2e585cf0baa) (w 0x1acc5e44191929a 0xd941744411897a 0x106632883be882b 0x2d5a0cbc6b1032d)) (q (w 0x2e9c381442b8d22 0x14262a689fc89d7 0x5ea285c2cd05d1 0x241c44181bd06e6) (w 0xc5428780d101ba 0xf1c1e58be109ae 0x44657417b926e 0x14c61f884e2862b))))) (q (q (q (q (w 0x32b2328c4c109c9 0x250c18a46858022 0x250c3424315893e 0x1c162a18a388d0b) (w 0x1fb62a185490d09 0x26de2a286df0a19 0x220c4fec3651481 0x14ac296894d1433)) (q (w 0x1a4437e4a278a1e 0x117c2318a3989c2 0xcfc3634a418d66 0x338253fc6af14e7) (w 0x2cbc2d385cd0ba2 0x21c02587c50d96 0x39c4fe84d9063e 0x1a7c1e383cb059a))) (q (q (w 0x29fc483404b929a 0x14b449b88830096 0x27f628785250a56 0x27f4577c1c30ad5) (w 0x33540328c3c93fb 0x25441a186bd11de 0x444191854b0d8e 0x1b1c1db89ce95eb)) (q (w 0x36c57a839112a2 0x6f441f88a31106 0x15ac0ce81c50366 0x2184354852b0ac2) (w 0x32aa4e7c91d13fa 0x2bd64a6891d19fe 0x289e2928a27126d 0x273c5138af50ac1)))) (q (q (q (w 0x27f443082cd0646 0x2540be49cf923a 0x273c3998906812b 0x27f635f8bc0939f) (w 0x6f4513c7ed0ad1 0x36c16b4af5939e 0x1a946628af51106 0x24ec19d8907059a)) (q (w 0x24744fe893f0b7e 0xb5e18f85a71466 0x33c20aecbcf02b9 0x141216bc6c705ae) (w 0x1afc5e789510fda 0x141649d8a330792 0x218444181b7144d 0x21c662814b01ce))) (q (q (w 0x141449f85c711de 0x241c49b893b059a 0x1abc35686a90d56 0x273c48e82d70d36) (w 0x16a4679414b8b4e 0x286216bca330d7e 0x26dc282c50f0a3e 0x27f6631862b0d0a)) (q (w 0x254435e86cf1009 0xb3416b893f13fa 0x241c49b894d1276 0x1abc35686a90d56) (w 0x1b0c344868b0d36 0xf2c0a586cb063e 0x273c066891d079a 0x24ec2db8cf08297))))))) (q (q (q (q (q (w 0x1a6c35486ab17ae 0x24ea16bc6cb0d86 0x1aa43558bd70b52 0x1f6416b49fd8d36) (w 0x2d0c45142d78296 0x21840578c0d0db2 0x1e7453e8385068a 0x1afc0fd8bc10fde)) (q (w 0xcec48382cd063e 0x169c3ec89fd0d8e 0x286648e814b05ae 0x149c1ae8637126d) (w 0x1b6435282fb170a 0x173443080af1276 0x241c50c88ef068e 0x24744a886c70676))) (q (q (w 0x169c3c38639139e 0x52c3ec89fd05ae 0x28660d98b18815f 0x7ec53e83911146) (w 0x1fbc3ce834311de 0x169c05786130b1e 0x247435f83c905ae 0x1b1c636831f079a)) (q (w 0x2be0a587d913fa 0x30a40d8812f09e1 0x24dc41f8141097a 0x15a421484f70932) (w 0x21843f6806b17ce 0x241c35786c7067e 0x24cc49d88ef0e6a 0x24fc2e285bf0b8e)))) (q (q (q (w 0x1f6416b85a7015e 0xf1c1e4814b0f4e 0x228a057c9cf079a 0x14ec2a387150722) (w 0x1e0441585050ac2 0x1a144a886bd0d9e 0xb3430886230c42 0x241c49b894d04e6)) (q (w 0x1abc35686a90d56 0x1704361831f0d36 0xf341e589431726 0x30340888c3c8297) (w 0x20fc45180db00ca 0x7ec0e281b31106 0xc7c35f88ef037a 0x247448382cd033a))) (q (q (w 0xcec1a2834310c2 0x52c49f87ed0ad2 0x24744e780af1292 0x268439a8cf48363) (w 0x24ec4778cd90fce 0x28042e485d11266 0x52c49f81b10d96 0xf341e380af1292)) (q (w 0x2b52057c9cf123a 0x147c49b888309ee 0xf1c1e4850f0a36 0x132434f817a8297) (w 0x109c3d489e7019a 0xf241e380af0926 0x33c4a8417b80d6 0x24dc25f89b71786))))) (q (q (q (w 0xf2421386e102f6 0x52c066891d078e 0x33e057849300d6 0x24dc26189ff0a19) (w 0x33446280cf09ee 0x2bc249806b0296 0x52e2618b56819f 0x3bc1e240cf819e)) (q (w 0x146c25f8b3309ca 0x1b1c0258cc882f7 0x12e287851f1106 0x52c0bd8937193a) (w 0x247449980cf10c2 0x644654417b8dca 0x2f920d8c6c30323 0xb5e35f893f0986))) (q (q (w 0x1b9448e817b0362 0x7cc2d2893e82f7 0x1ddc519823119b2 0x1a421487b10f4e) (w 0x24cc41f85bb0562 0x1284241847f1292 0x5ec34283150936 0x124c48e83c70792)) (w 0xbdc087015e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019703812),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(16,732891937394475107831146151941),(21,1044949476249747589),(30,108203214755541699262603271),(31,1135044553507569694),(37,623995532429275403945175965751),(58,923348437818286213),(63,2576175540341064627155385100779568),(67,466985),(74,66498484090639526938230929),(75,4462669916623847844076646281920645),(76,117112082825364),(78,314292731255246468189317730161955249549109068986220561),(87,13960134723),(94,841834288957424684238159142931),(95,1042370297902406326266942881811),(102,12215083075),(103,4949457654863854094019052209250329),(108,693273020434023943173495128069),(121,64382642513860942950875268),(123,55617340012328776111390855),(125,7416419879479216906373),(160,14899912839),(165,14899961991),(170,16376455369),(171,9224371956933029240979),(174,4605591204734474957207696851929431315518611506),(175,1999029),(176,115462009839751),(177,6788973841156560937015),(183,15503794311),(185,9335178535359261147297),(186,9335151505514958594196),(187,6789181028732605989010),(188,1900771),(189,604183051671347003814115303465),(192,8634121172123827626119),(197,26125523834744210752942738446213621525698821931025),(200,9298208462371629326391),(201,684596077332602947),(203,1139548160853319900),(211,1098995421161300116),(213,7416307274094698725521),(220,11274756136),(244,10773348923201055662084),(245,73751264213560905203613829),(246,810742502202318980),(247,1026915284316102788),(248,1026919682362613892),(257,10846928735012546469894),(258,10847144907794660253702),(259,10847144912193109417990),(260,7010591510958125162646),(261,6789226075724801294471),(265,819750800968704134),(266,1035923583082487942),(267,1035927981128999046),(268,1035927981531652230),(271,9335115476717939490980),(272,9298185943824139460677),(273,837769598330101906),(274,1144052860663316666),(275,1144045712428351662),(276,1144046262788341966),(278,1080995317645164718),(282,833265998501306502),(291,14352044302795457003554),(309,126941195826498353548787724),(312,17114808558),(313,623994626362167588914137268428),(315,1067452079008948356),(319,102762421323924269040902169),(324,93696104703966975552249871),(326,89767095817241578590060582),(328,128452426897000134244352014),(329,828762948696924320),(336,122060555935901),(346,277330607474187983474303189008),(351,1053944579265675409),(352,1085496165540438178),(363,8191340767554340151351),(366,1035941177416278150),(368,102763306808172203745714201),(370,11363464596172608667668),(375,115759370103550851404333136),(376,604186074354943536045479108789),(378,631425893596731169629923639458),(380,103366241173652),(381,76473782561672415852331212),(383,104465887043734),(385,11437260579666835849238),(389,93696104703966975753502742),(394,1085487370991140931),(426,9039940525199327559833),(428,16375947417),(429,623990692851703272654506631235),(435,101165807689789),(436,1053946228801650850),(439,9335106447525834768546),(440,314474553079800153585719427120),(446,2150145892881844370974053398265860),(448,9408965509455546138830),(459,1053947327709200543),(464,828749752879464584),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,124804368744580),(499,11953868503918762827780),(500,2028429149014349121198275170451460),(503,13245041498890371907606),(509,954875284611965060),(510,1026932878649892996),(511,1026937276696404100),(512,1026937276964839556),(520,139102516781257),(522,762608847411554062319732629524),(524,8892407134143825543328),(533,16846143623),(538,2072633),(543,15053020595190753755202),(545,923326993851793540),(548,932334193106534532),(551,986377388634980484),(553,119860593524899),(571,108203214755541699263078479),(574,128452427041132916653998094),(583,576943533701743051859398172822),(595,318055461352046643472697043883077354840936500159070249),(611,1085471976150343840),(613,2535603289261842429467073706270749),(615,68457838240874321096622714720937746473),(617,12544200349672429617172),(621,15089914065743839068194),(625,120960574849172),(629,1139531665762648224),(639,2941225),(642,547235690664830843685840527410),(644,13490184327),(645,93091568025198314727579668),(664,1031445275242733716),(679,1035929081647267993),(695,1837524729771876418),(697,1144046262788145326),(716,77078245421935183783190706),(717,70428452334171292339421334),(718,8781695141208057766014),(762,107599010100150317097787465),(764,2271899778577775274351287710793772),(765,13429788193594314162225),(773,1080994217999302828),(774,1135039063399170220),(775,9408924975959656243362),(786,8892375605650314944687),(792,134698496237605),(793,604185468379216044011839463601),(794,1144046262788087982),(795,11363577188362450542617),(803,1148555359571206354),(808,1098999269652856979),(813,891813893571395737),(822,102762421323925919114010644),(823,134155922383032),(834,119860593524803),(880,3514697),(881,11363577185613537116185),(897,139104060407996),(898,1139531666702352538),(899,8412562074958963245224),(904,14093889002892771967038),(905,13245338775502132592702),(912,14351864145614343290884),(913,93696436745360301518741529),(914,14352044320389790793794),(915,14647012050793696116740),(916,316950432235930101266975703069),(917,14942159955973048942596),(918,15089733908562725355524),(919,9924825742699498405954),(920,8458081755156015546082795113062420),(921,181),(922,107598124629397786098835497),(923,2596457942085776020266374278848532),(924,3547445),(925,124825944559043676800860182),(926,107598678076773038304157764),(928,108203214782563847118676038),(929,3481873),(930,115462211297415),(934,3514649),(935,3547417),(937,3416349),(938,140204176162999),(939,3514653),(940,3547421),(943,3514655),(944,3547423),(945,231981141728482844655400983932343267865469223761395716),(946,3252517),(948,3252519),(952,3023145),(953,3481897),(955,3547433),(956,126035018231867610875183154),(957,14610298719827390726178),(958,14905446625006743552034),(959,16443293846),(960,127243944051482240049889330),(961,130568490055422470280331314),(964,99437395542479395497361416),(965,1062977070778040516),(968,943342954769967026144683524116),(969,2548009),(971,3449143),(974,3547447),(975,3252549),(976,102762421323925919114084425),(977,3318085),(978,129202415255684),(981,316946806196354540473571155985),(982,115457138711704186299146334),(983,102763306749625409193877524),(985,80273342496875),(986,12950091770787864870978),(987,14610298737421724516418),(988,756685010740740136),(989,1026900988382969956),(990,900800198816596040),(992,76170517971991646007034017),(993,128150748948012475185659933),(995,1866199586675493380595453123526664),(997,841892318614237775160523653149),(998,38388006967746293204910118),(1000,21270224100671354795366779500466921513),(1001,954843394345042004),(1002,1134987379439861884),(1003,1143994578694602878),(1005,940873120095352198416231268381),(1006,70729097251990469134778513),(1007,38388006967746293205008422),(1010,14094164121),(1012,3449191),(1013,3481959),(1014,14966947907),(1017,141572087769837562967040294505719246561288),(1018,2515296122367639808584604935618594),(1021,76473561092628550025388180),(1022,314474553079768617940953825316),(1023,1080944183911415920),(1026,124826092412252981700476978),(1027,819735405523927094),(1028,1035908187637710950),(1029,684627416702812184),(1030,810728206269186100),(1031,657604719426961424),(1032,9335137989768207048904),(1033,59156893081821415007425470384019152916),(1034,881448370804924729786653646889),(1036,115154907193743536816980016),(1037,14094557334),(1040,107598678099293235598630948),(1042,3137845),(1043,16174932128),(1048,8855121781692070961176),(1051,2150098842092411620113824656441348),(1056,28135200106132086874089517689335148249828580032518),(1073,316950433158339364745715818537),(1090,114852675792889672457035836),(1106,711649014467035166),(1121,1148546562806874247),(1123,132506051117263),(1144,1139542662422634644),(1156,1035941177416278153),(1167,32519705015408352836630375904680141983094006906914),(1178,8855473082259450224692),(1180,9371972920119111884869),(1182,128453091209504457470115888),(1184,6752319063033396625460),(1186,89767464981835224367890480),(1187,93393799696301145501483044),(1189,93394057986749173678776356),(1191,14093443095),(1193,1148519071861825696),(1229,115457138711705835902058558),(1230,115457138711705834291126303),(1231,1148546560659128482),(1232,3416421),(1233,3137895),(1234,140201827098822),(1235,3383607),(1236,2547993),(1237,19607897943394122334570776875350802452),(1238,2393542236369772647757286555721750),(1239,3416445),(1240,945824880326280696912056999998),(1241,140203706269907),(1242,9002857885867424759941),(1243,1148538865957093530),(1244,2596462902913098066241086680350758),(1245,3383679),(1246,3137917),(1247,108505815248920068880187454),(1248,13893181590),(1249,117111478722693),(1250,3121521),(1251,2576175539736601708340871393149008),(1252,762606125262424593148619759641),(1253,138549270642718),(1254,108203214782563847118823494),(1256,140203236409551),(1257,1900697),(1258,1900713),(1259,2072808),(1260,1900757),(1261,3449141),(1262,140204511576223),(1263,2548021),(1264,13490389161),(1265,828762391826579496),(1266,9408668240540568117398),(1267,3416405),(1268,2576175540341064627155384631164976),(1269,126034796591680911625715732),(1270,127007687516310),(1271,12415467544),(1272,2072760),(1273,3449173),(1274,14094164118),(1275,9003002017000365596873),(1276,101715093651496),(1277,1148557009576886460),(1280,16174883000),(1281,8633913993345218453666),(1282,132505916743840),(1283,16442687540),(1284,1139543212245614780),(1285,2576140873485644109582156943425570),(1286,2150158270771006118241827568320546),(1287,134703596765236),(1288,14315051745353585434628),(1289,139104999932085),(1290,134155184283796),(1291,1139527817807241364),(1292,1704095),(1293,21103725755664602793293956060455157782),(1294,3416373),(1295,2793781),(1296,19275591001400993670928681107156402196),(1297,2924885),(1298,19275915559573569796066474858350149652),(1300,3514709),(1301,15570739369),(1302,1044936279962443912),(1303,139102986403949),(1304,13288857750),(1305,3383655),(1306,2941285),(1307,950360688727212182),(1308,9335151509363249291460),(1309,139103120785613),(1310,8458052033411365059301916618956820),(1311,132506050961568),(1312,1139531666299691213),(1313,70428452334171292339421337),(1314,11437512784544570728483),(1315,8892402627796627202245),(1316,3189150858733221330172583010611119795462086660),(1317,84122774044702),(1318,101166009729078),(1319,2535588435190223010516664742019092),(1320,3121461),(1321,3121509),(1322,93394242494730004807254076),(1323,21270183535851542254136674022431424532),(1324,16376537289),(1325,7416419867933875028113),(1326,125733008115370442315399216),(1327,170160459457165872263389095287473587060756),(1328,101708449873944),(1329,2531625),(1330,93393356740225405496377380),(1331,6789163015433608175749),(1332,93091568128783305247465492),(1333,1032480683002407281767987511332),(1334,3449161),(1335,140204713033950),(1336,3137847),(1337,16376045721),(1338,5608458756888971116553),(1339,93091568025198314727579684),(1340,2150098843603384418178676142686212),(1341,103064763441275221303656456),(1342,93696104730989123407880230),(1343,1482905),(1344,732891939054749636707565772838),(1345,732894659137843769623208861734),(1346,102762974757773327792111636),(1347,9335151503865624019122),(1348,1866199586675050582155596822380552),(1349,72846414536770851469263005),(1350,1900773),(1351,8855464076159572877366),(1352,1900727),(1353,1900725),(1354,8633904985595402510493),(1355,9003074085041173471396),(1356,810733700538114069),(1357,3121493),(1358,125731532119097580047204360),(1359,103366442475687),(1360,812119194395110487953636663321),(1361,8855464086055177527368),(1362,8412616116498780954676),(1363,8412616117598292582454),(1364,139104060350652),(1365,129204898652212),(1366,130870573684138970530070566),(1367,7674606730970861240456),(1368,1026930671908069381),(1369,17614360195764927671581866039235985412),(1370,93696104897625608222597158),(1371,2576175538828984902831325090914329),(1372,1020101282609553472421054029844),(1373,107598936367221066481573956),(1374,1080989261941514281),(1375,3481969),(1376,2531609),(1377,2924873),(1378,2924841),(1379,1794246),(1380,93090424309049696622772249),(1381,3481929),(1382,2695449),(1383,13288784019),(1384,756683907134595081),(1385,140204712902846),(1387,2793753),(1388,2433305),(1389,108203214782563847118823462),(1390,130869356172006858332340249),(1391,84931318886932350073716756),(1392,11363577186163292921881),(1393,140204713033918),(1394,732891031327367257607480066056),(1395,63144577098891861946400707908039254036),(1396,1031445275242299525),(1397,62870046267194771252543621),(1398,15571001528),(1399,14765654169),(1400,940873120095352198418110652508),(1401,14899912854),(1403,940873120095352198418110259245),(1404,120960239009951),(1405,9003056068993060806820),(1406,120960574455877),(1407,107900466575600955592851492),(1408,134154714382484),(1409,3137893),(1410,626471412766105104374633504936),(1411,119988322814686348131360772),(1412,15571001497),(1413,828762948695810071),(1414,18777130473263230519975806581998821396),(1415,732894658104826098746225115161),(1416,1507509),(1417,115759370103550851135701040),(1418,886403455692537632955302338601),(1419,16845947030),(1420,13959954591),(1421,19275591001400993670816077920654770184),(1422,1049455268926750792),(1423,1745080),(1424,127008962560166),(1425,115759370103549751624073264),(1426,72544367576330079193792656),(1427,125732122559049518329397256),(1428,886400735498763035597401940009),(1429,10920940896786848227363),(1430,107901352330105554903859260),(1431,3481957),(1432,14094557382),(1433,1098999269653364869),(1434,120960574963845),(1435,623979210749970383995009368236),(1436,13289054355),(1437,17114808510),(1438,3023129),(1439,900799093062967305),(1440,1053946228331790493),(1441,140204511314079),(1442,1049464619339218996),(1443,102762421305909871135719444),(1444,14698152093),(1445,1035943376439132297),(1446,99437395434389155948429320),(1447,17281748995341499459303909360840900616),(1448,896317493198864519),(1449,1049451976231035014),(1450,819743646491574288),(1451,14899888263),(1452,93696104730989123407650835),(1453,828750302635278469),(1454,569516195697485668369336287366),(1455,6789154008234084974727),(1456,129661574212671980068962324),(1457,828762948696793238),(1458,1900601),(1459,117111142907997),(1460,70728949673530431540297885),(1461,120960038019232),(1462,139101979877536),(1463,103065538357668497993728060),(1464,63140865368410444705342629295335899156),(1465,3449189),(1466,1876152),(1467,129208253546568),(1468,9408965505607322550471),(1469,140204712640671),(1470,103065206253218178899132484),(1471,14094483615),(1472,7416419867934143488133),(1473,9371765743541136334889),(1475,8412535051706494820393),(1476,157906306158329487247986210662206088093716),(1477,17114464416),(1478,69520983089115084254150809),(1479,15571132600),(1480,15504023736),(1481,16175128760),(1482,1139544860908814523),(1483,72846414554785801143861408),(1484,1148519072331612326),(1485,8855473099851636269140),(1487,2576175540341064600133237111128112),(1488,2576175539736601708340870654853168),(1489,812122821762932697843544236040),(1490,631424986533197362513558372509),(1492,17114480790),(1493,8892393607401622069408),(1494,17114382486),(1495,9298239956233342033961),(1496,8855391997672062066729),(1497,8855337954475728314409),(1498,8855464055267173736489),(1499,8633904985596073623711),(1500,139102516822164),(1501,1139539361270186146),(1502,102763306749625409194074141),(1503,1135011022027219100),(1506,9408979025752925774012),(1507,140201827098825),(1509,6652887872054543213228190672953369),(1510,1144034165945630846),(1511,886403455877045606638934597702),(1512,13135108664975164244003),(1513,767558489956262898957153460249),(1514,107599010140684363347304516),(1516,14020660473501886275644),(1517,7707939640084028306810199331209276),(1518,103365905481791),(1519,115457138711704186634248239),(1521,307042983687519092713074475052),(1524,13134604256868827963428),(1525,1135007721545826428),(1526,10920940896786378416136),(1527,108203214755541699464142895),(1528,11953868506667541897220),(1529,107598678076773038438522948),(1530,732891938021731961982089986073),(1531,1139531664151838868),(1532,14093889002893308944478),(1533,812120101089506725772310945817),(1534,940873120095352198417304920109),(1535,63145550654552837226653139162414743612),(1536,8634103167071704154212),(1537,127007888842902),(1538,14899789847),(1539,6375923735),(1540,1144011620587798544),(1541,13134604256868827963460),(1542,767558489734897463723427094553),(1543,70730204146716782342979716),(1544,108202919607636520111366185),(1545,2292167331388691287914193067581448),(1546,84930876147055783683063816),(1547,63145550647122476612680803369643114532),(1548,140203706269855),(1549,19275915564526235909572324747032952840),(1550,732891939128536614101445804040),(1551,115154464449364470646194244),(1552,13208332683068297371689),(1553,14898749463),(1554,2576083914037667158376979762454536),(1555,73752887671172173986431108),(1557,115457101809203890547515423),(1558,1499317),(1559,70730573144651400432124101),(1560,4949487368146208599243965603578004),(1561,2941239),(1562,287233524912066782588207128584),(1563,1004412676522704926),(1565,129659360333134167904780296),(1567,1098981675520925859),(1568,9297978736453596946455),(1569,8855419053362740494448),(1571,4482939947130961613721524744781852),(1572,70126220951332925597876358),(1573,15436906723),(1574,70126110207823587592184006),(1575,1080995317645164735),(1576,9408979020254428250318),(1577,122059281064071),(1578,116009349464196),(1579,115457138711705835902189662),(1580,1044949476249239623),(1581,231979223474086450316355096171151171724534633090662404),(1583,140202431103174),(1584,108207678930658481849253926),(1585,1148548762434330850),(1586,1076486768202145926),(1587,1076488417469587590),(1588,4949487363612441596252681468657815),(1589,981886983952621719),(1590,12415688756),(1591,6789158474995508510749),(1592,122059683864736),(1593,113812943667359),(1594,1876025),(1595,15369576632),(1596,1049454175388352649),(1597,77078245421930237054738566),(1598,77078245421930237725835398),(1599,9408965505605913084038),(1600,8486448139792660217990),(1601,1035937875525525638),(1602,886400735609443500039458119753),(1603,115457138711699237825658942),(1604,828750302635262087),(1605,16175112376),(1606,129757876101316),(1607,14295810198),(1608,1035923583082487959),(1610,2596462902913799249707862003007568),(1611,134155184283844),(1612,9003042553245503996105),(1613,812122821762932697843544301585),(1614,14899970201),(1615,1085497268139270320),(1616,693273020434118520415205924886),(1617,103065206037019005284663316),(1618,132506051117257),(1619,990909029500035205),(1624,8191286718314249969814),(1625,762606126184779812882075762717),(1626,139104060407965),(1627,828749752879464596),(1629,140204712960173),(1630,122059683528849),(1631,1098981675319574661),(1632,10268885140),(1633,2924853),(1635,102766848650588350994481172),(1637,20273120547284908781218140492195577876),(1639,140201827098774),(1640,125732122414916735919751176),(1641,767558489956258394258014412822),(1642,93696104730988573517668377),(1643,1999001),(1644,13208332667674329276457),(1646,828748653367836820),(1649,140202632241307),(1651,107603696131604588264226883),(1656,12415688744),(1659,16376455397),(1660,16376537319),(1662,93696437024583479422345241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570235,get4 s2570235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc49f8b2119cd 0x2684519823119b2 0x1ec43d487a70eee 0x16ec15880690852) (w 0x11fc4a48933107e 0x1a1418a849b0942 0x21c24983c70792 0xb5c0c841b18dca)) (q (w 0x12c43080cf1266 0x143428d89370d86 0x3340bd868f0d2a 0x247405781b10dca) (w 0x33e16685048097 0x1ab42868907126e 0x12c343868b0d5e 0x2bc066891d0362))) (q (q (w 0x1a54277404b810e 0x33640f9893f0b4a 0x1e9c3bb8a330462 0xac403484290f62) (w 0x11fc4a48933107e 0xc5424d84a10906 0xf1c1e4851d0d0a 0x1b0c2d380870926)) (q (w 0x1a3c17d417b8d52 0x7cc49f8b210b4a 0x1ddc519823119b2 0x1a421487b10f4e) (w 0x2524499883f0562 0x126c250848308fe 0xf1c1e48685062a 0x64635480870926)))) (q (q (q (w 0x64436d84c30a19 0x247436185a702f6 0x253435480af019a 0x2532025c7ed0096) (w 0x241c2868937019e 0x1a2c35686a9063e 0x1b0c3658a2b0d0e 0x33e066891d0ba2)) (q (w 0x271a0bdc04b19e1 0x14342f689510a1e 0x253449f893b0702 0x1734343868b0d36) (w 0x1b1c4f885a70b8e 0x124c066817b0d96 0x1fb406789490896 0x33602588ef015e))) (q (q (w 0x572067c5c70d91 0x19c21487a71466 0x241c43082cd0d4a 0xf1c1e4833d068e) (w 0x1afc2e6893b0b4e 0x25420aec5c7127e 0x1b1c0b186870e2e 0x171c49f86bf02ba)) (q (w 0x24dc0c9835a82f7 0x1ab435486ab068e 0x5ec36186cb0d36 0x2524499883f02f7) (w 0x126c24084a10906 0x24740668685062a 0x12c47780af0926 0x1afc0b189508097))))) (q (q (q (q (w 0x1b2c2e3893f0a96 0x12a44a4891d0686 0x31b2066c0af0096 0xf1c10f893b0e6a) (w 0x118c22f8461079a 0x646673894c82c7 0x32340c8816313e1 0x8cc66c81d9127e)) (q (w 0x1e9c3bb89a11466 0xac421487b10f52 0x23bc04385bb00d2 0x24741e383c9019a) (w 0x24cc231845f0926 0x20fc25489490946 0x336057804b0956 0x1c0c0b1c3b713e1))) (q (q (w 0x24fa0d8c5650327 0x28cc0c88cd9191a 0x10a43d487a71342 0x6461e383c900d2) (w 0x1aac1ad84f7126d 0x218436186a10d5a 0xcf41a3815d120e 0xe04114415d929a)) (q (w 0x1b2c36385c70d0e 0x5764a4817b02ba 0x57447785bb0321 0x124c48e80cd0362) (w 0x118c22f84610882 0x12a44a484a31266 0x2bc02584ab107e 0x31240c085a28097)))) (q (q (q (w 0x15c4057c5c5081a 0x57624e8662819b 0x325a0bdc2dd09dd 0x130c278418187e2) (w 0x162413b85848323 0x51a0d8c68b0d2a 0xb5e08f827780de 0x1b2a07bc11f01ed)) (q (w 0x123a18ac04b0672 0x15245a8831516a6 0x1a2c34684f109e6 0x1b1c02581230672) (w 0xc6218ac04b0672 0x1acc270433d8d2e 0x83418d433f8a4e 0xf1634589ec86b7))) (q (q (w 0xf2602380490cb5 0x27c2213c3390d8d 0x2040a3448f8672 0xbf61bf82fc893b) (w 0x10dc01584690801 0x2c00a87d286ff 0x3152282c96b0022 0x188e27a84f1082e)) (q (w 0x198e07580f50fa5 0x7b2342c2b71405 0x1e2c13a87a7806a 0x282437e868f0b0e) (w 0xcdc4f047ed8bfa 0x220e2d78c84907f 0x2c00880151015 0x130c382491d90de)))))) (q (q (q (q (q (w 0x128c00847058a3a 0xd4412d493f8936 0x273e38086fd04f6 0x27f64c5800b1885) (w 0x8fa4ffc19f1941 0xba2014c0310052 0x1adc0c04837906e 0x280e2618c5e8303)) (q (w 0x27da513c3630de5 0x124411649f78a4a 0x1a4c1494a2b8546 0x2bd627f859095ab) (w 0x13ca5c2c5ed0af1 0x290c5c64b9d8246 0x2e3630985909487 0x7ae35c810103d5))) (q (q (w 0x15ea105c12d0415 0x73c0e48ba787ba 0x2f0e2cc82149783 0x51a5e4c2b11655) (w 0x1ad40af4bd78792 0x22641c28b7a97c3 0x7340e58c0d148a 0x1c4e38985909133)) (q (w 0x1dc658787710c95 0x13c25bdca710e19 0x2bd45f64be58d22 0x2354192806b0c26) (w 0x72c2e685bf1172 0x1eb257ac5a7039e 0x72c5c64be78a76 0x318438e4b8d839e)))) (q (q (q (w 0x23442f68bd097db 0x30e60d2813e9853 0x30a2263c39f098d 0x30a639988bd0d42) (w 0x2fd60e481cb17e9 0x318a0aec62702b9 0xcdc3644c3d8c42 0x28be1ae8a2e9887)) (q (w 0x9f6237827d0c15 0x2342237c35d0775 0x11ba622c8c91782 0x2cac1738385054e) (w 0x1e743bb8739148a 0x22f419081c9039a 0x14bc380446f8e66 0x315639c87ee948b))) (q (q (w 0x2eea4f5c9eb0edd 0x12042b546298c52 0x1b143448c6298bb 0x30f2310c5c10c42) (w 0x16e45e04c3d8b82 0x164c35f88c09783 0x15ec42b84210672 0x1dcc597822f17ea)) (q (w 0x72c3c3878d1466 0x22f435281cf0392 0x17444ea4c5f8e66 0x154201843a98c3) (w 0x15ec117859307ae 0x2bc46a85ad0d7e 0x1aac4688bc11192 0x1dcc59786c30d12))))) (q (q (q (q (w 0x1b8c3c3878d1466 0xccc1a288c110ae 0x23640e586cb063e 0x318445c81cf0392) (w 0x10ee39988bd0d4e 0xc7c1a28bf510ad 0x2f043f187770b4e 0x318445c85cf1192)) (q (w 0x1a9c21d85c911a2 0x11ba631c733117a 0xc9c570446f8d7e 0x215a636c733117a) (w 0x11bc4608c6d0a9e 0x2f043f1873918c6 0x170446888c911aa 0x10ec2d385c90b9e))) (q (q (w 0x22e439988bd0d4e 0x34404c443b98c2 0x317c61a82eb07ae 0x232446a806b0d4a) (w 0x173c2e0885711a2 0x335c18f85a70b92 0x12f43568b1f13b2 0x318445c843b119a)) (q (w 0x1ccc45e81c9039a 0x139429488788877 0x1ccc45e80d101b6 0x2262237c6ad097a) (w 0x2bd43b688e7134e 0x238c2e588c917ea 0x199c35286a111a2 0x27642d3846f05d6)))) (q (q (q (w 0x10ec46f81c9039a 0x230439988bd064e 0x27c447146678666 0x199c23782eb0d42) (w 0x22f419381c9039a 0x18f4594446f8e66 0x235435288210d7e 0x172c2e288c111a2)) (q (w 0x7244f889d90666 0x10ec46f8733117a 0x30a42e589d88ccf 0x2fd4464866711c6) (w 0xc9c21d88df1656 0x1e1c5198733117a 0x11bc3c68b2f0ee6 0x3341888b2088df))) (q (q (w 0x232446a8c03081a 0x16ec2d88aed11a2 0x86c23785a70b6e 0x11be21d88df11b2) (w 0x22e4333c343163d 0xd144f8446f88de 0x2bb63568cd69133 0x3112237c46f10ae)) (q (w 0x1a9c2d385cd0baa 0x1ccc45e846f119a 0x2cbc1a186cb15eb 0x16dc6144b218f1a) (w 0x1aac35488d111c6 0x1e34597843b11be 0x1b0c594cb211172 0x18f435f85909657))))))) (q (q (q (q (q (q (w 0x172c2e28bd111aa 0x2fd411588c11192 0x1b1c42b831f0666 0x73c0e481cb19ae) (w 0x2334353843b11be 0x28cc39988bd08de 0x1e3459787730f0e 0x169c5948b211172)) (q (w 0x8ec1e14b219656 0x3444738149174a 0x71c0e682ed0ffa 0x1a1c1a286a711b2) (w 0xf743e58879036a 0x28a446885d51192 0x335c3558c290fc2 0x2c842d3843b11be))) (q (q (w 0x22f444c88e30392 0x2ca623788cd0e66 0x1a143e6839911cd 0xd741e183bd054e) (w 0x1f2c43c81b51652 0x171c46488d507ba 0x23640e381cb0baa 0x233439988bd0392)) (q (w 0x23441a28b2108de 0x1aac61487e11452 0x169c21d88df19ae 0xf0a0e3c89911c6) (w 0xd741538835037e 0xc84173822b1792 0x71c45c8a431182 0x238c61487e30eee)))) (q (q (q (w 0x2264345868d0d56 0x7340e5834519ae 0x1a9c21d88df0392 0x1ccc45e846f119a) (w 0x1b1a0e3c5a71642 0x2e3430888e70eaa 0xf7426b86750b22 0x23545198a2909ee)) (q (w 0x1f643f088d11192 0x2bd42e685d50b8e 0xc8c18f88b91182 0x215c0718ae118da) (w 0x73c0e585a7038e 0x2334353843b11be 0x2c8439988bd08de 0x22f45b28ae0838f))) (q (q (w 0x2c8423788cd0e66 0x274c42b41c9838e 0x5220e3c1c70392 0x2c620e4c34100ee) (w 0xd41fd41cb8962 0x73e29584ea839b 0xe6639c835d05cd 0xf0a21dc3311515)) (q (w 0x135e153846f86ba 0x15ba18ac31510c1 0x1aa44fd43cd879a 0x15be3568a1489d7) (w 0x32623e5c4bd199d 0x118452048358d6e 0x21863578cbe90af 0x2c52408c5211021))))) (q (q (q (q (w 0x16a45e748798b62 0x205635288149173 0x320a45ec69d17f9 0x1b645e248c1801a) (w 0x23363538a3c9193 0x293a468c5b91795 0x1ad4582466b8cd6 0x1fb635587ec91ab)) (q (w 0x2ffa409c6a51025 0x16b460d48d98d3a 0x238e2d68c1091bf 0x234245cc6bb1171) (w 0x17243f648d189ee 0x239e0608ace8fdb 0x15ea389c6bb0e25 0x27ee2b681e10d4a))) (q (q (w 0x285659f8a7510c9 0x9f6381827d02fd 0xd2c05d803d14f1 0x8ac17582e70506) (w 0x1ddc39c8a7d0612 0x7ec35f82cd0f3a 0x9841734a3d838e 0x1ddc39c8a3d0456)) (q (w 0x8aa51ec1fb059a 0x16b45f7828f051a 0xa3647181fb0d7e 0x8c01e80bb0e55) (w 0x269c175857b0612 0x1dbc3b68a1d1342 0xc0402582cd0d4a 0x16b40f086bf0ada)))) (q (q (q (w 0xbaa011c1c703f6 0xb3439c8a3d0036 0x1e0a01ec3010096 0x1cac1f386d10972) (w 0x108422c863d0bf6 0x15ec2bc891f003a 0x8ac01d803d0fc6 0x1e8c3f88023045e)) (q (w 0x12c352877d048e 0x16b42c98c210602 0xa342b686bf03f6 0x238c2ee81e1059a) (w 0x12ec3c140bb838e 0xdf43c1428f8dae 0x2f8c3cf86d307ce 0xf9e0e384590f6e))) (q (q (w 0x1e0c39084b71421 0x2ec1f386d7051e 0x108422c863d04c6 0xf43f1857b0af2) (w 0x3084180804b0d4a 0xec11588e30bba 0x7ec2d68593045e 0xee0e3856d0d7e)) (q (w 0x134201ec3cd1009 0x164117428f94f6 0x71c1f443cd83fa 0xfa6234870287cf) (w 0x15ea0e6c4670399 0x108635282eb1986 0x1eba22cc5cd0481 0x19f434186f31536)))))) (q (q (q (q (q (w 0xd3418244bb8d3e 0x2ad42c845fb8696 0xa0e14282830c7b 0x69c01a858307f9) (w 0x160e4bb8c00850b 0x1b5e1bd852f04f9 0x1c8609081190fad 0x1e0e0068005020d)) (q (w 0x3ce272810101e5 0x440058015101d 0x31742b241019096 0x134c1ef837c8f3f) (w 0x71c37685f109aa 0x12a429685668fe3 0xa04145864a8acf 0x28f61d28b42923f))) (q (q (w 0x13d2520c9a11025 0x1c42024c0450092 0x10345634a4f9626 0x12ac250800a94eb) (w 0x29260e38a4894f3 0x282a04ec1c70139 0x71c4204a0b838e 0x2ace0e38ab29083)) (q (w 0xdf2001c1c70005 0x71c396437d838e 0x1c9e0e387268e5b 0x1df2395c1c70e55) (w 0x71c0c5477d838e 0x136e0e384da8317 0x91a3bdc1c70ef5 0x71c5064247838e)))) (q (q (q (w 0xad60e382b4941b 0x2c1a3fac1c70fe9 0x71c62d4ab5838e 0x71e0e38836959f) (w 0x1dae395876b0409 0x1df241bc5d51885 0x101c2c94ae18e56 0x2c1603e823e95eb)) (q (w 0x2c1e3bd87690405 0x10fa589c06d028d 0x2dec53e4b158e5a 0x2c860ff861f071e) (w 0x2ca6262812709e1 0xbaa1f4c46707d1 0x217c1668b2b83c2 0x2cfe199831f13de))) (q (q (w 0x23ca314c62915c5 0x22225b2c8f509ee 0x2e360718b7b81b6 0x1a5c09183310631) (w 0x1c943e785188d2f 0x24405844fd89fa 0x2b9a048c071057e 0x26bc50e851701ce)) (q (w 0xafe1ec8b148163 0xf661f980fd09c5 0x2c420f5c32b03d5 0x1443d2432b875e) (w 0x5240a380f501d6 0x15403585a510de 0x2a0c119889103e6 0x2cbc04387770f86))))) (q (q (q (q (w 0xf740f088150fc6 0x262c4ae88fd0bda 0x17142e3898f12d6 0x1ab42c185a70b82) (w 0x1b1c5c886cb13e2 0x1794153832b122a 0x179c228844d088e 0x1692028c3b3075e)) (q (w 0xb1447e4519841a 0x1ac437f45a59316 0x264a3e7c5e30bd2 0x8ca541c92b073e) (w 0x14c2cf4ae783c2 0x2c562f385e50b42 0x2e960a380c10291 0x7ec53e87930461))) (q (q (w 0x15411d88fd0642 0x2f0635f85a7054e 0x2f1618389df05d5 0x51c5d281210f49) (w 0x26041d983851782 0x1b2c195891500a2 0x47c3d24bc9875e 0x8ec10a47a5822e)) (q (w 0x1e940a3831b008e 0x2f2449586c70d1a 0xecc1d782550d96 0x48c5ad404780a2) (w 0x1e961d783b3008e 0xd9428b85ed14bd 0x1aa437f4a5f8d4e 0x15b452f898f1793)))) (q (q (q (w 0x17344ae858307ba 0x113422385e913c2 0x25ac2d385e308a2 0x34401880fd0486) (w 0x1dc4c588910292 0xecc1d682c514ce 0x1412a8219075e 0x1e941958915008e)) (q (w 0x263a10cc0511302 0x25ac3e786a7082a 0x3d407e89771122 0x8ac0a481e101a2) (w 0x7ec15385a71782 0x1e643b98795143a 0x1afc1668321060e 0x23f43658b5b0212))) (q (q (w 0x11c3d2892b0432 0xeb41d983af070a 0xcac48a80511302 0x7ec53282ea808f) (w 0x29f210cc2cd0642 0x444181424383f6 0x1b3c4d8432b83f6 0x1056309807e8767)) (q (w 0xe023d2cb111229 0x17a44c989b18a96 0x25aa532c44d00a2 0x10545324bc1963e) (w 0x1444c08385054e 0x1aec5414a658c72 0x17a45e44a838d7e 0x7bc17b4bc98bc6)))))))) (q (q (q (q (q (q (q (w 0x90c165891510c2 0x8c43b689a7060a 0x23f4127832503f6 0x27ec1ee8bc083df) (w 0x784119876f1342 0x1b1448a8b77064e 0x93c0f7892b0e0e 0x1942ba8a83070a)) (q (w 0x14f450541ef91fa 0x1b9c1f1870d1336 0x22c433e82cf04ce 0xb944fd85791326) (w 0x26ec1cf839d1592 0x1db44958a1d1342 0x38c11982190ede 0x24544b5832703c2))) (q (q (w 0x1940f786af0d5a 0xb1c162810111fa 0x250c1538a651316 0x11c48e83af070a) (w 0x2a0c223844d08a2 0x1a7402889810ada 0x11e1d68bc9131e 0x11c2d485ad0b49)) (q (w 0x161a023c0511302 0x2c3c0ec895d0b96 0x1aac2f385e30456 0x7be5ba897680a3) (w 0x1e9a023c3af008e 0x17243c585871526 0x179c2f1824f0d56 0xc16071813a8433)))) (q (q (q (w 0x7cc0fd83171255 0x50425e817a875f 0x16962f98a0c87c7 0xc242ca8c070e15) (w 0x1db44d38a331376 0x24540fd82cd00a2 0xccc19d891d1256 0x113422386c719ae)) (q (w 0x1aec35585b108a2 0x1b3c38f80870c26 0x8644c588fd054e 0xed4363405192ee) (w 0x1aac028898f0f9e 0x1c644c9405192ee 0x11c2f285e900a2 0x17942f4871880a3))) (q (q (w 0xd7c3be4219808e 0x15e4011828d04ce 0x28744d08a3305ce 0x784115876f0eda) (w 0x7ec166898f0d4a 0xcec4958bc9122a 0xa9c18f8333076a 0x1442d6856d0bb2)) (q (w 0x99c05d402391fa 0xb3412182e70712 0x28cc4d38a1d0d76 0x1dbc4d085790eda) (w 0x99e2d6856d03c2 0xd9444881bd0779 0x11c1ae8bc9131e 0xc5c6488318851b))))) (q (q (q (q (w 0xa3417382cb0d8b 0x1dbc50e82671256 0x264c2c6804704aa 0x23f40f080230432) (w 0x1a34363428d80a2 0xa3411583af0dcf 0x16b402382a703c2 0xa3601188fd00a2)) (q (w 0xa321d7caff0af1 0x14458889150d4a 0x14c10a40518046 0x48c34b831d09e6) (w 0xc9c190886f1256 0x1443d288fd04aa 0x8e2c680470046 0x8a028c2670455))) (q (q (w 0x27c44c7428d8686 0x136a385c28d0d2f 0x220c21f82650696 0x13ec2fa8579110a) (w 0xa1c4d089af1466 0x17b43fc87f7138e 0x15b434e87cd082a 0x12642c189e90c96)) (q (w 0x1b2c4ae85a70b9a 0x1144226844713c2 0x184c35d89430bb2 0x14e226dc71f0d9e) (w 0xa9c26d478b837a 0x114422682c30202 0x262c385828d088e 0x8644c98023058a)))) (q (q (q (w 0x1b2c19982348047 0x5bc2e285a10203 0x8c4c085e70bca 0x34457e896a8433) (w 0x204c371857d0a1e 0x1dbc50e89a114d6 0x78438f85ed0466 0x2f2448a898f0d42)) (q (w 0x264c15383b50676 0x17a42f280470e32 0x298c1194235864a 0x24544b581e10dc6) (w 0x1b1c19286af0d5a 0x262c2d382a7046a 0x11442df85830b82 0x23f4035844d088e))) (q (q (w 0x257401189810b8e 0x7845558316846b 0xa36118823303e6 0x124c1dac1c50ad5) (w 0x200c377864d0a1e 0xa9c3b78777135e 0x93c2e382c90b4e 0x264c38f86cf04aa)) (q (w 0x17a42f280470e32 0x1a742e0898b0bda 0x8c4c085bf0b06 0x136e226844708a2) (w 0x136c14683270f49 0x24ac19989f1131e 0x169c02382a7046a 0x111c22885bf0b06)))))) (q (q (q (q (q (w 0x171c47e806b089a 0x8d64ae80231302 0xb341198a6305cd 0x402146c6a503c2) (w 0x179411a85a1162a 0x86401189810bce 0x11442268447123a 0xd1438f86968203)) (q (w 0x1abc43189148433 0xef4363898f06ba 0x8641a2808713e2 0x17a42f287191326) (w 0xb242c188fd037e 0x17042df85c71316 0x11c12a824f13a6 0x111c22684510202))) (q (q (w 0x1612011c0231302 0x93c023c5870f4e 0x6e2080c5e70bc6 0x13c5af4219810e) (w 0xcc06183d0846b 0x30e25e833e8067 0x149c35984bd1665 0x114651b84f0888f)) (q (w 0x9c62f285e904e1 0xc5a20ac5a90829 0x1a9402844db8d1a 0x1462d681fb03c2) (w 0x1c2e16782d11565 0x27ea3d2cb5702f5 0x144437747a787ba 0xea45a146d18da2)))) (q (q (q (w 0x58602981608753 0x13fe54084ff15b5 0x84a080c6ab0201 0x263a3e7c5a1162a) (w 0x28d405d47f793ae 0x1f3a430c1e11042 0x179e2f382550bca 0x218c1b1835f10c1)) (q (w 0x238a3e7c6a10bda 0xebc31f87d91466 0x17b42b687cf1042 0x16c4080897703c2) (w 0x1a842f3898103f6 0xcec1a1891511fa 0xccc3fb892b063e 0x1794011865f1316))) (q (q (w 0x129a080c6cb0bc6 0x207440f8a3316e6 0x24aa253c56d102e 0xb9c4c982cd0eaa) (w 0x6f41e1835d0ffa 0x2cbc39c87c31122 0xf742f6857d0fc6 0x23f44ae898b03c2)) (q (w 0x17942e385c50b82 0x1a7408085a70046 0x2c7c4b589f1131e 0x179e36386af122a) (w 0x7cc495865b10dd 0x2b9446f88d10806 0x1a43bb86e10852 0x78442587e30fc2))))) (q (q (q (q (w 0x23f424984b113f6 0x2ddc2e8866107ba 0x8c2f185e51316 0xeca2f2c1010b4e) (w 0x9c431fc9930e3e 0x1f644dd83851506 0x1a742f683dd0aee 0x2cdc1dd465b8ada)) (q (w 0x93e0118259049e 0x90c495839f0c7d 0x1f8c3ec879d1376 0x175447e81e11042) (w 0xe14541865b12ba 0x26042f285ed049e 0x1b1c35789150bce 0x4042d38b1f12d6))) (q (q (w 0x7bc4f8898f0d3a 0x16544a7830883df 0xac44f4424f83f6 0x4042e382188bcb) (w 0x174410c45e783de 0x18fe0f781011316 0x22f424b834b1419 0x221437784fb050e)) (q (w 0x1eb41d986450c86 0x1fe440f8adb1106 0x26845978a331376 0x25ac1ee85770fb2) (w 0x184c367871f163e 0x17b413889930d76 0x25742b686970d3a 0x17642e685d512ee)))) (q (q (q (w 0x260408085a71286 0x7bc10c863f0bce 0x13d40298b5c83df 0x1092228c45109e2) (w 0x1e8224bc5771586 0x188a27dc6ef1536 0x179e0d7811d16b6 0x29ac06883d716cd)) (q (w 0x7842f682eb102a 0x18fe4d08a1d0d42 0xb9a138c2711325 0x2b9232dc1e10d4a) (w 0x24ac35281fb04ce 0xc7c19d8333122a 0x26044bb806b03de 0x17442e085c911fa))) (q (q (w 0x9c4080898b16ee 0x2f2234bc86f0cbf 0x21e44c787ef0732 0xb34138831f0f9e) (w 0x23f40f083331256 0xcec48a86a50686 0x28a413f439983de 0x2244173896b0f1e)) (q (w 0xdec1ae850f0a4e 0x178c2f48bc90dfa 0xb3408086c1063e 0x23f40f083331256) (w 0xcec48a86a50686 0x133c4b547a183de 0x169c3ca89a70c7e 0xd0c47e8101063e))))))) (q (q (q (q (q (q (w 0x2454199892b059a 0x9c436781ef0676 0x1cac00c86228c7f 0x7d4084877d0a9a) (w 0x29f41838b5903f2 0xefc1c283ab0c7e 0xd8c1b28891037a 0x263c431835d06be)) (q (w 0x26042e2895d0f42 0x96412a88dd0732 0xc7c01189430bb2 0x1a5c43787090202) (w 0x9c435e834311fa 0x2454199892b059a 0xeca12ac1ef0676 0x96635e824314e2))) (q (q (w 0x28a412784b509a9 0x1e1c3c789a71466 0x36c35384f70c6e 0x143c293889112d6) (w 0x2f2437e837b06ba 0xc7c2d385e30bd2 0xd0c47e81010d82 0xccc49582cd0d7a)) (q (w 0x184c0f7833b122a 0x13dc0718736849f 0xf8c2b2896b0a1e 0x6cc1df835d0a9a) (w 0x9641c283911162 0x26044ae824f131e 0x9544bb85bf0b96 0xccc48a88fd1256)))) (q (q (q (w 0x8c226833b0686 0x9c408081ef063e 0xb72011c69710de 0xd14011404d809a) (w 0xd14437402383de 0x2e1212ac1ef0cbe 0x966350856d03c2 0x17144bb87a112b9)) (q (w 0x1c7c4c781010b7e 0xe66011825504e2 0x93c4bb85cb12b9 0x28cc1cc898110f2) (w 0x149c4b586370f0e 0x263c5e486fd06ba 0x23f449582710e3e 0xcec1a18333122a))) (q (q (w 0x7bc36085e30bd2 0x21bc12a80230202 0x1dea011c1ef068a 0xb3c1734101956a) (w 0x38c1ee88cc83df 0x9562948af8849f 0x9c60f183e50af5 0x1c9a1ccc4af0ac5)) (q (w 0x1bc2226c77b03f2 0x1eb22b1c6d306be 0xd6c16e45d98d9e 0x17a62f686428bc7) (w 0x2ba231fc68b0fc9 0x12c4330465f81fe 0x1b4e33c85908d2f 0x81a3d0c0e90e4d))))) (q (q (q (q (w 0x81e11782330502 0x23523fbc0650465 0x87456d484b86ea 0x170c2568436843b) (w 0x21be25189fc90c3 0x2246198839f0631 0xe541cd81d304b5 0x22c601183190636)) (q (w 0x190a010c01b0041 0x1dea23ac47508f2 0x76c3b144798552 0x1dea45ec1e1059a) (w 0x1eda155c2af0556 0x11e2157c5150a22 0xd7c0f742ad855a 0x22d4297887683df))) (q (q (w 0x265c0da843a88f3 0x21d447488971262 0x2acc2c8443b8046 0x76c34082d1059e) (w 0x7540e9831691a3 0x76c1b082e491ab 0x23f60fd859491bb 0x7b248ac5bd0b09)) (q (w 0x15c448a46078c0e 0x24ae011899e922b 0xe5a12dc02304b5 0x8c54a43978046) (w 0xda601183689287 0x9ca4a7c0231681 0x8c5b442738046 0x25ae0118b9692bb)))) (q (q (q (w 0x2eea4bbc023176d 0x8c1b749818046 0x2e011800a86df 0x423eec0230fb9) (w 0x8c00a40118046 0x230e01188c2802b 0x30c2307c0230c1d 0x8c617498b8046)) (q (w 0xbd601182f4931f 0x31a2160c0230581 0x8c54549938046 0x28de0118c0e933f) (w 0x273a319c0230c65 0x8c05749cf8046 0x1a160118684815f 0x24fa066c0230199))) (q (q (w 0x8c53c493f8046 0x246011809094cb 0x8aa011c0230c51 0x6cc42a422b854e) (w 0x2c40646298386 0x2a0e15383c094f3 0x2a2e0058015100d 0x2c549c0150fa9)) (q (w 0x2a56251849b127e 0x2c00a80111011 0x2aae0f98ada9537 0x2b0e0de81b310ed) (w 0x54574c01114f1 0xf0c15e892a95f3 0x543dc4afd877a 0x1a141e04aff8016)))))) (q (q (q (q (q (w 0xe543424b159256 0x15e259bc3c3077a 0x118c37e4b418ada 0x2c0088a929687) (w 0x214c073885c9527 0x38c4344b599532 0x2d7e2f6857c96bb 0x2bf41b583771629)) (q (w 0xdde244871686d7 0x2a4a58ac2db06b5 0x4457f4b678956 0x2a2e0088a8a95ff) (w 0x1fea5b4c39504b5 0xe5a3fdc6b506ea 0x1a144bb4397857a 0x2da21b6c37906da))) (q (q (w 0xf7c15f49778736 0x2da630d870c857f 0x2dde2a3855115f1 0x253a5c2c61b0c89) (w 0x2cde59b895d056e 0x2ef428b836516dd 0x46e08d8cb696df 0x2cda5cbc5c71221)) (q (w 0x27144424b37837a 0x2eee2e886ca976f 0x1f5255dcabb15e1 0x2e125e0c07700da) (w 0x17c42d24b8597be 0x147c29680148b4b 0x13465be84d09793 0x1c325bec37b10fd)))) (q (q (q (w 0x305409e428b8516 0x2f3e51989cc9797 0x2f464b0871f12bd 0x2ba2268c3dd09a1) (w 0x2be2574c51f1792 0x19325efc51d0a56 0x16c09d4be38926 0x26fe4df8ada97df)) (q (w 0xba25facb5107a1 0xa9c3254bfd8d02 0x14445064bff8926 0x17345c74c018a2a) (w 0x300e254856a971f 0x2eea59bc32f166d 0x14b448e4c07868e 0x17343558c42981f))) (q (q (w 0xa862a982a09823 0xdaa2a9c34713c1 0x253c57e436b837a 0x19ae3358a5e95fb) (w 0x214a60ac51706ca 0x253c1e14c1b8a2e 0x6d457e4c29836a 0xe8c15b83c095fb)) (q (w 0x74c1204afd95fa 0x274c434424183a2 0x2bf60da8afc985f 0xdb41e183970779) (w 0x28cc01d436d8366 0x10843c383e5072f 0x7842b6826705d6 0x30c619082cd0d4e))))) (q (q (q (q (w 0x1d8a45ec1df1179 0xdec522476383be 0x17042e48972948b 0x24942e4892c986b) (w 0x24842e58924988b 0x1f643bb839698b7 0x15b40f085790fc6 0x32ec4954397859a)) (q (w 0x183e32a860e98bb 0x1b6438c848d15a5 0x317e19381b88cab 0x81c11987690555) (w 0x318e28e8afe840f 0x9f215fc3c7057d 0x6742b4427d837a 0x31cc5ef856498d3))) (q (q (w 0x227c0d98b6d16ee 0x1ce4597881296ef 0x1b12636c7c90f8a 0x210218bc317153e) (w 0x1aa4522484191ba 0xcec1998904948b 0xb9451788129907 0x28be2e586c29027)) (q (w 0x1592642c29d0459 0x6cc44e4c918366 0x245c500890a9927 0x328613a81ec9933) (w 0x1ac42c286070b11 0x181e02785a28b0b 0x28b2316c62d15c5 0x21641a088cb0102)))) (q (q (q (w 0x1fac138803a945b 0x1e543cc89a10ee6 0xb340f0856d0d46 0x32ae14c822c9953) (w 0x26041bc892b0c59 0x2c00887bc8c5b 0x2b041724981802a 0x32be2a88cb0995b)) (q (w 0x2d02658cca90485 0x32de5978b418b5a 0x2a5a631cb6d18c5 0x16b461845bd8b7a) (w 0x2fe45818be8952f 0x181429b86fc9607 0x90c5388c868a6f 0x118e23182fa97d3))) (q (q (w 0x1bf2618c1b70ad5 0xfec2c2446388c6 0x2c3a2c2c00507f7 0x76c1734cb983e6) (w 0x232635488c89977 0x7aa07cc0f90cc5 0x1aac67b41eb85aa 0x27ee2d689fa8cc7)) (q (w 0x9522ecc71f0bb1 0x7041cc41a98352 0xe663558a2e84ab 0x14da1a3c3470939) (w 0xf2c1be45378d62 0xf2e13187f486fb 0x289a1d6c3ad0c65 0xf1c1f346338d42))))))))) (q (q (q (q (q (q (q (q (w 0xf9e35d8414878f 0x1e9a1d9c6bb0765 0xc9419544158b72 0x90e35f82428657) (w 0x23f2028c32100a1 0x1a8c13847a78d7e 0x1fd63508af684e3 0x2d7a12cc5a904b1)) (q (w 0x6f44cf48fd8d3a 0x28be34e8af0944f 0x3ca578c34115f9 0xc8405d40f38d72) (w 0x12ee28b84ba8177 0x2c2048c0090121 0xc843e740b18d42 0x99e19082668d73))) (q (q (w 0x179a3e7c6bd1641 0x13dc12745e78a9a 0x2bde3508b6e849f 0x32a22d2c5db0b49) (w 0x7fc1414afd8642 0x2c863528b3e8507 0x297a512c6a31449 0x16b427f4a5f81ce)) (q (w 0xe5e2d6839689ff 0x129a01dc1e10075 0x1af45f444a78b62 0x62e0d0818a967f) (w 0x1fc245ec3211179 0xca41d646eb8dd6 0xeb638f83b28653 0x131a121c3210485)))) (q (q (q (w 0x6fc04843b3865e 0x2c61b280b08123 0x2bf2133c6a504cd 0x1afc14144c78b5a) (w 0xe5e35283968507 0x2cfa01dc3210075 0x176c37547f18642 0x2bf635481548dd7)) (q (w 0x2ab259fc3dd168d 0x321c389882f0d02 0x16cc4c14aad8c26 0x32dc3c64b478b76) (w 0x258c2e5897c96bf 0x2fa61eb8cc696df 0x32a651987730075 0x316265bc33313e1))) (q (q (w 0x1cec3a34c5980aa 0x32fe0ef82ea8e77 0xfbe0fd83ef10f1 0x331642c80dd10f5) (w 0x331e42d80dd10f9 0x332648280e71101 0x333644380e71215 0x29e2667c0e71119)) (q (w 0x230e2a288c3002a 0x1ad41b78b9504b5 0x1a3c344870086df 0x2e560db878294f3) (w 0x336647585b9121d 0x78450e89a11025 0x290650e8a409027 0x285a66dc6db05f5))))) (q (q (q (q (w 0x2c7a260c0f10982 0x14d465a4a178666 0x23c07f817e8a6b 0x14742958504811f) (w 0x32d614a825a81ff 0x222266fc343019d 0xff2670c5270a5e 0xb3c1744ce588be)) (q (w 0x33a6250850499cf 0x2472595c6a51655 0x541e74ceb96da 0xfe41fa84530022) (w 0x541e984e899db 0x114c008800b131e 0x33c60d2883a99df 0x2af44af85b712ad))) (q (q (w 0xe3c0fa8a7c99e7 0xcd408b8b1499eb 0xf4c1e7833e866b 0x2c58ac01508a6) (w 0x1e7c40884a90022 0x33de2938a050ad6 0xb9267dc3fd067d 0x1ac42de4cff94c6)) (q (w 0x3406166865a8b7b 0xe5a05dca350175 0xd1443a4d038bd6 0x13fc31d83ae9a0b) (w 0xebe2b681e10d4a 0xea27fc4bf09c1 0x1dcc3f58b2b01ca 0xb343ca8799143a)))) (q (q (q (w 0x9341d540e58642 0x24ac011463b8492 0x1804275402386f2 0x2e3a683c0231256) (w 0xc840dc4d098686 0x343652087489a17 0x441e9810309d1 0x33b422980150016)) (q (w 0x2caa274c6b30c0a 0x1f8c3bb87390042 0x16b40f083971682 0x860fd82cd0d4a) (w 0x21d21cbccad027d 0x10b2656c9310646 0x19041d747898f12 0x238a1d7c1fb0042))) (q (q (w 0x540814c339866 0x33de0e18cf69a1f 0x343a688c3d71029 0x20442548cef0016) (w 0xedc502856b0f3e 0x33dc29386b306f6 0x281666182e49023 0x15ea67bc14f0ef5)) (q (w 0x78e2dc81e307c2 0x149c3598b3319f5 0x15ee24d856087c3 0xbc267dc0c10205) (w 0x322c50487ed0d1e 0x65e2e485fd032e 0xf82178c3330d8d 0x2aa438085ff0d22)))))) (q (q (q (q (q (w 0x1fb629386b31022 0x118c408c3b70ad5 0x20441f44a098e02 0x1a441f084e110ae) (w 0x149c35987ed1412 0x2046348833e8fdb 0x5d242bc2270cc1 0x20420bac5270d66)) (q (w 0x1acc55487010afe 0x13a451c457f8a4e 0x13a629386b319da 0x14dc008845307a5) (w 0xcfc260865f0d22 0xcfe2938ced09d2 0x2562260c57f13b1 0x13a65a3895f0b62))) (q (q (w 0x23fc47985af11f1 0xe441f7453789d2 0xac40328cd087df 0x15fe41e881303c2) (w 0x154624f85510ad1 0xebe2db8d0b075d 0x2f7232fc37516f9 0x30fc45f4811854e)) (q (w 0x36603080d89473 0x7440e98b05101d 0x2c160098009001e 0x2d1e06f80d30e59) (w 0x2472017c02f03d9 0xac43fb4b7d8952 0x261c010897c8fef 0xbd668382f497bb)))) (q (q (q (w 0x1b5636a83890e1d 0x1c6a61fc68d084d 0x33462a586cb061e 0x311a687cc2d1225) (w 0x13cc0058011002a 0x12f427281a70aaa 0x25a457986ad0f96 0x311e06880e301b6)) (q (w 0xfe429189d1131d 0x139c27281a707e6 0x25a444786ad097a 0x21b43d980e301b6) (w 0x3440918127025a 0xce43738890834f 0x69c623886d1123 0x26444948c2d1226))) (q (q (w 0xbc43458ba8834f 0x10843418a2493a3 0x28960f085b907ba 0x27464c889d11251) (w 0x1a2c2a58c7d0d95 0x4ea623c6c70d0e 0x23ec03585b91a1a 0x256c623831f066e)) (q (w 0x17145484c478bb6 0x198c4ba8c4718fb 0x424091812d10da 0x343c4c8892913a2) (w 0x69e4bf8929034e 0x2ea24e8c1231121 0x13dc4b48c47897a 0x34365d6840d12b6))))) (q (q (q (q (w 0x1a2c38d830f0d8d 0x285c4b44d0f8d22 0x13bc206895b09ee 0x21b4686854b1a1e) (w 0x24a44bf81a713a2 0x280411641a79322 0x2d5c1d3848918ce 0x1a2c38d871709de)) (q (w 0x152c36386cb0d0e 0x16344c88929074f 0x543d941a7834e 0x25d24e8c0110016) (w 0xccc4944d0d944a 0x344e25e84ee9a1f 0x13c20d3cd0f034d 0x1b9c18c433d867a))) (q (q (w 0x2d4a687c3390246 0x13c42798161090e 0x1b1c365868b1486 0xce40918d0f0626) (w 0x584373831a82c3 0x58649481230672 0x256c38f8a011311 0x25a435484f7131a)) (q (w 0xc4e1998b1f0d8e 0x2d642e48d0d1225 0x25a44ad88fb0432 0x2eec51386cb0e66) (w 0x26241998b1f1402 0x236c65b898d0e3e 0xc4e43683130bbe 0x302a243ccb71251)))) (q (q (q (w 0x294c5ec46e787ba 0x25d44b4835d0dce 0x1ecc2e681eb136a 0xb54357820b1886) (w 0x2c7c3c541eb866e 0x1e2e19985690ac2 0x11fc5ecc68b09dd 0x1104199878b0d8e)) (q (w 0x24a4243878b8896 0xfe428d898e890f 0x1ecc59a83f307ee 0x2bcc68981411326) (w 0xfce46d84bd0d5a 0x2a842d38c4311f5 0x29b427b83dd0dce 0x16b42c743f796e6))) (q (q (w 0x103447d897f0d76 0x17741fb895b106e 0x28cc40e84030bbe 0x20fc47d43f7902e) (w 0x25fc35d858f0b5a 0x100c2ef85dd081a 0x256c27b866c8bbb 0x1abc48980e30bba)) (q (w 0x207451989f307ee 0x17842ed86ef102e 0x6f42b243f78d3e 0x143c28b888f0bbb) (w 0xbc21fbc98d07ee 0xfde1fb84ef0d16 0x25d42f0c6ab05e1 0x2ca41f9896907ee))))))) (q (q (q (q (q (q (w 0x60c0c3813887ef 0xc4c1fb886c8307 0x121c49481a702c2 0x147429589d0830f) (w 0x19b65a189d087ef 0x1b9e27881910d22 0x19b634884c30cd9 0x256c27b806b0f11)) (q (w 0x19b427784030862 0x169c4b486e70212 0x23ec1f98493033a 0x2ca42b085650d86) (w 0xfdc4f886a9066e 0x24a42438187086a 0x28920c3c16110da 0x171447d895b09ee))) (q (q (w 0xfce07185df0b8e 0x2c447d8b37111d 0x2fe4581882903c2 0x244c1f9897f0d76) (w 0x236c19987330d96 0x1aac4ba85a70d3e 0x25a419982f10d96 0xc4c65b898d142e)) (q (w 0xf7452f43f390da 0x169c4ad897507ef 0x20fc608888f12d2 0x236c59b8b1f0d96) (w 0x8645dd89890bbe 0x1a744ba4435863e 0x17344ad8b3903d6 0x33c41b82dd0b4e)))) (q (q (q (w 0xb54357820b0d92 0xc7c10c84351226 0xc4c65b898d07e6 0x5840c3853b0a92) (w 0x2d8a067c929034e 0x29a426a41618666 0x69e2e2859e830f 0x11320f5c5cf1521)) (q (w 0x117404641f583ea 0xcd408b88c0811b 0x1dc040806d0fa6 0xe3c0ff89be8103) (w 0x294437a43138d7a 0x1a84073851705d2 0x1af467e433586ca 0x39c6518bbc87e7))) (q (q (w 0xf7c51044358d3e 0x16dc2be444d83be 0xd4c0b6815a890f 0x32421a9c18d0192) (w 0x2d5c16e466d8a3a 0x18940e9825a8dcf 0x2d5c09782dd0b42 0x195c327819109de)) (q (w 0x5b453c87030c02 0x112c261870502b2 0x55c33685610aca 0x16820abc51d0db6) (w 0x195c32783bb0622 0x29e438183950cb2 0x3241a9812f02b6 0x1c143d2819116ae))))) (q (q (q (q (w 0x19b42b0844b0986 0x182c28e8565037a 0x1c04381824d0d62 0x644064835302b6) (w 0x14742b286db088a 0x12ca0acc7050cda 0x112c0ac81bb02ae 0x14742b08565088a)) (q (w 0x118c1db8c7682af 0x55c25686a90e02 0x14742b085650db6 0x8220abc51d193a) (w 0x75c34c4159865e 0xde4381416d83aa 0xc462a181568413 0x13ba197c2b11619))) (q (q (w 0x40c5dc43538812 0x114a231c4bd088e 0xdec0de83e90f3e 0x233c06184630a4e) (w 0xa0411944638026 0x16860f0806b15ca 0xba300c3b70e05 0x11c4381821f06f2)) (q (w 0xbe25183ed0c0a 0x1c0a1f6c5490af5 0xf745f944718c0a 0x18963d489a10af7) (w 0x19dc33989471655 0xd4e2a483528c9f 0x314c594802b07a5 0x152424d840906a6)))) (q (q (q (w 0x2b4450a88f28caf 0xbe295802e8cb3 0x2182336c54918e1 0x27f454d83cf146e) (w 0x1ac600880150016 0x237a382c70b045d 0x39c54b478983c2 0x5c40487210f76)) (q (w 0x4843dc8807101a 0x4416e47a58232 0x4458a483788fe 0x20fe2558a650a0a) (w 0x4ba430c5491979 0x32dc27784f30a9a 0x251e1888a371132 0xc444a383530021))) (q (q (w 0x27040d9812e928f 0x26fe00784530cda 0x10e421e85cb0801 0x24fc00885490092) (w 0x28dc4a384bd07a6 0xc4444c8cb7137e 0x10e40b183e8887b 0x103c5b684a3008a)) (q (w 0x13cc3488a08928f 0xbc35486c70b9e 0x284c20785d50a56 0xbe295840f162e) (w 0x26fe58b877f0df9 0x1044302802f06fd 0x103c251852b137e 0x9940c5402f928e)))))) (q (q (q (q (q (w 0x28743af8ac90c6e 0xb341f987950f36 0xe445fb880d0646 0x203c00b81d10222) (w 0x1ecc3eb87d3114a 0xbc221880b100e 0x7140de853b020a 0x2db425185610366)) (q (w 0x10f422a852b0822 0xbe44c8cb70096 0x416476834313c5 0x99600a800b005d) (w 0xbc21ec005025d 0x4b409383ce8f67 0x27462a58ad2928f 0x167a05bc1c5016d))) (q (q (w 0x15e24f1c5710b7e 0x20ac4d087e9043a 0x176430983711052 0x8762f6869d0ada) (w 0x282612682530591 0x33b4510c52509c1 0x29e61b18cba94d3 0x2a861e883d309dd)) (q (w 0x218a581c8250e19 0x25bc4b683650e3e 0x25c424782191726 0x22245c889651122) (w 0xd6c10888f501f2 0x1ccc48683390636 0xbb45288bda8423 0x259435286e506ca)))) (q (q (q (w 0x16262df8588962b 0x1662108cc3f0421 0x25c436386870d1a 0x2dcc2bc45998672) (w 0x221458a881d0d02 0x1b3c38f85ed06ca 0x25ba58ac9650d4a 0x166458a848f891e)) (q (w 0x171c4b688f503c2 0x1ccc48685a70b82 0x47c07c888901a2 0xce41088b9112ca) (w 0x1b2a07cc3390d96 0x25da108c3390b32 0xd941de888902ee 0x46c431811706ba))) (q (q (w 0x1c7c0e182191982 0xce44678cb712de 0x84407c8733121a 0x171c47a85c112da) (w 0x3e64e985bf12ca 0x1b141e082d90581 0x3dc5ca8234822f 0xc6418d829b042a)) (q (w 0xce460384270d1a 0x3de07c87330246 0xce404081c3028d 0x233c29d84508103) (w 0x8745ba89648237 0x1aec4b688f50b62 0x25c408d80f712ce 0xce407c80811122))))) (q (q (q (q (w 0xef2040c123091e 0xbc207bc1bd129e 0x46e19980f989b6 0xdcc1de832912b9) (w 0x19fc59f4177837a 0x75c2d14211944a 0x230a194c40d03a6 0x174412043738ab2)) (q (w 0x123e2e688d288a3 0x4c40383391499 0x201c091800f0012 0x3c00480130b33) (w 0x16f62fe85bc949b 0x29ba2a0c7b50a81 0x101421247b58a96 0x35c3d0442588ee))) (q (q (w 0x1e8625c84d488ef 0x6ac12a8171020d 0x13d424580a305ba 0x4c2a6819b0332) (w 0xe14128800f0012 0x226c0d682df0b1a 0x132442c80091496 0x1b1c34589f48147)) (q (w 0x21640048a4b1136 0x41e45d88590682 0x41a0b8c2c31609 0x10ba051c0a30486) (w 0x12641ee85ed0c4a 0x116447085a70f76 0x2400984510482 0x41e0e981d1001e)))) (q (q (q (w 0x10b436484030efd 0x12640a380550476 0x1ef416288e10b5e 0x2442c8341093a) (w 0x23920ccc013001e 0x8fc02a89f1020e 0x1ef40e981d10332 0x2442c8341093a)) (q (w 0x203a083c013001e 0x4c1a0810702e2 0x41e42c800f0012 0x21640b8c6ab19ad) (w 0x1ee426388d30333 0x28c3cc8acb020e 0x4c44d81ad0d4e 0x21640048a4b001e))) (q (q (w 0x41e21982dc8147 0x2bcc0a384f30ab6 0x12f40d683451612 0x4c52580a30fa6) (w 0x163442c800f0012 0x175451640a39136 0x70c42c41ab8836 0x1f45d1880e8483)) (q (w 0x3c004801300aa 0x17c02b837c84ab 0x2cfc2698ba30a2a 0x52416180d1101e) (w 0x1b845148255047e 0x17b41ee857b0fc2 0x2e3c2d388e10f76 0x1ef412089d3180e)))))))) (q (q (q (q (q (q (q (w 0x236c0e981d10356 0xd144f888e50d4e 0x216400780130012 0x17e66b885880af) (w 0x32c420a83870175 0x232a05dc6bf0b66 0x17dc3ff80bb1402 0x1aac3dd80210bda)) (q (w 0x15c3dc8d0b00be 0x2400989f111ca 0x21641a280a3001e 0x1f4c356805e80af) (w 0x3c004801300ae 0x17e23f82dc80af 0x1ae2051c52516d5 0x1ee447087bb0e3e))) (q (q (w 0x4c2ea8a0118ee 0x175a05dc00f0012 0x239405d858d02e2 0x21641a289d313e2) (w 0x9061c883ac847f 0x1f943ec88a51376 0x335c467868b0af6 0x17343dd85ed163e)) (q (w 0x1a842d388e1047e 0x27c447280bb0f7a 0x2442c834513a6 0x52211fc013001e) (w 0x154211842101a2 0x15b41338ae503c2 0x1ee468587bb03f6 0x1ef411f85d10b92)))) (q (q (q (w 0x70c47285a70176 0x2400989f113a6 0x21641a282cd001e 0x8fe1a28a008177) (w 0x1ae205dc0bb11d1 0x28043dc88e1075e 0x3c00480130356 0x95642c83450d7e)) (q (w 0x152c2b4805f17b1 0x1aac3dd82550386 0x2ec4f886c711ca 0x240098057068a) (w 0x15e2c68859001e 0x216205dc5ad0439 0xa9c03f4255949a 0x4c02b859880ff))) (q (q (w 0x15e42c800f0012 0x22fc1ba86b51471 0x15c53f88be858b 0x28d420a405790b2) (w 0x1a440743419842 0xa9c16381fb0462 0x301c1e087b90432 0x176438a87ff070a)) (q (w 0x1fbc3f58777105a 0x70c00780090026 0x1aec42c89d30b4e 0x239436780570c3a) (w 0x123c45d437d93e2 0xe1e2d387a7139a 0x14ec29f8a4b09e9 0xdf41c344238012))))) (q (q (q (q (w 0x187435d840513a6 0x11cc20d82dd0846 0x216402b858d001e 0x22ec60389b086fb) (w 0x1eec467880d0682 0x2dd434386ad0d5e 0x4c1be87d70d8e 0x11cc2c6800f0012)) (q (w 0x15e42c825500ae 0x841a0cb11117d 0x1ee410c87bb0bda 0x28040d58c7711c2) (w 0x239412a80571196 0x3c004801313e2 0x2bea02bc859068a 0x161c30681d703a2))) (q (q (w 0x6ae0eb81d10496 0x13bc0978c671831 0x4c0cc8af30262 0x8920ccc4bd001e) (w 0x95c1f1816d0896 0x38c10841d7897a 0x92e2e286ca8423 0x216402b834511ae)) (q (w 0x331417e88be84ab 0x7440ea80d101c6 0x1ad445f41d18262 0x6aa0e8c0e303a2) (w 0xb1217ec5cb0d56 0x8ba162c2df0676 0x32a43c6437d94c6 0x21ea1c3c2cd0f0e)))) (q (q (q (w 0xbac3e980db0a6a 0x3c00480130dc6 0x17141944423859a 0x7841c3842288a3) (w 0xd0c4f844598d4a 0x1166681845888e7 0x234c247c5cb13ad 0x202423987b908b2)) (q (w 0x4c162880d08a2 0xbf2228c00f0012 0xd0c45d42fd891e 0x11662d385b70d96) (w 0x239224ec34313c1 0x1afc1d786b913ae 0xccc40383291012 0x12743dc833b101a))) (q (q (w 0x14d6009800f0012 0x1144211806106f9 0x840fd88e50bd6 0x202435f83af0d72) (w 0x78435285350b8a 0xcec199880d100e 0x243dc845904aa 0x127410c8013001e)) (q (w 0x23a41c283ac84ab 0x1f645cc88d51376 0x7540108259100e 0x127410c87b903a6) (w 0x20244f888e50bda 0x4c12a86cb0b8a 0x9541a0800f0012 0x75627b821083a7)))))) (q (q (q (q (q (w 0x35c1e181f50455 0x29e41ae835f01d2 0x29341668a7705d6 0x21ec0de81d510b2) (w 0x1ddc39c8a290f86 0x20543f187e1165e 0x1b1c357880d03c2 0x21c58f88cf07ba)) (q (w 0x1ef42da88db118a 0x239434e85ed03a6 0x2400987bb13e2 0x2c7c3e94211801e) (w 0x171c404805709ee 0x3c00480130d96 0x152c2ec88e88457 0x134c28785650a76))) (q (q (w 0x21ec4dd8a29037a 0x15ec52f87d90fc2 0x203440480e30ada 0x1b1c36586af0b8e) (w 0x239434e85ed0b6a 0x2c7c46783dd13e2 0x240e987bd0456 0x235a115c013001e)) (q (w 0x216402b89d30b8e 0x1eec10888bb0456 0x84600780090026 0x7840ea8a1f0dc5) (w 0x37c0698ae08457 0x2cac53c81f906be 0x1ce42d08ae514ee 0x78446d88c50eee)))) (q (q (q (w 0x956166806b0d4a 0x138404c85290205 0x1f8c40a83d7097a 0x1fb447285ed04aa) (w 0x8ac3e985b50d82 0xd0c3dc8333100e 0xcec40683451016 0x74c3de8211063e)) (q (w 0x3c00980090f76 0x201c11587d313b2 0x202c1a187b90666 0xc7c19d880d068a) (w 0x1eec0e987bd0422 0x74e00780130012 0x95c0eb85430449 0x6620b6c4bd02da))) (q (q (w 0x276435582f10a96 0x5b418884628333 0x4c458f833b0332 0x1324331880900ae) (w 0x18e40e982fd0d56 0x666009800f0012 0x2c5c302852b0df9 0x152409782dd08a6)) (q (w 0x202402b81310a9a 0xc4400780090026 0x15941db870083af 0x4bc02f8a188423) (w 0x2b3a112c4f109de 0x9561a5810d0506 0xc24587863711ba 0x1ddc39c8a330486))))) (q (q (q (q (w 0x13543e487bf0f3a 0x84422680170a1e 0x89434884b5148a 0xb3435381fb03ae) (w 0x201c40687b90d7e 0xb140e8831f0686 0x236c46289f1196e 0x13dc09885af0d56)) (q (w 0xbf43de880900ae 0x3c004863903a6 0x7460cc88cf0026 0x2c3c31b8a7904a9) (w 0x1ce451982430612 0x1f243df879d0eee 0x15c2d788db118a 0xb340fd86bf0d3e))) (q (q (w 0x143c2ee887a83af 0x11340eb84d50f5e 0x13dc0988225096a 0x239434f82fd0f7a) (w 0x6ac2e682190f72 0x201c166863903a2 0xcec40680e305e2 0x233c0e986ab0d8e)) (q (w 0x4c40480570332 0x1fc20ccc00f0012 0x23a4452871f0722 0x66429d854b0a9a) (w 0xbc419d8807101a 0x1ee447288090d8e 0x1aac0e881ab0b9a 0x3c00481d30c72)))) (q (q (q (w 0x6660e986630026 0x19120d5c4610ac9 0x16a430986cf176e 0x146c2b241d18bda) (w 0x114a0ebc54303a7 0x28c212ac5250a36 0x10742bb4257823a 0x22e42b68c95058b)) (q (w 0x1ef43dd85ed0d3a 0x1b3c2d385d50b9a 0x2024308851885fb 0xf441ea8c870e22) (w 0xbf440443418332 0x292c1c8880685fb 0xf44279434b8246 0xd2e1a5819907a6))) (q (q (w 0x35606a80e10e55 0x168c2cf829d0ae5 0xe445bf88a481c3 0xf4c107837d900e) (w 0x84a107c19907a2 0x112438480e10b8e 0x18e41ea819907a2 0xda417c4213841e)) (q (w 0x1f4c071880d05aa 0xf4c1e780d10132 0xbdc13683ba85f3 0x1abc16a83690e0e) (w 0x27c43ea426d8666 0x2b943b78a410bda 0xbe4136880d18be 0x171419987bd00d6))))))) (q (w 0x83c109820d0f72 0xd2c405838503e6 0x3842df87bb0b4e 0x6641e884490e12) (w 0x106c63907aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,32644797613768524266119209),(17,1148557009375174818),(20,6789194545579406041221),(21,1044949476249747589),(23,1144053407063097476),(25,7342691439533838475398),(29,7261835529744121302002566739337220),(30,8377645362256788207715756328763442),(31,1135044553507569694),(35,604186074354943536044875022504),(36,14899290247),(37,1491011),(38,1035941177416278159),(40,38387195256937462955900969),(43,10939588632),(47,1035942826683719814),(58,923348437818286213),(63,3590300974399609955154283031470142),(64,116560514719828),(67,466985),(70,9887945740058032709636),(71,66498779238544706290983045),(72,6862968002277859770501),(74,66498484090639526938230929),(75,4462669916623847844076646281920645),(76,117112082825364),(78,38365811920806453636391324482660539411576364630033),(81,117111747322016),(87,1040455772226896040),(88,126035239624304647532355613),(91,936845489248256136),(93,314474553264290111771061764137),(94,841834288957424684238159142931),(95,1042370297902406326266942881811),(97,16980287684),(102,1040457421494337704),(103,876598),(106,14942245541958624911366),(108,693273020434064477219677478917),(112,76775645027646455489872070),(114,93997782959210404992327709),(121,66498779337645340180627590),(123,855785095948419229),(124,104465954168998),(125,7416419879479216906373),(127,1139532215988371540),(128,2150098843603716468584700197396484),(130,100060390408232),(131,8597218679525999714438),(139,4888630224328889504866152666644640),(141,12752183462),(160,14899912839),(165,14899961991),(170,16376455369),(171,16980361435),(172,855784546259771542),(174,9408924972659309617328),(175,1999029),(176,100617260621974),(177,16980091041),(182,76776087803546869419278499),(183,15503794311),(184,1876121),(185,9335178535359261147297),(186,139103590588564),(187,9002839870919159333021),(188,1900771),(189,8486502188486216974470),(192,125908847075529),(193,693275137234939515924220420116),(195,56498437090246746967971531993240739860),(197,389300641935232441916208542080267184160785),(200,14899962006),(201,139104060407969),(203,9335151512112632397992),(204,1335409),(211,1071983720075436230),(212,117111948304541),(213,122059818115232),(216,70126147096801536703266948),(220,11274756136),(227,3434472669205577010997255577311419462680887300),(228,761196308224704645),(229,132501889867921),(230,995412079304810661),(231,139101979771040),(232,316951038064025096667380809776),(233,122060489269408),(234,841829755227279142411370307609),(235,14698586272),(241,107598678045244540498288645),(244,10773348923201055662084),(245,16174882999),(246,810742502202318980),(247,93091900318794869966807076),(248,1026919682362613892),(250,2150098843603716459575852614696964),(257,10846928735012546469894),(258,10847144907794660253702),(259,3300664114626761056438986344254592105171714054),(260,139104060407981),(261,828762948696875143),(262,571978776189867422220987277375),(264,9335178535359194300601),(266,1035923583082487942),(267,1035927981128999046),(268,1376313),(270,2576175540341064600133237581004841),(271,9335115476717939490980),(272,9298185943824139460677),(273,837769598330101906),(274,569519521202796869322038984838),(275,1144045712428351662),(276,1144046262788341966),(277,250089580302790492980439752729),(278,1080995317645164718),(282,828754151395762311),(287,16174882969),(288,115457101809203891151495199),(289,11437445230550093045801),(291,1751958533056086060),(293,15503794360),(295,1032472521277227706945060118553),(298,121510330744995),(299,13288857753),(300,107599010140683813456879657),(301,102266259734690),(306,9372085520010770481353),(307,89767428043307229095829545),(309,126941195826498353548787724),(312,107598235323386772274356229),(313,76171219038349435975893196),(315,7416419867933875028103),(318,76473413554722349822222484),(319,102762421323924269040902169),(321,886458763716739079472035536943),(322,604185166959516967586600624276),(324,93696104703966975552249871),(325,945824880326280696908633989159),(326,2109620680803662948188856632287240),(327,19275915537287626663686616996913905672),(328,128452426897000134244352014),(329,828762948696924320),(336,140202497794205),(341,14610330271413866733609),(342,14610298719827592028177),(343,119688268305299409180672066),(346,33853833920188962826453008),(351,262470492295739760873408970758),(352,132503634845858),(354,7220825053633943386428761229041735),(363,7416419880578728534151),(366,1035941177416278150),(368,102763306808172203745714201),(370,11363464596172608667668),(375,115759370103550851404333136),(376,1999031),(378,9408979022454189392034),(381,76473782561672415852331212),(382,32705068985105675949008847781579589296012955361374),(383,104465887043734),(385,11437260579666835849238),(386,693273021504043199033845661704),(389,93696104703966975753502742),(392,2072795),(393,2596462902913688551228471345864751),(394,548888),(395,69520245237367084473008296),(404,127558852616355),(405,93695551328666361425813529),(407,18777130473263230261707875452178300945),(410,309521886043722871594081992733),(414,999903583230419094),(415,76473007681312884855832728),(416,519981866173686294135118181485717301739582),(419,905316444572688534),(421,46246799653084015480414271),(425,14094557385),(426,9039940525199327559833),(428,16375947417),(429,8523224525002509721750),(435,101165807689789),(437,1148519071391957149),(438,1139511872137216159),(439,9335043392732535292066),(440,314474553079800153585719427120),(441,1148540514217656372),(443,1148555358832812231),(446,519994665043203081653791481919),(447,71637415128354257066598598),(448,9408965509455546138830),(451,93393320049403090404974596),(459,1785000614852978234564148115701768),(460,1876169),(464,828749752879464584),(467,140203169087671),(468,140204511256735),(470,14093884498193834369086),(471,3407764237611097366052571850383401),(473,1148550408412930208),(474,14765654161),(482,134705678196886),(483,30225949719762040749342724),(484,828762947018891399),(485,37480832969660160073408558),(486,732891939128536606404528775175),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(492,990909029500002437),(496,9335079439124156481736),(497,1035949974381773000),(499,38388006967746293205024816),(500,139101979844796),(502,14765646025),(503,2576145825246206989394837147738134),(505,11437553313092724842521),(507,2535581006341135292618279110483997),(509,42041541452770861791971978035911262340),(510,1026932878649892996),(511,1026937276696404100),(512,1026937276964839556),(520,139102516781257),(522,107598198429891477224464425),(524,8892407134143825543328),(528,2109620692288900960889202582781972),(530,59489605733910268203474826212166672452),(531,16376062105),(533,16846143623),(538,2535519103596072233007514510573597),(541,9371513504573776166936),(542,6715326495144419672197),(543,15053020595190753755202),(545,923326993851793540),(547,16980287621),(548,932334193106534532),(551,986377388634980484),(553,119860593524899),(567,101166882226237),(568,1139536614571745468),(569,2072745),(570,111225898279994892218916935),(571,14647097636781151133702),(572,995382387389218844),(574,128452427041132916653998094),(579,881448370989410184922258546724),(583,16980418761),(587,19275996696640531701773554442528407620),(590,1646761),(595,63307079739874798150436261614186176553),(605,316950432235930103465864568852),(608,139103590588604),(611,93997782959226897801060393),(613,2535603289261842429467073706270749),(615,68457838240874321096622714720937746473),(616,19275996696640531701791573239889805385),(617,12544200349672429617172),(619,101165807673393),(621,1103486374659940518),(625,120960574849172),(628,1080990367828746281),(629,140204713017532),(637,174245343525695838983103707213150439489609),(638,262471398953210985346937094171),(639,1098999270056042692),(642,981901280825409620),(644,13490184327),(645,93091568025198314727579668),(664,1031445275242733716),(667,1080990367829262441),(672,32040039506528530462162974),(679,1035929081647267993),(680,132505043992735),(681,13490266265),(689,114852675792886373586264117),(691,1085489569745600669),(695,14765695124),(697,1144046262788145326),(701,881448370804924730888380129353),(703,23112447970016232277178472501638540137867627405332),(705,1026940575633997924),(706,42041541452770861791971978035911262343),(708,9003051565393433362596),(717,70428452334171292339421334),(718,8781695141208057766014),(722,309519165997544756919495245870),(734,1139543212379906212),(748,14093884498193834369118),(750,14899970205),(752,1876151),(753,4178671614518807011346619657535622),(754,21104030026474001425656910898503426065),(755,1040432679865278617),(756,911162559152462536124746473552),(762,107599010100150317097787465),(764,2271899778577775274351287710793772),(765,93696104726487173115076646),(768,1139540462862278817),(771,8560329705973257265287),(773,1080994217999302828),(775,1148550411768438946),(784,140203907670200),(785,1040453570586132612),(788,10804772888),(790,1148557008704086178),(792,134698496237605),(793,114852675792889671047356461),(794,1144046262788087982),(795,11363577188362450542617),(797,1144019320927789214),(798,59489240650539215899052608955766726694),(799,16442974361),(803,1148555359571206354),(807,19774619464241131486659961247844565012),(808,1098999269652856979),(810,140204712779966),(811,1044948926493810850),(812,7379454317793766481929),(813,93091014622876103306788905),(815,139100904914972),(817,1892581),(819,1745065),(821,1393950400484699774318308261039289876105895956),(822,13893181600),(823,134155922383032),(834,102266461036706),(843,1085498367919128721),(856,65894058146400494131478630),(860,316950433158348394484891820073),(866,69520245219352135872135336),(872,114852675792886373586526293),(873,108203399286036679835312166),(874,115457138711701986000461879),(875,9335133490562666307732),(880,3514697),(881,11363577185613537116185),(883,8486502188486216974535),(885,3791296843711222844304677996411036128646430726),(897,139104060407996),(898,27038962371691805898128501536506245975899488976900),(901,2150190453584401461496005454520324),(905,2596462899286689726949350430982182),(912,1143998428126150782),(913,93696436745360301518741529),(914,14352044320389790793794),(915,1787965337157812228),(916,316950432235930101266975703069),(917,1823994134176776196),(918,1842008532686258180),(919,9924825742699498405954),(920,8458081755156015546082795113062420),(921,181),(922,107598124629397786098835497),(923,2596457942085776020266374278848532),(924,3547445),(925,84931392511760914035556374),(926,107598678076773038304157764),(928,108203214782563847118676038),(929,3481873),(930,115462211297415),(934,3514649),(935,3547417),(937,3416349),(938,140204176162999),(939,3514653),(940,3547421),(943,3514655),(944,3547423),(945,1900389513039731463417044860373756957269681058753605156870),(946,3252517),(948,3252519),(949,252559716987521837668862312452),(952,174243349440283527341017540166483695681561),(953,3481897),(955,3547433),(956,126035018231867610875183154),(957,1783483730447679532),(958,1819512527466643500),(960,127243944051482240049889330),(961,954862087519248519),(964,2353014560199572512209740788736008),(965,138553364963511),(968,943342954769967026144683524116),(969,2548009),(971,3449143),(974,3547447),(975,14765645984),(976,102762974726248130400124947),(977,3318085),(978,345765104721392349424876011996440052138069),(981,316946806196354540473571155985),(982,115457138711704186299146334),(985,628950011931474664579096830098),(986,17114833134),(987,14610298737421724516418),(988,756685010740740136),(989,1026900988382969956),(990,900800198816596040),(992,76170517971991646007034017),(993,128150748948012475185659933),(995,1866199586675493380595453123526664),(997,140202028425366),(998,38388006967746293204910118),(999,316951037953299570387239477295),(1000,21270224100671354795366779500466921513),(1001,954843394345042004),(1002,1134987379439861884),(1003,1143994578694602878),(1005,940873120095352198416231268381),(1006,6936804534662414467217),(1007,38388006967746293205008422),(1010,14094164121),(1012,3449191),(1013,3481959),(1014,9335079439123485237428),(1017,141572087769837562967040294505719246561288),(1018,114852675792889672456642605),(1019,732894659248524227467590967313),(1021,1139531664353304724),(1022,314474553079768617940953825316),(1023,1080944183911415920),(1026,124826092412252981700476978),(1027,819735405523927094),(1028,1035908187637710950),(1029,684627416702812184),(1030,810728206269186100),(1032,103364830945329),(1033,8458391268877382425671391185805332),(1034,107598382910851808959569961),(1036,115154907193743536816980016),(1037,14094557334),(1040,107598678099293235598630948),(1042,3137845),(1043,16174932128),(1048,8855121781692070961176),(1050,1031445275242807497),(1051,8486484173537817460935),(1055,9335034400928590602324),(1056,3434472669205577010997255577311417814017540102),(1061,9335079442970702160040),(1067,628946386445504106124769886382),(1072,13892845713),(1073,316950433158339364745715818537),(1079,8855419055012142719088),(1084,108203546837467422882455593),(1089,108203214796074095909396553),(1090,114852675792889672457035836),(1096,140200014717078),(1100,2072729),(1106,711649014467035166),(1112,828762948696899734),(1116,13208440776058035019846),(1118,421971238626495623837783361260723659489286),(1120,126457260195987),(1121,9408843893572164288564),(1123,132506051117263),(1124,140204712763580),(1126,1032468592268291441402105470996),(1128,3991994022093203360272889059534160422133604356),(1132,7708197101385844351988185782845500),(1134,93089354384378223936118804),(1135,2353014560199572512209739983388680),(1137,13208364209366676987945),(1139,13288775827),(1144,1139542662422634644),(1150,107599010140684363212816420),(1156,1035941177416278153),(1162,9003096605238333579460),(1166,981897982155882520),(1167,111225898279992691584786471),(1173,140200551743650),(1178,8855473082259450224692),(1180,9371972920119111884869),(1182,128453091209504457470115888),(1183,119860794826887),(1184,6752319063033396625460),(1185,828759099332354205),(1186,89767464981835224367890480),(1187,887309742778802308),(1189,93394057986749173678776356),(1191,103915527094429),(1193,1148519071861825696),(1198,6789226074624819986589),(1205,8892177421425301536928),(1211,105015642783906),(1216,981897982156275784),(1221,604183655986723406334272274580),(1223,8412697195593711812805),(1225,604179122219720415050137354391),(1229,115457138711705835902058558),(1230,115457138711705834291126303),(1231,8892159406475626938525),(1232,3416421),(1233,3137895),(1234,140201827098822),(1235,3383607),(1236,2547993),(1237,19607897943394122334570776875350802452),(1238,2393542236369772647757286555721750),(1239,3416445),(1240,1148555360040960206),(1241,140203706269907),(1242,9002857885867424759941),(1243,1148538865957093530),(1244,2596462902913098066241086680350758),(1245,3383679),(1246,3137917),(1247,1139540462862385302),(1248,13893181590),(1249,117111478722693),(1250,3121521),(1251,2576175539736601708340871393149008),(1252,762606125262424593148619759641),(1253,138549270642718),(1254,108203214782563847118823494),(1255,76473782561661418252648610),(1256,17114833086),(1257,1900697),(1258,1900713),(1259,2072808),(1260,1900757),(1261,3449141),(1262,140204511576223),(1263,2548021),(1265,130857387729094),(1266,9408668240540568117398),(1267,3416405),(1268,2576175540341064627155384631164976),(1269,89767022003242036384530452),(1270,127007687516310),(1271,12415467544),(1272,2072760),(1273,3449173),(1274,14094164118),(1275,1098995421161300169),(1276,101715093651496),(1277,13134545706772720951337),(1278,1080983771162443888),(1279,693273020434118519865450110998),(1280,16174883000),(1281,17114554566),(1282,13171245515396144726036),(1283,16442687540),(1284,1080966726785761424),(1285,314470321470415540720478142508),(1286,262470492037476332793191841836),(1287,134703596765236),(1288,14315051745353585434628),(1289,139104999932085),(1290,900803498021822473),(1291,1745079),(1292,1704095),(1293,21103725755664602793293956060455157782),(1294,3416373),(1296,1098995421161300164),(1297,2924885),(1298,2048766032816022954160487756275732),(1299,1085468677548294301),(1300,3514709),(1301,131957436235919),(1303,114852675792889672457035868),(1305,3383655),(1307,8043699260975622668420),(1309,139103120785613),(1310,17114808479),(1311,132506050961568),(1312,1032474637598514405937420509204),(1313,70427677453826056135180441),(1315,8892402627796627202245),(1316,389300641935207681905832873525591345864708),(1319,2596462900193605457090606491222064),(1320,3121461),(1321,3121509),(1322,93394242494730004807254076),(1323,21270183535851542254136674022431424532),(1324,16376537289),(1325,7416419867933875028113),(1326,125733008115370442315399216),(1328,101708449873944),(1329,2531625),(1330,119860794368133),(1331,6789163015433608175749),(1332,73752924587179969481392333),(1333,1032480683002407281767987511332),(1334,3449161),(1335,140204713033950),(1336,3137847),(1337,16376045721),(1338,15503941833),(1339,93091568025198314727579684),(1340,762608847411554062319732760617),(1341,103064763441275221303656456),(1342,93696104730989123407880230),(1343,1482905),(1344,732891939054749636707565772838),(1345,104465953980465),(1346,102762974757773327792111636),(1347,9335151503865624019122),(1348,1866199586675050582155596822380552),(1349,981897982156128310),(1350,1900773),(1351,8855464076159572877366),(1352,1900727),(1353,1135026966690889852),(1354,1135026966892191868),(1355,314467903544966805623409025044),(1356,810733700538114069),(1357,1035947774888738918),(1358,125731532119097580047204360),(1359,103366442475687),(1360,999888187517091972),(1361,8855464086055177527368),(1362,8412616116498780954676),(1363,8412616117598292582454),(1364,139104060350652),(1365,108205022599515166275854437),(1366,174245675751557717948377515542046430388262),(1367,7674606730970861240456),(1368,1026930671908069381),(1369,2150190453584585897409895756611588),(1370,14647012062339038109700),(1371,2576175538828984902831325090914329),(1372,1020101282609553472421054029844),(1373,517288350962096842560927001475288666964036),(1374,1080989261941514281),(1375,3481969),(1376,2531609),(1377,10804772892),(1378,2924841),(1379,1794246),(1380,93090424309049696622772249),(1381,3481929),(1382,2695449),(1383,28317776302989068642133190450579977017154502541316),(1384,756683907134595081),(1385,140204712902846),(1386,1130504673822105760),(1387,2793753),(1388,2433305),(1389,108203214782563847118823462),(1390,130869356172006858332340249),(1391,84931318886932350073716756),(1392,262463237744553761983627837444),(1393,140204713033918),(1394,732891031327367257607480066056),(1395,732891939054749636707565772808),(1396,8154388734265127051316),(1397,62870046267194771252543621),(1398,1745049),(1399,14765654169),(1400,1148510824584945817),(1401,14899912854),(1402,886400735277397600362601693191),(1403,309521886043736398337828888605),(1404,981897982156111924),(1406,16980435145),(1407,981897982156013608),(1408,134154714382484),(1409,93394242503737204196360254),(1411,262460819745340580137078677510),(1413,828762948695810071),(1414,18777130473263230519975806581998821396),(1415,732894658104826098746225115161),(1416,1507509),(1417,6789163015433339715719),(1419,16845947030),(1420,13959954591),(1421,19275591001400993670816077920654770184),(1422,1049455268926750792),(1423,1745080),(1424,93094114090236391240957972),(1425,115759370103549751624073264),(1426,72544367576330079193792656),(1427,125732122559049518329397256),(1428,14899667091),(1429,93091014604860055328464916),(1430,107901352330105554903859260),(1431,3481957),(1432,14094557382),(1433,1098999269653364869),(1434,120960574963845),(1435,100616656666781),(1436,13289054355),(1437,17114808510),(1438,3023129),(1439,102762421305909871135760404),(1440,107598678076772488547999780),(1442,1049464619339218996),(1443,15089733919008555704326),(1444,14698152093),(1445,1035943376439132297),(1446,99437395434389155948429320),(1447,17281748995341499459303909360840900616),(1448,896317493198864519),(1449,1049451976231035014),(1450,819743646491574288),(1451,14899888263),(1452,810733705034899477),(1453,828750302635278469),(1454,8412399899736201928725),(1455,93393799696300595745202212),(1456,129661574212671980068962324),(1458,7822320299543273734169),(1459,9298140912781171499132),(1460,945824880326280696912056664111),(1462,139101979877536),(1463,1144042406913278024),(1464,63140865368410444705342629295335899156),(1465,3449189),(1466,1876152),(1467,1139521218723348510),(1468,9408965505607322550471),(1469,7822122094977765023765),(1470,8892312543159561420824),(1472,7416419867934143488133),(1473,9371765743541136334889),(1474,63478101042414914699239955438148321327),(1475,8412535051706494820393),(1476,157906306158329487247986210662206088093716),(1477,17114464416),(1478,954848886466486293),(1479,15369437353),(1480,15504023736),(1481,16175128760),(1482,7822230223706731487367),(1483,1049437680566059060),(1484,1148519072331612326),(1485,8855473099851636269140),(1486,115462009970841),(1487,2576175540341064600133237111128112),(1488,2576175539736601708340870654853168),(1489,812122821762932697843544236040),(1490,828750302635253896),(1491,881448370657337264749968695332),(1492,17114480790),(1493,8892393607401622069408),(1494,17114382486),(1495,9298239956233342033961),(1496,8855391997672062066729),(1497,8855337954475728314409),(1498,8855464055267173736489),(1499,111528129788949442226593852),(1500,139102516822164),(1501,16174743721),(1503,1135011022027219100),(1504,9297920205609078169724),(1505,42374213544980782013414385284440973446),(1506,19608465850863024581342657294729658388),(1507,140201827098825),(1508,121509860581523),(1509,17281748995341499385625023305551626248),(1510,1144034165945630846),(1511,124825944802264998271033414),(1512,9298239987020003795016),(1513,767558489956262898957153460249),(1514,107599010140684363347304516),(1515,6789226065828122902663),(1516,16443490502),(1518,5152301560659016346569042962063401),(1519,1139532215585505332),(1520,2072757),(1521,111228886720091576624545840),(1522,16846143638),(1523,115460643597584540124455015),(1524,102766849015396963443163156),(1525,1135007721545826428),(1526,7261734054629726838555180886933542),(1527,693273021061321325871452291079),(1528,11953868506667541897220),(1529,107598678076773038438522948),(1530,60150848751903525773131908),(1533,812120101089506725772310945817),(1534,93091568200840899285393428),(1535,111228886940776205038501992),(1536,2535563671855448907461402672087084),(1537,132505916776608),(1538,14899789847),(1539,16174620825),(1540,1144011620587798544),(1542,767558489734897463723427094553),(1543,8154442778558623580184),(1545,2292167331388691287914193067581448),(1546,20771479613851007436457157337637167124),(1547,63145550647122476612680803369643114532),(1549,5756068766866458976280),(1550,732891939128536614101445804040),(1551,115154464449364470646194244),(1553,14898749463),(1554,2576083914037667158376979762454536),(1555,73752887671172173986431108),(1556,6789194548327916740761),(1557,115457101809203890547515423),(1558,1499317),(1559,127558650462232),(1560,120960238985369),(1561,11474370266437979136041),(1562,132506788348004),(1563,1004412676522704926),(1564,693273020434010430175254290440),(1565,129659360333134167904780296),(1566,140203907670242),(1568,9297978736453596946455),(1570,1049438776252465206),(1571,17114505366),(1572,70126220951332925597876358),(1573,15436906723),(1574,70126110207823587592184006),(1575,1080995317645164735),(1576,9408979020254428250318),(1578,2941237),(1579,115457138711705835902189662),(1580,1044949476248707081),(1581,1049438775446929462),(1582,1148557008569884834),(1583,92362802372633),(1584,1974441),(1585,76472712479357910354493480),(1586,1076486768202145926),(1587,1076488417469587590),(1588,14899871777),(1589,981886983952621719),(1590,844307751627136604152753627156),(1591,6789158474995508510749),(1593,113812943667359),(1594,1876025),(1595,15369576632),(1596,1049454175388352649),(1597,77078245421930237054738566),(1598,15503794359),(1599,9408965505605913084038),(1600,8486448139792660217990),(1601,12415582260),(1602,1080995317645164711),(1603,115457138711699237825658942),(1604,828750302635262087),(1605,16175112376),(1606,129757876101316),(1607,14295810198),(1608,14899970207),(1609,92369781587998),(1610,2596462902913799249707862003007568),(1611,134155184283844),(1612,828761294999453748),(1613,812122821762932697843544301585),(1614,14899970201),(1615,1085497268139270320),(1616,851279296895164548),(1618,132506051117257),(1619,990909029500035205),(1621,1080995317645164721),(1622,9371765728147973546037),(1623,932349587209052310),(1624,19608222563472465505014597166687494185),(1625,762606126184779812882075762717),(1626,860289795288826018),(1627,2072759),(1628,732910980079206987729029373977),(1631,762606125114837128110189740037),(1632,10268885140),(1633,2924853),(1635,6198808653876867432469),(1636,6715425576530815139861),(1637,20273120547284908781218140492195577876),(1638,7379508363184359145493),(1639,8486204891529061244949),(1640,1148555359503704215),(1641,767558489956258394258014412822),(1642,93696104730988573517668377),(1643,1999001),(1644,8412526037910505988148),(1645,76473561182722535221584076),(1646,828748653367836820),(1647,16376455337),(1648,139103052660764),(1649,140202632241307),(1650,1026935627428962436),(1651,93091568025199964062130196),(1652,8043735294171023548500),(1653,76472601798893467560247320),(1654,1031444175731146949),(1655,4949472510447885535449209307201684),(1656,6641476413471297085465),(1657,1080989268317118505),(1658,767561212105392368128467787817),(1659,119687567058781688916320283),(1660,16376537319),(1661,6641530511650326749316),(1663,10957636226550998532116),(1664,93091014622876103441031209),(1666,139650392899608),(1667,1148557009375191202),(1668,1876137),(1669,92362802389045),(1672,107601666449312979251273769),(1673,14899912902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570235 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf410683850235 0x8360cc83d107a6 0xccc07c87e91555 0x176409785a91056) (w 0x153427987d50f76 0x13bc35486ab0a76 0xd2c1c283d307a2 0x83440486bb0c26)) (q (w 0x1534452420d8332 0x66455088070722 0x84e0358304841f 0x83610682f1041d) (w 0x260464385c51011 0x31b426781d51376 0x110c224844f010e 0x169c38f86cf0332))) (q (q (w 0xb82107c0e30bda 0x20a400b87bd13ce 0x1ee41a08b37093a 0x48c3dd880b041e) (w 0x1aac40687d30e3e 0x1f5429d84f30d96 0x13bc3638b11163e 0xf4c1e88333196e)) (q (w 0xbf200bc20d0332 0x1fa418382190b8e 0x20a4415879d1342 0x1c7c4cd82cd105e) (w 0x226453f87d5101a 0x13cc084812f13a6 0xf44277853b0a9a 0x1af4106819907a6)))) (q (q (q (w 0x334a00bc017100e 0x152c277420d859a 0x6641e983d1041f 0x19aa136c0170fae) (w 0x17b42da83dd0a2e 0x1ab429484e085ab 0xbde34f84fa85c3 0x2cfc2be82e311b1)) (q (w 0x1a9c4f389a1135e 0xc9c10942e387ba 0xbe62a48b568427 0xed217ec54316ad) (w 0x19a426843058962 0x19221a0c67b0cf2 0xd2e2f68a2f138a 0xda64fe800b04d9))) (q (q (w 0xdf6251893f002a 0x15943cf856b0a8a 0x17142058c4c876b 0x102e1b2843487ab) (w 0x57a0bac17511e1 0xa14273415f8d5a 0x25c40af891a850b 0x276425e828482bf)) (q (w 0x27aa142c41b0d5a 0x7ec4cc822f0d42 0x160413a89871552 0xc40f881ed0b7e) (w 0x276414285a701a2 0x317c16f81d9059a 0x24c20f6c90300d6 0x7b635681ed05e2))))) (q (q (q (q (w 0x138c298803503e1 0xfc40d88834806b 0xd401881f10b96 0x22dc0d98c728063) (w 0xb3435f81fb181a 0x5544d38931130e 0xd94172878705e2 0x2f3444b899901b6)) (q (w 0x149428d85290a4e 0x7640f689630062 0x317c48182df0d5a 0x7ec185403190ea) (w 0x6c61998c8a806b 0xc20f6c2b9129d 0x8e458f403195da 0x1cec09e41f193b2))) (q (q (w 0x221202dc05b0402 0x1ce440f82e70cfa 0x17b441087e3165e 0x12f404c42398d42) (w 0x57c0f880308133 0xb6412d403192e2 0xa9c1e1415f9162 0x146c292883683e3)) (q (w 0x13d213ac5650ad2 0x3072142c489091a 0x181c62442b980d6 0x14cc291800a85b3) (w 0xc2e2098b3085cf 0x300a1f8c56d0841 0xe1410644238a4a 0x36c1b282e4886b)))) (q (q (q (w 0x11261af81f48887 0xfc2198c33117ad 0xcfc3f643f183c2 0x6f401783110f3e) (w 0x3042238cfb0a4e 0x642226c4bd1772 0x15c42c4444f8a86 0x1a0c57b44518d56)) (q (w 0x116c1e344598cfa 0x134c05e805900d6 0x4e406c813f02d6 0x3743a687571452) (w 0x2f62e789d680b3 0x366130825f05c9 0x97e2b8859d13c5 0x1b1c3438b7917b1))) (q (q (w 0x2eb21e3c54b074e 0x1c6c38b830f0b2e 0xc3c38e445b8a96 0x10ac5d4820f18ce) (w 0x152c0aa845b0d22 0x2a2222dc3c70d82 0xccc1e3446396b2 0x1a2c6688ba889a3)) (q (w 0x134427dc6c30d0e 0x14c608c84f28a33 0x14ce51b84090015 0x384220848307a9) (w 0x118457c41a7834e 0x1206280848107ab 0x1c7c0e8836707cd 0x1bc44de83ac83a3)))))) (q (q (q (q (q (w 0xf0c1e0835d070a 0x17b438f81d1054e 0x1b1a0e8c6cf0d3a 0x2be21f3c3450c7e) (w 0x246229ac4ab0942 0x14b404b457d9132 0xa8c0524097888a 0x8c40fd89108547)) (q (w 0x3d404b8ae88b03 0xb405c4587800e 0x319c5ec45898292 0x1436386870e2e) (w 0x20ea2ccc54b13a6 0x2943af8aeb1492 0xc0c2658bab0f36 0xe4443f846d08d6))) (q (q (w 0x24142c38af903f6 0x241c36383550a92 0x169c00c80051226 0x70c5ad810913a6) (w 0x86447583e7113e 0x2e4c488856d180e 0x246c3678171121e 0x15f428783450b32)) (q (w 0xc0e28084810a76 0x209c181868b02f5 0x70c0028b930d8e 0xd441d54303868a) (w 0xa9c1e183c1177e 0x319c38b891b1742 0x48c18584ef0b0e 0x143c37285a7000a)))) (q (q (q (w 0x1b1c343868b16b6 0xf9c1a2869d13a6 0x243c18189170bda 0x15a4249857d02e2) (w 0x280c29c43ab8386 0x724533891b01fa 0x24442eb805f03a2 0x243c2b484610756)) (q (w 0x70c37289d3000a 0x245c2be8171068a 0x26f451740fd8606 0x1b3c1d5c71f1856) (w 0x48c48d890508db 0x3f429d84811716 0xf9c44f8303122e 0x243c1a281c316b6))) (q (q (w 0x3f6287857d02e2 0x1b1c33686870701 0x227c1f7891b0a96 0x424091811d120a) (w 0x245c0b8890f16b6 0x175410c88eb0b9e 0x70c4e985c51222 0x159207ec34501fa)) (q (w 0x246c35d821d0a76 0x23ac48881c3076a 0x173c2ea85c5122e 0x243c2be89d30b4e) (w 0x1932181c0fd02e2 0xac424c835d176e 0x1c4013883b02fe 0x1c7c36780f50bda))))) (q (q (q (q (w 0x9c1a28148804f 0x274c2d38171121e 0xc0c48580fd0afa 0x230a013c0f5036e) (w 0xa842b2879f012e 0x6dc07a80271236 0x3272013c0fd000e 0x48c482417f81fa)) (q (w 0x1c3c44f81430722 0x5fc29d854d068a 0x19cc33f84d901a2 0x26ec4f98b730aee) (w 0x1c7c5178817103a 0x1a744e985a70d9e 0x17b40e18303154a 0x243428b8171121e))) (q (q (w 0x9c43f857d15da 0x246c2a58564804f 0x9e07e81c3004e 0xd64343868b18fd) (w 0xa8618189d3000a 0xa9c41d81c10b11 0x32541b884930932 0x1b3c38f817f0a76)) (q (w 0x1dc48882a11236 0x9c47589f90b8e 0x169c0b8890f0bda 0xc0c485857d13a6) (w 0x2be42548aee804f 0x245c07e85490a86 0x9e07e8c9d004e 0x246a03bcb250e31)))) (q (q (q (w 0x2d2c0a340fd8a96 0x17042e787a502ff 0xeac48b42a1980e 0x1c2401383010542) (w 0x1b3c2a6889f0abe 0x1a2c3658525121a 0x5c448783450d8e 0x2464287853b01fa)) (q (w 0x152457c852d17be 0xd1c0bf42a18a02 0x24140918a430b36 0x1b1c345868d0542) (w 0x5fe2af83450d96 0x2ce416d859b020d 0x25041e4880d098a 0x13cc5a98a42820f))) (q (q (w 0x2c7c345868d0f06 0x25040838145084e 0xd144e98549004e 0x150c57c4107920a) (w 0x11b448b82a18952 0x1e7c1f3856b113e 0x3f429d81070386 0x41e0b8890f02fe)) (q (w 0xa862b5879f0541 0x227a181c1b702fe 0x245c29d846d07ce 0x243c07e81070606) (w 0xf24406430382e2 0x3ae66e814701d6 0xc0c4828a611282 0x9c0988107036e))))))) (q (q (q (q (q (q (w 0x29840db80ea820f 0x9c48289410262 0x145c58f890c81d7 0x4c453080eb10fe) (w 0x2bb448640eb820e 0xc0e083887f0a2e 0xe141538b230e1d 0x30021acc3bd0786)) (q (w 0x26ec36a8c570c32 0x22143fe881703ba 0x242c249835906ba 0x24444e985c50ad6) (w 0x5fc2db87d1043a 0x1af438f85ed0d9e 0x24341a28303036e 0x3f408380eb15da))) (q (q (w 0x244c0b8890f0a76 0x7445cb40eb920e 0x23ac0b8890f13a6 0xc0c0db834501d6) (w 0xa8448b40eb81fa 0x15f40e1817f01d6 0x3f63468a4281d7 0x2032083c6ad09fd)) (q (w 0x1a2c2788b570232 0xd1407580270d8e 0x3ae0c78568804f 0x5fe1d884830ad1) (w 0xdcc53789f117be 0xe8c1bc89cf1192 0x1b6450388bf1256 0x77648c89d11232)))) (q (q (q (w 0x44448783ef1221 0x320c2e585c511d6 0x1b0c42e831f0686 0x246c5038cd713e2) (w 0x246405e891703ba 0xc0e485891916ee 0x188c09481251541 0x4a60028102824b)) (q (w 0x18f21acccfb184d 0x2be21b9c79d0fd2 0xc444138bdf1806 0x6cc612889e86f3) (w 0x2be21d1c19d10ba 0x320a1d5c49f0952 0x21c0ee891b0746 0x9c42e84f700d6))) (q (q (w 0x1b0c2eb837913e2 0xc0c20d858d140e 0xde648c85750436 0xf26287852f08c5) (w 0x27c41bc81fb1905 0x1fb458f43799232 0x106c1bc890d07cf 0xde62ba89190606)) (q (w 0xde447584731231 0xcfc226881a86f3 0x15a2213c311097a 0x152417c84ef00be) (w 0x227c0cf8c24889b 0x15940e7854d0cbe 0xe8c1888bdf15f2 0x1ac4f88c8303f6))))) (q (q (q (q (w 0x31d442e830311d6 0x281c48c86c30b9a 0x246c0138379121e 0x694197446383ba) (w 0x14bc41d887f16b2 0xe8c231879f10c2 0x31d448d8c8303f6 0x23ac03585c9122e)) (q (w 0x109c486885d0606 0x27c450386c30b9a 0x7740138379121e 0x109c48684f71232) (w 0x7741bc890f13e2 0x9c42e89190606 0x21fc4308cf083bb 0xcbe0ce852f17be))) (q (q (w 0x14d444f81a31075 0xcbc2b2856b0a9a 0x227a197c311033a 0x15ac2a684930fe6) (w 0x12643f943798aca 0x7140d9883b113e 0x169c48b8c8306f2 0x13dc552832f0792)) (q (w 0x198c67c83e7121a 0x171c475806b0836 0xc7c1818a070d86 0x21740ee891113e2) (w 0x14d20eec919004e 0xc0e2b2856b0a86 0x2184197c52d15f1 0xde60dd83030a3e)))) (q (q (q (w 0x209c2b38ae90ac9 0xa8615085648747 0x1a7436185c9121d 0x23021e4c1dd0d36) (w 0x2ccc67c810319f6 0x243435684bd0ade 0x9c0ee850f0a2e 0x206c57c446390fe)) (q (w 0x26425e856f08ce 0x4d427b80d1121a 0x227c0cf8111027a 0x217422783ab1432) (w 0x1c1124481804e 0x2be41fe854905f2 0x119c67c85c90a36 0x1ab425e89d90ade))) (q (q (w 0x13dc068890d0132 0x9c42e813d026a 0x72c41d42258836 0x6740cf81a5113e) (w 0x120408482250397 0xcba112c02710ba 0x209c1d182a10a86 0xe445c4432f837a)) (q (w 0x67c48d84f716b2 0x149444f854b121a 0xeac57c8a190ad2 0x209c197887f10ba) (w 0x13dc5fd43a38542 0x15a448684030926 0x150c261851b09de 0x9c42e82a10746)))))) (q (q (q (q (q (w 0x9fc48642a18792 0x198c67c890f0d5a 0x1a042a58bec8747 0x7ec1c883091236) (w 0xe8c48886bf0656 0xec40d9889f0222 0x269c3a489e70542 0x1d2c56587471466)) (q (w 0x1ac197887f044a 0x9c42e834311d6 0xcbc2318c830666 0x1d3c09a42258836) (w 0x30ac0cf8111105e 0x27d448d853b113e 0x34467d8ba909e2 0x1ab425e856f1666))) (q (q (w 0x77443f8517121a 0xa86287802710ba 0x4f40c484f709f9 0x20bc30c874f0ec2) (w 0x30ac0d1811113d2 0x227c22a86bd0722 0x124c25982b11236 0x20ec29d854b0a9a)) (q (w 0xde42ee879f0ad6 0x143c1508165037a 0x106c0ee8913120e 0x245c013885d00d6) (w 0x243c3318934827b 0x227c35e846d13d2 0x14ec2a5854d1236 0x1dc20c4c91703ba)))) (q (q (q (w 0x198c488893503f6 0xa3c48d8aa50e3e 0x1a7c27784b51366 0x2434241847f09ee) (w 0x177429685290966 0x126415881890ad2 0x7740de83791076 0x9c42e806b0836)) (q (w 0x16020c4c13d122e 0x200c48787770cc6 0x1c7c367864b0696 0x198c552428f83ba) (w 0xb7427b8b590f8e 0x146c277890d0806 0x15a429a84c305fa 0x20ec0e288610606))) (q (q (w 0x1ac20d828f0562 0xa3e2dd802710ba 0x12642b481c51075 0x146c29a42a18926) (w 0x71448683030ad2 0xac44f9883b04fe 0x17b45178ba1103a 0x24d4331890f0d3a)) (q (w 0x774367871f051e 0x62443f802710ba 0xd0c47585bb1906 0xf52147c9170542) (w 0xec42b4856508fe 0x1a1c36f84ef0d8e 0x152c38e87171366 0x33e43448c3c8697))))) (q (q (q (q (w 0xa845ac87c68747 0x24142018189027a 0x1ac2a5851909de 0x245c2da868b010e) (w 0x9c42e84f70746 0x243c356890d07ba 0x171c4ea41898cc6 0x6260c488eb0757)) (q (w 0x1a1c204840d0701 0xf262a586c317b2 0x12f44fb835315f1 0x127448543d58d5a) (w 0x15c432b80e08903 0x33620685c5019a 0x12040668179034d 0x171453a840d07aa))) (q (q (w 0x3364858639117e 0x2f6448784031399 0xcac48282f10d56 0x5e6013885d0b62) (w 0x243c2da82a10bd1 0x23ac24e8d091216 0x1e743f48abf02f2 0xeb4417882b105a)) (q (w 0x18e449a81dd0e3e 0xc5a0bcc9110d76 0x243c3ef8b5306ba 0x1aac5ec81f300a6) (w 0x1e2c08d86cb0d1a 0xe444828c8305e2 0x1b944888179070a 0xde443f405383ba)))) (q (q (q (w 0x19fc035883b1636 0x13dc24b88eb0f56 0x100c2e38109154a 0x2f6436584f1121a) (w 0xbc4199868b0d5a 0xa8420d802710ba 0x16d40ee85ed0d3a 0x21fa08dc663121e)) (q (w 0xbdc28785170bba 0x2a9427b84970cfe 0x1a7420d802710ba 0x23aa0bcc1dd121e) (w 0xc5e18f828f027a 0xf563568b1f19be 0x2f6466f83170d8d 0xf5448681790806))) (q (q (w 0x17b42da811b120a 0x33433182a1121e 0x1b3c384863900a6 0x2a22029c1dd0e3e) (w 0x21fc5ac850f033e 0x20ec0e283790606 0x106c55284f70f56 0x11b208dc85d00d6)) (q (w 0x243458f8c83027a 0xeac47582190236 0x198c48785ed0b6a 0x9c3848639019a) (w 0x227c29d81dd0e3e 0x324444f411b8a9a 0x14ec51780530a1e 0x1a742f6821d094e)))))))) (q (q (q (q (q (q (q (w 0x77438f86cf0b62 0xe4444f41798d76 0xa3c29d854d155a 0x242c482813d03f6) (w 0x1aac1cc82f10d8e 0x24d435d8179121e 0x18e410c81dd0e3e 0x4f647589110b62)) (q (w 0x1a442158c67041d 0x15a210ec54b02f3 0x5fc38d43038762 0x1b0c363821d0702) (w 0x5fe2a586ab0732 0x280c29a84610965 0x18ac2cb85650ad2 0xd0c38d85d70762))) (q (q (w 0x169c10e831f044a 0xd2c2a586c30d8e 0x2d5c63243179216 0xc5c345818917b2) (w 0x6261a5854b1216 0x227c4888c330655 0x1c6c51e80af070a 0x9c42e86870d12)) (q (w 0x184428c89050a96 0x1274475890f0696 0xcac44f43178312 0x304a195c385074a) (w 0xa6405b883b00ca 0x8b420184330862 0x1c6c3488353041e 0x238c3f7879d0656)))) (q (q (q (w 0x55448b8a2b1222 0x86418b86c314b2 0x243c0c4849d11d6 0x24142a5802710ba) (w 0x2de1a586110a32 0x5fc0c4c5c90d85 0xd2c05b86ab0cc6 0x1b0c09e8b44816f)) (q (w 0x242a0bfc6ab1a12 0x4f448b85cf044a 0x1b0c18f83430b4e 0x72c54442998d8e) (w 0x118c5ac806b09ee 0x23ac10c8aa510fe 0x2eec2e7832f1932 0x72e013885d0c72))) (q (q (w 0x21fc24c8517138d 0x7140de890b1076 0x4f42f681d1093a 0x169c36081cb122e) (w 0x5fc487869d1222 0xa64356890d03ba 0x164c62c81348397 0x1e643cd87eb0e9a)) (q (w 0x227c0cf87230222 0x2d6448584ad1432 0x245c197822510fe 0x23ac09e81fb0b5a) (w 0x1b2c18f83431906 0xa64356890d0396 0x1aec0bf890f0ada 0x4f6013885d1222))))) (q (q (q (q (w 0x5fe32e82bb044d 0x27320e5c49d0431 0x20745198b73058a 0x246a14cc56d102e) (w 0x8641d580b7027a 0xb161e2866e8577 0xeea18bc5a917e5 0x243a195c7191956)) (q (w 0x16ec2db890b0732 0xd2e3568a58865f 0xde60da89531851 0xbda1e2c6ad02a9) (w 0x5fc33242f78682 0x20bc1b9882a82ff 0xcf21a0c6bd0e1a 0x58219ec39d0256))) (q (q (w 0x19fc60f41618256 0x25740f687dc86e7 0x242c66c822483db 0x2a4467c8689015e) (w 0xeac15d85c11726 0x2dc48d813d0cc6 0x243413f887e844b 0xa9c58f894313e6)) (q (w 0x28bc5d0828f103a 0x227c0d985650a1e 0x17b408d80530542 0x245c38f80cd065e) (w 0x23ac487869d044a 0xaec45f83ab0cc6 0x9c42e81dd0d9e 0x9e05b891b027a)))) (q (q (q (w 0x31427885070d31 0x52c16e40538182 0x20dc27a40cd9406 0x4f624882a28237) (w 0x8962038405057d 0x11fc147c9b31349 0x17241c042a18906 0xa8e35586630d86)) (q (w 0xf8a15dc11d0321 0x1952197c44b0a86 0x100c2c743d598ba 0x118e25a867f09de) (w 0x29ba240c54b18a1 0x124631384838ab2 0x125e16d81270635 0x2e2259c2c70d2d))) (q (q (w 0xf4227ec1bf058e 0x344c0a08af30182 0x141e0e28aae89ff 0x1432094c00d0251) (w 0xe02019c4e10066 0x1ab4270450d8dbe 0x2cd427f856e8a33 0xa7c0524535897a)) (q (w 0xd5e1ab8cb4853f 0x6dc00380f5012d 0x17b439e8b3e812f 0x3d64d089e707ba) (w 0xe822b3c9a31171 0x131409743a1823a 0x15de2a584ef175a 0x15f62628c791181)))))) (q (q (q (q (q (w 0x206c27984331211 0x161e32c813a8b03 0x42e085810f0e4d 0x1afc07282cd1819) (w 0x2404439892f03f6 0x12740e182f10396 0x9b43ff410f9396 0x6660cc88e08b13)) (q (w 0x12ea2c9c4c3150d 0x4a225dc72901ce 0x12fc27384e10a46 0x146c2928afe89cf) (w 0x16660e288608a47 0x8222cec0db1871 0x7342de42098c12 0x97a0e6c5fd122a))) (q (q (w 0x178c59c425f8b7e 0x13ca2cfc20b024e 0xd6e105835b05ba 0x168616683911371) (w 0x3fa2d1c6a919f1 0x9a404640ff8a4e 0x55e2a28156811b 0x562134c5570575)) (q (w 0x93404841598736 0x8619080208123 0xbf2126c6a10ac5 0x1aac0c442bb8986) (w 0x14c6262853085fb 0x1b42150c5590541 0xc8467a45578d3e 0x65e35581968ac7)))) (q (q (q (w 0x15ea115c3250455 0xc9c0ea457b8d46 0x16ee250883e83ab 0x29e22dec6a3174d) (w 0x13dc10945cb8d42 0xcc608f83308427 0x12ea147c559051d 0xb3401d44bb86ca)) (q (w 0xa36190828c8077 0x2f721d7c21b075d 0x1aa417a45e38642 0x17a622986b085eb) (w 0xfc215cc5b30571 0x1afc65843f18b5a 0x5b6356816c8bfb 0x118a14cc5ab0531))) (q (q (w 0x4c42c344638cea 0x16e089805a8b0f 0x2e405982970149 0x21cc0718918814b) (w 0x21d40ae891c8167 0xa5e523827282bb 0x181e367871f1109 0xf441e98b9d100d)) (q (w 0x12a424f858287a7 0x1e7c25585828c13 0x1a84174460d8ad6 0x28ba30ec2cd0646) (w 0x2722311c6cf0e3e 0x1082312c6a106ca 0x8bc1c3801d0036 0xb340fd826714ee))))) (q (q (q (q (w 0x242a00dc1e10ada 0x3c4328462794fe 0x18fe199899e8c7b 0x6ae2a681ab1631) (w 0x25e447f85fd1305 0x20dc27745fd925a 0x19261bd81ce8c8b 0xb720bdc42b02f5)) (q (w 0x158421584ef0946 0xba2325c6910882 0xd9e166830706ce 0x19460ee8a0714e5) (w 0x21ca0e9c54703a5 0x10c46334547868a 0x1b7c38b85470d96 0xa845498ac70296))) (q (q (w 0x152c2b2856908c2 0x1e3a2a3c8730386 0x2cac03286559876 0xe6424e897b1202) (w 0x26140fd8b0e8cb3 0x6243318995175e 0xc8c0f0863112f6 0x26542d38c9a8313)) (q (w 0x34245dd86cb0442 0x1b8c0c489010686 0x1d2c50e87731596 0x258427b89ff0e92) (w 0xb34088884f0cb2 0x19660cf80e30646 0x13dc38d83851711 0x12bc29c89610dbe)))) (q (q (q (w 0x15942b4850f08c2 0x22540cf8659038a 0x38c26483230a96 0xa842b444af8d4e) (w 0x14b40de8a930cb3 0x19762a585dd0a3e 0x1c74181c2a10605 0x146c2998c671526)) (q (w 0x5044ec8b1f0a4a 0x12bc4b785351a26 0x12be2a588e50cba 0x5ea32fc73303b9) (w 0x88433182a30d22 0x258427b806b1512 0x17740ad417b8a96 0x26dc0c68ce30192))) (q (q (w 0xa8454981910986 0x1c6a064c54b0ac2 0x83c36386910762 0x22520adc54b17b2) (w 0x143c296817b01ba 0x194c2e885611202 0xc7c0a0838112de 0x1b0c3638c670b2e)) (q (w 0x3762a587170882 0x22d466884af125d 0x2ea45ab818f18ce 0x67406e868b140e) (w 0x152c38d871702b6 0xe041d88a0081bb 0x152c38d80dd081a 0x376220815b0a8e))))))) (q (q (q (q (q (q (w 0x5ee2a384af0cbd 0x14b444a810f0cbd 0x10344bd8561130a 0x1a1c2228399152a) (w 0x43e0ad854b01ba 0x24bc0c7817b1169 0xb74633845b0e3a 0x10ac3618ba9021e)) (q (w 0x56c06e86870d22 0x14e206ec54b0882 0x13ba087caf3089e 0x1a4436f821d0a66) (w 0xf1c187871b0e3a 0x15a20adc54b09f6 0x197c15084af1396 0x56c49785471526))) (q (q (w 0x23942a5865d021e 0xfc25780b682f7 0x1b7c2a387090e66 0x43c0ad892f02f6) (w 0xfe2a588e50cba 0x152c01f80c90ac9 0x15942308568807f 0x152c01f80dd016f)) (q (w 0xd3415483ca807f 0x2b2417287f70466 0x1d2c50e8a410ee6 0x19431881350e92) (w 0x11545a989010432 0x1aac4bd85a70882 0x258420689848193 0x237413f822f0e16)))) (q (q (q (w 0x28744f387731592 0x18c409a87490e96 0x2d4c480821900ca 0x263428785390896) (w 0x1aac4bd85a7129a 0x3264b780c9112a 0x240427b8069169d 0x11fc2188b5312c2)) (q (w 0x213c06485610926 0x24640ce81bd038a 0x1ccc4b780b30b4e 0x3265ec84030262) (w 0x240427b806b0f8d 0x10c45a989610442 0x15a4287849308fe 0x42400c80c90aca))) (q (q (w 0x13c45ab840317ea 0x1b2c4728b2917b2 0xbc4355868d0d16 0xccc58f896f0166) (w 0x852064c1310e66 0x13b45a8831b0b36 0x128c25485d681bb 0x1dcc3828ac8821f)) (q (w 0x4d43a4874b143a 0x1ac21c896082b7 0x22540cf815b00aa 0x43c2b584670a5a) (w 0x2614362897704ba 0x169c472894d131a 0x43e043821b0526 0x7540adcad70425))))) (q (q (q (q (w 0x64087824b12c2 0x13cc59c812d0faa 0x22d410d863101ba 0x150c2a48a930a9a) (w 0x1a2c3658c2d1232 0x25ec199868d0526 0x326a087c2f10d56 0x213a0bdc067169a)) (q (w 0x38c0ce817b038a 0x150c5b3418d89ee 0x143c2b2879f0ad6 0x24c052419189a6) (w 0x4ac5638a651526 0x1cc226835b05ba 0x171c360868d0d16 0x8842e88995031a))) (q (q (w 0x169c2ea89610d56 0x1450386ad12de 0x69459b889480e7 0x2394039884f02f6) (w 0x265435582210b4e 0x13dc50380e30ba2 0x1ab44b785d512c2 0x326c566813a80e7)) (q (w 0x1ce41b3409380ce 0x213c0c887c90f3a 0x38c19186bf0126 0x5a049c18d09ee) (w 0x113410589990b3e 0x1754346868b007e 0x17444ca86c10b8e 0x634049892f00e6)))) (q (q (q (w 0x26142e889950d82 0x17544b082210b8e 0x1a6c356896f0b4e 0x3102039ca070d56) (w 0x27d440d88b506b6 0x1b042ea868d0d16 0x512039c0730212 0x160416e8147172a)) (q (w 0x1abc34584f31036 0x1b042e385d50d5a 0x2fa049c07310e6 0x1df43ae872b0972) (w 0x2dcc13540a59492 0x79404583610af6 0xd2442780a50bde 0xa415386850586))) (q (q (w 0x286c0f9820103fe 0x34444a8bd90a76 0x11340a48a6705ba 0xb341c880190386) (w 0x2f0449780170c26 0x48c0908999116a 0x263401f87e50232 0x281c34588e5129a)) (q (w 0x1b042d386ad12de 0x17444ca85d512c2 0x25ec2e389850ada 0x42403988730d56) (w 0x1b9c5ec40178126 0x240400b89d48053 0x1ce4a384f2802f 0x1b0a00bc0170d8d)))))) (q (q (q (q (q (w 0xd0c00b408b8ba2 0x16e457340179202 0x2c6423f8a928127 0x6bc12b82690356) (w 0xfbc091892e814b 0x22d404381470212 0x265463b897b014a 0x92c4c2803f1332)) (q (w 0x2fe0e180171402 0x26141f781090af9 0x4ac59c892e8257 0x1e4219806f0faa) (w 0x28044bd8995017e 0x5c0438c770496 0x29445a803f1332 0x19fc5b040798d96))) (q (q (w 0x1084287878f017f 0x12ac166856b1656 0x2a4c497897b0442 0x113c52186ab0c62) (w 0x246435386c710c2 0x34407680c5018e 0x3404281c10286 0x5c043821b000e)) (q (w 0x1b2c2d38b1f12de 0x70c5ad408580f2 0x160427984170faa 0x21436586c70d16) (w 0x1dcc5d78232810b 0xc1c4c287990b82 0x1af41c882cd11be 0x24bc4bd822100e2)))) (q (q (q (w 0x1a6c35586310faa 0x1b1c08c81230ca2 0x1540428109008a 0xfc4cc8017010e) (w 0x2c7c4b780a5116a 0x1e603c86cb0b4e 0x52408480d11789 0xe4416681c3028e)) (q (w 0x18c4521892f0d7a 0x1944345868d0d36 0x5c043821b0d8e 0x29445a803f1332) (w 0x1e61a280790d96 0x21621b84671899 0x29650c81ab0235 0x113c45a89cb0a9a))) (q (q (w 0x2a4a062c1090222 0xcbc25e8ced1442 0x6244bd896f0b32 0xae457282130c62) (w 0x1e643cd87730e9a 0x246416680c50612 0x21c20d806b0e66 0x1afc2c6807910e6)) (q (w 0xea062c01703f6 0x8bc3cc80610fd6 0x16b40f082670612 0x266448c897b059a) (w 0x21c01f87330732 0x7ec35f807910e6 0x1860628961002e 0x287459580df0075))))) (q (q (q (q (w 0x1e643f587730f2a 0x2862095c3090237 0x44445a844f152a 0x3144b080610212) (w 0x2ba030c07910e6 0x5160aa80c58d12 0x261418080170436 0x12fc677417b80c2)) (q (w 0x1e7c27284e308be 0x22540de85290ad6 0x29920c4c0d101b6 0x15340928a1903a6) (w 0xfc4cc83f3116a 0x1dcc1198baf038a 0x2cac3c3878d134e 0x25bc3568cf90312))) (q (q (w 0xb342dc822b03c2 0x2394331865f12f6 0x1ac0308985010e 0x21cc00b817b12c2) (w 0x1a4c4f2406180f2 0x1a0456e417b8752 0x7840ea8a250f92 0x7720c4c4f701c6)) (q (w 0x24bc0438189185a 0x21cc00b896100c2 0x25ba0c6c97b00f2 0x24bc0c68191942e) (w 0x18449785e100c2 0x24bc0f58994831b 0x3720d7c18d00c2 0x37627988b10492)))) (q (q (q (w 0x1a540158073086d 0x29d432b80e1152a 0x24bc47285c5081a 0x6bc31c818d00c2) (w 0x2b6409a403f807e 0x67442780650fee 0x2fac276810f00ea 0x25bc06e8a930212)) (q (w 0x18c436585430a92 0x324345868d0d5a 0x26142d882f10666 0x5c043821b007e) (w 0x184497807910e6 0x64200bc1af031a 0x18449780790166 0x20d200bc733002e))) (q (q (w 0x2a7a01fc4bf0a36 0xf941c34061977e 0x1dc56a82c880e7 0xe7c1e083bd04de) (w 0x12dc25c82be80eb 0x9da03cc4d309aa 0x342c1f840b38242 0x2e8a064c0e7059a)) (q (w 0x317c0c440dd8f52 0x6fc52d40e18436 0x6363928a10821f 0x28343d1855717e1) (w 0x16420c8c4570efa 0x9ca0d7c61703ee 0x1a2c01441c18912 0x756003812e8053))))))))) (q (q (q (q (q (q (q (q (w 0x77625e84ff184d 0x1d61b581ed00e9 0x1432105c11317dd 0x122c026421d8896) (w 0x8862298532809b 0x42115c375004d 0x17e212bc2bb05f2 0x1c3423d8a0d16d2)) (q (w 0x12f41f042699336 0x265c500896284d7 0xa745e1426f868a 0x47c343868d0eaa) (w 0x224436380f90d96 0x153a07cc39f068a 0xd1436585d11726 0x11bc00d411f92be))) (q (q (w 0x70c02886a5054e 0x25641a280870c4e 0x174447985a71726 0xd1436585c912ae) (w 0xbb4558838684e7 0x221c66683650192 0x25844aa82cd03c2 0x1abc3568a0f06f2)) (q (w 0x1b1c30789f10d36 0x47c490827304de 0x17442e488f312ae 0x232c5c986cb12b2) (w 0x2efa064c34512be 0x1dc195822d036a 0x1c6438d810f091a 0x17f418483850212)))) (q (q (q (w 0x342c35f81fb098e 0x9c4c1892d059a 0x169c2e288ff01f2 0x1a1c3578b1d12f2) (w 0x2c7c63b86cb0aa6 0x8fc1a289f10d8e 0x39453e40778192 0xeec0da83851126)) (q (w 0x1441ae82a70786 0x260c35281fb0036 0x17144bc88ff1a16 0x1b2c63b85530b4e) (w 0x24b435e823f068a 0x1dc13780c9047e 0x464059858880ef 0xd1401380fb047e))) (q (q (w 0x1dc037814701cb 0x50a037c0c9068a 0x1bc2c480ed01ca 0xd1403b802701f6) (w 0x1be0e180c9047e 0xc6c1cd82c50429 0x2d6c2c482db0632 0xb5c11f8077868e)) (q (w 0xd1403780c90386 0x9a037c06f0246 0x147c4fe40c98e66 0x128c10e89fc81cb) (w 0x152c1e485690b8a 0xccc49640ed8cda 0x25b42188a970d96 0x2b1c2a1851b0ad2))))) (q (q (q (q (w 0xe644bc849d11fe 0x2b6a07dc0ed132e 0x5340a88a0b1566 0x1d5c1388167029e) (w 0x1e343c78a33165e 0x110c0cf84cb0f0e 0x22cc4b686cf06ca 0x2db40d58525132a)) (q (w 0x16b407d89fd08aa 0x25244c486bb0ada 0x25e40f0866d0396 0x265c24e88ff0732) (w 0x3b628780db01da 0x103434483331891 0x17140b781550496 0x150c43740fb893a))) (q (q (w 0x43e33685650ad6 0x3b4449852d01c9 0x19b407d8983021e 0x1bc438895f0192) (w 0x2cac03983f081cb 0x2f944ee4073859a 0x22cc084855d01db 0x7ec08d8c0d0612)) (q (w 0x43e19182cd0d7e 0x13aa08fc0650569 0x341c0118ae30832 0x4ae0fd812a8047) (w 0x98c2b185fb023d 0x46c00d822f0bb6 0x16b4010805104ce 0x7ec16686bb03c2)))) (q (q (q (w 0x50e3c886ee823f 0x25f40a6c0e300e5 0x90a0b7c9711262 0x1672116c2cd0236) (w 0x47a11fc6251582 0x17244ac89570d4a 0xf8a131c3230b82 0x258c61b81090f96)) (q (w 0x46c1318c0d0612 0x255c16686bf03f6 0xc7c490895911e6 0xbc467c85d10b92) (w 0x255435689d9163e 0x259a137c0e50192 0x1b0c34486ad015e 0x9ce4ec88f484e3))) (q (q (w 0x18ca13bc2fd12c9 0x45a13fc5cb14a2 0x11ac0bf429d977e 0x1c2433680fb123a) (w 0x12b42b585010b9e 0x152c43a42a3947e 0xa8e4328a3f0546 0x152c481816f130d)) (q (w 0x15ac1cc8085081a 0xc8c18084ad147e 0x23ca0b7c49d0b9e 0x25644ab807318c2) (w 0x258c07183a305fa 0xa8c191816f12aa 0x132413782a282df 0x1bc06480e502de)))))) (q (q (q (q (q (w 0x324072816f0696 0x188414e416f80de 0x18fc4b583b3073e 0x258c49080230666) (w 0x152c51f40239196 0xa740f58930853b 0x32416f816f0046 0x11ac110402381ca)) (q (w 0x3ec4ec808502fe 0x15ac280866d05fa 0x173c38484ad147e 0x221a042c02301ca) (w 0x28545a48135034a 0x12c44c081091086 0x229c50c81ab13ea 0x1e3c4d3874d07e6))) (q (q (w 0x1a2c4ab8b2b0f0e 0x38c36182fd104e 0x3184479826304de 0x3941518323059a) (w 0x214011806f0192 0x5fe29d871482df 0x53c0a880291416 0x2d040b3882708ba)) (q (w 0x26ec597875702d6 0x1e1c3c6878f033e 0x1aec221825d114e 0x7841c28977073a) (w 0x23cc62f811712b2 0x24cc1788c611726 0x2efc1ae81b112ae 0x1b3c35082df12d6)))) (q (q (q (w 0x18fc443851701b6 0x255465b89611196 0x110a0d8c333163e 0x7ae4798c5f03c2) (w 0x2140b781b11241 0x32407282a30046 0x2c2c09a402380de 0x1e3c3b9874d045e)) (q (w 0x28540f580858f1a 0x6740de81c5110e 0x248447981e118be 0x1ab44aa80e300e6) (w 0x17244ab86c70d1a 0x2e4c36589590b4e 0x8c6308c5f11e6 0x30dc5f240e580de))) (q (q (w 0xc244538109147a 0x7ec35f811b181a 0x98c4ac895712c6 0x317c47985c10b92) (w 0xccc49082cd18c2 0x189408886548237 0x221c4538a1501b6 0x6740de81b3038a)) (q (w 0xccc490816f859a 0x318462f88f301ca 0x258a072c06f0046 0x275c131811b05ea) (w 0x258463088f31196 0x32dc490411b81ca 0x39607289610236 0x39208dc5eb0669))))) (q (q (q (q (w 0x2d7c22141b18732 0x6f464f88810bd6 0x2494497892703c2 0xee42e786c30d36) (w 0x19461d41eb9402 0x22b4424878f0222 0x38c0d981c51656 0x317c0ce827112e6)) (q (w 0x17ac64f422f859a 0x303212ec5cf0042 0x222c455862513be 0x1afc12e81bd0366) (w 0xee462f822f03f6 0x1b0c34480af1402 0x2612117c2cd0b9e 0x8bc4b7897b029a))) (q (q (w 0x1b0c34480af03d6 0x39405e8c5f0b9e 0x240a057c1b10046 0x17ac19a86cf1676) (w 0xec40de8c9f10fa 0x1b0c50086870772 0x240447a8c5f0b9e 0x2f405788ed059a)) (q (w 0x173c548802301ca 0x1274072834b01ca 0x280443240af81ca 0x574252866481cb) (w 0x1c6c01085550bd6 0xe8c343886910d6 0x173c43a8a5905fa 0x214a0aec49d10b6)))) (q (q (q (w 0x1b3c0de8c9f0236 0x2f44ec887310ce 0xec442f82cd02ba 0x39418f83330772) (w 0x1bc05788650b9e 0x212057c0c90046 0x169c06d844300ca 0x1b2c449884d0d1a)) (q (w 0x6740de81c50d8e 0x78465b89950666 0x31dc4bc88ff18be 0x257c011849d0666) (w 0x9c03780af10e2 0x1afc09540238e66 0x265a042c2cd0646 0x5144c1810f023e))) (q (q (w 0x23fc1cc89790d4a 0x8c4968323093a 0x257c4388733004e 0x1de2011c06f015e) (w 0xa42072cacf0972 0xa2430f81ff0506 0x14a42b2410f871e 0x29c44ce411b837a)) (q (w 0x3444271412b87e6 0x1da0aec50f0dda 0x162203bc1230166 0x57a0d8c12d024e) (w 0x25dc17f831d00c2 0x9c54c8b7a80c3 0x15a4280856a82bf 0x251c1e8843683d7))))))) (q (q (q (q (q (q (w 0x3292096c12d024e 0x114c12a822f8a86 0xca212ac4bd06a6 0x180c42b425d8b86) (w 0xe544bb839b0582 0x93450642638882 0x88e111859284df 0x73635581cd032d)) (q (w 0xbda138c08110cd 0x2a2a141c5ed0b6a 0x12fc53242898616 0x18f42b5826d166a) (w 0x220410380370a52 0x110c0f7883d16aa 0x1f8c3bb87390fee 0x24a401381e10af2))) (q (q (w 0x17b4356831f0b6e 0xcec476806b0d3a 0xf5c64b4037924a 0x1bd4597850f102a) (w 0x36c31287910f1a 0x17b435685b706ca 0x1fda103c1e10d3a 0x201a148c2b1128a)) (q (w 0x23c54583fd09ce 0xd74148883d0956 0x152c498871f10c6 0x1e7c2b5863d0926) (w 0x22040de85290236 0x4c435685b7040e 0x9c0f0841b0bda 0x3440ae408f924a)))) (q (q (q (w 0x7844d08a6b1482 0x19e419d808e82bb 0x23b42c680370d02 0x198c496831f0756) (w 0xdc1e28920806f 0xdc57e892e806f 0x30c17983e8811f 0x23c3f6817504d6)) (q (w 0xde01b892f0cc6 0x23e3158413051d 0xde01b834510bd 0xb62061c4ab0ad5) (w 0x152418584f50d2a 0x62464141758826 0x24941d588ed1242 0xdc491831f0cc6))) (q (q (w 0xeac0a2834510be 0x3845888026806f 0x1ea464d4145924a 0x5160a288ec840f) (w 0x2482062c0c50cdd 0x198c1d581450496 0x2f8c6184145806e 0xf0c28786e9054e)) (q (w 0x2204341835d09b2 0x1ce43e18b2b05ca 0x1fe43f18b2f0386 0x7845208c6d102a) (w 0x9ae2f686a30b6e 0x9ac147ca7f004d 0x27c4497821911da 0x25c144426b924a))))) (q (q (q (q (w 0x1b1c1e98b490d16 0x6dc66e8c890232 0x9ac0688a7f1992 0x217c49681990bce) (w 0xdc0628aa7028a 0x248a0a2c6630756 0xde01b8145163e 0x285c01b4145985a)) (q (w 0x205459787c284d7 0x20c4119428983c2 0x1ddc0de81ed142a 0x23f414487e310a6) (w 0x216c43281e107ba 0x1a2c34685a71486 0x1ccc36386cb004e 0x9ac13883330496))) (q (q (w 0x86401b81990bda 0x1a2c07e42718756 0xce461780fd8d8e 0xdc331827110d2) (w 0x1abc0bb42718756 0x2854418809282ef 0x253c635817c8513 0x5842cd858308ca)) (q (w 0x1b2c3cf856b0526 0xbc45a4868b0d1a 0x25940de87370a1e 0x58638f8333163e) (w 0x193404d809f0dd5 0x279c3a18abf015a 0x68c09f87490e96 0xd741de839d1156)))) (q (q (q (w 0x126438f80e302c2 0x28244be896509ee 0x33cc5da8847142a 0x257403a8b1f12ae) (w 0xccc12581bd03da 0x8640cc893b11ee 0x6f40f6409b8262 0x1fdc63e88430666)) (q (w 0x7840708a410ede 0x86401b81990b6e 0x297204fc0e30756 0x20e42da849901ea) (w 0x1f7415388f316ca 0xccc0de895d18fa 0x1a840cc835d013e 0xeac01b809b0bda))) (q (q (w 0x9c407184c90cc6 0xf7456880dc82c3 0x2d942d38839049e 0x31f436581ed11e6) (w 0x5844318333037a 0xdc04d82190332 0x9c426486630756 0xccc0de807481bb)) (q (w 0x1c7c04f81991206 0x9c404d85ed01ba 0x27e33183ab006e 0x126406ec71f0521) (w 0x2c7c4aa8971108a 0x6f403a8c7d03da 0x6642db81e10666 0x9c404d85ed0432)))))) (q (q (q (q (q (w 0x27c33183ab006e 0x1d450b88f480eb 0x1d601b83ab013e 0x1d4013832d02ed) (w 0x221a03ac0370332 0x252c37a409b98fa 0x24c0e28a82813f 0x2554422839f00d6)) (q (w 0x1a0433c833512e2 0x1e343fb8b2f0af2 0x2904221871f0ede 0x1a842f681e110c6) (w 0x5ec455416186ca 0x164109819f0212 0x32e202cc4f70e9a 0xb2c22c8b990c82))) (q (q (w 0x1643ba878f05d2 0x145c25d871f12fa 0x5844ab896509ee 0xccc1b286a119e6) (w 0x23d416a88f280b3 0x86463e805911ee 0x38404d405986ca 0x164445887d1112)) (q (w 0x514013826b02be 0xeac331827100ea 0x32dc01b4059806e 0xf9a02cc059002e) (w 0xce407e407595fa 0x257c070887113a6 0x26e47f8979004e 0x128c4f6802b0259)))) (q (q (q (w 0x195c0d385e90d2a 0x17142068a750792 0x6642c6896d0136 0x198c02c8733142e) (w 0x222a015c0370756 0x27a01bc88701c2 0x1a941b284430a2e 0x26e5c9802a80b3)) (q (w 0x27e296851f0015 0x1cd204dc3330135 0xb94597878f017e 0x7841b280e70f86) (w 0x38405740bf8a2e 0x3f6013863910be 0x25f44b180e110e9 0x3f4476412d9206))) (q (q (w 0x229a07ec3430676 0x22ac0a2c89d01c2 0x7ac607856a82c3 0x5ee20d802282ef) (w 0x2764491813101f9 0x198c492802b0b82 0x5f60158b930136 0x69e254852d1861)) (q (w 0x26c0be89d310bd 0x2cca015c02b0b82 0x69c5e6409b85ce 0x265c2e081751692) (w 0x1e3459788fd036e 0x5d61ee802b0602 0x15447e8ac515c9 0x2e4c0da8149132e))))) (q (q (q (q (w 0x35c07481f51a0a 0x2cac2e581ef01a2 0x4b405f889702ea 0x16e41ee81e10312) (w 0x2644180804b0aea 0x86c35382cd12c6 0x25f20bac02b0642 0x88a0bac1750cc6)) (q (w 0x18141fd8bcd000e 0x924129862f008e 0x11042c240478ae2 0x15c431a85731892) (w 0x16fc12f8047039a 0x1aa4264802b0602 0x11c44c812c808f 0xb7c10d81751332))) (q (q (w 0x11c1d58902808f 0x1082023c0fb0192 0x25c20bac2cd03c2 0x26620bec047078a) (w 0x1e3459788fd07ce 0x9c0f082cd1656 0xc7c19d890312fa 0x1b1c66f86630b4e)) (q (w 0x265c0be802b0d86 0x11c4b886ad19f2 0x2cac66188fc836b 0x3440da41b783c2) (w 0xf5c02389710ade 0x146c185898a836b 0x26844d78aba839b 0x7320f6c5ed0d3a)))) (q (q (q (w 0x6d426e84df0cc6 0x5f402389710d5a 0x11c2948970836b 0x17b41b28c16839b) (w 0x149c4cc42238d4a 0x1ce459788230446 0x78406d8b2b0f1a 0xcec6828027059a)) (q (w 0x73444b86c7063e 0x240c2dc802b0a1e 0x258c4b886ad19be 0x6d4228897d02fa) (w 0x325a018c0470062 0x6d4018817d8d5a 0x265a018c04712e2 0x25c4356803119f2))) (q (q (w 0x1fd41374031808e 0x3d426682e2808f 0x6d62da85ed03da 0x24a0e6ca530c45) (w 0x196c02a835d03e2 0x3443bb87390292 0x78447e81b70fc6 0x45407481f48293)) (q (w 0xc1c59585cb03de 0x12c3ce873914fa 0x784166869f0602 0x13cc090858883db) (w 0x1ec421484030a62 0x1af41c8806903da 0x124c2558031109a 0x25c64e8aef0a96)))))))) (q (q (q (q (q (w 0x22cc5a489fd0a5a 0x2fc0a489891126 0x6642f3869f07ba 0x9c16681c31726) (w 0x1a2c185802b0e66 0x9a204bc3450d8e 0x1bcc29e85f106be 0xe4461586ef04fe)) (q (w 0x12c35e86cf0e3e 0x20bc41182cd0602 0xbac1af876283e3 0x45466080d105d2) (w 0x29f418381f90212 0x7c413f879d0e72 0x25d4455871f0722 0xb34180804b12f2))) (q (q (w 0x208a0f8c6cf0d7a 0x229c311839103da 0x7c404b802312b6 0x6642f38b910d3e) (w 0x1ccc01383451726 0x1ee20f6c02b0d7a 0x32745ab809f1792 0x11b419a853b10fa)) (q (w 0x227447b88ff0bda 0x191c01886cf03da 0x1a1c34582cd0616 0x1b1c2f38219004e) (w 0x3144e985a70e66 0x2e441d5802b0602 0x27e1a28b930332 0x247c3218619008d)))) (q (q (q (w 0x20b42d089af157e 0x30ac2f6871f1052 0x227447d88f711fe 0x11e36783010096) (w 0x229c26789bb1339 0xac04b802317a2 0x2e4c0cc85e70dca 0x169c3998027068a)) (q (w 0x1cb204bc6cf13a6 0xc1c0ef843f022a 0x1e743bb82330c32 0x20bc03489e903f2) (w 0x30ac4238bb50b42 0x22ac306871f0722 0x25c4bc897512ae 0xc435e86cf008e))) (q (q (w 0x152c2a18493059a 0x2bbc01385a70a76 0x274c2f38219193a 0xc04062804b0e66) (w 0x2e4c0cc8b910056 0x145428881c3068a 0x11e1d5809f0a1e 0x2a0402e84770555)) (q (w 0x172c0f781f515ca 0x3a43f187770e72 0x17b40db848701ae 0xb3434f83010096) (w 0x1762dc81e107ba 0x21c44138b7d02ed 0x214c0de8b4900ba 0x219443483dd017e))))) (w 0x1ccc07d8663004e 0x11c436885b010e 0x11e34f83ab0056 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,2064508),(13,21103847450122224813843838500354826281),(16,3984960646211910934569),(17,917576),(19,1474612),(20,1103508367442821320),(21,1892406),(23,1144053407063097476),(24,17047543934),(25,340322912878049595222002457726033773895814),(26,767558491468895913001538101270),(27,564561109960881122918252380185),(29,886454532439467932373360123908),(30,8377645362256788207715756328763442),(31,125908779966665),(35,127001982312472),(36,14899290247),(37,1491011),(38,126457260597391),(40,38387195256937462955900969),(41,9003029041896664244371),(43,10939588632),(44,517249969098018363025908434157722610671641),(45,19608202243916197124102777795615334407),(47,1035942826683719814),(48,76169115861794063803187350),(55,10268573768),(57,255046176605932330365764313108),(58,1139537714620309684),(59,8855342480073038233753),(60,56494542842844045061542538519756570630),(63,3590300974399609955154283031470142),(64,116560514719828),(66,31133566345106709893292054),(67,466985),(69,16376537257),(70,1207024624592855044),(71,17114652879),(72,779206857906569349),(73,732891031327367257607949852680),(74,66498484090639526938230929),(76,14295793812),(77,9002970490153437732997),(78,38365811920806453636391324482660539411576364630033),(81,117111747322016),(82,69521425964104585254789270),(87,16174153800),(88,126035239624304647532355613),(89,905324690909896839),(91,14899847328),(93,314474553264290111771061764137),(94,16980517065),(95,20771540443742914410735699923753574429),(97,120960037683345),(100,52),(102,9408875427566655750344),(103,876598),(106,14942245541958624911366),(108,11363446580124563382292),(110,172884213875450590446055863862346345816081),(112,3726625148993387438105),(114,1405414752755594211209163137893507946707656213118149064294352336134148),(117,999913479304634519),(118,140202632011926),(121,66498779337645340180627590),(122,69288544868725441439903952752473612308),(123,855785095948419229),(124,140200014839961),(125,1892553),(126,72844606746827382153977910),(127,139103053660244),(128,2150098843603716468584700197396484),(130,100060390408232),(131,120960977641668),(133,14647012049144898576388),(135,578539513006268212442194661313869657817135),(139,4888630224328889504866152666644640),(141,14899912861),(143,21103847469929265442391907950341201945),(146,1040453570586206340),(148,810733705035423879),(149,316951038063939501882960240665),(150,628942456108145531304272371765),(158,131402243891334),(160,14899912839),(161,1427417854162500312950492595914231152596254740),(162,495226796428201961972371275801),(164,16809053097194846044411984652679041511453941448745),(165,14899961991),(166,255046176605932330365764313113),(170,16376455369),(171,17114833115),(172,100617059377302),(173,103064062397431580375326742),(174,567626381315971077364094575652562817949737),(175,954862087518232597),(176,564561110403931761053071032345),(177,16980091041),(182,9372081023008682606755),(183,33233965738940638272735371178944045081),(184,1876121),(185,9335178535359261147297),(186,2109620692288900960890302295777300),(188,9408970012505619022024),(189,1646704),(190,14765695172),(191,115460643593078191449555006),(192,125908847075529),(193,693275137234939515924220420116),(195,56498437090246746967971531993240739860),(196,30528513220555479965835289),(197,389300641935232441916208542080267184160785),(198,2150158272584468679683760567369732),(200,284361451966142713493642354762580764939469722738851844),(201,139104060407969),(203,1139543212245614760),(204,1966243),(211,132504909750425),(212,117111948304541),(213,13758627999),(215,886400735609443500039457857577),(216,131953677492356),(218,567612258207646352412329360106001736958005),(220,11274756136),(224,623994626140779625236309573831),(227,3434472669205577010997255577311419462680887300),(228,761196308224704645),(229,1646649),(230,13171547294508356771932),(231,139101979771040),(232,55616491232402408829935717),(233,120410818740383),(234,6715326495144419573893),(235,14698586272),(238,73752887711706219900321924),(241,107598678045244540498288645),(244,10773348923201055662084),(245,14698545312),(250,2150098843603716459575852614696964),(257,10846928735012546469894),(258,10847144907794660253702),(259,1030000268677159626225790165009),(260,139102986543277),(261,693273021061321342364328034311),(262,93696104730988573517619222),(263,17114480838),(264,9335178535359194300601),(265,84627943648308485461057558),(266,1035923583082487942),(267,1035927981128999046),(268,1376313),(270,1148549861811667163),(271,9335115476717939490980),(272,981897982156284103),(273,63145550647121569770728624058783793181),(274,262474421489152474352848510994),(275,1144045712428351662),(276,1144046262788341966),(277,16980090932),(278,255046175757382102975124938777),(279,132505916891337),(282,828754151395762311),(284,2596457948433190047622982770532388),(287,2535519094830290084594336279961608),(288,115457101809203891151495199),(289,11437445230550093045801),(291,1751958533056086060),(294,14020102025498287628341),(295,1032472521277227706945060118553),(298,1085484621876502691),(299,14094532743),(300,107599010140683813456879657),(301,102266259734690),(302,132506654941347),(305,628946386224044096398179098786),(306,9372085520010770481353),(307,89767428043307229095829545),(310,80273342496881),(313,127554623799336),(314,8486502190135081754784),(315,132505379045460),(318,76473413554722349822222484),(319,2596457951152867110720444878397481),(321,2596457948433116220129686395174985),(322,16040714390),(324,402934203331122986244155567027143863246872),(325,945824880326280696908633989159),(326,257522055762161382530610438152),(327,1253428),(329,828762948696924320),(331,76171219038349435975893189),(332,7727890247903465320234632484626505),(335,927846537203146886),(336,17114472655),(341,14610330271413866733609),(342,14610298719827592028177),(343,119688268305299409180672066),(348,732891635790277066021579030553),(349,1794183),(352,132503634845858),(366,1035941177416278150),(368,117112082825373),(370,11363464596172608667668),(375,115759370103550851404333136),(376,1999031),(381,76473782561672415852331212),(382,1974501),(385,1148539964663259321),(386,16175038609),(389,15503868111),(392,2072795),(393,2596462902913688551228471345864751),(394,548888),(395,107598678099293235598630980),(408,100616052613255),(410,309521886043722871594081992733),(414,122058140213407),(415,76473007681312884855832728),(416,21270224100668936611663615824914472998),(421,16174981321),(425,14094557385),(426,9039940525199327559833),(427,860284847150874779),(428,40546078788255499425032903639398801540),(436,8855419053362740609158),(438,1139511872137216159),(439,9335043392732535292066),(440,314474553079800153585719427120),(441,115154464449364470646071364),(443,1148555358832812231),(444,9408668236691203661977),(446,1080983771363786953),(447,71637415128354257066598598),(448,9408965509455546138830),(451,93393320049403090404974596),(459,1785000614852978234564148115701768),(460,1876169),(464,101165741318280),(467,140203169087671),(469,1892521),(470,14093884498193834369086),(471,319424197616734829433634332713),(474,1148549861140406432),(486,732891939128536606404528775175),(487,887298196832829572),(489,5977434210898224906294),(490,1148557008570015906),(492,990909029500002437),(499,1139536064346128564),(502,14765646025),(505,11437553313092724842521),(507,2535581006341135292618279110483997),(510,1026932878649892996),(511,1026937276696404100),(512,1026937276964839556),(517,309511609325692409056575504413),(520,139102516781257),(522,107598198429891477224464425),(528,2109620692288900960889202582781972),(529,132505447014560),(530,59489605733910268203474826212166672452),(531,76776124629471674699776152),(533,16846143623),(538,93698798207824914244902934),(541,9371513504573776166936),(542,6715326495144419672197),(543,15053020595190753755202),(545,93091900048575592447320089),(547,16980287621),(548,170158797070203461017491916287379673071620),(551,1794198),(561,13208868616373434900563),(568,1139536614571745468),(569,2072745),(570,111225898279994892218916935),(572,995382387389218844),(574,128452427041132916653998094),(576,1148557009308401870),(577,140204713033935),(583,16980418761),(584,140204713058511),(587,101167352037523),(590,1646761),(595,63307079739874798150436261614186176553),(601,132507124990097),(605,38690238310050061189816349),(608,139103590588604),(611,93997782959226897801060393),(616,17114669239),(617,12544200349672429617172),(619,101165807673393),(621,1103486374659940518),(628,1080990367828746281),(629,140204713017532),(638,8892267476372868399240),(639,999916226137464964),(642,981901280825409620),(643,936841640957542536),(644,13490184327),(645,93091568025198314727579668),(652,120960574963908),(657,995412629463040040),(665,981896882443313314),(666,122060556378274),(667,1080990367829262441),(672,32040039506528530462162974),(680,132505043992735),(681,13490266265),(689,93696437024583479422476329),(691,14130777979743512600646),(695,14765695124),(699,9408731290384253255814),(701,107598382910852910686052425),(703,23112447970016232277178472501638540137867627405332),(704,1049465171108610185),(705,1026940575633997924),(707,5679569915818379353270398910382100),(708,131951194325124),(716,1695889),(718,693273020434118518765669982216),(721,16980517095),(722,309519165997544756919495245870),(733,1139530566519103572),(734,107598235323386772274618404),(741,93091900048575593386975273),(748,14093884498193834369118),(750,14899970205),(753,628943061603883831368224251945),(754,21104030026474001425656910898503426065),(755,1040432679865278617),(762,107599010100150317097787465),(768,1139540462862278817),(771,14020097521898996146236),(772,1085492869153300580),(773,1080994217999302828),(775,1148550411768438946),(782,93091900066591091609247764),(785,14020097521898996146268),(786,93091900048575593386844185),(788,10804772888),(790,1148557008704086178),(795,11363577188362450542617),(797,1144019320927789214),(802,69521425964110086101631176),(803,1148555359571206354),(804,139101979541661),(805,1130529965207158989),(807,19774619464241131486659961247844565012),(810,93391585744695292663595016),(812,140202632405152),(813,93091014622876103306788905),(815,1015860),(817,1892581),(819,1745065),(822,13893181600),(860,316950433158348394484891820073),(873,108203399286036679835312166),(875,9335133490562666307732),(880,3514697),(881,11363577185613537116185),(897,139104060407996),(905,2596462899286689726949350430982182),(912,1143998428126150782),(915,1787965337157812228),(917,1823994134176776196),(918,1842008532686258180),(919,9924825742699498405954),(920,8458081755156015546082795113062420),(921,181),(923,2596457942085776020266374278848532),(924,3547445),(928,108203214782563847118676038),(929,3481873),(930,115462211297415),(934,3514649),(935,3547417),(937,3416349),(938,140204176162999),(939,3514653),(940,3547421),(943,3514655),(946,3252517),(948,3252519),(949,252559716987521837668862312452),(953,3481897),(955,3547433),(957,1783483730447679532),(958,1819512527466643500),(960,127243944051482240049889330),(961,954862087519248519),(964,2353014560199572512209740788736008),(968,943342954769967026144683524116),(969,2548009),(971,3449143),(974,3547447),(975,14765645984),(976,102762974726248130400124947),(982,115457138711704186299146334),(985,628950011931474664579096830098),(986,17114833134),(987,14610298737421724516418),(989,1026900988382969956),(992,76170517971991646007034017),(998,38388006967746293204910118),(999,316951037953299570387239477295),(1000,21270224100671354795366779500466921513),(1001,954843394345042004),(1003,1143994578694602878),(1005,940873120095352198416231268381),(1006,6936804534662414467217),(1007,38388006967746293205008422),(1012,3449191),(1013,3481959),(1014,9335079439123485237428),(1018,114852675792889672456642605),(1019,732894659248524227467590967313),(1021,1139531664353304724),(1026,124826092412252981700476978),(1027,819735405523927094),(1028,1035908187637710950),(1029,684627416702812184),(1032,103364830945329),(1033,8458391268877382425671391185805332),(1034,107598382910851808959569961),(1036,115154907193743536816980016),(1037,14094557334),(1040,107598678099293235598630948),(1042,3137845),(1043,16174932128),(1048,8855121781692070961176),(1051,8486484173537817460935),(1056,3434472669205577010997255577311417814017540102),(1061,9335079442970702160040),(1072,13892845713),(1073,316950433158339364745715818537),(1084,108203546837467422882455593),(1089,108203214796074095909396553),(1100,2072729),(1116,13208440776058035019846),(1118,421971238626495623837783361260723659489286),(1120,126457260195987),(1123,132506051117263),(1124,140204712763580),(1126,1032468592268291441402105470996),(1128,3991994022093203360272889059534160422133604356),(1134,93089354384378223936118804),(1135,2353014560199572512209739983388680),(1139,13288775827),(1166,981897982155882520),(1180,9371972920119111884869),(1182,128453091209504457470115888),(1189,93394057986749173678776356),(1198,6789226074624819986589),(1211,105015642783906),(1216,981897982156275784),(1223,8412697195593711812805),(1225,604179122219720415050137354391),(1229,115457138711705835902058558),(1232,3416421),(1235,3383607),(1236,2547993),(1237,19607897943394122334570776875350802452),(1238,2393542236369772647757286555721750),(1239,3416445),(1240,1148555360040960206),(1241,140203706269907),(1242,9002857885867424759941),(1245,3383679),(1246,3137917),(1247,1139540462862385302),(1248,13893181590),(1249,117111478722693),(1251,2576175539736601708340871393149008),(1256,17114833086),(1257,1900697),(1258,1900713),(1259,2072808),(1260,1900757),(1261,3449141),(1262,140204511576223),(1263,2548021),(1267,3416405),(1268,2576175540341064627155384631164976),(1271,12415467544),(1272,2072760),(1273,3449173),(1274,14094164118),(1275,1098995421161300169),(1277,13134545706772720951337),(1281,17114554566),(1282,13171245515396144726036),(1285,314470321470415540720478142508),(1286,262470492037476332793191841836),(1289,139104999932085),(1290,900803498021822473),(1291,1745079),(1292,1704095),(1294,3416373),(1297,2924885),(1299,1085468677548294301),(1300,3514709),(1305,3383655),(1309,139103120785613),(1311,132506050961568),(1312,1032474637598514405937420509204),(1316,389300641935207681905832873525591345864708),(1319,2596462900193605457090606491222064),(1320,3121461),(1321,3121509),(1322,93394242494730004807254076),(1323,21270183535851542254136674022431424532),(1329,2531625),(1330,119860794368133),(1331,6789163015433608175749),(1332,73752924587179969481392333),(1334,3449161),(1338,15503941833),(1341,103064763441275221303656456),(1342,93696104730989123407880230),(1346,102762974757773327792111636),(1348,1866199586675050582155596822380552),(1349,981897982156128310),(1350,1900773),(1351,8855464076159572877366),(1352,1900727),(1355,314467903544966805623409025044),(1357,1035947774888738918),(1358,125731532119097580047204360),(1361,8855464086055177527368),(1368,1026930671908069381),(1369,2150190453584585897409895756611588),(1370,14647012062339038109700),(1371,2576175538828984902831325090914329),(1372,1020101282609553472421054029844),(1374,1080989261941514281),(1375,3481969),(1376,2531609),(1377,10804772892),(1379,1794246),(1381,3481929),(1383,28317776302989068642133190450579977017154502541316),(1384,756683907134595081),(1385,140204712902846),(1391,84931318886932350073716756),(1392,262463237744553761983627837444),(1398,1745049),(1400,1148510824584945817),(1401,14899912854),(1402,886400735277397600362601693191),(1406,16980435145),(1407,981897982156013608),(1408,134154714382484),(1409,93394242503737204196360254),(1411,262460819745340580137078677510),(1414,18777130473263230519975806581998821396),(1415,732894658104826098746225115161),(1417,6789163015433339715719),(1419,16845947030),(1420,13959954591),(1423,1745080),(1424,93094114090236391240957972),(1427,125732122559049518329397256),(1429,93091014604860055328464916),(1430,107901352330105554903859260),(1431,3481957),(1434,120960574963845),(1438,3023129),(1443,15089733919008555704326),(1444,14698152093),(1447,17281748995341499459303909360840900616),(1450,819743646491574288),(1452,810733705034899477),(1453,828750302635278469),(1454,8412399899736201928725),(1458,7822320299543273734169),(1460,945824880326280696912056664111),(1462,139101979877536),(1463,1144042406913278024),(1464,63140865368410444705342629295335899156),(1466,1876152),(1472,7416419867934143488133),(1473,9371765743541136334889),(1474,63478101042414914699239955438148321327),(1475,8412535051706494820393),(1478,954848886466486293),(1479,15369437353),(1484,1148519072331612326),(1485,8855473099851636269140),(1487,2576175540341064600133237111128112),(1488,2576175539736601708340870654853168),(1490,828750302635253896),(1493,8892393607401622069408),(1496,8855391997672062066729),(1497,8855337954475728314409),(1500,139102516822164),(1503,1135011022027219100),(1507,140201827098825),(1508,121509860581523),(1509,17281748995341499385625023305551626248),(1511,124825944802264998271033414),(1512,9298239987020003795016),(1513,767558489956262898957153460249),(1514,107599010140684363347304516),(1516,16443490502),(1520,2072757),(1523,115460643597584540124455015),(1524,102766849015396963443163156),(1529,107598678076773038438522948),(1533,812120101089506725772310945817),(1534,93091568200840899285393428),(1535,111228886940776205038501992),(1536,2535563671855448907461402672087084),(1538,14899789847),(1539,16174620825),(1540,1144011620587798544),(1542,767558489734897463723427094553),(1546,20771479613851007436457157337637167124),(1549,5756068766866458976280),(1553,14898749463),(1562,132506788348004),(1570,1049438776252465206),(1571,17114505366),(1573,15436906723),(1575,1080995317645164735),(1578,2941237),(1581,1049438775446929462),(1584,1974441),(1585,76472712479357910354493480),(1586,1076486768202145926),(1588,14899871777),(1591,6789158474995508510749),(1593,113812943667359),(1595,15369576632),(1597,77078245421930237054738566),(1600,8486448139792660217990),(1602,1080995317645164711),(1604,828750302635262087),(1605,16175112376),(1606,129757876101316),(1607,14295810198),(1609,92369781587998),(1610,2596462902913799249707862003007568),(1616,851279296895164548),(1619,990909029500035205),(1622,9371765728147973546037),(1623,932349587209052310),(1625,762606126184779812882075762717),(1627,2072759),(1631,762606125114837128110189740037),(1635,6198808653876867432469),(1637,20273120547284908781218140492195577876),(1639,8486204891529061244949),(1642,93696104730988573517668377),(1643,1999001),(1645,76473561182722535221584076),(1647,16376455337),(1648,139103052660764),(1650,1026935627428962436),(1651,93091568025199964062130196),(1652,8043735294171023548500),(1653,76472601798893467560247320),(1654,1031444175731146949),(1657,1080989268317118505),(1659,119687567058781688916320283),(1660,16376537319),(1661,6641530511650326749316),(1663,10957636226550998532116),(1664,93091014622876103441031209),(1668,1876137),(1669,92362802389045),(1673,14899912902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570235 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1764e989d910cd 0x25e4b68aed10e1 0xef41e1838500fd 0x1fe38f886306ba) (w 0xb241ab852d0129 0x13e431d82950a0a 0x28341de83c31112 0xd741b1836506be)) (q (w 0x1fc431861b0c32 0x191c01886bd0e3e 0x5241ed85e70616 0x1a2c3578027059a) (w 0x23d44b289550d0e 0x70c58f86c712d2 0xac180804b068a 0x17040cc85bf0b4e))) (q (q (w 0x193203fc2190b8a 0x14ec249899b1022 0x214c294811b0ad6 0x5741b287f91052) (w 0x1af438f886306ba 0x152c08d40958bda 0x3161b28853013f 0x19e437a850f02f9)) (q (w 0x208c40a857907ae 0x196c3c68739165e 0x78416685ed0d3a 0xac04a8031018a) (w 0x9c1d5885b0432 0xa3204acb1f0676 0x2854418885306ca 0x9c04a81c5037a)))) (q (q (q (w 0x219c4348b1f0676 0xeac015807f10b6 0x17142df85c10b4e 0x11c02e85c1012e) (w 0x24c5318b20808f 0x6f450a883116b2 0x9c4328087038a 0x2474255828880ff)) (q (w 0x1364287879f0ad6 0x1e3c33f87731452 0x21c59081750f1a 0x25643283dd0d4e) (w 0x25406886d716b1 0x33e42d3886900fe 0x275c18880270cc6 0x1aa401586c70e66))) (q (q (w 0x1fe57e83ab10b6 0x16fc58f8be10fd9 0x2bf403f805d10ce 0x11e02380171132) (w 0xc0402583630891 0x104c2ad8d1280bb 0x15540a58c7a80ff 0x152c0ee40959406)) (q (w 0x3160088368812f 0x35e2968bc90a3e 0x30a062c0150189 0x218406240c38376) (w 0x4560dd80c31692 0x1a8c31183730505 0x16d447b41498bda 0x120a0a5ccf311fe))))) (q (q (q (q (w 0x16d40a4415d8c56 0x2324062414987ba 0x1e6c3a6813a82eb 0x6de19189aa82ef) (w 0x16642dd80ff0ad5 0x338413e40ff838a 0x2cac06880db02be 0xa343b7835d143a)) (q (w 0x3fc4228bb10fee 0x255447a806b03c2 0x275c57e85a70b8e 0xc8c166896d0622) (w 0x11c06482df0056 0x1fb207fc5750b46 0xb7c03a415f82aa 0x1d607f85750192))) (q (q (w 0xb7c4f8866302bd 0x259207fc6a90192 0x1d603a80ff0cc6 0xc2407fc9a90425) (w 0x12c3bd81f5156a 0x57e19182cd0602 0x18b40ae809502e9 0x168c0cc89d70db2)) (q (w 0x57656f8586812b 0x7845958a630fed 0x13dc01189571086 0x424287815d16ca) (w 0x1a4425a84f505f6 0xc2c20985490b32 0x132419182cd018a 0x5d618886a701c6)))) (q (q (q (w 0x73a0ddc1b30355 0x2d9409c835d033a 0x2874409874d0c6e 0x4441f987950f36) (w 0x38c2648323028a 0x3fc1f941ed8a56 0x255c47b81ef8222 0x5d40dd81ed1156)) (q (w 0x337c33186c30b4e 0x1aa4023802b0192 0x25401880750b46 0xed203ac6a902aa) (w 0x8c31c81bd01ae 0x166428240958836 0x22a4422844f0356 0x86c4fa816082ab))) (q (q (w 0x9141a78a7d040a 0x1d9c046816902a6 0x2ad4001873f0ea2 0xcd42f58c8d1562) (w 0x19ec25a84b707ae 0x145c20584d30cea 0x434089819d02aa 0x4ec09f81090222)) (q (w 0xc04025858d047e 0x269c1b280db01f6 0x28a43ab874d0f0e 0x1d400b86250f1e) (w 0xac0648323059a 0x1dac53e4003808e 0x234122834f00ca 0x5ac39f875102a6)))))) (q (q (q (q (q (w 0x44c0998ab502ce 0x36c180804b0222 0x1d5c3c389a706ca 0xc8c16686250f1e) (w 0x255c2f680228267 0xe4143876b00d6 0x32340998309041a 0xf5c00e83350bd6)) (q (w 0x19d433d84b70972 0x163428b840b09a6 0x36c07d83010096 0x1e3c5148787134e) (w 0x32419182cd0c4a 0x23d200ec0470056 0x744aa806b0756 0x1d400b80fb0006))) (q (q (w 0xeac5b24003808e 0x11c07d895500d6 0x33cc0f08222803b 0x8c331863912ae) (w 0x13dc01cc3ab11e6 0x2cbc07d801d0a2e 0x189439c88230f1a 0xc8c1668075002e)) (q (w 0xc023802b0192 0x2cbc07d8038803b 0x189439c88230f1a 0xac0648323059a) (w 0x5c27b8517008e 0xe001804700ea 0xe607d8c7b0d85 0x1af436786070079)))) (q (q (q (w 0x33e44b680390062 0x1a4434584b50e5a 0x27d427a80050032 0x44c454854d024a) (w 0x16340848111021a 0xb3402383010096 0x233c06486a10056 0x25b428782228073)) (q (w 0x15944b28abd03c2 0x153433188f50962 0x22a442283ab1432 0x4d40ce819f034a) (w 0x7400189550072 0x1ce4597874d1046 0xd943c3878d0f1e 0xc8c16680170c4a))) (q (q (w 0x36c07d80750056 0x263a001c0c9008e 0x264c28d852519da 0x3ec6898af30a6a) (w 0xc2c3568cf90332 0x181c455401d897a 0xfcc27088b307ea 0x152c06280310a4a)) (q (w 0xc2c00e854d0a86 0x324023802b097a 0xd9400186ad19f2 0x1ce44118787134e) (w 0x32419182cd0c4a 0x1d400b80470056 0x206c03f812e8007 0xc0400380050136))))) (q (q (q (q (w 0x1ab402381310056 0x35c08a4039897a 0x1dbc3fb88430b32 0x2a8c4ab81e11482) (w 0x18e433188f319e6 0xc8c44380230756 0x3ec023802b0192 0x160a01ec075002e)) (q (w 0x6ac58c84f508fe 0x42408888ab0a9a 0x12d4287815c80ff 0x26e18585990f3e) (w 0x22ac2a583f30061 0x160c29681ab0bba 0x84c3a389a70136 0xac191818900fe))) (q (q (w 0x13dc06480e301f6 0x1fe0de8b49008e 0x4440d1814b1795 0x2b4441c84930952) (w 0x6ac061856b028a 0xf7427b83230a5a 0x301404d411391ee 0x44c57f85490826)) (q (w 0xc8c0de8b4900fe 0x32407180fb0056 0x21f203fc04709ee 0x1a8407d807f006e) (w 0x38c01e8075002e 0x198c1d580c9008e 0xe4672856a807b 0x3ec25e852905c2)))) (q (q (q (w 0x124c06e80308073 0x17742b588450a96 0xc8c06280d70186 0x2d24023802b0192) (w 0x25b41d588f5037a 0xc42498ba080ff 0x23c2b48bb10a1e 0x1fc2a485990f3e)) (q (w 0x1b0c2d3896d0bda 0x7840de86a119f2 0x1fe06483ab11ea 0x25b4047c71f0255) (w 0x14ec2a584a90062 0x6ac2ee856b1152 0x1a2c18585050a5a 0x2d2401c896500fe))) (q (q (w 0x324023802b037a 0x21dc04780308073 0x14ec2a6854b1126 0x2224356801d19f2) (w 0xac01e86630072 0x1d400b80c9008e 0x294430e40038006 0x187200ec6a10de2)) (q (w 0xae19181391582 0x1c72018c6390045 0xe62a5871b02f2 0x1ed415080eb0509) (w 0xa201ec54b0902 0x11e3438bd906ee 0xc36380758a96 0x1fe4ea85d50686))))))) (q (q (q (q (q (q (w 0x144c23a80250319 0x22e418b85790a2e 0x16a42b6869d0c46 0x256c49989571546) (w 0x1154684895f0e3e 0x2afc2a185491302 0x20b44d089af0fd2 0x1c7c3d688291056)) (q (w 0x257c4b188870d9e 0x14ec03f800312b2 0x17644de8606804b 0x5c24e8024811f) (w 0x26e2a688aa804b 0x93423a81e70321 0x20841898c95062e 0xc0402585ed1172))) (q (q (w 0x20ac3f489a10c26 0x1fd4350882d157e 0x20a44d7871f0d9e 0x255a06ec5a90bb2) (w 0xd0c0de81d11a12 0x258c0018959004a 0x8c00b807f093a 0x1f02012c03108e6)) (q (w 0x744220844b08fe 0x1b1c00b8bd90052 0x944af834308e6 0x1fc4b1800312b2) (w 0x110424f81c08063 0x22c4eb8bd90052 0x9400180310ba2 0x2e3c4ab40258aea)))) (q (q (q (w 0x963338343004a 0x92018c1c303a1 0x146c083407f893a 0xd9452a862481d7) (w 0xeb207dc6a70a2e 0xfcc1c8879d105e 0x26bc6008622820f 0x1f343ef87e704c2)) (q (w 0x136c20181f31172 0xe141c9838b17b2 0x17641d6853b0a7e 0xc4eb89848227) (w 0x1b1c35585d6824b 0x30a099c0030d96 0x150c57f40c38a5a 0x19b42b585650946))) (q (q (w 0x23e408380268277 0xcec01189ef020a 0x152c48180030666 0x128c0dd8569113a) (w 0x19b409d8c631202 0x322082c3b111e6 0x1c7c1d688290162 0x23e447f821d1206)) (q (w 0x150c53a887d095a 0x41457f851f03d6 0x148c63188f51202 0xe140dc866d0276) (w 0x1392082c8f30762 0x1b6c29086b30066 0x173c1d280388067 0x68c2588838828b))))) (q (q (q (q (w 0xe141d889ad0ad2 0xe402386c7004e 0x23e435f84f70e66 0x18e405785cf0006) (w 0x7520a5c145113a 0x1ab457981dd0282 0xc0445d814b11ea 0x5142e785c90262)) (q (w 0xc03a86c28283 0x106c0018074828b 0x5120a5c639015e 0x54e31c80af0836) (w 0x42408880ed1139 0x216c26888ed0282 0x52c66b854b02a6 0x1bb4381890081db))) (q (q (w 0x15ec1ae850f0bd6 0x279c4d0824f09a6 0x50607185ab0372 0x1fb2027c04f042d) (w 0x2bc20d8527032e 0x2bfa0a5c33b0c72 0x227464981bb104e 0xf740a0879507e6)) (q (w 0x2d9417e831111ee 0xc47c814b11ea 0x240c31c80af0836 0xccc47689ef01da) (w 0x10ba0a9c33b004e 0x286424984b115a2 0x1e543d483f3113a 0x23dc2d583dd0282)))) (q (q (q (w 0xc47c84f705fa 0x3b44818639015e 0x9c19988ed13de 0x154457f41558676) (w 0x227464981d30846 0x209c2118afe82c3 0x189443e81bd1692 0x5841f98795143a)) (q (w 0x54c480815511ea 0xcec4768027059a 0x240c0dc833313de 0x55658f815381da) (w 0x2b445b28c6f1511 0x71442d887d198e 0x6e40ce81c3037a 0x54c31c80af0836))) (q (q (w 0x45a0b0c15511ea 0x12a4476829304c6 0x150c3ca8aff07e6 0x9c34680290282) (w 0x22ec39986c7104e 0x3b4481800311f2 0x322c47b83dd02c2 0x5545b288f502a6)) (q (w 0x45e31c80af0836 0xd244dd8a0b0e29 0x17dc16084b70f0e 0xcd43308ccb05d2) (w 0x21f411380e706ca 0x15ac235852d1756 0xb3457f84550952 0x23b429d85430722)))))) (q (q (q (q (q (w 0x24041aa80290d9e 0x27c43638827004e 0x23bc08b885b0e66 0x1aec20d88bb0372) (w 0x23e42b680ed1206 0xf740b086a30006 0x23d40a98c8b11ee 0x3b631c80af02aa)) (q (w 0x1b1c2a688270051 0x3b444e81178006 0x322c47b83dd02c2 0x54c31c80af0836) (w 0x1382076c15511ea 0x9d4689414199da 0x16640ae41538006 0x13bc57f8109096a))) (q (q (w 0x1a9c0dc8ac709ea 0x3b409989ef01c6 0x17a0aac733004e 0x2d940aa88370576) (w 0x27bc287815311ea 0x15340dd81330aca 0x3b4001841b1432 0x1f9c45c405f8366)) (q (w 0x9c20188f70162 0x6e43998ac70732 0x23fc38f800311f2 0x140c4ee890301da) (w 0x35c57f890110fa 0x15942b4846118c6 0x23cc0d98c7301da 0x5562a688f500be)))) (q (q (q (w 0x5540e980a315fd 0x6cc02f88f318e6 0x2bfc25e89f680bf 0x12f41a940a38d5a) (w 0x5762228cda82ab 0x58600185450439 0x26ec0b082411205 0x17b434e83170fb2)) (q (w 0xf5c47b815d1202 0x148c05180eb007e 0x23fc00188f902aa 0x1ab402f889d01da) (w 0x240201fca1711da 0x9c4f78427020e 0x1ccc58f8cd70bae 0xc47c890304e6))) (q (q (w 0x17c44e80ed11fe 0x285c47686ad0992 0xf5419f40a3807e 0x33541c2803881d7) (w 0x6e43128787134e 0xb3400188f90d7e 0x57404f887c82bb 0x175c01380eb1202)) (q (w 0x5841a289ef0676 0xfc05186c70d86 0x22ec3568a1711da 0x17c44e80ed0006) (w 0x159415080d6807f 0x5741d8887d0ad2 0x9c2a581450072 0xccc4f7833b11da))))) (q (q (q (q (w 0x4cc02f889d01da 0x2f1c4d8403981da 0x1b1c04fc68b0d0e 0x28e07680390006) (w 0x2f1c19a809510f9 0x41438d86910d9a 0x23b401382cd0a96 0x17b405183330676)) (q (w 0xe420d839911ee 0x23d407688ff0372 0xc0c5694039807e 0x1aa436384810a96) (w 0x3b400180391202 0x10245f484388073 0x2d9402a849b07da 0x118c0d18139026a))) (q (q (w 0x6e42cc85491072 0x5fc325409591ea 0x2bfc29587010d9a 0x20bc31b835d012a) (w 0x28744f387eb0e9a 0x1e543cc879b0f3a 0x335435380e30b4e 0xe4432f89d70222)) (q (w 0x2264476831110b6 0x227448086a9196e 0x1aec01f88f500be 0x23e401c89030c26) (w 0x25607688ff0006 0xccc4f7812b11d9 0x6f406b813b0266 0x176441480b110fa)))) (q (q (q (w 0x227400188f90372 0x1c7c01f88f500be 0x23fc01c8903012a 0x28e399802701da) (w 0x15a4099843117b1 0x27bc4e981c319ae 0x44a075c0ed10b6 0x2f6447b84030ace)) (q (w 0xccc178813318ee 0x23bc075810711da 0x23fc00188f911f6 0x23d402f889d01da) (w 0x25401c8903007e 0x28a01cc733004e 0xe601c853b0a92 0x108201fc5a917a9))) (q (q (w 0x9a02fc3e503ce 0x1a842854095936a 0x3ae2a488c68147 0x332076c6a10e61) (w 0x33a2066c44b0aaa 0xb7c08141058956 0x44e35a80268207 0x2e0a09cc2df0705)) (q (w 0xb7c5c3413b85be 0x57616f8bbe828b 0x9a0b4ca13004d 0x3cc01341759386) (w 0x5e616f878281e7 0x2d620bfc84b004d 0x1fec013418d85be 0x9e1b780268323)))))))) (q (q (q (q (q (q (q (w 0x33ea0cbc2df0fd9 0xb7c65041b985be 0x75616f83588383 0x4a20eec2df07cd) (w 0xc4b3412985be 0x1f603e850683d7 0x32ca0cac195053d 0x5e464441ed859a)) (q (w 0x7c60ed82e482f3 0xb3418485630201 0x135433f85908203 0x5de0bb830883e7) (w 0x40206fc0df197d 0x76c1918a7d0712 0x8dc10a410183be 0x51e0a3831b046a))) (q (q (w 0x10020fac4a70ddd 0x14024843907aa 0x110401e854b0aee 0x66424084890936) (w 0xdf201ec9d10f6a 0x29d410e40498936 0x152c2b48a3f0092 0x12f435b814083f3)) (q (w 0x81633886d28283 0x8761b181e50471 0x1a745f98a5316e1 0x12f41f585188447) (w 0x8d61a585888467 0x4bc227822109e5 0x12f4097c35304ae 0x52110c233142e)))) (q (q (q (w 0x8cc06089c1089e 0x3cc12a85888183 0x12f4284823302ea 0x40a079c54d1a26) (w 0x30411080f3166a 0x95c11a40c1897a 0x3bc1ec8233097a 0x162425681a881df)) (q (w 0x329c0788257025e 0x285c25e80ef0182 0x312060c56f0466 0x304292851b02aa) (w 0x13143d940c18696 0xe1c59781e281df 0x22241b28d010f1a 0x1b2c4b7860f06f2))) (q (q (w 0xa3c44c869b1a16 0x2bc4678cd7068a 0xc4b3856d0c72 0x21406440f18436) (w 0x3ce00189670222 0x6c02881c309ad 0x3c434d8d0b12e2 0x219c66b8345051e)) (q (w 0x2bc2d5821b01e6 0x9dc00189670c72 0x1f6a00dcc6111ea 0x1962028c69f06ca) (w 0x279c0c340af8a96 0x1e7a078c6a7143a 0x3ce220844b0a72 0x4be2d7856d07ed))))) (q (q (q (q (w 0x1e641a087eb0409 0x71a0aac1fb0486 0x76c0ef8681035e 0x21020bac2e505d2) (w 0x165439c81fd03ee 0x3b437987e71046 0x1a84309871f0d9e 0x1242b040ed86ca)) (q (w 0x1060208b06830f 0xb720d4c4950c85 0x20da0e3cac70576 0x1a4427785610c96) (w 0xc22581c683b7 0x19ec5f38462838f 0x1bb426941e38c26 0x152c0ab818683ef))) (q (q (w 0x14ac31580c482af 0x3040ab87b5007a 0x324042897c82af 0x106c03f80390732) (w 0xc4c341878222 0x55c50c88b7030e 0xc0418880bd0092 0x28ec48e41878262)) (q (w 0xc440ab84ad0922 0x21d20abc8990a96 0xc040c381571132 0xc443368cea82af) (w 0x72c0398868830f 0x63403f8039091e 0x61c0de80c110ce 0xba0c3c41b1132)))) (q (q (q (w 0x64434988e7012a 0x8ac2af817309da 0x61c06440958226 0x1a442af84ee8227) (w 0x21aa0b9c6ff0e06 0x44e44c81130006 0x13c02280a10549 0x1c0436e8b1704b6)) (q (w 0x1aa41db83b90762 0x1160cc81c513e2 0xe1409a89a90419 0x1bdc58b83bb0212) (w 0x10d41dd404f8646 0x1a643a386f9134e 0x131408480cb026a 0x2e3402784f30646))) (q (q (w 0x2c5c0b4404f898a 0x8ec017804f012a 0x154022807b047a 0x1af4180837f0872) (w 0x8240dd80c10226 0x128c295856108d2 0x8a45b681bd033a 0x17fc0ab87090882)) (q (w 0x11630280031896 0x222c42388dd0315 0x2874409875f12ea 0xe445e987950f36) (w 0x1af4180804b0222 0x84455404f859a 0x13e5c6804f115a 0x1562d385b10249)))))) (q (q (q (q (q (w 0x5fc1dc83b10549 0x85c02a804f004e 0x28424e80390432 0xc1148045081e) (w 0x7140cc80230a76 0x17fc3028561037a 0x6ec2958b6d0412 0xc0422084550946)) (q (w 0x55c384841b0dca 0x9e2f580c10226 0xeea022c31104c9 0x8f411d860b0c76) (w 0x3421c80830ba6 0x28642cc802f0802 0x10241bf83ed0df6 0xbe06080450936))) (q (q (w 0xba003c0070879 0x270450c8007091e 0xc0401380450936 0x44c09881570e12) (w 0x2f640b18172804f 0x9c20485490cda 0x14ac0c98b6c805f 0x1c24013802f008a)) (q (w 0xedc260402782ae 0x149c58f81970f3e 0x308c2ca402f804e 0x1db44d38a330612) (w 0x20c443a86130462 0x216417e83d510e2 0x1afc4f8831f0a92 0x169c001886b03f6)))) (q (q (q (w 0x166450a86a90d86 0xf743c44045804e 0x27bc50a804510d2 0x27c44358599063e) (w 0x219443386a70006 0x226401782cd004e 0x4240d98cae808b 0x90c18488a9070a)) (q (w 0x2c3c3b689a707e6 0xb344b68bb112e2 0x13e0fd86bf0646 0x12d4084815b09a9) (w 0x11fc28784ef09ea 0x15240d98a190aca 0x15627b80e30d4e 0x6740d284790ac9))) (q (q (w 0x20cc45982b1161a 0x44407f8c0c80f7 0x38c27b805500f6 0x1afc19182cd009e) (w 0x13e0fd85990a92 0x269c03dc1010dc5 0x8c43b7876d143a 0x25544b1895b1766)) (q (w 0x28541ea81fb009e 0x16640cc85370072 0xc0402582fd0686 0x4c401780270dca) (w 0x1afc2c680450646 0x7bc096404f93e2 0x175c02a84911156 0x27c41a186c30072))))) (q (q (q (q (w 0x1634027896512ae 0x114098802f004e 0x154456404f8d52 0x11cc4c3803903de) (w 0x25cc46b895907aa 0x7ac02280270006 0xe2027c02f009e 0xc8c0c4805588e6)) (q (w 0x7ac04280548107 0x444027802f0106 0x5344ac4095808a 0xc8c4aa802511e6) (w 0xe1465740258006 0xe4042822d0212 0xd0c1b640858646 0x7ac45481b3010a))) (q (q (w 0x940418095119e 0x1140178027009e 0x1160018a9a805f 0x182428281891239) (w 0x20c2c1404f8952 0x20e0178505123a 0x14ac2ff86010ad5 0x52c01c804f0106)) (q (w 0x22c18882fd063e 0x2264354802313e2 0x219a027c639005e 0x175a041cb8d031a) (w 0x11cc36183b708e2 0x14ac00186a913e2 0x22e0278027010b 0x9c04581c70189)))) (q (q (q (w 0x26fa045c04f005e 0x704002800705ba 0x18142b5845f043e 0x3142eb852b039e) (w 0x1aa418884730d86 0xbc01383010006 0x312002c08b009e 0xbc00283110376)) (q (w 0x28740f64005809e 0x32444c8004804f 0x26ec1458a7c800b 0xbe1c786bd134e) (w 0x188a027c33318ed 0x20a442989af0a2e 0x22e0e883ad037a 0x77c0ba8ab315e9))) (q (q (w 0x19dc34082cf05a2 0x2562d982e905ca 0x152c18789b309e1 0x313a050c003074e) (w 0xe9c050830f050a 0x16ac2bd40a18006 0x3fe177870c8197 0x162202bc05711ad)) (q (w 0xe2036cb5b00da 0x7444454113971e 0x342a092c88d112e 0x82096c0c900fe) (w 0x16045d2414b8bda 0x1c7c028414d8232 0x17b42f140518d9e 0x276c40e805116de))))))) (q (q (q (q (q (q (w 0x2e04092836503da 0xe4059814d04da 0x1a2c355813303f2 0x1b1c0e189d300fe) (w 0x1a9c1a28003025a 0x1fe03786390192 0x4b64b180771261 0x2d6c091809f1241)) (q (w 0x1324064817904da 0x53403f806f0c72 0xd1436586c70d16 0x2e04136409f8006) (w 0x27c57881330166 0x1b1c365868b029a 0x4c40018057068a 0x249204fc06f0c72))) (q (q (w 0x31dc03b89270062 0x1fc04f812d0006 0x1de1a2806f0c72 0xcc44608b5b04d9) (w 0x1dc490809f8246 0x1fc03783450006 0xc04f406f8386 0x131c1214077868a)) (q (w 0x2234445807f870a 0x3e41bc83c11102 0x32460382c70072 0x6fc098800300ae) (w 0x27e1a286c70d56 0x27c0998af11125 0x4c40018057068a 0x25f204fc06f0836)))) (q (q (q (w 0xf0421d803900fe 0x265c6048c0705fa 0x324098809f130e 0x6fc05383450006) (w 0x13f4242819480ff 0x6fc5ad80710122 0x2024685807280e3 0x9e403887bb07a6)) (q (w 0xd440bc814d04b6 0x594073868b02ba 0x1b2c01c83c30782 0xbf4163807f19ae) (w 0xd140648639180e 0x1324098800300ae 0x2c4a02bc1bf0dca 0x225c53385890e42))) (q (q (w 0x25f40e1812f029a 0xc0648987132e 0x335c355868b0d96 0x1bc20d83450266) (w 0x1bc20d800300ea 0x106c03a407199ae 0x1fe66b800300de 0x24c40f0806911bd)) (q (w 0x25f449c813b10a2 0xe41aa807f130e 0x1aac0388c0700ae 0x1a9c1a2800319ae) (w 0x15e037841b0192 0x1f640748a330075 0xee20a8a9704ce 0x71c41381a70089))))) (q (q (q (q (w 0x2fc0e1803b111a 0x32435380031a16 0x301c01c80570836 0x2202034c06f07ba) (w 0x209c05f8a8b034e 0x1a40e18219038e 0x106c06486a707ba 0x301c1aa803900de)) (q (w 0x1a61a28cd70006 0x222c3ca8365004d 0x15ac1c8852d0486 0x209c2c186091156) (w 0x5140e181c7022e 0x1a9c0348c35188a 0x15c037841b0192 0xe436582fd0c72))) (q (q (w 0x335c0018c0706aa 0x86c0994027868a 0x9c037841b068a 0xe84460806c80d3) (w 0xd1400181ad023a 0xc08c88c080db 0x1fe0908b1280e3 0xc45680311165)) (q (w 0x299403e4091868a 0x1c9c67b816680fb 0x12e43a981ff0402 0x1e5c3c0875b061a) (w 0x213404e81a11492 0x14ec22a85f700fa 0x145c01480c50446 0x3cc068802d06ca)))) (q (q (q (w 0x299c0e481091126 0x1fc2c4801916b6 0x70c0e3856d0b56 0xc544c189890d8e) (w 0x13241a280030262 0x1c436786e50d4e 0x1af406482cd07ba 0xe403680910722)) (q (w 0x9c037841b00d2 0x333c60a402d80ae 0x1fc2c48a67024a 0xc06481c30062) (w 0x9c02b8709068a 0xf742ba841b00e2 0x16d42f680690072 0xb6016803180de))) (q (q (w 0x70c4e9868d028d 0x24b409181590d8e 0x1a401c802d0062 0xb601383450006) (w 0xd144bc8b8f0265 0xb4013806f0836 0x2e3c03688aa8063 0x2dd44b94069868a)) (q (w 0x2dd4492406d8006 0x222c533858880fb 0x14401c8b8f00fe 0x20a43ce89af0486) (w 0x1f41c883ad105e 0x9c02b80c900ee 0xc4037841b00e2 0x70c1a2802d00da)))))) (q (q (q (q (q (w 0xc403481328063 0x1bc20d8027005a 0x226400b4027868a 0xe82013c027005b) (w 0xd14001811d0b02 0x335c36588a90d16 0x20449183450036 0xc6013896d004e)) (q (w 0x70c0e8807512e1 0xd14001855319ae 0xc42f680210072 0x3240408923005a) (w 0x9c0f5817112ca 0x29a4022402795da 0x78467f8092805b 0x104401985328063))) (q (q (w 0x312019c40f097a 0x83a022c5550ab2 0x5b425e844105ba 0xc17e83ff07fa) (w 0x15842a5822680af 0x119c05e85cf052e 0x97412884010882 0x162425680c1079e)) (q (w 0x201a034c58905fa 0x1622037ccb7000a 0x1b9402b407185fa 0x15e2c48069079e) (w 0xf3c02b806f11c9 0x126256804880af 0xeba034c0030701 0x1aec05d406f8d7e)))) (q (q (q (w 0x1fe19282b880ef 0x1ca040c5b1035d 0x1a9c0f640738642 0x24e06081528123) (w 0xc4a04ec32701bd 0x31c029409f8c3e 0x29e19980fc80a7 0x17a059c71f0291)) (q (w 0x1afc02d405f81d2 0x2ee35180f480b7 0x55205ec6a1017d 0x1adc01640bf8642) (w 0x31606081dc805b 0x43a063c321023d 0x1a840da40df8d76 0x25e060809681cf))) (q (q (w 0x50a074c16f10c9 0x174401c40f38d3a 0x3e615e803881eb 0xe207ec2b70071) (w 0x175401c410f8b9a 0x46619b8038822f 0x85201cc3430071 0x86c2eb411d8436)) (q (w 0x3b62d880ec823f 0x202c13680e10045 0x1c43dd4121804e 0x7dc12740718242) (w 0x279c07183dd0196 0xe436541219342 0x162403880f581ea 0x264170810280e3))))) (q (q (q (q (w 0x1f4c25e802700ae 0x1c6064805780e2 0x26606a87a10e55 0x21aa06ac1e10c9d) (w 0x1c2091c003004e 0x2e00a80110016 0x2dc4138a3f038e 0x5630a81a88023)) (q (w 0x10e05c80430169 0xbaa05cccb710bd 0x3212069c0d305a2 0x1a343aa8b99178e) (w 0xbc419986390d16 0x49620d80030046 0x2f2096c039163d 0x320464740bd87ba))) (q (q (w 0x1f9c3ce80e4825f 0x2f6420188b90fde 0x87402f853b06be 0xb3406e809f003a) (w 0x1a9c07186bb0646 0x16a42b685ed0d9e 0x2e141c58040803b 0x20a42c78591075a)) (q (w 0x1aec30987e70ff2 0xfe458040418d9e 0x26ec0f1880480bf 0x23a04fc6bb1466) (w 0x1340cd408f86ca 0x12f4097404d89ea 0xc6414d811c81bb 0x39616d8127092e)))) (q (q (q (w 0x15e208ec35f19cd 0x49e35085f703ca 0x1a841b185f7165a 0x14ac28e800a825f) (w 0x1465b89228263 0x7c397808c8267 0x7e0b3816b02a2 0x1982046c0e112f1)) (q (w 0x24209dc4a90c06 0x108c005409186ca 0x74c413800a8287 0x50a0a2c1b30356) (w 0x13ba0a1c82703ae 0x1c74348842b18ca 0x2a142c841478e36 0x2e605c88728293))) (q (q (w 0x6f41e080fd01ed 0x3f6024856a81ef 0x39a0a6c4a90015 0x43402e40e787ba) (w 0xaaa02ec213161e 0x12c109805d156a 0x2bc005405d8602 0x12e440240af816e)) (q (w 0xb342e540b785a6 0x11401984ee82a7 0xce0cc84bd0822 0x4c004800f00e1) (w 0x3e00381d48013 0x1f5a009c6b700bd 0x16bc432404581ca 0x312c029405f90d6))))))))) (q (q (q (q (q (q (q (q (w 0x28144fd40538016 0x8bc0e3407183c2 0x1a20a6c14d02ab 0x158402482a103b6) (w 0x2482034c1610a96 0x340724157804a 0x12542d2400d8006 0x184c35d837113d2)) (q (w 0x1284255800a81cb 0x1a6001806882b3 0x206c0c083eb00a5 0x4a40dc810301ba) (w 0x5f42b78b350d5a 0x532029c003097a 0x152c0348561118e 0x29c01d886a80d3))) (q (q (w 0x1fa06ec00301c2 0x1e344d387730202 0x1fe0fd86bb0f0e 0x222c4468a971101) (w 0x23604680228203 0x3fe35d861301fd 0x187408e83631419 0x7c2081c6a10646)) (q (w 0x2a4216412986c6 0x1254202847d0566 0x3941238a0d0f0a 0x20ac536882d0c26) (w 0x2062054c5af0bb2 0x3662f987f501b2 0x279c3f482030291 0x20a4415800107be)))) (q (q (q (w 0xe2c176870d03d2 0x1d943b482cf06be 0x1aec1578541141a 0x145428886cf0d4e) (w 0x41c58b028003 0x150436786bb141a 0x2a2000c5150a22 0x20bc39c80d9023a)) (q (w 0x16bc36786130bb2 0x366355811e8153 0xccc36386cb024a 0x52c4b240e58006) (w 0x45c365412592de 0xd7c1c68a0c822f 0x10fc5a3802b036e 0xd8c01541498222))) (q (q (w 0x44421f8149168e 0x150c2a481408057 0x20bc5b481028283 0x14fc3ca879d143a) (w 0x1af409583f30722 0x60a081c71f0d9e 0x184c07f8643167a 0x2da441282e481ff)) (q (w 0x17cc00081e90726 0x1c7c36780ff0dda 0x38c28885150206 0xabc3b286130d76) (w 0x2ff438940018a7e 0x20bc1c982810e72 0x176405489e90dda 0x1aec3098001192a))))) (q (q (q (q (w 0x38c38f86cf0d42 0x190a000c5150a22 0x1b8446688010dda 0xf7c031842f0f52) (w 0x38c38f86130002 0x2d3c202802a8003 0xb340d1811100b6 0x1f44600402b8d7e)) (q (w 0x47404a86ed002a 0x1ce43f48abf0252 0x1eb4417882b105a 0x1aec38f86cf0d42) (w 0x48459340158b62 0x49a02dc3dd0b56 0xd243a48a0b1342 0xeec0848139026a))) (q (q (w 0x184409d897700c2 0x186004856d08aa 0x13bc2b0847f0051 0x22a2014c68b0006) (w 0x2222031c8770a2e 0x7ac4b68965011e 0x13dc073408f92e2 0x1c7c2ec8829110e)) (q (w 0x224c44b888d1116 0x256047851710a6 0x7ac4b681d112c9 0x74445540a992e2) (w 0x81a073c8b3115a 0x1b442480bb07ba 0x1b627b80031306 0x24ec4bc89750001)))) (q (q (q (w 0x19c426400189ee 0x13dc00081d100b6 0x25741538a4e8003 0x25e4492871f0c26) (w 0x3e44bb40bb8012 0x24b207cc00912ba 0x419180bb03a2 0x19c02d400181ce)) (q (w 0x44be8851195a 0xc07184f700da 0x21a2000c0390226 0x21ac43a88710116) (w 0x256c5e8801c80b7 0x24844ab895912c6 0x12c02d800112be 0xe1424980a901f2))) (q (q (w 0x30c0de80f70ad6 0x15242a6800b012a 0x71c2d380290a76 0x44c08b86cb002e) (w 0xe44f88b1f0d8e 0x2428780690006 0x84402481da8003 0x7641cb401d8ac2)) (q (w 0x117c1ae868f0b16 0x18142b581cf0dfa 0x47c04284f700d6 0x32dc00280871242) (w 0x742a4800b13ae 0xc4400186a913e2 0x316c0e2857e80b7 0x67c02d841b16da)))))) (q (q (q (q (q (w 0x14c5c688810266 0x169c496885f010e 0x22842a4800b13ae 0x27c4188801d0a9a) (w 0x32dc00280030d52 0x16c0de864880b7 0xc4400e85490016 0x7600186a913e2)) (q (w 0x7ac4b681071245 0x40c440405b92e2 0x14544498897111e 0x2e3402d85170a22) (w 0x306c433405b8096 0x2f64218802880db 0x16c19982f10d96 0x15942b081b300c6))) (q (q (w 0x5c029806d00d2 0xa62878001003a 0x225c44680771115 0x1aac0478517011a) (w 0x1534031805b05e2 0x14c03680290a76 0x7400b80690006 0x27a2014c50f0002)) (q (w 0x25b45cd8bb10d76 0x5202dc97103d6 0x22dc45688a7115e 0x248203bc8b31146) (w 0x4ac0678927002a 0x5602580e30e3e 0x24b4015c4f70055 0x8c4c18989109a)))) (q (q (q (w 0x1444274804b002a 0x364365401581c6 0x216001833305e2 0x258c428802b1261) (w 0x1dc00a89871322 0x12c28884e901c6 0x20c435d8b9e802b 0x54435887510e2)) (q (w 0x28540be805b010a 0x12422f845509d2 0x14ec2a6800b0926 0x4543cf856b1692) (w 0x5c01481bd0bba 0x143c0348003003a 0x3112000c001010e 0x27c44eb8133014e))) (q (q (w 0x5631c8005196e 0x1e1c20f8061179d 0x110c1cb8333054e 0x78449180710062) (w 0x16cc35d83650a26 0x24dc44489650036 0xbf4034897103d6 0x106c50a8087033a)) (q (w 0xc1407a86390046 0x2e342b0854d00c6 0x14c00a801700da 0x2c254856b037a) (w 0x143c00080eb02aa 0x6c28b80368037 0x14c00a801700da 0x3d401181bd0836))))) (q (q (q (q (w 0x12a42b582fd0c72 0x143c07581550016 0x892000c0270002 0x2b200dc4b9096e) (w 0x4d40858185055a 0xa60a780650112 0x36c19186550145 0x101c03c402b86ca)) (q (w 0x28cc4f9858f1106 0x134c1ef809880b7 0x1e3c0178a290efa 0x18619180e30f0e) (w 0x27426a84b902bd 0x1d1c50e89e7005e 0x1af416680e30e92 0x22f43c9805c805f))) (q (q (w 0x43403086e3013a 0xb3401782130416 0x1cdc1b1835f0d42 0xcf2017c6cf01c6) (w 0x113c005405d8a9a 0x243ee40619382 0x196004897680c7 0x13fa034c009144d)) (q (w 0x2429a406d8012 0x1de004809680e3 0xaa004c00901ed 0x4f425940798222) (w 0x9e413d8043016a 0x18c1e0839d00ca 0xa2021c4b1038a 0x1d5c0b3816b0156)))) (q (q (q (w 0x1e343c787430e9a 0x1ac0f080310886 0xd2014c36501b6 0x44404886bf13be) (w 0x21e462a8b2a80c7 0xb341908b2a80cb 0x78435080f31296 0x207433f805a8113)) (q (w 0xd940288ab7102e 0x1aec30986a701c6 0x29ec269405b8b5e 0x28cc3a084d48117) (w 0x10743a4874713ce 0x2fea046ca89027e 0x279c56584d50036 0x1ac04587490e96))) (q (q (w 0x1aec0fd807a8037 0xfa03dc7390f3a 0xfe1ee84d31446 0x25ca045c10f1519) (w 0x271a047c5af0b6a 0x17b431180958532 0x26601c86c6812f 0x188c30986bb0129)) (q (w 0x1c03b40958bda 0x13dc0594007831e 0x261c4b9896700ef 0x28640dd86448147) (w 0x71c00188ab0136 0x1a843098107012e 0x26e35f8003011e 0x25f407184f7007d))))))) (q (q (q (q (q (q (w 0x1dc03e403f92e2 0x3e400440779246 0x13dc02d4009837a 0x2404b89651116) (w 0x1aec04d80cf00ee 0x23c051803f0c26 0xe404c81130d16 0xfe00b86a10006)) (q (w 0x25443489ef0225 0xfc435887500be 0x5c35080030002 0x2b3a01fc12d00aa) (w 0xc8c05b80df023a 0x1b3c35d86a1059a 0x4da02dca3301c6 0x54403387b70216))) (q (q (w 0xd940cf8167003e 0x17400488b31126 0x24b44c489490072 0x49c2fa81e700b6) (w 0x2cbc21285bd0196 0x1ce43ac8a331596 0x1efc3e2879d0e9e 0x15b41ee84d30f92)) (q (w 0x13dc04589790b56 0x265c4b686bb01c6 0x21c44c189491312 0x5c0018001007e) (w 0x262004c12d00aa 0x26001800900ea 0x43c08c815712ad 0x229a00fc9d713e2)))) (q (q (q (w 0x26bc490804100ba 0x15b43118025025e 0x44c4ab8aa30b52 0x25845e886cf0072) (w 0x21944b1812d003e 0x257c001895912b6 0x311c0038092803f 0x2844ab8921004a)) (q (w 0x152c02381470116 0x40048865003e 0x50403640078006 0x12f45dc84470a4e) (w 0x22340ce802a8013 0x206c08d80930212 0x12f4001802d0a92 0x6740158ac2803f))) (q (q (w 0x9657980930212 0x15240a085250015 0x224c08388968017 0x94049819d00f2) (w 0x2c0388529003e 0x36c076401f80d6 0x24c444089270d76 0xbc4193804b125a)) (q (w 0x14a4201801f019e 0x71c00580711a26 0xc0008009002e 0x1b0a004c0070d5a) (w 0xc0038009023e 0xd442f40098d5a 0x4c41181b10f3a 0x1c7c36780d10de6))))) (q (q (q (q (w 0x5c1b280ed0d42 0x149c084840310a6 0x1c45798d130a52 0x21c443683150016) (w 0xc43586bb010e 0x1a9404a80168027 0x71c0098869018a 0x24435887110ea)) (q (w 0xc00384e90002 0x1f243f781f28013 0x1a9c35d807b03f6 0xc17889268027) (w 0x6c2ce401f8d52 0x22042cc883d0932 0x4c435380e309ee 0x32dc00e81330a5e))) (q (q (w 0x14067806b064e 0x124c634808c804b 0x9400f402b89ee 0x2a7200fc0050002) (w 0xbc4496402581e2 0x1aa4002801f005b 0x1c004800309d2 0x1c7c27b802e803f)) (q (w 0x25fc4c38967124e 0x1e62017c04b064e 0xd45d8803f927a 0x27455a8493020a) (w 0x1fc3bd81b31632 0x1aec19389691152 0x184c05f8389059a 0x177c04f8ab88083)))) (q (q (q (w 0x38c27b80130bb6 0x41c3e7827f0082 0x1c7c3508327059a 0x1792020c6130d9e) (w 0x15ac29d883d0926 0x84a02ac565022a 0x15a400d8837180a 0x35c29685490056)) (q (w 0x12ec44081bd00aa 0x33c49180e309ee 0x1c7c30986bb0082 0x1a84035832709d2) (w 0x6cc052401b8096 0x42408888b70a9a 0xb340fd86bf02ee 0x25c449880e309ee))) (q (q (w 0xc042802f0036 0x6e0e3806b064e 0x47404e810d02bd 0x1fc0bb861f02a6) (w 0xc9c16681fb0026 0x38c35d86a100d6 0x1aac016801389ee 0x265c4b680e112f2)) (q (w 0x6c4c189491312 0x13a4000801f002e 0x260048003000e 0x424418803f0069) (w 0x2c64026849302b2 0xe4442a86290a9a 0x5c38f80bf070a 0x13a4042885f000a)))))) (q (q (q (q (q (w 0x21c43098087038e 0x21d4001886b0d76 0x24a004c0070012 0x47c4b0800b01d2) (w 0x285c49089d9000a 0x71c43283270006 0x28645ff83be8017 0x1bcc453838506ba)) (q (w 0x1b3c0748107017e 0x25845e888031046 0x214490800500f6 0xc9c4ad893309d2) (w 0x25644af861310ca 0x2c4aa86a70006 0x1c000800912c6 0x1b1c1d880ae800f))) (q (q (w 0x3342a58047028e 0x1e01380070006 0x260288a510121 0x2e0038039022d) (w 0xb3445b80651155 0x1400b401b8642 0x16dc2f68088800b 0x259c071839912e6)) (q (w 0x49200fc3210006 0x2d24024402b8732 0x40400d81bd1432 0xc08380090732) (w 0x2607183210602 0xac004839912f9 0x8c060801f0d72 0x21a2004c6e50836)))) (q (q (q (w 0x2443586b90732 0x2c0018001000a 0x26003841b0046 0x6e4c3806f12f9) (w 0xe6400d871f0009 0x8c00580030012 0x3ca002c0070836 0x3ba004c1e10bda)) (q (w 0x12403083531432 0x74188852b0262 0x5c35482f1002e 0x38c2db80088037) (w 0x304027896712e6 0x761938003124e 0xe6454781f51249 0x1f9c468401f8d42))) (q (q (w 0xd9405880fb14ae 0x3f2015c6a1064e 0x222c0de8b4901ae 0x1d1402b80190056) (w 0x2594178868b06a6 0x16c419380091276 0x742004c333001a 0x38c5c68965037a)) (q (w 0x1aec36783330012 0x7c02780c10c26 0x8c00e86bb0c26 0x1c7c36780cf0836) (w 0x2b82004c41b0046 0x4a408e80d30102 0x1ddc39c8a33079a 0x1f8c3ec80d50032))))) (q (q (q (q (w 0x9642f6856d008a 0x25f4071874503c2 0x13c19989710d16 0x24c42d880c105e2) (w 0x1a84004898712a2 0x8c00183270036 0x962004c0cf0836 0x13c05c8869039a)) (q (w 0x24435887510be 0xc0008023000a 0x1600580070836 0xdec433808300e5) (w 0x17ac43984eb0066 0x21a4010806f0d72 0x21ac072839910be 0x2620d80230006))) (q (q (w 0x3600180330079 0x6f445580631115 0x24944b281f90366 0x223200cc32712e6) (w 0x38c0de879100b2 0x2d5200dc96703f2 0x1ce40fc87f70886 0x96401087e30eee)) (q (w 0x16dc0f083270036 0x3400b80190bda 0xe6420d80230006 0x1407280090182) (w 0x1601380070016 0x3844b3400781ea 0x26001812312e6 0x1a9407080c712e1)))) (q (q (q (w 0x157c0078af28017 0x5140a181bd00a6 0x3650b86ad097a 0x25d44be801312c9) (w 0x2c0258015002e 0x18e401180090602 0x211415380428017 0x67c1b280290062)) (q (w 0x1a445480831112 0x2594491833300ba 0x8c0358327126e 0x92007c0cf0c72) (w 0x22ac01b819f06ca 0x2494199805d00d2 0x3c07084f716ba 0x1ac0058015002e))) (q (q (w 0x169c31c8023064e 0x214a009c5c9001a 0x37405e885f00d2 0x5404380170076) (w 0x4c43a886910ce 0x8c2e4800d0012 0x384492400d8c72 0x5c0058a91001e)) (q (w 0xbf400485b3002a 0x264ec86390046 0xbf436580dd10d1 0x2764004887510ce) (w 0x18e40008023001a 0x1b1a000c007000a 0x1d400881470762 0x400280030a96)))))))) (w 0x9c002863902f6 0x192 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h96 h107 h112 h124
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u124 (R u112 (R u107 Z2255 107) 112) 124)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u128 := (R u124 (R u112 (R u96 Z3309 96) 112) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,Z956,Z1763,Z2794⟩,⟨⟨Z187,Z3945,Z187,Z187⟩,(R u21 Z1130 21),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨Z505,Z4032,Z505,Z505⟩,Z1341,(R u101 Z2304 101),(R Z3207 u128 128)⟩,⟨⟨Z724,Z4149,Z724,Z724⟩,Z1546,Z2580,Z3530⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,Z994,Z1822,Z2837⟩,⟨⟨(R Z348 u69 69),Z3965,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1170 85),(R u112 Z2046 112),(R u57 Z2953 57)⟩,⟨⟨(R u107 Z547 107),Z4053,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1396,Z2361,Z3317⟩,⟨Z779,(R u96 Z1587 96),(R Z2642 u123 123),Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3905,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,(R u101 Z1889 101),Z2874⟩,⟨⟨(R u65 Z434 65),Z3985,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1223 96),(R u121 Z2100 121),(R u124 Z3093 124)⟩,⟨⟨(R Z613 u108 108),Z4090,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u96 Z1437 96),(R (R Z2404 u43 43) u48 48),Z3394⟩,⟨(R u112 Z821 112),(R (R u96 Z1657 96) u128 128),(R u124 Z2678 124),Z3708⟩⟩,⟨⟨⟨Z155,Z3926,Z155,Z155⟩,(R u21 Z1078 21),(R u101 Z1933 101),(R Z2909 u128 128)⟩,⟨⟨Z474,Z4010,Z474,Z474⟩,Z1299,(R Z2164 u108 108),(R u121 Z3144 121)⟩,⟨⟨(R Z669 u69 69),Z4112,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1517,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3467⟩,⟨Z898,Z1728,(R u37 (R u21 Z2720 21) 37),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,Z967,(R u107 Z1796 107),Z2799⟩,⟨⟨Z258,Z3950,Z258,Z258⟩,(R u21 Z1141 21),(R u101 Z1996 101),(R u121 Z2932 121)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,Z1365,(R u101 Z2317 101),Z3211⟩,⟨⟨Z747,Z4154,Z747,Z747⟩,Z1566,Z2591,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1007,Z1841,Z2841⟩,⟨⟨Z359,Z3970,Z359,Z359⟩,Z1188,(R u112 Z2051 112),(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u107 Z556 107),Z4059,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u96 Z1421 96),(R u112 Z2368 112),Z3322⟩,⟨(R u112 Z807 112),Z1598,Z2648,Z3653⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3911,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u101 Z1894 101),Z2883⟩,⟨⟨(R u65 Z443 65),Z3993,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1231,Z2117,(R u124 (R (R Z3102 u108 108) u123 123) 124)⟩,⟨⟨(R Z617 u108 108),Z4095,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1447,(R u112 (R u107 Z2413 107) 112),Z3433⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),(R u124 Z2684 124),Z3715⟩⟩,⟨⟨⟨Z160,Z3932,Z160,Z160⟩,(R u21 Z1086 21),(R u101 Z1937 101),(R u57 Z2915 57)⟩,⟨⟨Z479,Z4016,Z479,Z479⟩,Z1311,Z2168,Z3174⟩,⟨⟨Z696,Z4118,Z696,Z696⟩,(R u96 Z1527 96),(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3501⟩,⟨Z906,Z1735,(R u101 (R u85 Z2746 85) 101),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,Z982,Z1801,Z2806⟩,⟨⟨Z285,Z3956,Z285,Z285⟩,Z1154,(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨⟨Z518,Z4043,Z518,Z518⟩,Z1375,Z2335,Z3235⟩,⟨⟨Z762,Z4160,Z762,Z762⟩,Z1572,Z2616,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3895,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1014,Z1850,Z2853⟩,⟨⟨Z400,Z3976,Z400,Z400⟩,Z1201,(R u112 Z2057 112),(R u121 Z2977 121)⟩,⟨⟨Z565,Z4064,Z565,Z565⟩,(R u96 Z1426 96),Z2372,Z3331⟩,⟨(R u112 Z812 112),(R u96 Z1638 96),Z2654,Z3660⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3917,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),(R u101 Z1901 101),Z2889⟩,⟨⟨Z459,Z4001,Z459,Z459⟩,(R u57 Z1245 57),Z2138,(R u57 Z3111 57)⟩,⟨⟨Z622,Z4101,Z622,Z622⟩,(R u85 Z1475 85),(R u112 Z2417 112),Z3445⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),(R u124 Z2691 124),Z3752⟩⟩,⟨⟨⟨Z178,Z3936,Z178,Z178⟩,(R u85 Z1105 85),Z1957,(R u57 Z2919 57)⟩,⟨⟨Z492,Z4021,Z492,Z492⟩,Z1325,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3180⟩,⟨⟨Z704,Z4123,Z704,Z704⟩,(R u96 Z1537 96),(R u121 Z2516 121),Z3510⟩,⟨Z933,Z1752,Z2767,Z3810⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,Z988,Z1814,Z2814⟩,⟨⟨(R Z298 u69 69),Z3961,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1159 85),Z2030,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u107 Z542 107),Z4048,(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1390 u123 123),(R Z2351 u48 48),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z773,Z4167,Z773,Z773⟩,(R u96 Z1583 96),Z2627,Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3900,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1030,(R Z1866 u108 108),Z2859⟩,⟨⟨Z405,Z3981,Z405,Z405⟩,(R u96 Z1216 96),(R u57 Z2074 57),(R u121 Z2982 121)⟩,⟨⟨Z588,Z4082,Z588,Z588⟩,(R u124 Z1430 124),Z2380,Z3339⟩,⟨(R u96 Z817 96),(R u96 Z1649 96),Z2663,Z3668⟩⟩,⟨⟨⟨Z149,Z3921,Z149,Z149⟩,(R u85 Z1073 85),(R u37 Z1911 37),Z2901⟩,⟨⟨Z470,Z4006,Z470,Z470⟩,(R u121 Z1274 121),Z2142,(R u121 Z3132 121)⟩,⟨⟨Z654,Z4107,Z654,Z654⟩,(R u85 Z1490 85),(R u107 Z2425 107),Z3458⟩,⟨Z883,Z1723,Z2700,Z3775⟩⟩,⟨⟨⟨Z182,Z3941,Z182,Z182⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨⟨Z498,Z4027,Z498,Z498⟩,Z1337,Z2276,Z3202⟩,⟨⟨Z719,Z4144,Z719,Z719⟩,(R u96 Z1541 96),Z2563,Z3517⟩,⟨Z944,Z1758,Z2776,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z957,Z1765,Z2795⟩,⟨⟨Z188,Z3947,Z188,Z188⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨Z506,Z4033,Z506,Z506⟩,Z1362,(R u101 Z2310 101),(R Z3208 u128 128)⟩,⟨⟨Z734,Z4150,Z734,Z734⟩,Z1551,Z2583,Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1000,Z1833,Z2838⟩,⟨⟨(R Z349 u69 69),Z3967,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1171 85),(R u112 Z2048 112),(R u57 Z2954 57)⟩,⟨⟨(R u107 Z548 107),Z4054,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1397,Z2362,Z3318⟩,⟨Z782,(R u96 Z1588 96),(R Z2644 u123 123),Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3906,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,(R u101 Z1890 101),Z2880⟩,⟨⟨(R u65 Z437 65),Z3986,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1225 96),(R u121 (R u107 Z2102 107) 121),(R (R u124 (R (R Z3099 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R Z614 u108 108),Z4092,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u124 (R u96 Z1438 96) 124),(R u112 (R u107 Z2409 107) 112),Z3395⟩,⟨(R u112 (R u96 Z822 96) 112),(R (R u96 Z1658 96) u128 128),Z2679,Z3710⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R Z2910 u128 128)⟩,⟨⟨Z475,Z4013,Z475,Z475⟩,Z1305,(R Z2165 u108 108),Z3155⟩,⟨⟨(R Z670 u69 69),Z4113,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1518,(R u112 (R Z2483 u108 108) 112),Z3488⟩,⟨Z899,Z1729,(R u101 (R u85 Z2736 85) 101),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,Z1797,Z2802⟩,⟨⟨Z261,Z3953,Z261,Z261⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R u121 Z2933 121)⟩,⟨⟨Z513,Z4038,Z513,Z513⟩,Z1366,(R u101 Z2320 101),Z3232⟩,⟨⟨Z749,Z4155,Z749,Z749⟩,Z1569,Z2592,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1011,Z1842,Z2849⟩,⟨⟨Z369,Z3973,Z369,Z369⟩,Z1189,(R u112 Z2052 112),(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u107 Z557 107),Z4060,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1422,(R u112 Z2369 112),Z3325⟩,⟨Z808,Z1605,Z2650,Z3654⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3913,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1061 85),(R u101 Z1895 101),Z2884⟩,⟨⟨(R u65 Z446 65),Z3994,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,Z2121,(R (R u124 (R (R Z3103 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,(R u21 Z1449 21),(R u112 (R u107 Z2414 107) 112),Z3436⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),(R u124 Z2687 124),Z3735⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,Z1102,(R u101 Z1939 101),(R u57 Z2916 57)⟩,⟨⟨Z486,Z4017,Z486,Z486⟩,Z1312,(R Z2169 u108 108),Z3176⟩,⟨⟨Z697,Z4119,Z697,Z697⟩,(R u96 Z1529 96),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3505⟩,⟨Z923,Z1749,Z2753,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,Z983,(R u107 Z1808 107),Z2811⟩,⟨⟨Z286,Z3957,Z286,Z286⟩,(R u85 Z1156 85),Z2011,(R u121 Z2941 121)⟩,⟨⟨Z520,Z4044,Z520,Z520⟩,Z1378,Z2339,Z3236⟩,⟨⟨Z763,Z4161,Z763,Z763⟩,Z1573,Z2618,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3897,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1015,Z1854,Z2855⟩,⟨⟨Z401,Z3977,Z401,Z401⟩,(R Z1203 u32 32),Z2060,(R u121 Z2978 121)⟩,⟨⟨Z570,Z4079,Z570,Z570⟩,(R u124 (R u96 Z1427 96) 124),Z2373,Z3333⟩,⟨(R u112 (R u96 Z813 96) 112),(R u96 Z1640 96),Z2657,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3918,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),Z2891⟩,⟨⟨Z462,Z4002,Z462,Z462⟩,(R u57 Z1251 57),Z2139,(R u57 Z3112 57)⟩,⟨⟨(R Z644 u5 5),Z4102,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1481 85),(R u112 Z2418 112),Z3452⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1703 65) 101),Z2692,Z3756⟩⟩,⟨⟨⟨Z179,Z3938,Z179,Z179⟩,(R u85 Z1106 85),Z1958,(R u57 Z2920 57)⟩,⟨⟨Z495,Z4022,Z495,Z495⟩,Z1326,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3181⟩,⟨⟨Z715,Z4141,Z715,Z715⟩,(R u96 Z1538 96),Z2537,Z3512⟩,⟨Z936,Z1753,Z2768,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,Z1818,Z2815⟩,⟨⟨Z305,Z3962,Z305,Z305⟩,(R u85 Z1166 85),(R u112 Z2042 112),Z2946⟩,⟨⟨Z544,Z4049,Z544,Z544⟩,(R Z1391 u123 123),(R u112 Z2356 112),(R (R Z3260 u123 123) u128 128)⟩,⟨Z775,(R u96 Z1584 96),Z2630,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3901,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1034,(R Z1868 u108 108),Z2861⟩,⟨⟨(R u1 Z408 1),Z3982,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1217 96),(R u57 Z2083 57),(R u57 Z3010 57)⟩,⟨⟨Z589,Z4087,Z589,Z589⟩,(R u124 (R u96 Z1433 96) 124),Z2382,Z3341⟩,⟨(R u112 Z818 112),(R (R u96 Z1654 96) u128 128),Z2666,Z3670⟩⟩,⟨⟨⟨Z150,Z3922,Z150,Z150⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1912 37),Z2904⟩,⟨⟨Z471,Z4007,Z471,Z471⟩,(R u121 Z1277 121),Z2143,(R u121 Z3137 121)⟩,⟨⟨(R Z665 u69 69),Z4108,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1493 85),(R u107 Z2426 107),Z3462⟩,⟨Z894,Z1724,(R u37 (R u21 Z2710 21) 37),Z3776⟩⟩,⟨⟨⟨Z183,Z3942,Z183,Z183⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨⟨Z499,Z4028,Z499,Z499⟩,Z1338,(R u37 Z2278 37),Z3204⟩,⟨⟨Z720,Z4146,Z720,Z720⟩,(R u96 Z1542 96),Z2565,Z3521⟩,⟨Z945,Z1760,Z2777,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,Z959,Z1771,Z2796⟩,⟨⟨Z190,Z3948,Z190,Z190⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R u57 Z2929 57)⟩,⟨⟨Z507,Z4034,Z507,Z507⟩,Z1363,(R u101 Z2311 101),Z3209⟩,⟨⟨Z735,Z4152,Z735,Z735⟩,Z1553,Z2588,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1003,Z1839,Z2839⟩,⟨⟨(R Z352 u69 69),Z3968,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1180,Z2049,(R u57 Z2955 57)⟩,⟨⟨(R u107 Z551 107),Z4057,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1402,(R u112 Z2366 112),Z3319⟩,⟨Z788,(R u96 Z1589 96),(R Z2646 u123 123),Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3907,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1050 21),(R u101 Z1891 101),Z2881⟩,⟨⟨(R u65 Z440 65),Z3991,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1226 96),(R u121 (R u107 Z2106 107) 121),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩,⟨⟨(R Z615 u108 108),Z4093,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u124 (R u96 Z1439 96) 124),(R u112 Z2411 112),Z3405⟩,⟨(R u112 (R u96 Z823 96) 112),Z1659,(R u124 Z2681 124),Z3712⟩⟩,⟨⟨⟨Z158,Z3928,Z158,Z158⟩,(R u21 Z1081 21),(R u101 Z1935 101),(R Z2911 u128 128)⟩,⟨⟨Z476,Z4014,Z476,Z476⟩,Z1309,(R Z2166 u108 108),Z3158⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,Z1519,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3491⟩,⟨Z901,Z1732,(R u101 (R u85 Z2742 85) 101),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,(R u107 Z1799 107),Z2803⟩,⟨⟨(R Z270 u5 5),Z3954,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1143 21),(R u101 Z1998 101),(R u121 Z2934 121)⟩,⟨⟨Z515,Z4039,Z515,Z515⟩,Z1367,Z2325,Z3233⟩,⟨⟨Z751,Z4158,Z751,Z751⟩,Z1570,Z2594,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1012,Z1843,Z2850⟩,⟨⟨Z378,Z3974,Z378,Z378⟩,Z1194,(R u112 Z2054 112),(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨(R u107 Z558 107),Z4061,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u124 Z1424 124),(R u112 Z2370 112),Z3327⟩,⟨(R u96 Z809 96),(R u96 Z1634 96),Z2651,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3914,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u101 Z1896 101),Z2885⟩,⟨⟨(R u65 Z449 65),Z3995,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1239 57),Z2124,Z3105⟩,⟨⟨Z619,Z4099,Z619,Z619⟩,(R u21 Z1452 21),(R u112 (R u107 Z2415 107) 112),Z3437⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),(R u124 Z2688 124),Z3737⟩⟩,⟨⟨⟨Z175,Z3934,Z175,Z175⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u57 Z2917 57)⟩,⟨⟨Z488,Z4018,Z488,Z488⟩,Z1313,(R u107 Z2214 107),Z3178⟩,⟨⟨Z700,Z4120,Z700,Z700⟩,(R u96 Z1530 96),(R u57 Z2490 57),Z3508⟩,⟨Z930,Z1750,Z2764,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,Z985,(R u107 Z1809 107),Z2812⟩,⟨⟨Z288,Z3959,Z288,Z288⟩,(R u85 Z1157 85),Z2017,(R u121 Z2942 121)⟩,⟨⟨Z524,Z4045,Z524,Z524⟩,Z1384,Z2346,Z3237⟩,⟨⟨Z767,Z4163,Z767,Z767⟩,(R u96 Z1580 96),Z2619,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3898,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,Z1863,Z2856⟩,⟨⟨Z403,Z3979,Z403,Z403⟩,(R Z1206 u32 32),Z2064,(R u121 Z2979 121)⟩,⟨⟨Z586,Z4080,Z586,Z586⟩,Z1428,Z2374,Z3335⟩,⟨(R u96 Z815 96),(R u96 Z1643 96),Z2659,Z3663⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,(R u85 Z1068 85),Z1905,Z2892⟩,⟨⟨Z463,Z4003,Z463,Z463⟩,(R u121 Z1265 121),Z2140,(R u57 Z3118 57)⟩,⟨⟨Z645,Z4103,Z645,Z645⟩,(R u85 Z1482 85),(R u107 Z2420 107),Z3454⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1704 65) 101),(R u124 Z2693 124),Z3763⟩⟩,⟨⟨⟨Z180,Z3939,Z180,Z180⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R u57 Z2921 57)⟩,⟨⟨Z496,Z4023,Z496,Z496⟩,Z1335,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3183⟩,⟨⟨Z716,Z4142,Z716,Z716⟩,(R u96 Z1539 96),Z2541,Z3514⟩,⟨Z941,Z1755,Z2770,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,Z1819,Z2823⟩,⟨⟨Z308,Z3963,Z308,Z308⟩,(R u85 Z1168 85),Z2043,(R u57 Z2951 57)⟩,⟨⟨(R u107 Z545 107),Z4051,(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1392 u123 123),(R u112 Z2358 112),(R (R Z3262 u123 123) u128 128)⟩,⟨Z777,(R u96 Z1585 96),Z2639,Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3902,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1035,(R Z1869 u108 108),Z2863⟩,⟨⟨(R u1 Z421 1),Z3983,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1219 96),(R u121 (R u107 Z2093 107) 121),(R u57 Z3012 57)⟩,⟨⟨Z590,Z4088,Z590,Z590⟩,(R u124 Z1435 124),Z2398,Z3372⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R u96 Z1655 96) u128 128),Z2674,Z3684⟩⟩,⟨⟨⟨Z151,Z3923,Z151,Z151⟩,Z1076,(R u37 Z1915 37),(R Z2906 u128 128)⟩,⟨⟨Z472,Z4008,Z472,Z472⟩,Z1282,Z2148,(R u121 Z3138 121)⟩,⟨⟨(R Z666 u69 69),Z4109,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1500,(R u107 Z2427 107),Z3463⟩,⟨Z896,Z1726,(R u37 (R u21 Z2716 21) 37),Z3778⟩⟩,⟨⟨⟨Z184,Z3943,Z184,Z184⟩,(R u85 Z1112 85),Z1983,(R u57 Z2925 57)⟩,⟨⟨Z500,Z4029,Z500,Z500⟩,Z1339,(R u37 Z2285 37),(R Z3205 u128 128)⟩,⟨⟨Z721,Z4147,Z721,Z721⟩,Z1544,Z2567,Z3524⟩,⟨Z946,Z1761,Z2790,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,Z962,Z1775,Z2797⟩,⟨⟨Z247,Z3949,Z247,Z247⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u121 Z2931 121)⟩,⟨⟨Z510,Z4036,Z510,Z510⟩,Z1364,(R u101 Z2316 101),(R Z3210 u128 128)⟩,⟨⟨Z743,Z4153,Z743,Z743⟩,Z1565,Z2589,Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1006,Z1840,Z2840⟩,⟨⟨Z353,Z3969,Z353,Z353⟩,Z1182,Z2050,(R u57 Z2956 57)⟩,⟨⟨(R u107 Z554 107),Z4058,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1408,(R u112 Z2367 112),Z3321⟩,⟨(R u96 Z806 96),Z1597,Z2647,Z3652⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3910,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),Z2882⟩,⟨⟨(R u65 Z441 65),Z3992,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1228 96),(R u121 Z2109 121),(R (R u124 (R (R Z3101 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R Z616 u108 108),Z4094,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u124 Z1440 124),(R u112 Z2412 112),Z3432⟩,⟨Z830,(R u37 (R u1 Z1666 1) 37),(R u124 Z2682 124),Z3713⟩⟩,⟨⟨⟨Z159,Z3929,Z159,Z159⟩,(R u21 Z1085 21),(R u101 Z1936 101),(R u57 Z2914 57)⟩,⟨⟨Z478,Z4015,Z478,Z478⟩,Z1310,(R Z2167 u108 108),Z3173⟩,⟨⟨Z694,Z4117,Z694,Z694⟩,Z1520,(R (R u112 Z2485 112) u128 128),Z3500⟩,⟨Z903,Z1734,(R u101 (R u85 Z2745 85) 101),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,Z980,(R u107 Z1800 107),Z2804⟩,⟨⟨Z284,Z3955,Z284,Z284⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨⟨Z517,Z4042,Z517,Z517⟩,Z1373,Z2329,Z3234⟩,⟨⟨Z756,Z4159,Z756,Z756⟩,Z1571,Z2615,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1013,Z1844,Z2851⟩,⟨⟨Z379,Z3975,Z379,Z379⟩,Z1195,(R u112 Z2055 112),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z559,Z4063,Z559,Z559⟩,(R u96 Z1425 96),(R u112 Z2371 112),Z3328⟩,⟨(R u112 Z810 112),(R u96 Z1637 96),Z2653,Z3658⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3916,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),(R u101 Z1898 101),Z2888⟩,⟨⟨(R u65 Z450 65),Z3996,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1242 57),Z2135,(R u57 Z3106 57)⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,(R u21 Z1461 21),(R u112 Z2416 112),Z3439⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),(R u124 Z2690 124),Z3742⟩⟩,⟨⟨⟨Z176,Z3935,Z176,Z176⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u57 Z2918 57)⟩,⟨⟨Z489,Z4020,Z489,Z489⟩,Z1314,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3179⟩,⟨⟨Z701,Z4122,Z701,Z701⟩,Z1533,Z2511,Z3509⟩,⟨Z932,Z1751,Z2766,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z986,(R u107 Z1811 107),Z2813⟩,⟨⟨Z291,Z3960,Z291,Z291⟩,(R u85 Z1158 85),Z2023,(R u121 Z2944 121)⟩,⟨⟨Z541,Z4046,Z541,Z541⟩,(R Z1389 u123 123),Z2348,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z772,Z4164,Z772,Z772⟩,(R u96 Z1582 96),Z2626,Z3575⟩⟩,⟨⟨⟨Z88,Z3899,Z88,Z88⟩,Z1025,(R Z1865 u108 108),Z2858⟩,⟨⟨Z404,Z3980,Z404,Z404⟩,(R u96 Z1213 96),(R u57 Z2070 57),(R u121 Z2980 121)⟩,⟨⟨Z587,Z4081,Z587,Z587⟩,(R u124 Z1429 124),Z2375,Z3337⟩,⟨(R u112 Z816 112),(R u96 Z1644 96),Z2660,Z3665⟩⟩,⟨⟨⟨Z148,Z3920,Z148,Z148⟩,(R u85 Z1069 85),(R u37 Z1906 37),Z2897⟩,⟨⟨Z469,Z4004,Z469,Z469⟩,(R u121 Z1268 121),Z2141,(R u57 Z3124 57)⟩,⟨⟨Z651,Z4106,Z651,Z651⟩,(R u85 Z1487 85),(R u107 Z2421 107),Z3456⟩,⟨(R u85 (R u65 Z875 65) 85),Z1712,Z2696,Z3774⟩⟩,⟨⟨⟨Z181,Z3940,Z181,Z181⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R u57 Z2922 57)⟩,⟨⟨Z497,Z4026,Z497,Z497⟩,Z1336,Z2238,Z3193⟩,⟨⟨Z718,Z4143,Z718,Z718⟩,(R u96 Z1540 96),Z2562,Z3515⟩,⟨Z943,Z1756,Z2771,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,Z991,Z1820,Z2824⟩,⟨⟨Z309,Z3964,Z309,Z309⟩,(R u85 Z1169 85),(R u112 Z2045 112),(R u57 Z2952 57)⟩,⟨⟨Z546,Z4052,Z546,Z546⟩,Z1394,(R u112 Z2359 112),Z3266⟩,⟨Z778,(R u96 Z1586 96),(R Z2641 u123 123),Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3904,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1036,(R u37 (R Z1888 u5 5) 37),Z2868⟩,⟨⟨Z429,Z3984,Z429,Z429⟩,(R u96 Z1222 96),(R u121 Z2096 121),(R u57 Z3014 57)⟩,⟨⟨Z591,Z4089,Z591,Z591⟩,(R u124 Z1436 124),Z2402,Z3375⟩,⟨(R u96 Z820 96),(R (R u96 Z1656 96) u128 128),(R u124 Z2675 124),Z3707⟩⟩,⟨⟨⟨Z154,Z3924,Z154,Z154⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R Z2907 u128 128)⟩,⟨⟨Z473,Z4009,Z473,Z473⟩,Z1288,Z2161,(R u121 Z3143 121)⟩,⟨⟨(R Z668 u69 69),Z4110,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1507,(R u112 Z2465 112),Z3465⟩,⟨Z897,Z1727,(R u37 (R u21 Z2719 21) 37),Z3780⟩⟩,⟨⟨⟨Z185,Z3944,Z185,Z185⟩,Z1128,(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,Z1340,Z2299,(R Z3206 u128 128)⟩,⟨⟨Z723,Z4148,Z723,Z723⟩,Z1545,Z2579,Z3525⟩,⟨Z954,Z1762,Z2793,Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
