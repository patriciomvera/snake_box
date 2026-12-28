import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s2743184 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (lf 1351843) (lf 114912455614601) (lf 57731273498697)) (node (node (lf 9961593105864873598982) (lf 15771828248) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11745419407) (lf 123709085556937) (lf 111830139851395718072385586)) (node (node (lf 118207768879251) (lf 16643981347) (lf 118207768879251) (lf 118207768879251)) (lf 8120606745) (lf 123709622509769) (lf 17114816699)) (node (node (lf 8117414157133615939724) (lf 16644595832) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221944865) (lf 140202833862863) (lf 3416479))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (lf 88859811120685952352403462) (lf 1695939) (lf 8121032777)) (node (node (lf 6493974569610265067656) (lf 126454307012636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318457409680) (lf 14698569875) (lf 9224480056518695862450)) (node (node (lf 7896026202252887867526) (lf 12080472116) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 68723570860061) (lf 9150593986187843240136) (lf 9445872513899808129212)) (node (node (lf 8191210140627843072142) (lf 1736804) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1597507) (lf 106389051217826615441096736) (lf 3309863))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (lf 1925293) (lf 14832738445) (lf 7315693645)) (node (node (lf 29139004497941) (lf 123155906297886) (lf 29139004497941) (lf 29139004497941)) (lf 1098977826827436180) (lf 103367511432038939215151174) (lf 8121147447)) (node (node (lf 972865490711134344) (lf 136351656640566) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115557073053) (lf 123709890978005) (lf 9445881518900173848766)) (node (node (lf 53330676293661) (lf 15033262176) (lf 53330676293661) (lf 53330676293661)) (lf 117111747289221) (lf 9445746397715736690848) (lf 3375433))) (node (node (node (lf 84122371432581) (lf 85772107743256) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 14966972559) (lf 1076488969238724782)) (node (node (lf 117110136283269) (lf 13422362659) (lf 117110136283269) (lf 117110136283269)) (lf 9076653868811560468630) (lf 9076798001593970114710) (lf 141303956300009)) (node (node (lf 15944730714125) (lf 13422362691) (lf 15944730714125) (lf 15944730714125)) (lf 140200686117047) (lf 9298167940976811278492) (lf 141304358969537)) (node (node (lf 123705863938201) (lf 16912449643) (lf 123705863938201) (lf 123705863938201)) (lf 7896134315035445444742) (lf 128108608643239) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 128106595131529) (lf 66527500755017)) (node (node (lf 96217938911367) (lf 86871887822876) (lf 96217938911367) (lf 96217938911367)) (lf 8781505959783715618958) (lf 941365585509941392) (lf 2007251)) (node (node (lf 100615582834823) (lf 2080803) (lf 100615582834823) (lf 100615582834823)) (lf 991257) (lf 119311441666201) (lf 68726792364093)) (node (node (lf 105014166282391) (lf 2080963) (lf 105014166282391) (lf 105014166282391)) (lf 141300197744829) (lf 140202699612319) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 819750800901554310) (lf 1925339) (lf 16644907208)) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 117112149942421) (lf 8389566565)) (node (node (lf 88520954929301) (lf 17047126068) (lf 88520954929301) (lf 88520954929301)) (lf 68723570810909) (lf 14967087323) (lf 141304358985951)) (node (node (lf 35736342749213) (lf 16644735096) (lf 35736342749213) (lf 35736342749213)) (lf 811075) (lf 106390194929469984315408416) (lf 3162411))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 5436465223) (lf 68726792429613)) (node (node (lf 99516339626131) (lf 138549069316126) (lf 99516339626131) (lf 99516339626131)) (lf 93696104730988573316399126) (lf 103367511432038939215052822) (lf 17114800375)) (node (node (lf 10404369013426501148690) (lf 13087801408) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905971885) (lf 139103053766813) (lf 70926889590881)) (node (node (lf 53330676293649) (lf 17047486560) (lf 53330676293649) (lf 53330676293649)) (lf 47834058006599) (lf 1053968771877191842) (lf 3490121))) (node (node (node (lf 900799099506311300) (lf 98966247473176) (lf 900799099506311300) (lf 900799099506311300)) (lf 15906218125) (lf 53331750412361) (lf 13577380159482921549872)) (node (node (lf 1237015) (lf 14362001443) (lf 1237015) (lf 1237015)) (lf 8120623157) (lf 53332287348761) (lf 9445854497302812360920)) (node (node (lf 103914386186389) (lf 14362001475) (lf 103914386186389) (lf 103914386186389)) (lf 105015911309471) (lf 53332690034775) (lf 141304224555201)) (node (node (lf 123705863905425) (lf 17047683192) (lf 123705863905425) (lf 123705863905425)) (lf 1646665) (lf 128108608413863) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (lf 810742502000967812) (lf 8560262138234951729288) (lf 7047258185)) (node (node (lf 927837190414786694) (lf 105563585773596) (lf 927837190414786694) (lf 927837190414786694)) (lf 401453) (lf 1728595) (lf 2023635)) (node (node (lf 118209782145171) (lf 12080144436) (lf 118209782145171) (lf 118209782145171)) (lf 16845873339) (lf 123709622493337) (lf 114852675792889672121417788)) (node (node (lf 122606218076311) (lf 13422592072) (lf 122606218076311) (lf 122606218076311)) (lf 141300197728433) (lf 9371954918371161194702) (lf 3522833))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 401445) (lf 100344827939109294114897932) (lf 876643)) (node (node (lf 12013707411) (lf 98966650126366) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 9003002018649834406084) (lf 16712114389)) (node (node (lf 119307817394327) (lf 109963377180726) (lf 119307817394327) (lf 119307817394327)) (lf 106115557187741) (lf 14967070931) (lf 141304358887615)) (node (node (lf 35736342749201) (lf 14362116182) (lf 35736342749201) (lf 35736342749201)) (lf 1859779) (lf 123710025113761) (lf 3408183))) (node (node (node (lf 40133852209157) (lf 109960827043856) (lf 40133852209157) (lf 40133852209157)) (lf 4094042157) (lf 14027448519) (lf 1957999)) (node (node (lf 99516339658901) (lf 12214255651) (lf 99516339658901) (lf 99516339658901)) (lf 135802505322663) (lf 118211661586583) (lf 17114783975)) (node (node (lf 102814874558611) (lf 123158187999296) (lf 102814874558611) (lf 102814874558611)) (lf 9298023808194401632412) (lf 123709890863261) (lf 8658034785)) (node (node (lf 123705863954589) (lf 16912449636) (lf 123705863954589) (lf 123705863954589)) (lf 56630687948871) (lf 107598678058756990325784612) (lf 3342667))) (node (node (node (lf 86321394720901) (lf 13087473688) (lf 86321394720901) (lf 86321394720901)) (lf 3154436111) (lf 6510223437) (lf 958547)) (node (node (lf 47832447000599) (lf 819235) (lf 47832447000599) (lf 47832447000599)) (lf 450585) (lf 66526963769417) (lf 1153058410315186392)) (node (node (lf 121506840682645) (lf 819267) (lf 121506840682645) (lf 121506840682645)) (lf 140200551833775) (lf 53332689936415) (lf 1157564759124213952)) (node (lf 8264866511433774596240) (lf 99135754527527676485877828) (lf 9076870068535266394310) (lf 3391845)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 1695949) (lf 7047258185)) (node (node (lf 97316511015053) (lf 14228357148) (lf 97316511015053) (lf 97316511015053)) (lf 4362477585) (lf 14698586323) (lf 2056371)) (node (node (lf 118209782145159) (lf 117659824472116) (lf 118209782145159) (lf 118209782145159)) (lf 1548349) (lf 136904298930377) (lf 141304224522429)) (node (node (lf 7010483411371519295630) (lf 138551887888456) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1153027620231151792) (lf 9371954918370892693662) (lf 3277083))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (lf 10994736881380318609442) (lf 14832738501) (lf 1925347)) (node (node (lf 7748434236364146507923) (lf 13087522846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 134702859460757) (lf 9003002017000365523092) (lf 16443416757)) (node (node (lf 720660063086346376) (lf 12214632502) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021021) (lf 68725987057755) (lf 9445881521099734106334)) (node (node (lf 35736342732825) (lf 138552827412566) (lf 35736342732825) (lf 35736342732825)) (lf 11953940561512599404548) (lf 141302345474257) (lf 3506497))) (node (node (node (lf 4899151881) (lf 15771762704) (lf 4899151881) (lf 4899151881)) (lf 11879686309) (lf 14966972615) (lf 140203773452495)) (node (node (lf 117110136316053) (lf 548899) (lf 117110136316053) (lf 117110136316053)) (lf 1107989974220161190) (lf 8191327264458147414166) (lf 16577781943)) (node (node (lf 981886983952629915) (lf 15772155968) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691405471) (lf 139103053652125) (lf 141304359002361)) (node (node (lf 106113677910161) (lf 138553901154406) (lf 106113677910161) (lf 106113677910161)) (lf 118210990497927) (lf 108203214782563847118798886) (lf 3473751))) (node (node (node (lf 112710479126669) (lf 123155503644696) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 6510223377) (lf 1007715)) (node (node (lf 47832447049751) (lf 876579) (lf 47832447049751) (lf 47832447049751)) (lf 4362510361) (lf 123709622509781) (lf 8389615675)) (node (node (lf 121508719730829) (lf 1925187) (lf 121508719730829) (lf 121508719730829)) (lf 9371810785588751483038) (lf 123710025195679) (lf 3252619)) (node (lf 303139) (lf 119310502125765) (lf 9076870067985174806694) (lf 3539301))))) (node (node (node (node (node (lf 286727) (lf 3506535) (lf 286727) (lf 286727)) (lf 1368227) (lf 128107668906183) (lf 7047274597)) (node (node (lf 87420906365063) (lf 136349643374616) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 123709085556881) (lf 2023669)) (node (node (lf 87421443301511) (lf 16644333688) (lf 87421443301511) (lf 87421443301511)) (lf 532505) (lf 136904298930391) (lf 9372081034554964132026)) (node (node (lf 8117414157133615890572) (lf 16912449603) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 96718788228421268288176160) (lf 140202833862815) (lf 3449251))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (lf 100617059360903) (lf 1794255) (lf 136904835915977)) (node (node (lf 7674566190327676371080) (lf 10469859356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 8043744303020015894674) (lf 8389599349)) (node (node (lf 7896026205551422750854) (lf 15772057652) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723839311925) (lf 8265118743802991411352) (lf 9335178535360133824700)) (node (node (lf 8191210140077751713934) (lf 15436775526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 565315) (lf 106390194929471084095537184) (lf 3408169))) (node (node (node (lf 11208351879) (lf 9663963152) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 15906480269) (lf 8389501005)) (node (node (lf 86321931657363) (lf 10604019742) (lf 86321931657363) (lf 86321931657363)) (lf 9002857884217955877012) (lf 103366625961301253300994070) (lf 7986798679)) (node (node (lf 972865490711117960) (lf 138550679928886) (lf 972865490711117960) (lf 972865490711117960)) (lf 139101174472877) (lf 123709890977949) (lf 9408965512754617893054)) (node (node (lf 35736342700049) (lf 15772418144) (lf 35736342700049) (lf 35736342700049)) (lf 918844288368394372) (lf 9445746396616225063072) (lf 3408201))) (node (node (node (lf 110510650499205) (lf 86871619387416) (lf 110510650499205) (lf 110510650499205)) (lf 11611185293) (lf 16040714383) (lf 1144045712696787118)) (node (node (lf 6641530511650192507012) (lf 13423108168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362526773) (lf 1777753) (lf 141303956283625)) (node (node (lf 85837127537679366701088780) (lf 13423370312) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106115691307167) (lf 9298154428528259072156) (lf 141304358772929)) (node (node (lf 106113677893777) (lf 16913358972) (lf 106113677893777) (lf 106113677893777)) (lf 8486430125394151096454) (lf 131407277777095) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (lf 6778363941) (lf 128107668971721) (lf 8121032807)) (node (node (lf 113810124955783) (lf 10940022812) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 1008921229322190992) (lf 2007219)) (node (node (lf 118207768879239) (lf 2080931) (lf 118207768879239) (lf 118207768879239)) (lf 12819341499) (lf 136903762043033) (lf 114852675792889672658419804)) (node (node (lf 122606352326807) (lf 14228717640) (lf 122606352326807) (lf 122606352326807)) (lf 106115691323553) (lf 140202699579599) (lf 3293453))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 1035923583015338118) (lf 1053962173398220994) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 17046929436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 121510599237829) (lf 8389566517)) (node (node (lf 84122774184073) (lf 105565330604086) (lf 84122774184073) (lf 84122774184073)) (lf 68723570745373) (lf 14832853203) (lf 141304358985919)) (node (node (lf 53328528793629) (lf 16913170556) (lf 53328528793629) (lf 53328528793629)) (lf 1614019) (lf 141302345490653) (lf 3309867))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 7449731143) (lf 139104127393965)) (node (node (lf 117108525670547) (lf 17046945822) (lf 117108525670547) (lf 117108525670547)) (lf 105015642841255) (lf 103367511432038389123694614) (lf 16712130791)) (node (node (lf 87421711769747) (lf 109964048269376) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971869) (lf 123709890928845) (lf 8658067553)) (node (node (lf 88521357631641) (lf 15435874404) (lf 88521357631641) (lf 88521357631641)) (lf 56630151028807) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 900803497552822404) (lf 100065759117336) (lf 900803497552822404) (lf 900803497552822404)) (lf 1433647) (lf 5436465225) (lf 13577380159482652917808)) (node (node (lf 47830433718291) (lf 14362632278) (lf 47830433718291) (lf 47830433718291)) (lf 532535) (lf 66526426882121) (lf 1153058410315284712)) (node (node (lf 121506572230805) (lf 14362894422) (lf 121506572230805) (lf 121506572230805)) (lf 140200551866551) (lf 53332690034719) (lf 141303956119745)) (node (node (lf 123708011454617) (lf 17047715964) (lf 123708011454617) (lf 123708011454617)) (lf 40136939708425) (lf 127008828350631) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 98967590576290) (lf 8560262142083443769480) (lf 860261)) (node (node (lf 927837191354310790) (lf 10469531676) (lf 927837191354310790) (lf 927837191354310790)) (lf 4362477585) (lf 6107619411) (lf 2023603)) (node (node (lf 100615985488007) (lf 13087703092) (lf 100615985488007) (lf 100615985488007)) (lf 12819325107) (lf 136903762026697) (lf 114852675792886373586534460)) (node (node (lf 105014031999119) (lf 126457259802696) (lf 105014031999119) (lf 105014031999119)) (lf 141300197728417) (lf 8265145767599913156766) (lf 3375385))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 303113) (lf 14027432133) (lf 1007723)) (node (node (lf 14161191059) (lf 100066161770526) (lf 14161191059) (lf 14161191059)) (lf 93091568025196665124454420) (lf 8117540287063797563540) (lf 16712114357)) (node (node (lf 119307280507017) (lf 14228570166) (lf 119307280507017) (lf 119307280507017)) (lf 139101174472891) (lf 14967070875) (lf 141304358756543)) (node (node (lf 53328528793617) (lf 126458199326806) (lf 53328528793617) (lf 53328528793617)) (lf 1613893) (lf 123709890961617) (lf 3178813))) (node (node (node (lf 4899020805) (lf 14228258832) (lf 4899020805) (lf 4899020805)) (lf 7315267629) (lf 14966989007) (lf 7449927759)) (node (node (lf 117108525703317) (lf 12215148598) (lf 117108525703317) (lf 117108525703317)) (lf 135802505322647) (lf 122609976533143) (lf 17114783959)) (node (node (lf 120407060603027) (lf 12885721152) (lf 120407060603027) (lf 120407060603027)) (lf 9298010295745849426076) (lf 139103053717709) (lf 8658034753)) (node (node (lf 88521357598865) (lf 2080868) (lf 88521357598865) (lf 88521357598865)) (lf 56630687883271) (lf 107598678076773038304034852) (lf 3391821))) (node (node (node (lf 95117487743109) (lf 109961363914776) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 6510223433) (lf 1007735)) (node (node (lf 47830836371475) (lf 1335396) (lf 47830836371475) (lf 47830836371475)) (lf 991287) (lf 53332287234073) (lf 1153058410180968664)) (node (node (lf 121506840682637) (lf 1597540) (lf 121506840682637) (lf 121506840682637)) (lf 140200551833759) (lf 12913148743045081579550) (lf 1157564758855778496)) (node (lf 8265006124671624773784) (lf 99135754527523827993837576) (lf 9076870068535266394278) (lf 3424613)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 6912598055) (lf 1679555) (lf 8121032777)) (node (node (lf 97316511015049) (lf 117658213859356) (lf 97316511015049) (lf 97316511015049)) (lf 106114751783057) (lf 14295916691) (lf 1859795)) (node (node (lf 6715326495144419672198) (lf 123157382692916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311931) (lf 123709622395033) (lf 9445872513900345131228)) (node (node (lf 8191075032088930599054) (lf 17047289928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1153027620231151776) (lf 9371950412022486253726) (lf 3391773))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 15906480325) (lf 2056427)) (node (node (lf 1220629) (lf 109961766567966) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 9003002018649834291348) (lf 2023543)) (node (node (lf 7969714099905612644488) (lf 126456051843126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557138605) (lf 68725718605853) (lf 9445881521099734106302)) (node (node (lf 53328528777241) (lf 17047404630) (lf 53328528777241) (lf 53328528777241)) (lf 117111747322053) (lf 141302345474209) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 136349106503696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12685025453) (lf 16040714439) (lf 140203773452463)) (node (node (lf 99516339626117) (lf 1597475) (lf 99516339626117) (lf 99516339626117)) (lf 1107989974220161174) (lf 9076798002144061571222) (lf 16577650871)) (node (node (lf 981886983818403986) (lf 136352327729216) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200686117051) (lf 9298167940976811344076) (lf 141304359002337)) (node (node (lf 123708011454623) (lf 17047535718) (lf 123708011454623) (lf 123708011454623)) (lf 127008023109831) (lf 108203214755541699262988326) (lf 3490135))) (node (node (node (lf 112711552966797) (lf 10201366552) (lf 112711552966797) (lf 112711552966797)) (lf 11879702671) (lf 123709085573321) (lf 1007699)) (node (node (lf 47832446984199) (lf 1925155) (lf 47832446984199) (lf 47832446984199)) (lf 8120705077) (lf 119311441764553) (lf 17114833147)) (node (node (lf 6936696433977169445004) (lf 1597547) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9371806279240076607646) (lf 123710025162959) (lf 3260675)) (node (lf 319523) (lf 128106595147973) (lf 1908841) (lf 3359079))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1466531) (lf 128106595147913) (lf 7047274569)) (node (node (lf 96217938927759) (lf 138548666662936) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 123709085524113) (lf 2056437)) (node (node (lf 100615985504407) (lf 16912449571) (lf 100615985504407) (lf 100615985504407)) (lf 991297) (lf 123709622509721) (lf 2072701)) (node (node (lf 1302559) (lf 16913031292) (lf 1302559) (lf 1302559)) (lf 106115691421873) (lf 140202699612375) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 1925327) (lf 16644907238)) (node (node (lf 7674638247921714299016) (lf 15771861020) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 121510330785989) (lf 8121131109)) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 9150593986187843141784) (lf 9445872510601273245884)) (node (node (lf 1318945) (lf 1736811) (lf 1318945) (lf 1318945)) (lf 581699) (lf 106390194929471084095471648) (lf 3457321))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 8707854109071898083468) (lf 8389500973)) (node (node (lf 99516071190675) (lf 15771877406) (lf 99516071190675) (lf 99516071190675)) (lf 1098981675319459988) (lf 103367511432038939215151126) (lf 7986798647)) (node (node (lf 32437673631771) (lf 17047142454) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472861) (lf 139103053766869) (lf 2105473)) (node (node (lf 53328528744465) (lf 136354475212896) (lf 53328528744465) (lf 53328528744465)) (lf 954875284410613892) (lf 1859683) (lf 3424585))) (node (node (node (lf 110511187370117) (lf 10200834072) (lf 110511187370117) (lf 110511187370117)) (lf 15906218149) (lf 8781650092566125265038) (lf 8657936465)) (node (node (lf 7822122132367603810436) (lf 1736739) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 450613) (lf 53332287348809) (lf 141303956283609)) (node (node (lf 85837127663781805736280084) (lf 1736771) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200686117039) (lf 9298167940976408625308) (lf 141304224751841)) (node (node (lf 123708011454621) (lf 2081003) (lf 123708011454621) (lf 123708011454621)) (lf 8486466154191170060422) (lf 131407277777063) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (lf 6778429477) (lf 128107132035209) (lf 7047274569)) (node (node (lf 113811198828687) (lf 98966515908636) (lf 113811198828687) (lf 113811198828687)) (lf 401455) (lf 1008921229322158224) (lf 2056439)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 12685107379) (lf 123709622493385) (lf 114852675792889672658419772)) (node (node (lf 122608365609119) (lf 117661166649416) (lf 122608365609119) (lf 122608365609119)) (lf 141300197744817) (lf 140202699579551) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (lf 319525) (lf 1679437) (lf 893035)) (node (node (lf 10134659219) (lf 10603487262) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 121510599237781) (lf 7852564533)) (node (node (lf 119307280507029) (lf 12214362166) (lf 119307280507029) (lf 119307280507029)) (lf 95507501207548606221221916) (lf 16846135515) (lf 141304358953199)) (node (node (lf 35736342749209) (lf 2080980) (lf 35736342749209) (lf 35736342749209)) (lf 1630403) (lf 123710025212065) (lf 3326251))) (node (node (node (lf 1122313) (lf 9664225296) (lf 1122313) (lf 1122313)) (lf 1053944579064430754) (lf 5302181903) (lf 138554371817644)) (node (node (lf 117110136283283) (lf 12080021539) (lf 117110136283283) (lf 117110136283283)) (lf 100617327796375) (lf 122610110881991) (lf 16712130775)) (node (node (lf 102815008792731) (lf 14228652096) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 139103322218709) (lf 8658067521)) (node (node (lf 88521357631633) (lf 1925220) (lf 88521357631633) (lf 88521357631633)) (lf 56630687899719) (lf 107598678076773038304280644) (lf 3244363))) (node (node (node (lf 1155085) (lf 105563317338136) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 6510223439) (lf 13577380158383141290032)) (node (node (lf 47830836387863) (lf 15033172003) (lf 47830836387863) (lf 47830836387863)) (lf 4362526745) (lf 48934106505241) (lf 1153058410315284696)) (node (node (lf 121506572230797) (lf 15033172035) (lf 121506572230797) (lf 121506572230797)) (lf 140200551866527) (lf 53332690001999) (lf 1157564759124410592)) (node (lf 123708011454609) (lf 44535120453641) (lf 131407143297191) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (lf 94569074278532) (lf 8560262142083443753096) (lf 66527500738633)) (node (node (lf 82209907429036952849072136) (lf 13087506460) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 532529) (lf 5839151123) (lf 2056419)) (node (node (lf 118208171532423) (lf 109963242962996) (lf 118208171532423) (lf 118208171532423)) (lf 12819325083) (lf 119311307448473) (lf 141304224768221)) (node (node (lf 122606218043535) (lf 15772221512) (lf 122606218043535) (lf 122606218043535)) (lf 141300197630113) (lf 9371954918371161194654) (lf 3473689))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (lf 401417) (lf 14832771277) (lf 1941739)) (node (node (lf 10403111059) (lf 105563719991326) (lf 10403111059) (lf 10403111059)) (lf 103915996995749) (lf 9003002018649834406036) (lf 16980549845)) (node (node (lf 119307817394325) (lf 117659958689846) (lf 119307817394325) (lf 119307817394325)) (lf 103916399665309) (lf 9224371956933029675162) (lf 140204310388927)) (node (node (lf 53330676293663) (lf 15772336214) (lf 53330676293663) (lf 53330676293663)) (lf 55530505183301) (lf 141302345474265) (lf 3375425))) (node (node (node (lf 1677860873) (lf 117657408552976) (lf 1677860873) (lf 1677860873)) (lf 4094009381) (lf 16040730831) (lf 7449927727)) (node (node (lf 99516071190661) (lf 12885426211) (lf 99516071190661) (lf 99516071190661)) (lf 135801968320663) (lf 135804116066455) (lf 17114783927)) (node (node (lf 120407194820755) (lf 126456722931776) (lf 120407194820755) (lf 120407194820755)) (lf 1564735) (lf 121510330736797) (lf 70926620958785)) (node (node (lf 106113677910169) (lf 15772467302) (lf 106113677910169) (lf 106113677910169)) (lf 118211393167559) (lf 1892455) (lf 3359063))) (node (node (node (lf 112709673787525) (lf 14228324376) (lf 112709673787525) (lf 112709673787525)) (lf 7449468943) (lf 53331750363153) (lf 974947)) (node (node (lf 47832446984211) (lf 15435874339) (lf 47832446984211) (lf 47832446984211)) (lf 8120623129) (lf 66526963769369) (lf 2056315)) (node (node (lf 121508719763613) (lf 15435874371) (lf 121508719763613) (lf 121508719763613)) (lf 140200551768223) (lf 123710025195735) (lf 1157563659344150720)) (node (lf 8265006124671624773776) (lf 99135754527527676485877768) (lf 8781695141208057757862) (lf 3457381)))) (node (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (lf 6912663591) (lf 1794253) (lf 991337)) (node (node (lf 114908697059465) (lf 123155772080156) (lf 114908697059465) (lf 114908697059465)) (lf 106114751766673) (lf 14698602707) (lf 1859763)) (node (node (lf 7895918115861830975622) (lf 12080414772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33539064504349) (lf 136904298930329) (lf 9445872513900345131196)) (node (node (lf 8191210140627843104918) (lf 14363033686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1153027620231053472) (lf 1843297) (lf 3522845))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 13758931085) (lf 1941613)) (node (node (lf 15944596496403) (lf 14228373534) (lf 15944596496403) (lf 15944596496403)) (lf 1098981675319574692) (lf 1761367) (lf 8121147495)) (node (node (lf 972865490711134356) (lf 12214689846) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557138589) (lf 68725987057741) (lf 9445881521099733975230)) (node (node (lf 35736342732817) (lf 15033204832) (lf 35736342732817) (lf 35736342732817)) (lf 112713432342661) (lf 9445746397716005191888) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 138548129792016) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 13893165199) (lf 140203773255855)) (node (node (lf 117108525670533) (lf 1335363) (lf 117108525670533) (lf 117108525670533)) (lf 1107986125593821334) (lf 9076770979996205891734) (lf 2039929)) (node (node (lf 981886983952621714) (lf 138551351017536) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691372719) (lf 8265136760400524181660) (lf 141304359002305)) (node (node (lf 88521223381137) (lf 16643981419) (lf 88521223381137) (lf 88521223381137)) (lf 118211393151111) (lf 108203214782563847118569510) (lf 3211615))) (node (node (node (lf 918828891648401540) (lf 126454038577176) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 114912858284177) (lf 1007667)) (node (node (lf 87421443301523) (lf 1335403) (lf 87421443301523) (lf 87421443301523)) (lf 434201) (lf 136903762043093) (lf 16980599003)) (node (node (lf 8117288054694580748428) (lf 1925315) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1581121) (lf 140202833862871) (lf 3326211)) (node (lf 417827) (lf 110514274869385) (lf 7047274597) (lf 3408231))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 1859747) (lf 128107132035269) (lf 860263)) (node (node (lf 113810124972175) (lf 17046896664) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 1008921229322191048) (lf 2007267)) (node (node (lf 118208171548823) (lf 16912769148) (lf 118208171548823) (lf 118208171548823)) (lf 8120705049) (lf 136903762043081) (lf 68727732019261)) (node (node (lf 86441664369572614550798358) (lf 2080835) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691421857) (lf 122610245099679) (lf 3383707))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 1794243) (lf 15638249672)) (node (node (lf 7674638256168252850316) (lf 136349911810076) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 121510330785941) (lf 8121131061)) (node (node (lf 84628054144109948558278664) (lf 138550545711156) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723570810925) (lf 6376104027) (lf 141304358985967)) (node (node (lf 18144022470681) (lf 1925332) (lf 18144022470681) (lf 18144022470681)) (lf 680003) (lf 106390194929471083827036192) (lf 3522857))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 1695823) (lf 68726792429645)) (node (node (lf 117108257235091) (lf 136350046027806) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 103367511405016791359471638) (lf 7986667575)) (node (node (lf 50029859676187) (lf 12885450816) (lf 50029859676187) (lf 50029859676187)) (lf 103915996946589) (lf 121510733455517) (lf 8658067577)) (node (node (lf 53330676293657) (lf 138553498501216) (lf 53330676293657) (lf 53330676293657)) (lf 1630279) (lf 6913040483) (lf 3457353))) (node (node (node (lf 110511187435657) (lf 10939990040) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 1712209) (lf 13577380159482921549904)) (node (node (lf 7822230220957683957892) (lf 1736867) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691421721) (lf 66526963769431) (lf 141303956185305)) (node (node (lf 85837127663781805736230924) (lf 1736899) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200686117023) (lf 1826911) (lf 141304224751809)) (node (node (lf 106113677861009) (lf 138555109113976) (lf 106113677861009) (lf 106113677861009)) (lf 8486466157489704943750) (lf 135805324288167) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 7969930299079227113608) (lf 8121032805)) (node (node (lf 927828394321764486) (lf 100066027552796) (lf 927828394321764486) (lf 927828394321764486)) (lf 4362477615) (lf 1008921229187940496) (lf 2023651)) (node (node (lf 100615985488019) (lf 105565196386356) (lf 100615985488019) (lf 100615985488019)) (lf 12685107355) (lf 136904298930389) (lf 114852675792889672658288700)) (node (node (lf 87421577519247) (lf 123158724870216) (lf 87421577519247) (lf 87421577519247)) (lf 141300197744801) (lf 140202699514015) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (lf 401447) (lf 7315497029) (lf 909419)) (node (node (lf 10403094675) (lf 10940039198) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 121510330671253) (lf 16980582645)) (node (node (lf 88520954929289) (lf 13087719478) (lf 88520954929289) (lf 88520954929289)) (lf 106115557187765) (lf 14832853147) (lf 141304358887647)) (node (node (lf 53328528793625) (lf 123159664394326) (lf 53328528793625) (lf 53328528793625)) (lf 1728707) (lf 123710025179297) (lf 3522869))) (node (node (node (lf 40133852209159) (lf 13087408144) (lf 40133852209159) (lf 40133852209159)) (lf 3288703013) (lf 7449862223) (lf 130307833036972)) (node (node (lf 86321931657349) (lf 12080930868) (lf 86321931657349) (lf 86321931657349)) (lf 105015642742935) (lf 122610110881943) (lf 16712130743)) (node (node (lf 120407194837147) (lf 117660629778496) (lf 120407194837147) (lf 120407194837147)) (lf 7084401006900703232156) (lf 123709890928797) (lf 70926889394241)) (node (node (lf 106113677910173) (lf 16643981412) (lf 106113677910173) (lf 106113677910173)) (lf 47833655336967) (lf 107598678076773038304280612) (lf 3293515))) (node (node (node (lf 9887797121270329483268) (lf 10201096216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 5436448841) (lf 1007733)) (node (node (lf 47830433718279) (lf 15033720928) (lf 47830433718279) (lf 47830433718279)) (lf 8120705079) (lf 66526426882073) (lf 1121531563521933528)) (node (node (lf 103914654638229) (lf 15033983072) (lf 103914654638229) (lf 103914654638229)) (lf 105015642808479) (lf 53332690001951) (lf 1157564759124410560)) (node (lf 7084274890716363292816) (lf 48933703852041) (lf 135805189808295) (lf 3375461)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (lf 98967120789636) (lf 12175328519692063703106) (lf 8121032805)) (node (node (lf 82209907429036952849055752) (lf 109961632350236) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 401425) (lf 14430150867) (lf 2056403)) (node (node (lf 118209782210711) (lf 14228553780) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150620029082) (lf 136903762026649) (lf 141304224768189)) (node (node (lf 122608365592719) (lf 136352864600136) (lf 122608365592719) (lf 122608365592719)) (lf 869299194305052832) (lf 9371954918371161129118) (lf 3522841))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (lf 10920940892388130586632) (lf 14027432077) (lf 1958123)) (node (node (lf 14161207443) (lf 10603749406) (lf 14161207443) (lf 14161207443)) (lf 103915996881045) (lf 9002984002601856041108) (lf 16980549813)) (node (node (lf 119307280490633) (lf 123157516910646) (lf 119307280490633) (lf 119307280490633)) (lf 139100906021045) (lf 1810525) (lf 140203773386943)) (node (node (lf 18143888220177) (lf 136353804124246) (lf 18143888220177) (lf 18143888220177)) (lf 55530236715013) (lf 123709890961569) (lf 3408193))) (node (node (node (lf 4899086345) (lf 123154966773776) (lf 4899086345) (lf 4899086345)) (lf 7315365933) (lf 14027448463) (lf 13503516619794991923246)) (node (node (lf 117108257235077) (lf 12886237248) (lf 117108257235077) (lf 117108257235077)) (lf 855784546461073558) (lf 9076798002144061571270) (lf 16577781975)) (node (node (lf 837756402579759250) (lf 12885778496) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405495) (lf 139103053717661) (lf 8657838145)) (node (node (lf 123705863954585) (lf 136354877866086) (lf 123705863954585) (lf 123705863954585)) (lf 127008023060679) (lf 108203214782563847118798918) (lf 3408215))) (node (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 5436416017) (lf 974931)) (node (node (lf 47830836371463) (lf 15436374118) (lf 47830836371463) (lf 47830836371463)) (lf 532533) (lf 66526426767385) (lf 8389615707)) (node (node (lf 121508719730837) (lf 15436636262) (lf 121508719730837) (lf 121508719730837)) (lf 7084410014100092207262) (lf 140202833862875) (lf 3227907)) (node (lf 1335331) (lf 99135754527527676485861384) (lf 9076843046387410583718) (lf 3506533)))) (node (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (lf 56628540137479) (lf 1925325) (lf 860233)) (node (node (lf 114909770817673) (lf 10469802012) (lf 114909770817673) (lf 114909770817673)) (lf 105564995961004) (lf 14430134419) (lf 1728691)) (node (node (lf 7896026205551489900690) (lf 126455917625396) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 68723570860085) (lf 136903761928345) (lf 9445872513900345000124)) (node (node (lf 8191210140627843104910) (lf 15034122336) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1153027620096835744) (lf 106390194929471084095537232) (lf 3522847))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 15906611405) (lf 8389501029)) (node (node (lf 15944596496389) (lf 117658348077086) (lf 15944596496389) (lf 15944596496389)) (lf 1098981675319574676) (lf 52232775721031) (lf 8121147479)) (node (node (lf 972861642219094152) (lf 15772074038) (lf 972861642219094152) (lf 972861642219094152)) (lf 139101174472885) (lf 68725987057693) (lf 9445881521099197104318)) (node (node (lf 53328528777233) (lf 126458870415456) (lf 53328528777233) (lf 53328528777233)) (lf 117111478853765) (lf 9445746397716005191840) (lf 3342661))) (node (node (node (lf 110511187370119) (lf 17046831120) (lf 110511187370119) (lf 110511187370119)) (lf 15906250925) (lf 16040845519) (lf 1144045712696983726)) (node (node (lf 117110136348821) (lf 1597603) (lf 117110136348821) (lf 117110136348821)) (lf 1107989974220062870) (lf 9076798002144061472918) (lf 113643749955258445950943320)) (node (node (lf 1286173) (lf 17047224384) (lf 1286173) (lf 1286173)) (lf 106115691372703) (lf 9298167940976811344028) (lf 141304358969569)) (node (node (lf 106113677893785) (lf 16644923512) (lf 106113677893785) (lf 106113677893785)) (lf 127008023044231) (lf 128108608643271) (lf 3318163))) (node (node (node (lf 918828892453707908) (lf 10201423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 123709085573265) (lf 811091)) (node (node (lf 100615582834835) (lf 1925283) (lf 100615582834835) (lf 100615582834835)) (lf 991285) (lf 119311441764505) (lf 17114816731)) (node (node (lf 8117414157133615939732) (lf 16643981379) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362575905) (lf 123710025162911) (lf 3350935)) (node (lf 811043) (lf 128107132035271) (lf 66527500755045) (lf 3424615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13024f6c4f11315 0x267a4f7c3cd09ca 0x624f8c99d09ce 0xb7a4f9c05d00c2) (w 0xb1216bc2d70d26 0xd1c15dc2bb0d16 0xb6a16fc0db041e 0x34410849f5854a)) (q (w 0x98c0bd49f7819e 0xd9412649f984c2 0x19400c435b86b6 0x20c43f849fb80be) (w 0x130a4ffc80d13fb 0x1c82261c4c90cee 0x130a264c7250d0a 0xafa390c56f09d2))) (q (q (w 0x162c26b4725867a 0x20ec3ea4a018da6 0x130c502c7c11407 0xf3430683f3140f) (w 0x282e418882e9413 0x283e3858a0d8fc6 0x1a5c39c4a118b46 0xc3c0ae4a138d22)) (q (w 0x10aa50ac17d0306 0x12ca50bc5810aee 0x12d2259c4bb0d12 0x1ad438d84bb8d2e) (w 0x286e37d871a9433 0x1b4c26d4a1d8d6a 0x62510c107143f 0x137a511c0c501aa)))) (q (q (q (w 0xf5426cc4d90d22 0xefc25b44df8af6 0x1a14513c0e1144b 0x282c4064a298d2e) (w 0x28b6333870b1457 0x28be15682ab02b5 0x2872390c0ed0e41 0x221443a886d0eba)) (q (w 0x1d6450d4a31910e 0x249c4948a1b8d5e 0x1adc4f34a33924a 0xd8c1264a358d66) (w 0x7540a0435986b2 0x28de2e385d686c7 0x249448a8513122d 0x252c289894c9473))) (q (q (w 0x147c4c54a3b92b6 0x14544d44a3d8a2e 0x21d251fca3d132e 0x28fc44188730a26) (w 0x1f8c418879a9483 0x245428a89168f37 0x1bec3ae871e9487 0x291e06c84b4948b)) (q (w 0x1a34364871d13d5 0x20c43db4a498dda 0x1d843ac895c8f6f 0x27ac3b3895e9497) (w 0x1a0c3784a4d9496 0x20ac3e546f38de6 0x6661b38198949f 0x2912528c6fb0e3d))))) (q (q (q (q (w 0x1f82529c33f0d6e 0x20643404a559076 0x1d8c2df46818f0e 0x125c2c68a1e8f0f) (w 0x246445889171252 0x27a43ae895a9033 0x1f6252bca4d13ce 0xb5a52cc8011026)) (q (w 0xdcc16d4a5b86e6 0x14544a64a5d8daa 0x29543ea4a5f9296 0x1fa252ac4c10fab) (w 0x169c3dc87e98fd6 0x297449547b98706 0xf5c26e4a6192be 0x6660ea819894c7))) (q (q (w 0x1c72532c3bb0961 0x1ae45234a678df6 0x29a61ec84d8948f 0x20b2535c1df1111) (w 0x36444c4a6d9076 0x1a4c15f4a6f911a 0x245428f892494e3 0x29d61dd84b294e7)) (q (w 0x29de36486cd1375 0x29e64c580d91229 0x29ee35986af124d 0x24ca53ec5670b49) (w 0x26a253fc90d01b2 0x2a0e4928a8181b2 0x26a2542c2650499 0x245a543c6af0d6a)))) (q (q (q (w 0x3644d64a898d6a 0x2a22546c9291517 0x27fc3364a898d6e 0x2a463f085a6951f) (w 0x105c3d587df0f9d 0x1b3437647cf8472 0x2a5636786ec9527 0x2a5e06682a9057d)) (q (w 0x6254cc0cd0031 0xcfc38f4a9b87b2 0xd9c1ce4a9d8d6e 0x1dfc3d64a9f83aa) (w 0x1a2426e47ad8472 0x2a8636683d90dde 0xb6a551c4970969 0xab416d4aa58daa))) (q (q (w 0xd2c35b871e954f 0x28862c68a209553 0x2aae06880d3122d 0x1ad425a4a6f94de) (w 0x10cc2094aad8aae 0x96412644338822 0x240c4c08018955f 0x142428f89b69563)) (q (w 0x265c285898c9567 0x32c2594ab39566 0xafa55ac3bb0aaa 0xdac1264ab78696) (w 0x2aee31f887a9573 0x2af636487590dd5 0x2afe48d81eb121d 0x253254dc3ad1535)))))) (q (q (q (q (q (w 0x253a560c99f03d6 0x2082561c9af03d6 0x20ec3fd4ac59046 0xb72563c7ef1077) (w 0xb72564c6910d3e 0x1eac11c4acb8daa 0x2b3636486ec8f57 0x2b3e29484390855)) (q (w 0x2b4625081530a69 0x50a569c6850e79 0x6256ac1df01a2 0x59a45cc8af1172) (w 0x1b6c16e4ad78a7e 0x80c10288d315b3 0xa9435b8ab695b7 0x42407f8018956f))) (q (q (w 0x2b7e27384c295bb 0x2b864c48add1289 0x2b8e0ef8345073d 0x2a62572c8231065) (w 0x1ac43774a9981c2 0x2ba629686a095cf 0x1dc2575c55514e9 0x6fc2d24aed8e86)) (q (w 0x2bc6406866c95df 0x2b3e25b8acf0969 0x245a38ac7150d41 0x1acc3588af385ee) (w 0xe5a57ac4e30dde 0x26b257bc27f04ee 0x2b9c57cc94d0ec2 0x1b2c2f484e315ea)))) (q (q (q (w 0x1ede3db882e95eb 0x138c2f48af50de5 0x2bee172893295eb 0x33c0a14afd922e) (w 0x2c0631f870c95ff 0x221a581c7591359 0x144c3774b058eb2 0x2c1a584c6b1160f)) (q (w 0x2c1e35885e90d96 0x1f12585c1b510c5 0x2c3e3f28b0d9046 0x2c4e2d38b1187ea) (w 0x20f258ac6fb0e71 0x1c0c3504b1780ae 0x2c6e1a4824c9633 0x2c6a58ec5370971))) (q (q (w 0x283c2cf4b1b866e 0x2c7e34c8742941f 0xab4350872b05b5 0x1e04417870e9643) (w 0x2c96506870e9647 0x83c1604b278b52 0x2cae175886a9653 0x173a596c81b0f99)) (q (w 0xc643864b2f8cf2 0x2a641528679057e 0xbdc11988690b9e 0xa9416042338d52) (w 0x1f1411983f49663 0x1e043c187f1105e 0xa54336880d101e 0x21ec31f86111656))))) (q (q (q (q (w 0x1d84442886d08e6 0x1bac3a288870eb2 0xeb43588b0710e6 0x12c10186cb078e) (w 0x932119caf50bd2 0x174219cc339069a 0x1dfc3be434d841a 0xda4130824c8efb)) (q (w 0xa944fa82c1057e 0x1e0606480188eff 0x1f6a3c1ca031059 0xaac12647db8fd6) (w 0x2bd623985a68fe3 0x21d2583ca0d0b51 0x29542d142338466 0x2cce31f893894ab))) (q (q (w 0x168a59ac4730b51 0x133439c4b37964a 0x2ce637586f30d0a 0x2cee35884fd0dd1) (w 0x2cf636585e90dd5 0x1ac459fc2fd122d 0x1b2c3758b418d66 0x1c041264b438bd2)) (q (w 0x2d0e5a18232968b 0x1e5a3e4c7eb0f91 0x1ac44d647978f0a 0xe741a083588fd7) (w 0x169a5a3c1cf073e 0x1ddc0024b4988f2 0x9dc1cc47778ef2 0x5340ce477984fe)))) (q (q (q (w 0x8943f882da9697 0xa9415e47f18406 0x2d3e3c287a6969b 0x2d46239861f07e9) (w 0x1e143d74b5380b2 0x1ebe58785a88f0b 0x1d0a5aac47307e1 0x19e42e64b5786aa)) (q (w 0x1f363e6841696b3 0x9325adc32f0499 0x1c4a19ac347066a 0x204c40847b78f6e) (w 0x19b45aec7e71023 0x53c29a4b5f8b52 0x1f0a5b0c6ff0b12 0xb415f4b6393fa))) (q (q (w 0x2d9e012806a96cb 0x24325b4c261057d 0x243a176c2f905da 0xbb6176892b05ce) (w 0x21423e3c8130f8d 0x60a5b5c47308f2 0xc0c4954b6d80e2 0x71c0dd889096df)) (q (w 0xafc016878096e3 0x1e061528335169a 0x1cea5b9c1bb0b45 0x2b45904b7586c2) (w 0xafc01680190166 0x2d12590c2a5169a 0x16243a14b458c76 0x80c112878096ef))))))) (q (q (q (q (q (q (w 0x2de617889348f03 0x29325bdc2f116dd 0x1bec39d4b7d8606 0x2e0628989ac96ff) (w 0x1baa5c1c5131339 0x1abc59e4b858d96 0x1c145be8232967b 0x9c00c4b3d967a)) (q (w 0x2e1e178823296fb 0x2dbc5c4c7611289 0x8941198b871686 0x2e1e27e86ee96df) (w 0x2bb25c5c0310031 0x93419783110616 0x144c1f0842508b2 0x1bbc15f826109fa))) (q (q (w 0x8a41528b310dd6 0x1b2c1d68a9916de 0x17a402582030b3a 0x2bb63598b3d0bda) (w 0x2d0c57c83030465 0x2682576caed167b 0xdcc3a14b438c7e 0x2e3602680a896df)) (q (w 0x274a5c7c077014d 0x1f542d34b918c7e 0xab43504b938986 0x52c05c4b958936) (w 0x243c3b08928972f 0x2e6e1b687429733 0x2bb411983031731 0x1b2c375823305fa)))) (q (q (q (w 0x8ce59e86b10bd2 0x2512576ca0516a1 0xbdc4a64b3d85d6 0x2e7635789aa9733) (w 0x1a825cfc0610145 0x5441bc4ba18946 0x2c0c4d541518296 0x2c0c5ce86ea9607)) (q (w 0x2b9a581c5e90d96 0x1b2c5818ae78a2e 0x12d2581c2330bd2 0x147c3774b9d8aae) (w 0x2e960d281429747 0xf825d3c63f0e15 0x2ea622c850b0a3e 0x1c325d5c49709b5))) (q (q (w 0x167a5d6c645064e 0x2b9c4d64baf8faa 0x2ec611985e90d96 0x15cc20b8a4f0fb9) (w 0x1f7614080a08ae7 0x1d0a527c071173d 0x914380822906d6 0x1c045cd4bb38406)) (q (w 0x2ed614080909737 0x25325dbc3291121 0x8cc2f486cb15ce 0x2e625dccbb10ec2) (w 0x8cc2f486cb15ce 0x2b9a5d8cbb10ec2 0x8cc2f48bbb8d96 0x2efe35986ee977b))))) (q (q (q (q (w 0x142c5df8bbd122d 0x2ec411985e90d96 0x2b9c5d88916977b 0x2ec636585e90466) (w 0xd425adc33b16b5 0x2c845d98bc184c2 0x1b2c10187811662 0x17b42f5804b075a)) (q (w 0x24ca2f5c7610d66 0x8a23c0c22505d6 0x288c2ce87710bd6 0x1c143c0837d08b2) (w 0x147c1f084251606 0x12c5de83ad177e 0x8cc57382031762 0x1e065dc86cb0bd2))) (q (q (w 0x8a2581c0b70945 0x1ce44d64b218406 0x142c28f83e108b2 0x2b9c37586f10d0a) (w 0x17a402583ad0d96 0x8ce3c082330bda 0x11641f08519133d 0x2ce434286b10e72)) (q (w 0xeb436586eb0de2 0x8cc2f685e90096 0x1b2c3f586e88de3 0x1e0428789ac8f03) (w 0x17a411986f11392 0x1e0635986ea8de3 0x24a259cc51d177d 0xc0c4438b3905ee)))) (q (q (q (w 0x1b2c4e4876b12be 0x2ce637882330bd2 0x288c5df8ba90bd5 0xbac43c891b126e) (w 0x1b2c101830305ee 0x1d642f4804b075a 0x8cc3b089511386 0x17ae3788b390ebe)) (q (w 0xb6a378c497096d 0x1ac45c34b39820a 0x2ea61408092970f 0xafc056802d0031) (w 0x8941528b5b169a 0x2ec602583ad0406 0x36c5d9c2590429 0xcf415f82bd073e))) (q (q (w 0x76c1bd4bb983ca 0x8ec11f839f0732 0xafc016821504b2 0x2ef6364894486f7) (w 0x1d7c4af4bc38dda 0x2f1e1b08928978b 0x2f2635886b3122d 0x1dac376850f122d)) (q (w 0x1b3c17e890f1797 0x2f3e5dc80e4979b 0xafc5a6802d015a 0x1a825e8c2a516b6) (w 0x10a431c897d1606 0x4408e4b038c76 0x2c0c5e88bd3802a 0xd7437685030a1e)))))) (q (q (q (q (q (w 0xa94367876b06be 0x2f56287894c97a3 0x175a5ebc6cf0dda 0x2f6e2638bd98cfe) (w 0xb645e88bc517ad 0x2d045e682a505ba 0x2d6a5a0c1250d9e 0x2f361ce839b0536)) (q (w 0xe6c1cf829d06b5 0x1bb4287893297bb 0x1dac35989450d92 0x2a4e2818a9297bf) (w 0x1c7434c82590579 0xdec15e4be184be 0x24345ef8b7a86f7 0xbc417e8b4117c7))) (q (q (w 0x2f9636a89e89683 0x51c3e74be785b2 0xd844f44145828a 0xc24178894117d3) (w 0xbc44a082a517ce 0x256c18482fd124a 0x26a25a0c3091682 0x2f4416c4be78d72)) (q (w 0x1ac428786ec97d7 0xde25f7c76b17db 0x2dea5f8c23b047e 0x4725f9c90f1662) (w 0x47a5fac009000e 0x98415f82a9054a 0x2f4c10b82150d66 0x96c150411f97ea)))) (q (q (q (w 0x2fe63b58a9297ef 0x24345bd89350d66 0x2fae5f582dc97f7 0x2a4c48c8bfd854a) (w 0x2b943f94bff8ed6 0x253c5e28a929803 0x1b2c0928bff1807 0x2fee17e82f117f6)) (q (w 0x24a25ffc57b09ad 0x246428184d70afa 0x301636786890d66 0x301e4878bf91231) (w 0x2a4c376850f1339 0x2d32549c6cf0ed6 0x300a5b2c2a516ca 0x300e17e8c051526))) (q (q (w 0xc44d484f90de1 0x9fc16d81111562 0xb0415f8b5b0446 0x1b6c15289df0406) (w 0x12742ba84d6980b 0x301407089a89813 0x127c26e4c0b924a 0x602606c6db0222)) (q (w 0x57421581e50aa2 0x125c24e857b01ca 0x1b6c60684dd09b2 0x60427c89a88303) (w 0x2d6c1268b4d04c6 0x27d413f835f06ae 0x1b6c4c089df0406 0x11c0888ab08303))))) (q (q (q (q (w 0x4946028c0b0302 0x96415d4181924a 0x15f439e41e5873e 0x602602c6db06c2) (w 0x256c49289b717ce 0x2d0418482fd1806 0x2fa61848be88303 0x4940ed8bf50429)) (q (w 0x300e130895b097a 0xe74605c76313d1 0x2d6c13b8c03181f 0x1ae454c82c1057e) (w 0x80c16d80471352 0xa944ad898113be 0x24945f48be51807 0x2d0418482fd12b6))) (q (q (w 0x1544284be98302 0x1d044d6405580b2 0x9dc13f839d0b5e 0x1acc376850f0506) (w 0x128a608c6cf0ed6 0x10a44be86a10166 0x2d345988b5b0c76 0x304e15286b30d9e)) (q (w 0x305619f89e316b5 0x69409380ed1179 0x27d41cf879506be 0x1e9405682591026) (w 0x8dc07282150176 0x2d6c02c8b65057e 0x304c10489a71316 0x304411585e11772)))) (q (q (q (w 0x12f41018219024a 0x138c3c085fb054a 0x1acc37685190a1e 0xafa2f0c6cf0ed6) (w 0x1bb428782a5179e 0x1e56367876b0d66 0x18ec21486391741 0x4c111879516b6)) (q (w 0x143c2f0800f000e 0x49435982a50dda 0x1dac36784bd0406 0x1e5635889168bc3) (w 0x2e8619883410499 0x1cf25dcc7951795 0x1b3c5dc4bcb8b06 0x178617e85e11773))) (q (q (w 0x2f5a530ca611169 0x17844878bc50d66 0xbf45a0818117d2 0x1c3453687fa8303) (w 0x1fee2e3863f0bb2 0x29b62ee8a59098d 0x298607480ed14c1 0x1bb23fdc6a90ff5)) (q (w 0x85415e4b41978a 0x25025e7c23f054e 0xc2417e818117c6 0x2f7c486418185e2) (w 0xc2417e8bd79282 0x17845494be385e2 0x1b3c3598beb0d66 0xf9a549c2a5024a)))))))) (q (q (q (q (q (q (q (w 0x8943a084590afa 0x27d416c80470506 0x93436a876306c2 0x2a4c4ef890313d2) (w 0xc24152833b065e 0x30125f4cbe3075a 0x1dac48c8c070d0a 0x1245e5811c97d7)) (q (w 0xb6416b8699055a 0xd845f584bd0bc2 0x249449486cf0ed6 0xbf40928be317d2) (w 0x625f1c1810612 0xb5c5fa82ad0092 0x12f42f081db05b2 0x1dac1b08beb0736))) (q (q (w 0x249446789290d9e 0xeb418482fd024a 0x2ff20edcbe30302 0x1cea2f0c6b30d9e) (w 0x8ac2f68bb10d0a 0xe6416c804704ee 0x1b543b1836113ea 0x2a4c4ef890313d2)) (q (w 0x60418481db054a 0xc2417e8bd717c6 0x12c16e41db85e2 0x82415d4a938092) (w 0x2b40168ab09763 0x2f5e15282bf169a 0x1fcc2ed822d0b9d 0x20cc41888230ffa)))) (q (q (q (w 0x20be30185c7105e 0x9325f1c67f0bb5 0x47c185826106de 0x253454c8bf3057e) (w 0x1acc4ac88d7024a 0x243c15282dd05b2 0xeb425e8b7b0d9e 0xbf448782a51526)) (q (w 0x2dec184895b0d9e 0x2fa631186ee9533 0x256c3598a9917f5 0x17ac17e890f0612) (w 0x6040ed830912b6 0x140c28c83e49533 0x208c40743e5875a 0x1ffe3ff866917d7))) (q (q (w 0x2a4c54c83e51681 0x2dec36786b3054a 0x6040ed895b121e 0x8aa0c0c2fd0612) (w 0x2b2416d81db84fe 0x1ffc2ec43e58d3e 0x2a6601e81408fff 0xb7416d8a9303b5)) (q (w 0x25320edc10d09ba 0x2f145f9c6ed0d62 0x2fee0c0886d0a3a 0x3540a180250581) (w 0x2fec364895e97fb 0x301e287887497f7 0x30463b586f30a3a 0x1bb2609c6b110e9))))) (q (q (q (q (w 0x305e6098c07980e 0x1b244434c198ed6 0x1fca60ccc191837 0x30042e747f39046) (w 0x85454682c09047 0x242c5fe837b0676 0x14743b582e51252 0x1a0c0c08c1903d6)) (q (w 0x251436786c90d26 0x20021bdc6cf0d92 0x98410a48019026 0x2fea60ec2c1057e) (w 0x43456d437b86f6 0x189a0edc1db183f 0x4241154c2187d2 0xb6416d820304ee))) (q (q (w 0x103c26983e69847 0x106420d83bd000e 0x2b40bb856301ce 0x170c0a081430a52) (w 0x5de24280670b82 0x24a21dec06515fd 0x1cec57fc94505ca 0x308c0bb82a104fa)) (q (w 0x7ac1ce839b04b6 0x1ac4357868b0d0a 0x14743b586ed0d66 0x30961b089ac82ef) (w 0x5dc48b82e51266 0x1bb435886b30c4e 0x304460c851d06f6 0x5de5fd876b0302)))) (q (q (q (w 0x1bb435986b115f9 0xdee365851d0ed6 0xd8439d85e505b1 0x1a2c1bd87eb15fb) (w 0x147437986ed0d0a 0xb721bdc6cb0ed6 0xb722f4c4dd0bd2 0x1a23f5c21901d2)) (q (w 0x4f416e803d0046 0x1b2c5f94bfb8282 0x204c3fa4bf38a3a 0x504011813c8feb) (w 0x306629b84b29823 0x5dc1bd8bc517e5 0xafc1858bc086f7 0x3144f94bc18582))) (q (q (w 0x2fce0f48141027a 0xfdc3368beb0f89 0xe723e2c05708ee 0x2d6c1ac8c2784ee) (w 0xa741ac4c298676 0xa22615c39b073e 0x30a41ac829b010a 0x30a6615833b16b6)) (q (w 0xd6c5ad829d073d 0x30b60f68bcd06ca 0x16dc327825f073d 0x16de38e871f087e) (w 0x304c3b586cb180d 0x30be11282d89827 0x5dc1bd8c1310d9 0x2b9441041778302)))))) (q (q (q (q (q (w 0xe72572c6df0e1e 0xa0c13b87410b5e 0xd7436a876305b2 0x30c65f184c69827) (w 0x2d6c1528c13110d 0xbcc43588671102 0x30ce44182ff10d2 0x130c61aca031039)) (q (w 0x30de27583cd0dbe 0x12d425980b71715 0x2e2e1e385da816f 0x4740568acf10e9) (w 0x1a5c2c085830afa 0x88c39d87410d0a 0x1d8c4fa82d90506 0xd7461988870daa))) (q (q (w 0x2204438886716b6 0x21a4179886b054a 0x221a567c88305fe 0x1312619c7790ec6) (w 0x221a61ac6df186a 0x30cc16c8c398daa 0xbcc43582a506ba 0x932619c2ff10d2)) (q (w 0x53418b4c3b86ae 0x30fe1d9840e987b 0x310636a836105b1 0xbcc43582a5110e) (w 0x2eaa621c2ff10d2 0xd844434c4589f2 0x311e44182f310d6 0x312601180250575)))) (q (q (q (w 0x21d2602c7631809 0x220c17f88690d72 0x1b6405689f49897 0x27d2626c22b0032) (w 0xb462680471872 0x311c6258b4d057e 0xa945678c331886 0xbfc179886910d6)) (q (w 0x219c438886d1106 0x8520c0c1770302 0x2d3415f825901aa 0xbcc4994acf854a) (w 0x50428889e91867 0x2b3c1148047007a 0x2bdc1cb839b0ec6 0x88c5ad4acf83d6))) (q (q (w 0x259c4d389331446 0x1d8c4f482f301b2 0x30e64d38b5a95ef 0x7ac57b839d04ee) (w 0x2c6257bcacf01b2 0x2c661d783b1084e 0x182e310860b1325 0x2b745fe85111359)) (q (w 0xa940f582471632 0x14445fe4c4385aa 0x2d6c4be8b0315ba 0x7ac16a810d1886) (w 0x310e152832f067e 0x1d1436f86a31355 0x91c4098bcd104a 0x8dc034822b0f4a))))) (q (q (q (q (w 0x9435d86d90c16 0x138c288851b009a 0x7ac09e813913ea 0x1cea28dc2090432) (w 0x9dc5ad8b450c6e 0xb546218763073a 0x146a305c33b03d6 0xb043058139007a)) (q (w 0x146e19f81eb054a 0x1a7c1548b7d096d 0x1e963b189448c17 0x24fc5ad8277073a) (w 0x146e0f582f30a36 0x277c5ad8277181d 0x7ac5678af70a36 0xa9401e82288a37))) (q (q (w 0x2a04409c2bf0272 0x9fc4ef8b5b03d6 0xb3c02382289503 0x29fc409422984fe) (w 0x7ac158893f16b6 0x278a567c22904fe 0x93431d86350e3a 0x30545a6839f04b2)) (q (w 0xf4282814095ef 0x25f43508a230946 0x93431d84290c72 0xe7c06280d904b2) (w 0xa940f58813169a 0x128c4f28b5a8947 0xe2454588128947 0xd841ab82d10946)))) (q (q (q (w 0x8a454082f3159e 0xb460f5851b04fe 0xbcc49982a51881 0x1444251c9a9135a) (w 0xbcc49f451b85a2 0x2aba540c9df1027 0xfc2fb4a8b84f2 0x2b3e28889a8955f)) (q (w 0xcec1cf82590589 0xb141538a8a96fb 0x24ca162c39f057e 0x1da457b4c0f8a22) (w 0x2bde1ae83570e0a 0x7ac09e80d90945 0xb4c4be8b188947 0xd5c57b84a315ba))) (q (q (w 0x7ac1528bfd1882 0x128e06c84b685a7 0x2ff41698ae105ad 0xbcc0f582a51882) (w 0x1c2c515866c85a7 0xdf40bb89e89457 0x184c4e74b198ec6 0xac453f81429887)) (q (w 0x2ff410a4c4783d6 0x182e3058c4b8582 0x2c64626c2f31289 0x2a0c0a14b198ec6) (w 0xaea627c1eb0562 0x2b3c6274bb39766 0xb02627c37d02ee 0xe72628c6870d3a))))))) (q (q (q (q (q (q (w 0x15f41ad874104fa 0x125c2514c538da6 0x314c4f44c558d72 0x314e5ad833b03d6) (w 0x67c39f852d02b5 0x9ec4f485830b7e 0x48c1ac839d04fa 0xec0f5800918a6)) (q (w 0x2d6c19d832f067a 0x314e13e873a8b07 0x1a144f4835b073a 0x85415482c10d06) (w 0xcec5ad85830032 0xec095898103d6 0xe7c6248bb28b07 0x160e09581eb0b06))) (q (q (w 0x12221c44300fd 0x2a042c1477d8efa 0x313c1be81771632 0x2ece2ba84d88b07) (w 0x160c627ca830279 0xdf40bb81eb0562 0x160e1be8177159e 0x182a62bc05707ed)) (q (w 0x1ae409e8b7d0076 0x7ac158893314fe 0x303c305cc47125e 0x160e58c858305e6) (w 0x2c661ae8c2705b1 0x31245fe8b5b0d06 0xa9409e814315ba 0xf462089e896fb)))) (q (q (q (w 0x3545118add0282 0x311e4c082a503d6 0x7ac6238c0b16f9 0x5dc567898113be) (w 0xb4a623c58306fa 0xdf40bb868305aa 0xd5c5454c598b06 0x2d6c1cd839f0576)) (q (w 0x7ac09e8c591632 0xb4a62cc583054a 0x160c1be817705a2 0xb4e1638ae085a3) (w 0x13742b1859b0b7d 0x10841d6841b084e 0xb4c0a08bfb13f6 0xd7c1ab824d053a))) (q (q (w 0x3141cd839f06c2 0x31645ad80d101aa 0x2c6435c86890e0a 0xa9462382d10d06) (w 0x2dd22b1c1eb0b06 0x158a2cdc6850d06 0x311c16886b9134e 0xf44b38a228ac7)) (q (w 0x354169814105ba 0x1d8c4d649fb854a 0xb4435c856316eb 0x30941cd4563988e) (w 0xa9458c89a716b6 0x144428d8b750d06 0xdf40bb81eb0ac6 0x2bdc1cd45638b06))))) (q (q (q (q (w 0x279c51a8769067e 0x50401e82dc95ef 0x2df406a8a2315ba 0x1a0c35b898513c6) (w 0x158c57b82a505a2 0x7ac1be81770b06 0x2bde11382dc85a3 0x30541cd836113d5)) (q (w 0x146c34186b71632 0x160c2b182a505a2 0x5de0f5837d02ee 0x5dc3b4876313d5) (w 0x27cc0a141778ac6 0x2fcc08480ff1446 0xe741ae8b5a85a3 0x1474567451b873e))) (q (q (w 0x160e1b089e48ac7 0x7ac567c39d0a36 0x2fce14b885e96fb 0x4f40a182d300c2) (w 0x27ee34186b913f6 0x3144c489f317e5 0x2ff4169813d0282 0x1d8c15281eb13f6)) (q (w 0xb4e0bb828b16fa 0x2b3a4fdc0250429 0x5dc145851116ea 0x277a169c2d303d6) (w 0x2f9a567c35b159a 0x1a4c6254b758d66 0xcec5ba89e90dda 0x5dc0f5828b073e)))) (q (q (q (w 0xcec1ce8b75159e 0x5dc14581eb073e 0x1bb436489ac959f 0x2b3c06c82b91352) (w 0x5dc14581eb073e 0xae61e685dc82ef 0x5de0bb876b1815 0x5da2eec0850341)) (q (w 0x1e9430541778ac6 0xb4c0bb82f3181e 0xb4e185837882ef 0x4fa2b1c3711571) (w 0xd42305c2bb13f6 0x2f9c16047a5848a 0x1eec3d382370412 0x15c23b866b102e))) (q (q (w 0x179450b8433132e 0x1cec39e85ed0ca2 0x277c12283110456 0x2ca22f6c2191302) (w 0x17b43d3c35117ce 0x1d3438282a505b2 0x1e9a2f6c6d512b6 0x27a23d3c7050616)) (q (w 0x273c30987a70bda 0x2f9c5eb45ed854a 0x4bc0848add0bda 0x7a442d89810252) (w 0x2a0c16045ed83c2 0xc2c1a8826117ce 0xac44f486d513ea 0x1e9e0f08705054a)))))) (q (q (q (q (q (w 0x1e9c5f38a83057d 0x250415282b10bda 0x17b60bb895b05d6 0x260456e8be717f9) (w 0x17b41588c4f054a 0x5dc4ad82eb1282 0x1e9e14182d88bdb 0x1b5437d83710e76)) (q (w 0x27d413f82dc902f 0x205c4f449fb854a 0x277c1a48337049a 0x256c1758941054a) (w 0x2ae62f689e702ee 0x27d438e836b1509 0x27a436a86fb102e 0x2ae415f82bd0252))) (q (q (w 0xbac4a082a513be 0x28d44f3817712b6 0x2b7462741298bda 0x17b451a812917fa) (w 0x250415289810562 0x4a60bb895b05d6 0xa4c42d81e905a1 0x260417589410252)) (q (w 0x2532094c17712b6 0xb4618282938d72 0x16c42d68445142d 0xdac188873d0c9a) (w 0x9322d6c6d506a2 0xc42d68337102e 0xb441608b290052 0x24ac15289591292)))) (q (q (q (w 0xafa168c30505e6 0x24ac15282d10526 0x1762168c30505e6 0x1b6461745ad8b8e) (w 0x784168895e8b63 0x25240848a2315ba 0xc140bb82f31256 0xa4c5fe42d18252)) (q (w 0xa944a48add05a2 0x4a418282f31256 0x1b644fa42d182ee 0x27d44fd82d28bdb) (w 0x28d65b482c085a7 0x28d4542c0d91299 0x1b544fa8563054a 0x2fac4104ab992b2))) (q (q (w 0x2b3e2be8a1e9043 0x24ac4af82931571 0x5dc094830505e6 0x1c091412985a2) (w 0x2cf44af42d18012 0x1bb436786c902ee 0x2da094c1290d66 0x1ae45fe82c10b76)) (q (w 0xb4c5f8860a9573 0x182e4fa813d03ae 0xb042dd80b71299 0x4245118add17fa) (w 0x212a05bc2a51292 0xa4c05b4b29852e 0x2da618c8bb0816f 0x158c54282931469))))) (q (q (q (q (w 0x257c36a80b713ea 0x2ae205bc2a512b2 0x2b744d482939446 0x288e4c082a50212) (w 0x27d42b18be71469 0x277c15289e90daa 0xc141588a231506 0x2de0948177016e)) (q (w 0x262457082931359 0x1d7c15282c70212 0x182a149c0b70252 0x5dc1588293151a) (w 0x2dc36781290ebe 0x256c179892a816f 0xc1417589408527 0x2f14149c2930c17))) (q (q (w 0x2cf40948177016e 0x4a405b82930ebe 0x9dc16b40b782ee 0x288e23b866c8253) (w 0x176a542c56313e9 0x2b861e68ab98b8e 0x5dc05b85111299 0x1d45d48b9e82ef)) (q (w 0xb6439e8a170b02 0x96414f40758daa 0x27ec3bf82d296eb 0x2a123bfc2a5057e) (w 0x1b0c5704a858daa 0x5dc18289a895c3 0x2de05b851d0a22 0x30b40bbc2971079)))) (q (q (q (w 0x2df644088870ec6 0x2ec61b086d513e9 0xd846098b5b0731 0x21b25e2c2a50ec6) (w 0x2dc0c0830916fa 0x1b3c3598b4096fb 0x2c6a5a0cb7d12b6 0x1cea5f3c2a5102e)) (q (w 0x2f545a04beb968a 0x300a5a0cb7d12b6 0x2a5216ac35d05aa 0x2fee3598bd58ed6) (w 0x26da601c29710a5 0xa0c16a87410afa 0x1b54620839916b6 0x277c4f4876306c2))) (q (q (w 0x2fca16ac2a51106 0xe7458181ed178a 0x2fec281850f17a2 0xb54359876b0d9e) (w 0x2dc0c0828b1682 0x28216ac2a516fa 0x27a2581c03d0086 0x7b46014bc59762)) (q (w 0x27ec2878c39073e 0x2f143b586cf17f6 0x60414582d51682 0x21b20c0cb7d016e) (w 0xbc44a042d596f6 0x1dac6034b419106 0x2f7a5e2cc1b0d66 0xb545a08bc505e2))))))))) (q (q (q (q (q (q (q (q (w 0x60605b8b7d0302 0x301a16ac04705b1 0xc1444186cf0d66 0xc0c05b82eb10d6) (w 0x1d7c4434b7d8302 0x2dc182888316fa 0x307a05bc1810606 0x31044854181858e)) (q (w 0x2f16101820516fb 0x1acc16080d911cd 0x2f1446982f31206 0x2dc46b8201040a) (w 0x240c2f088d297a3 0x2f44433830905e2 0x178605b820311ae 0x1bb4068876506a1))) (q (q (w 0x147436782bd0582 0x240c43388d30d66 0xdf4182830305d6 0x81410082490bc2) (w 0x24a205bc0b7047a 0x9f45a2423d8daa 0x12dc34f8b188bc3 0x50c4f980270542)) (q (w 0x27ce07f8add01ae 0xb5c063803d0031 0x27cc09e81411822 0x24a41b0839d04b6) (w 0x27ce48b85111226 0x27cc5e8c7631251 0xc142ce8abf121e 0xbfc11e82ff016e)))) (q (q (q (w 0xccc126423d816e 0x120c03a49f38686 0x11c12d8add0542 0x2c641ce82db142e) (w 0xd845e5873d1882 0x1a2c34286830ec6 0x2afc487823d1252 0x248c48983050b3a)) (q (w 0xe6a03ac0b705fe 0x167455f890f178e 0x1d405b82ff060a 0xbfc182890f17a2) (w 0x9141a94075816e 0x9f45bf423d8476 0x1a6439d4a1793e6 0xe7458c827d157f))) (q (q (w 0x2fdc1ce4bc786c2 0x2f1e1b08bc70736 0x50c03089e90ec6 0x2b744d4851101ae) (w 0xbdc4ad81eb1302 0x260603a80b7124a 0x4a61ae81290739 0x27cc12d82ab06a5)) (q (w 0xe6c1ce82db1742 0x277c09489e906c2 0x249417b895b03d6 0x302c4c08075016e) (w 0x2dc49282f712b6 0x28141fa435380ea 0x2b7601384b69303 0x1a4434180d70286))))) (q (q (q (q (w 0x2f461e684c09797 0x1d603a8be506a5 0x1d3431f87b70705 0x1ac405b891686a7) (w 0x2e643dbc6cf0dda 0x1b3c37686b103d6 0xdea5efc0750a3a 0x1d7c49482f71652)) (q (w 0x2dc0f481eb17be 0x14743db4bdf80ea 0x1bb43588b9900ea 0x1ede03a851d0d9e) (w 0xe723cfc7bb0f3d 0xdf41bd828b184a 0x147437686b10f6e 0xdee5ef80750d9e))) (q (q (w 0x24a23dbc1050279 0x1d41bd875f016e 0x2f9617b895e97bf 0xdec3b5875f17be) (w 0xbcc486407580ea 0xb944a0437b924a 0xdec5fbc2ff17bf 0x1bb4364892886f7)) (q (w 0x1dac28e89170d62 0xdec48682eb121e 0x1ce25fdc0b700ea 0x1ac45e14c078bc6) (w 0x24ac3b5851d1266 0x1d405b837b05ee 0x249203acbfb05ca 0x220a5e1c8690612)))) (q (q (q (w 0x302e17f8bfb85fa 0x2ee44864bc39786 0x21a418182f1121e 0x2ee605b80751786) (w 0x21ac3b586cf182d 0xbdc17e82e510da 0x2dc03a8bc31772 0x235c5be88d280eb)) (q (w 0x80c46782f705ca 0x1d605b8075040a 0x266205bc6bf13d1 0xc944474b7d8c42) (w 0x2cb43de4bb99286 0x41452e4b2d882e 0xdb439e4c0f854a 0x1c72609cb45049a))) (q (q (w 0xafc16286990c6a 0x1d02162c33f0736 0x48a39fc73f0d1a 0x8523a0c2a50552) (w 0x2ea260bc02904c6 0x10c5da4ba98086 0x8a61018228976b 0xaba60bc201182d)) (q (w 0x18ec38142af840a 0xf9e1d683e68e07 0x197a330c6370cc1 0xeb41f1465f8c6e) (w 0x17261d885c887c7 0xf121f0c3ad07c1 0xeac1e143c58756 0x137e28084de8787)))))) (q (q (q (q (q (w 0x198a115c2030455 0x18d432746638c6e 0x193631a864c8c9f 0x84210ac2010429) (w 0x80410b42118402 0x84e1008212842f 0x27d260dc6b31699 0x1b3459d4c1f8d9e)) (q (w 0x2cc63598b309677 0x2e1a616c6cf0f01 0x13fc62a4b878d9a 0x2a2e1008a8a9873) (w 0x882392c0d10e49 0x8044fb422183f6 0xee61d183b893ef 0x2ce232bc62f0cad))) (q (q (w 0x7745274b398d9e 0x128e35c84a2949f 0x27ba570c60115c1 0x141c55049ef8d86) (w 0x2d4e2798b529543 0x1fc25f0c34917c1 0x3c453047f18db2 0x2f3e1248bce94c3)) (q (w 0xf92615c1d91855 0x1b0c53643e58d22 0x30de3618c3694db 0xd4a3e2c2970f89) (w 0xe4450b43538d52 0x2bf636a8afc942f 0x1fea614c1d91851 0xb1c0ed47fb8bfa)))) (q (q (q (w 0x16de3b485b683b7 0x8e2002c77b0009 0x1f2c20b42398f52 0x105e3e884168ef7) (w 0x10c641887d30861 0x1e423cec7bb0f39 0x20a411c47918f76 0x1dee415877a8473)) (q (w 0x123d4c81b0f79 0x1f7c3c54005900e 0x1e3e3ef878e8f17 0x623ddc97d0031) (w 0xebc00c44218842 0xeae1d58018875f 0x623dec8db0031 0xe8400c47cb92f6))) (q (q (w 0xeb61d680188743 0x621d8c3b10031 0x109c00c441b8836 0x1f464b98018884f) (w 0x623e9c9630031 0x252400c47df92ce 0x206e4c28018900f 0x62414c9890031)) (q (w 0x24bc00c482b92d6 0x236e4bb80189063 0x62438c8710031 0x244c00c492f92de) (w 0x213e42780189227 0x10aa00cc8950031 0x237c2154017802e 0x36006842a912b))))) (q (q (q (q (w 0x2252009c0130855 0x23fc3dd442b91fe 0x172610385c88f77 0x1f2a3dec1f70f79) (w 0x23741d047cb91fa 0xec610383b08743 0x1f4244ac6b316c9 0x238c3e947d191e6)) (q (w 0x1f7e47387de8fa7 0x206a403c8d7100d 0x242c414481b920e 0x20ae475882a9053) (w 0x236a418c8d31061 0x219c43848db91ee 0x237e477892e90e3 0x213a489c8cf1225))) (q (q (w 0x222c00c4845908a 0x213e35b8be08033 0x30da3f8c7f105ad 0x187c3e246098c12) (w 0x24be1c28a168f8b 0x201a0edc6db03b5 0x174a4a4c10901fe 0xefc1d74963841a)) (q (w 0x153425a84b30936 0x9410a49678d6a 0x2ac24b5c2c1146a 0x277c0068013002e) (w 0x42407f83aa92df 0x42407f8ab092e7 0x25ee3548b0092ef 0x193c4bec2670e3d)))) (q (q (q (w 0x12cc21d8697130b 0x262650c86b5096a 0xd4415f4a178a9a 0x1a643808a351433) (w 0x2c062b18aa48e03 0x288e14c863f1445 0x2d9617782fb1219 0x2f8648a83cd123d)) (q (w 0x2c5439e828506ed 0xf3c3bb4c378df6 0x311e26284c3092a 0x4244b983ad0821) (w 0x183c48e4c4b81fe 0x315630789d2989f 0x2232380c6850e01 0x1c6a62cc323064a))) (q (q (w 0x126c1d54985930a 0x247262dc4b3148e 0x261262ec6a50d4e 0x247262fc4b10876) (w 0x244a630c9150c2a 0x19b2631c10901fe 0x186c23b86df1042 0x178612d85e088ef)) (q (w 0x27cc49783650739 0xa6c14e8c3a9043 0xe6a497c39f0736 0x13cc59a48219042) (w 0x30ee3ab81c7166b 0xa9c632c02d0579 0x9e41268bcf979e 0xb141cf839b109e))))))) (q (q (q (q (q (q (w 0xaec60b8182858b 0x173c33c870a909f 0x319e35489fd1416 0xfda634c47307ed) (w 0x99432747af8f5e 0xaf4636c43f18d7 0x1a34349871d0e3e 0x1ac427e86ec98df)) (q (w 0x1bec39e4c718d9a 0xcfc35b82c498e7 0xb41328214858b 0x1c7c34c82bd057e) (w 0x2f3c15f4c758992 0xa6c1264bcf854e 0x11c420b4c77853a 0x8742d64c7988da))) (q (q (w 0x30f61538c3c98f7 0x31f632885670e71 0x31fe316862f0cd1 0x240c4ef8c7710b5) (w 0x320e1af82da9903 0x1b6c1528c85822e 0x310e30e8c42990f 0x22ca644c6d318e5)) (q (w 0x232a645c94506ce 0x322e645835f06c2 0x29a646c58512dd 0x20c0d04c8f810e) (w 0x96410a4c919562 0x325601883c29927 0x1c7a64bc21d0bb5 0xf545004c99887e)))) (q (q (q (w 0x10fc2a2896e9937 0x327637d8a670e3e 0x12d264fc55314c9 0x5c4034ca181c2) (w 0x31ca651c00d0026 0x173c4784ca58eba 0x29a2653c1f903fe 0x18fc2e64115822a)) (q (w 0xea44b8898314d3 0x1c344f04ca98746 0xcb2319c62d0c66 0xd843a1432d8f66) (w 0x10f401583c28f67 0x1ae406f81830972 0x37c27d84b493c3 0x32b637c870e9957))) (q (q (w 0x1b4c3a14caf8642 0x289e35c8a269963 0x19cc32a821b0ffd 0x1d74533421b8cf2) (w 0x1b5c1eb84d69967 0x32de15282be996b 0x173a65cc37318e5 0x44440d46318c62)) (q (w 0x9443894cbb8232 0x32fe18d8cac997b 0x32da660c7f51049 0x1732661c6b7067e) (w 0xcfc5334cc58b8e 0xcfc5a64cc78d6e 0xd841cc4cc98d6e 0xb0c34c871e9997))))) (q (q (q (q (w 0x1ae44d54ccd8d6e 0x2ae635e8ab8999f 0x18c2668c05907e9 0x94438646318c5a) (w 0x125c65542518c92 0x2d643864cab8d72 0x334e23483f496b3 0x94266ac0310755)) (q (w 0x1f42128c649165e 0x192600680170026 0x1cf265ec2531979 0x1adc6674cd78eea) (w 0x336636d89f4999f 0x305266dc0e11035 0x335260ac33f120e 0x25646514cd58402))) (q (q (w 0x1d543a4895c9947 0x12dc21c85608eab 0x337e00b83ac99bb 0x5c00680131055) (w 0x2c3c1fb4ce1936a 0x1d0a672c5a719c7 0x33460e4ce78d2a 0x307651386b90552)) (q (w 0x1b6c1ec811909b9 0x2c4658885a899d3 0x32da63dc6c518f5 0x33ae35c833d01be) (w 0x32d2676cc010b99 0x2f3a65ac4fb092e 0x10e41e14cef8622 0x334678c4b5096e)))) (q (q (q (w 0x4641154cf38012 0x2d3444a821499eb 0x12408d4cf78d66 0x2fc467b4cf989ae) (w 0xf0a169cc1f05a6 0x12d425b8439001a 0x125c27e84b499f7 0x33fe3ac8a6699fb)) (q (w 0x19b2680c0e11661 0x11442434d038c7e 0x64c0c480a29a0b 0x2f341428b5a8313) (w 0x64e0ec8c2b1852 0x2792614c53f0b45 0xaf2683c63b0e72 0x341a684c2050402))) (q (q (w 0x1a641604d078c6e 0x34360b880e49a17 0x167a687c3df09b9 0x38400c4ce399c6) (w 0xcf415d4d1181be 0x34564fe85cc9a27 0x269c45e819310a5 0xcf46844d1791ce)) (q (w 0xf6466f4d199116 0x3341d64cdf87aa 0x19b45ae85a49a37 0x347e24b8a269a3b) (w 0x1362690c6f70e15 0xf142084d2387ae 0x3346884d258866 0x17c41418b209a23)))))) (q (q (q (q (q (w 0x18e42e44d278bee 0xec439486a08b93 0x12da694cc0d09ae 0x2b6c1f24d2b819a) (w 0xafa268c2c709a2 0x34ac1d64adb98ca 0x347c24b83d907f6 0x1d5c3a5895c98cb)) (q (w 0x34be14286609a5b 0x103a698cc9919fd 0x33e450f4d338076 0xf6408c84d899f3) (w 0x34de24f83ae9a6b 0xebc01e83c5081d 0x208e41187129a73 0x33da69dc0790305))) (q (q (w 0xdbc6174d3d97ce 0x37c19a82be985f 0x1c741328c1a9a7f 0x1d6437d8be71a7a) (w 0x11543314d3d8d66 0x350e1bb87429a83 0x125c27d8c6509ad 0xed432385cc98cb)) (q (w 0xfc44b046478d52 0x29a6a2c3a50746 0x135a6a3c0a90042 0x19ec5724d498b0a) (w 0x2b1436f46778cee 0x168c59b87e50ce6 0x17c42f585f295cb 0x116c1f145eb8d92)))) (q (q (q (w 0x134c1f04d4b8bc6 0x1bb26a6c04908b2 0x157a6a7c6cd0a16 0x209a2afc565083a) (w 0x19c0a145658fd2 0x354e3af8acc9aa3 0x50a6aac6b1096d 0x7926abc06501aa)) (q (w 0x7963b1835b0676 0x20826acc6d516fd 0x288a410c3610daa 0xc410a4a238e9a) (w 0x2bde36c8af69ab7 0xf8a6aec10d0279 0xf45574d5f807e 0x2b363b08acc955f))) (q (q (w 0x4fa6b0ca0d0b49 0x13126b1c2dd007a 0x33b43894d658cf6 0x33b635683230c7e) (w 0x1f562d187d50989 0x1fc13c8d050149 0x2fc40fa8379083a 0xb5c399818d0b2e)) (q (w 0xf7402580450556 0x137426d8ce91526 0x43426d4045892e 0x14fc1948ae484f3) (w 0x15942d343798d4e 0x1d7441043dd8dbe 0x359e3ae8b7e97e3 0xf726b4c61b0dbd))))) (q (q (q (q (w 0x50a6b5c61b08e6 0x1d9c3764d6d80c2 0x2b2426e4d6f8d5e 0x11e43364d71821a) (w 0x35d602f83ae9ae7 0x35de14c847916bd 0x5026bcc45907c5 0x1740e98d7b8206)) (q (w 0x194c1e585d69afb 0x19ac5ae85a88797 0x360634f896a9aff 0x2b1438586730dbd) (w 0x360e3f187e51416 0x361602e810b0281 0x50a6c3cc010e25 0xaea6c4c13d0076))) (q (q (w 0x9c01881430726 0x2cdc33d87d49b17 0x363e1df82149b1b 0x852583cb070e25) (w 0x364e1608d91946a 0x365614086d90455 0x15bc36f85650b3d 0x1ae415f4d978d7e)) (q (w 0x2f8e5f189ee9b33 0x366e2f882330be5 0x36760da856f0b4d 0x4e26cfca030989) (w 0x2826d0c0cf00c2 0x1e9a6d1c08504ee 0x125c26e47a7850a 0x1b3c16a8c1e9b4b)))) (q (q (q (w 0x2f9c38f42d5854a 0x369e35986fb0eb2 0x130a6d4c03b0149 0x2afc6204dab879a) (w 0x8aa55fc2250cb6 0x36be3d38dad808e 0x18fc354860f1b05 0xcc463b8b469b07)) (q (w 0xd142ab8a449b63 0x36d612f83989b67 0x1bac37986b10a45 0x130c52c85d69b6f) (w 0x78c63b839e9b73 0x171c3548a689b77 0x36c66d88c2a94d3 0xe6c39f827d1741))) (q (q (w 0x2d1e5a381cf06ce 0x2d126dec6c918e5 0x158c39f873d0f4e 0x37062f2822a9b7f) (w 0x356a5f4c50717d1 0x31dc1cb4dc3946a 0x1d8439e4dc583b2 0x1e9c6e08c409b8f)) (q (w 0x1bac39e873f0d32 0x1d8456986cf0ec2 0x8246334ad38d9e 0x372627c8aa29b83) (w 0x2f6e501883b17b5 0x131a6e5c2770455 0x4646d24dcd9406 0x171c2fe85ce9b9f)))))))) (q (q (q (q (q (q (q (w 0x2cd450687129ba3 0x131a506c53d0c86 0x330436f4dd381e2 0x25c43078ca91983) (w 0x375e3af89869bab 0x12d26ecc4fd12c9 0x1ac46edc4b1005e 0xafc1548cd49bbb)) (q (w 0x378625c8ddf8576 0x261a6f1c50f12c9 0x1b244c34de58eb2 0x2d260d98b489bcf) (w 0x37a62b781ab0fa9 0x37ae06e83bf0965 0xe8c1d2861b16a9 0x185c2e84b5592c2))) (q (q (w 0x125c27f8a208ba3 0x5c00683a09bdb 0xc3c19e815a9bdf 0x37ce36b84dc9be3) (w 0xea41d1820d0ba1 0x2d544b645d18d4e 0x37d60ea813c96ab 0x325a531c6d714c5)) (q (w 0x24b264bc3a9074a 0x188c4ba4df785e6 0xea41d1834c9bf3 0x136c22c84dc869b) (w 0x1b3427e84da9bf7 0x37fe28b89649bfb 0x1d646de4e0190de 0x12d421c84b69b7b)))) (q (q (q (w 0x337666e84b49c07 0x37f2702c3db1401 0x1acc15f4e078b16 0x25c43548ca89c13) (w 0x383635889649c17 0x383e6548ac7192d 0x384626b804909b5 0x384e366849709fa)) (q (w 0x261a70acb8712c9 0x12740094e178ec2 0x10cc26e84d908a6 0x11c36685070826) (w 0x11c26e4413807a 0xa542398af08867 0x188c2e6896113fa 0x1d5c1d483a30bf6))) (q (q (w 0x32a2578c6a90c7e 0x25c430883f116c6 0x32a635583a3074a 0x259270cc61f07e1) (w 0x354c4c34e1b8a26 0x1ce4697873c9c3b 0x383a70fc6c91a5f 0x260c2fd89710d52)) (q (w 0xe942748dd29c1f 0xafa6e9c6c7074e 0x128c259869f0e32 0x13ec35a8c9e9c43) (w 0x34c5ce4c9f892e 0x2e7624b84ff0d6a 0x261a711c2f312fd 0x1a5c7084e25959e))))) (q (q (q (q (w 0x15fc08a4e278d1a 0x34c1948892822b 0xaa424f80b89c53 0x37ba715c101018a) (w 0x36ca6f7c9790026 0x115439f4db38d6a 0x1942074e2d88a6 0x38c617189469c5f)) (q (w 0x25fa64bc6c5192d 0x25fc7068df70dda 0x37dc4bf8de71bee 0x38d635986ec9c67) (w 0x37dc4bf8dd71c65 0x38ce24e8e109baf 0x37e271bc0c70741 0x382c4c14df99c1e))) (q (q (w 0x383e3e189fd1c17 0x37dc4bf8de31bad 0x139463889689baf 0xfa42398d4512ca) (w 0x1f1c2fd8dd712da 0x188c64b89749bc7 0x24b44008de312c2 0x1ab41a64c978bf6)) (q (w 0x1b3428386ec9bc7 0x147c6f386ec9bef 0x37dc4b48dd310de 0x1f646eb896d125a) (w 0x374c7004e39992e 0x1b2c3768dd912d2 0x325c3ec892d0c4e 0x325e6eb896d1c72)))) (q (q (q (w 0x325c6f38e1b0dd1 0x21bc6ff86e89c03 0x1f045018dd31bce 0x11cc272861f1a8a) (w 0x25b44968e0112c2 0x25926f3cc971bae 0x325c6f389691676 0x325e70b8b3b9c1a)) (q (w 0x35126f3cb0912c9 0x13944f78605140a 0x28161d3896108e6 0x24b43638df91bcd) (w 0x2cec4c387590d92 0x17ec7078d449bcf 0x21bc57389649bff 0x13946ff86c91ba6))) (q (q (w 0x375c4b6896108e6 0x2cec4c387591bce 0x1f1c70c4dd3925a 0x11cc2728dd30fb2) (w 0xe8c1d28de712c2 0x24426e9cdd712da 0x1b346ec8bbf1952 0x37fc4b08dd312d2)) (q (w 0x38544b44ca98e0a 0x1b144ba4dd99ba6 0x37646f3cdf90c46 0x1c144968ca91bb3) (w 0x11cc6ec89609953 0x25b449687051952 0x127c5314ca99bae 0x349c20985f69bb3)))))) (q (q (q (q (q (w 0x104e31183d70d9a 0x2cec6548de51305 0x32a606b8e368bef 0x325e4968c971c61) (w 0x24b45df8de51bcd 0x374c4b486cd1676 0x325c48885f709c6 0x18fc3548d869bcb)) (q (w 0xc6438c89831c16 0x10e41e180071bbe 0x291c25180d90a6e 0x18444b2886f092e) (w 0x25c46f2896109e6 0x2cec3a28dd712da 0x17dc2718dd312d2 0x17de64b89110d66))) (q (q (w 0x2cee35880d319f9 0x136402f8453081d 0x15bc2d14c978216 0x375e1f184d69ba7) (w 0x17de49685f71c45 0x24b606c84ff1545 0x22da551c49d09b5 0x22da6f2c96d0ade)) (q (w 0x17dc2b78987181e 0x260c0f588209bcf 0x1d4c3a38947130e 0x1d142fb897911ba) (w 0x37e602f81409043 0x4246b14dff8212 0xb5c1c780449ac7 0x12c2d580458282)))) (q (q (q (w 0x1b3c6e78e13007e 0x20844b645ab8212 0x74c6f248218ea2 0x1d6437641e983d2) (w 0x15bc2654de58d5e 0xb741b980e9116e 0x17dc1d383a505b2 0x244429b8cec8997)) (q (w 0x132c34f82a50962 0x20ec36185db0432 0x2bc43f789751406 0x1d844c18e0b128e) (w 0xea41d183a51bca 0x1bb43a285fb12e2 0x261c2fb86cf0d62 0x1b3c4b2851715ce))) (q (q (w 0x174448844cb8bee 0x27f450184c11bce 0x1d4436f881f103a 0x1afc35284e70c1e) (w 0xe9c1d284cb12fe 0x145c37644cb92e2 0x1a2c0ed45d18d62 0x33a45318ca9096e)) (q (w 0x25944b0849719db 0x17dc08684e309e2 0x33b26f3c4cb12d2 0x125c27f85f7021a) (w 0x224a676c4cb12d2 0x37bc3a483790aaa 0x1ad429481a51306 0x379c25b84b3027a))))) (q (q (q (q (w 0x11642b38c391222 0x43424b84db09ba 0x25a427f85f70db6 0x33b44b086150996) (w 0xc8c572437992e2 0x154c4a387551306 0x14a42cb8def06c2 0x12c40c681a50a6e)) (q (w 0xfc34582d70282 0xde46548a930096 0x116467689610c2a 0x136c26e89110ace) (w 0x167427f84971872 0x25a42fb810d0db6 0x379c4b886a50996 0x33b61b082d686f3))) (q (q (w 0x32a21bcc37912c9 0x12c406b80d30b56 0x1ac46388497096e 0xde44bf850b0bee) (w 0xde64b284cb12d2 0xde61bc807512d9 0x132e06c86b90581 0x261a2d5c68914c5)) (q (w 0xc44b98de7950a 0x36435c84cb146a 0xa941bc897911ba 0xbc09f4e018bee) (w 0x38044b24e0d804e 0xe8424f8e249c03 0x138c2fb810d1c1a 0x12a47124e0f86f2)))) (q (q (q (w 0x38340a081e101ce 0x3c1bc85f7021a 0xf401f8d7081cf 0x39c09f44a98db6) (w 0x17dc0868e0f0952 0x251a073ce0109c6 0x37fc6b8c1eb05f6 0x35c409e4e0f8bee)) (q (w 0xefc4b98e0f1952 0x25a4275896112ca 0x2374700891101ce 0x39e27183790bee) (w 0x33a41fe8ca9027d 0x1b6c086849709ba 0x13c44b4896512c2 0x17dc073896d09ce))) (q (q (w 0x165a073c4e306f2 0xf143998d71883a 0x5045c386f3031a 0x136c1fe83fb07aa) (w 0xab424f8c0d05b6 0x38060868e0d0d9e 0x1064399818d0b2d 0x2b2469c86ed05b6)) (q (w 0x1a2434f8497093a 0xf6469a8dff080e 0x38041d08aa119d2 0xde446e810d1c1a) (w 0x39c4bf86cf09c6 0xc8c1594aa18bee 0x2b341518983128e 0x8644c382dd1bca))))))) (q (q (q (q (q (q (w 0x1fbc3c2883b0bb6 0x1ab46f1820d0ff2 0x2ec06c86c31222 0x25c44b9813f12ea) (w 0xefc2fd84090c46 0x25a44b286b115ce 0xea446e83a51542 0x25fc36784e306f2)) (q (w 0x112550c5f701ce 0x32a406984a90096 0x13741bc8e0d18e2 0x1b3c0868965092e) (w 0x25a42fb80e712fe 0x25b4550896109ca 0x14a46f7404589c6 0x11640228cfd1c06))) (q (q (w 0x1ac424b84db09ba 0x13944b48965021a 0x138c4b68aa112c2 0x17dc073897f0d9e) (w 0x25943588e1c808b 0x138c073897f008a 0x39e3678ae6808b 0x25a441086bf1ba9)) (q (w 0x11428b84ff12fe 0x1f245678b5488b3 0x25d43fb849714c6 0x1af47058969130e) (w 0x20846ea860f0d7e 0x208622c8971008a 0x24b467e8e291221 0x2bc44b64aa18d62)))) (q (q (q (w 0x25d45668d53128e 0x2a844b486c3130e 0x19cc4bd870b0a6e 0x2b9c358863f0d52) (w 0x17dc36785d10e8a 0x32a424d8e029543 0x188c11383c30742 0xe9410c85db12ea)) (q (w 0x1ac41bc85f70752 0x15bc26049758bf6 0x25a2578c3a7074a 0x22dc578873309b6) (w 0x261c6a9837312da 0x2a844ba8ac905ae 0x1fd4501883b106a 0x17442fd8e0b0fde))) (q (q (w 0x25fc36786b115ce 0x17dc22c8e0d1042 0x1aa4382804506f2 0x1b6c5d5445992e2) (w 0x36451a8de69043 0x237417d8911054a 0x260c35a85f712f2 0x36d453348b788b2)) (q (w 0xa0c4f9824d12eb 0x1d7416d82d70556 0x261c36a83611ace 0x25e446e88b7128e) (w 0x11644c186b50bee 0x145c6f28986916f 0x17dc45b897f0d9e 0x1b7a22cc4591306))))) (q (q (q (q (w 0x20742e68d450cca 0x1f6450189fd0f8e 0x1a9430a84c70fae 0xe8c1d383a50d7e) (w 0x25a407480450752 0xefc4b08971021a 0x23742fb845912e6 0x15c42643a986f2)) (q (w 0x1f2426183f303d2 0xd343f787f71406 0x50c48885fb0d5a 0x1b3c28b8b3115ce) (w 0x25c44b083a912fe 0x33546548027077e 0x42407f897312d2 0xe9422c80e9021a))) (q (q (w 0xde42fb83a311ba 0x1ccc2cb4045808a 0xd364b5813e83d3 0x2dba022c04512c9) (w 0xdcc17043798daa 0x1d344f343a98daa 0x5c3ef445992b6 0x19964d38013001a)) (q (w 0x1f7a426c36d1879 0x34da45bc0c501aa 0x1b5c26c84db07be 0x30c06787de92e3) (w 0x261e36c82d89307 0x1b2c28f86af0ddd 0x17d436b83e09543 0x33042e645f58be6)))) (q (q (q (w 0x2bc6352863f0e8e 0x1ac415280df0581 0xf2e30283ca96ab 0x2dbe0e481b51081) (w 0x37da585c1c71615 0x5c4384bab8d66 0x30f6440800d0026 0x356218ac31502b5)) (q (w 0xc2c1264ca98ac6 0x99e38f871b04ce 0x5c615d8171073d 0xb5c0208105011d) (w 0x12746a4408f976a 0xc540cd4cc18da6 0x34d628a8142862b 0x34de23a81b30b4d))) (q (q (w 0x148269cc0d51469 0x351609c813d00ce 0x1982532c54b14c9 0x24226a4c28708c6) (w 0x145c4724d598d92 0x37563b089089b6b 0xf345708a590985 0xafc05687bc9bc7)) (q (w 0x24226f7c8951bcf 0x23ec69e4df786e2 0x292700c90903ee 0x14646a94e0b88ce) (w 0x1ef407088e48a33 0x2b4c0c5851a9c1f 0xb3c08f89090ec2 0x23ec5ad8277008e)))))) (q (q (q (q (q (w 0x239208fcb3103ee 0x11cc588451b89fa 0x1bb428d811e95a7 0x49436786b31baa) (w 0x383a08fc30311aa 0x37bc023811f015a 0x47e35982a5008e 0xa9408f8c411211)) (q (w 0x242208fc30311aa 0xc0c46a851b9762 0x1d2c476411f823e 0x1acc3a286ed0a3a) (w 0x219470089050d9e 0x17444724b11823e 0x375608f88650d9e 0x37be08f8db510c9))) (q (q (w 0x1aa470ac63f0b9d 0x36743f189fd11e2 0x17ec0ff81f909ca 0x2a4c2684e1788e6) (w 0x34e426c84db12e2 0x43460f8a850e66 0x1acc15288fb03ee 0x375408f88650d9e)) (q (w 0x1bdc34044d19bde 0x16c3c4877b0926 0x8dc336847108f2 0x27f43298b4f101a) (w 0x329c3ff87f90fde 0x1aa431f82950d86 0x238431188f111ea 0x17ec26888e91c2e)))) (q (q (q (w 0x1d8446a8def0dde 0x40fe81fb1baa 0x23640ff81f90006 0x241436786b311f2) (w 0x303c4568b111c02 0x354a000c11f10ca 0x447680038a3a 0x608f88650d66)) (q (w 0x242202dc5170945 0x43426e40018002 0x7f627d8d1e823f 0x379a268c30511a9) (w 0x3fc3de468195b6 0x1b5448447898212 0x236628a8a268f7b 0x7ec6f188e111ca))) (q (q (w 0xb6411288f50f12 0x43447488f11bee 0x7ee15289fb01d2 0x15bc39f876311d9) (w 0x24243d381fb0ace 0x43447482a51bee 0x1ef44fd8105115a 0x4480886509a2)) (q (w 0x1d142b38c3483f7 0x134635f873b0e86 0x7ec34b84911212 0x3a415287a71bee) (w 0x23a447886170d4a 0x1ef44fd8865021a 0x28620fdc0011202 0x259c35c81eb03c2))))) (q (q (w 0x23b447088e51aae 0x7ec27184e709d6 0x4243c4810d11d2 0x240415281f710ca) (w 0x27ec122823b0002 0xc2448041e18f7a 0x23920f0c1e10002 0x88c70741fb8d72)) (q (w 0x2b41528df705b2 0x7863de81e113f6 0xa9408481fb0d01 0x23545ad830910ca) (w 0x23ec0008901060a 0x235428d81f703c2 0x60008901060a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12282404899),(1,1148554810553540761),(2,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(34,1253443),(42,109960826658825),(45,9187437930889862357145),(58,225),(71,7600914342913118437519),(91,139654620700759),(115,1121523864859762841),(138,8302007728899800424583),(143,74356907868128918665355417),(148,9445602261084432236694),(162,17613853160286055090968586459025743899),(168,76773873955536453938405523),(184,633892100386938397709701513373),(187,83572547788824),(192,118209782243481),(196,62871189992352237745176712),(201,77379886400857008009109649),(204,77076142159802075190575246),(237,69521204589670400959856793),(242,5172593872878760172897590335242388),(244,77681749056007523851034782),(254,968391031363379333),(264,98967590576260),(265,12081004709),(266,11544076420),(267,12080947332),(269,38690164613156207413559343),(272,10847144912193109417990),(276,12819161239),(277,126455515504774),(281,1121523314164293729),(284,14352044302795457003554),(286,1135011022027219100),(296,63145550654552837226635123111147970596),(307,5192923331761572821935160869372066),(316,74357129233564152391721113),(329,16644571318),(343,837769598330101906),(348,886400735498763035596462563366),(349,103366241058964),(354,77380587561785992039121056),(360,963870386419851397),(361,628948804665907066325897035926),(362,1121500773102297223),(363,104465886920854),(367,99517413433477),(374,105565331554329),(394,4503234731599910820776388678795406),(406,117268165960611931365933084),(410,8633927506343123763357),(412,9335106447525364908189),(422,73752444805181621541191828),(425,309515538592784015738666352672),(428,8633945526239057166495),(429,9408893426020367302818),(433,7969862721992052097160),(444,9408965508355497320607),(445,16644489396),(464,80273342496835),(468,9408663734191356371094),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(476,1459221259950268420),(478,7969898751339095335045),(481,112163609419908),(482,116561924366468),(485,13208400238163494821961),(494,21270102396309607776060447882545332256),(496,963883583378350214),(497,1035941177416278150),(498,8486452634043955724422),(499,1035945575865442438),(521,75264266387692935362191542),(523,15053020595190753755202),(525,923326993851793540),(528,932334193106534532),(531,986377388634980484),(533,119860593524899),(536,126034501605920164077404172),(537,74356907868128918665224327),(545,1067447680156934276),(556,1135043458425167992),(571,2596448046424512685985578189455377),(593,7969952822025031950489),(596,7969961814377993674887),(601,990910679573102740),(605,9261364524272049627284),(609,12617996333166656798742),(612,1153060608667254972),(613,959366238378950809),(616,2843685336058163943334888858323959250065965078),(620,999917878962077846),(623,1013428127551529110),(652,1148554810553540809),(687,1135030266232471708),(689,9408893424920318804130),(690,3088737),(697,262472003637517751443241058334),(705,129205569839287),(717,9445881518350417797303),(725,9039945046393288728726),(726,108203214782563847118823462),(728,1040435979809603759),(731,626473226745193407415064207548),(740,1884387),(744,1153058410315030681),(750,67102393539577835217404049),(752,9408970012502665863330),(756,4990049712380053956073185061781654),(757,9408961004756541432034),(758,1040435979809628310),(762,589329584920792348176835461254),(763,1491011),(772,316949224343209240451831373846),(773,16644489281),(792,13134604256868827963428),(793,14020660473501886275644),(803,107599010100150317097787465),(804,1053962173398220900),(806,16913375404),(807,15906472108),(811,1648378493358686254),(815,139654017630382),(816,131407076245678),(817,139654017433774),(818,119860996194508),(827,2596457950851521315726550784172092),(888,9002984003701568995476),(889,140754200363224),(896,77078319289954831235776660),(897,1144052860663316666),(906,636377653827673173427274530994),(912,12618009843414641926169),(914,9002880402216092672153),(927,1153061708313116862),(928,7896021713497137275014),(938,1135012667871666273),(955,14647012050793696116740),(956,1153027620096827559),(957,14499618272979467206722),(958,15089733908562725355524),(959,42207978943119045691707177698162032788),(960,1153058410315186357),(961,3121495),(962,3547445),(963,77077323035185857238147232),(965,3318029),(967,3318031),(968,3547409),(970,136905640804404),(971,3547417),(973,2892061),(974,3547421),(975,3547423),(978,9298023808193663434908),(979,1108016912255041711),(980,3252549),(981,14905446625006743552034),(982,15089914065743839068194),(983,21269757543345609902387198359876403208),(985,77078245480485829779923127),(987,7969817686545936883860),(988,21269615559049534883946869228933873696),(989,129202415255684),(994,4722852920012812353553),(995,3481929),(996,3514697),(997,80273342496875),(998,14610298737421724516418),(999,2150158270771006118241827568320546),(1000,80273342496868),(1001,900800198816596040),(1002,21270041497080665636292930020198055958),(1005,3514711),(1006,53199193175658590463164552),(1007,116558031536260),(1012,3514721),(1013,1107986125592780823),(1016,8634116662475879710870),(1017,3449189),(1018,3481957),(1021,2596457951153826584634148866457638),(1023,2596440616366130168563340597919782),(1024,3481959),(1027,864771401797632064),(1032,3481969),(1033,15772074105),(1035,9445881522744773197999),(1036,7969804170244596858910),(1037,1134987379439861884),(1040,8191327264458348617878),(1041,21270183520993844373979409911405576228),(1044,139647775719556),(1045,963850593599782998),(1047,115154538272371761660862534),(1048,819735405523927094),(1053,3383655),(1058,657604719426961424),(1062,77078245219249011094184093),(1063,8117414168678689382548),(1080,684627416702812184),(1098,1121499673590669445),(1115,954862637073735814),(1116,711649014467035166),(1132,7859258841835083341957),(1133,1035908187637710950),(1135,1008886589873487968),(1161,810728206269186100),(1174,9003002018100078354585),(1175,633896029395852146353091379345),(1188,7084373967159050666048),(1201,107598678076773038304034869),(1205,1098977826827305097),(1207,1117012568181407864),(1208,69823657410009289765077124),(1209,7268841412844082880644),(1210,633902378470266619079974944941),(1211,9150409303414520447096),(1213,14020102025499227496508),(1214,77380587633871627382128813),(1216,103669226351082535891025928),(1217,954849442934202502),(1218,9445872513900345000140),(1219,1040435979809603750),(1220,9445872497405791477908),(1264,544758000333995134208894566557),(1270,954873080286290009),(1271,103366958043230825345597513),(1272,1008923978503233625),(1273,9335106449725394895010),(1274,1107989974220185750),(1275,774709856154362005),(1276,6383316631413488566420),(1277,1107986125795221654),(1278,3416421),(1279,3023205),(1280,9408812373322977894598),(1281,3383639),(1282,7379161553578062700611),(1283,12138380987250208456726),(1284,255044061096568090692025499656),(1285,3416445),(1286,2596457949339662943325826173894681),(1287,21270183535851542844599138460688384080),(1288,21270183535851542844599138460688384032),(1289,1153061708313116883),(1290,544759509646406076895413289100),(1291,9445872500154570547348),(1293,1148557009912430812),(1294,9445881522748330311893),(1295,9408839395470833500310),(1296,9408812373322977501337),(1297,111225787558994202944086033),(1298,73752444949314405024301189),(1299,7969952822025367494789),(1300,9261238419633185661061),(1301,2596457951153752788651203925508144),(1302,2596457951153752797660603008909392),(1303,981885336094474395),(1304,8707854078280135606296),(1305,8707854093673298853940),(1306,1098977826827509908),(1307,108203214782563847118823494),(1308,977380083239551028),(1309,977386680309317696),(1310,136903761535048),(1311,119307280253000),(1312,119305065267224),(1313,977380085454143540),(1314,9408979022452780179644),(1315,8117540287063797440665),(1316,77380440032893040485433468),(1317,1157565308677881920),(1318,141303955292224),(1319,7674552683927042113669),(1320,9445881522748867182780),(1321,1148557007965921461),(1322,21270041497080665636292930020198367264),(1323,141295566651456),(1324,2941271),(1325,1148518521434792086),(1326,1148518522240098454),(1327,977386682523910208),(1328,7084351412871190749207),(1329,8523368657784919367830),(1330,73752777004220180550230217),(1331,9445881522748867313852),(1332,13134644787616139747396),(1333,7121168378863580069916),(1334,2231322579062941979623303044972566),(1335,84122639171612),(1336,1112523260997050516),(1337,8006697660043565269044),(1338,8117540287063462060180),(1339,16712130646),(1340,900804048113434676),(1341,136905640345652),(1342,106393699950458326626205728),(1343,819739254820618292),(1344,16644923574),(1345,1116976830227611700),(1346,77077654900917355112841366),(1347,16980549752),(1348,16980549684),(1349,1053947328648847525),(1350,139648245604404),(1351,13171551788761531154480),(1352,124524082223690521447628832),(1353,1107994922022486151),(1354,1153058410180837559),(1355,1098995419684708499),(1356,7969745628951496278151),(1357,7933005284632488460420),(1358,9445872513898734166197),(1359,9445881489758954447001),(1360,9335174025163100987545),(1361,9076798003793396162710),(1362,1148522370866495638),(1363,1107989974219931795),(1364,9445872513898734067869),(1365,86321931657268),(1366,9335025395928627650708),(1367,9076843046387410083975),(1368,1116972980930379896),(1369,977365239832690760),(1370,7969952819276588228755),(1371,1139511323186667668),(1372,108203325436006141721624614),(1373,83571273211928),(1374,1148557009912496360),(1375,633902378211953655252885364911),(1376,954851641957023808),(1377,7895931627206777421888),(1378,3449209),(1379,2941285),(1380,116010759012502),(1381,1148518522240155798),(1382,1148554810553467073),(1383,9408852906269715611798),(1384,9224371956933029240979),(1385,2596405950115430896283651307470856),(1386,7969862734086948462728),(1387,703187724824897537175839735820),(1388,968374537145335958),(1389,1098981675319574661),(1390,73752444949314401467441285),(1391,103367622126017478889357334),(1392,13208332683068834390054),(1393,9445872482559699689625),(1394,174245343505413428170378652231382816227360),(1395,1121531562716471449),(1396,74357940935342691024781490),(1397,7969952819276588228756),(1398,12654903332112018489352),(1399,871548476862227120910103715857),(1400,309521584181288442545931223108),(1401,14228553793),(1402,106390194929471083826978848),(1403,1040432131183132807),(1404,141303956013120),(1405,14228570165),(1406,633902378359536635932738773170),(1407,17047142580),(1408,77077654900915705845399702),(1409,6494006103054195196039),(1410,1157564209166483480),(1411,21270183520993844115684454984462073888),(1412,1121531562716471497),(1413,711652310518341665),(1414,3449161),(1415,2892105),(1417,21269757543346214365297005674597974024),(1418,9445881522749001547998),(1419,684626313096658953),(1420,77380329122715877623849120),(1421,9335106447525834768546),(1422,9002970490152766570589),(1423,9408947493956987895987),(1424,100067236438150),(1425,126035239624324992524320828),(1426,106692426510490925729022012),(1427,21270183535851542438748247541600976928),(1428,105562780467249),(1429,100065759207448),(1430,11990861078954968186946),(1431,107598936367221066481573924),(1432,1121496924677243028),(1433,100063947628598),(1434,106390194929469983308382233),(1435,21270183535851542438757256940415844384),(1436,9187334333253817720985),(1437,9187469458837173674137),(1438,17047142465),(1439,14228553753),(1440,136351656902776),(1441,14228103277),(1442,1148555905367113890),(1443,633902377769191265085330546845),(1444,106390194929471083826634769),(1445,67102393593621030745907350),(1446,1098981675453816996),(1447,3547433),(1448,12101501009900731940872),(1449,1477234008990990361),(1450,9187437916045448609949),(1451,9408965512754617892927),(1452,63145550654552837226653139162414743612),(1453,8633945525140149616802),(1454,3023201),(1455,2596415855751549849114834169626656),(1456,9408830389920510238877),(1457,2924873),(1458,100067638714433),(1459,900810645385060486),(1460,99515734925349),(1461,109960827248721),(1462,66497856775238581375606917),(1463,711647912471830561),(1464,864776896871931929),(1465,871548476862227120910640586777),(1466,105564995960997),(1467,77078245480485829578571935),(1468,117659958689817),(1469,12886392857),(1470,1135017065582633065),(1471,9445881522749001547966),(1472,139654688612553),(1473,1121515618589810774),(1474,1153058410180968679),(1475,136904768676053),(1476,1157562006385377334),(1477,108206203191132585085124646),(1478,7674638256168252850185),(1479,62870636653085369849487502),(1480,17046675565),(1481,2596388618048038957796489825615894),(1482,75566940623001156706558099),(1483,63475173286816934754680979),(1484,14228652085),(1485,9408947493956987871391),(1486,1139528917520195737),(1487,62870046267194771252543621),(1488,8633945525139679756445),(1489,9187586568371679338649),(1490,972861642084778017),(1491,114852675792889672658362460),(1492,113260906135695),(1493,1153058408234557621),(1494,114852675792889672657969197),(1495,103670111835338168452448336),(1496,1148524020133961878),(1497,8302021240249378193558),(1498,113260906021007),(1499,7084252354570109820981),(1500,9297978754048064987190),(1501,1121523866067968153),(1502,136905775038518),(1503,1121531562716496053),(1504,623995531359238162279860240532),(1505,16644472984),(1506,12953510051),(1507,77380661402805482539974800),(1508,16712114228),(1509,9113664467040757555333),(1510,633896029395861152452834492561),(1511,134153036587189),(1512,846786653983331405525146026057),(1513,963859941059395735),(1514,9187577550725990326455),(1515,614092010897345138692159750264),(1516,108203214782563847118676038),(1517,8376927353406708660923870835425302),(1518,633902377769060657947357741201),(1519,136351656640565),(1520,8486403092793753395252),(1521,487341176321185540725606491530273262977062),(1522,17047224373),(1523,633902378470221580884208165026),(1524,9187586568371612344521),(1525,633902378211985178799935684770),(1526,1153058410315129045),(1527,1121531562246709441),(1528,77078356106882334879662240),(1529,17046831153),(1530,963857191877664901),(1531,16644489269),(1532,1121530462735098049),(1533,136349643374645),(1534,73752444805181622010978437),(1535,74357239914028594649227462),(1536,3121509),(1537,14228258865),(1538,9408965501208202059959),(1539,633902378359595183829956673735),(1540,9076811514592278274246),(1541,16644243509),(1542,972895730301067411),(1543,1148518522441425049),(1544,972865490711134341),(1545,5192928282312435154891671529078943),(1546,869298644079460476),(1547,1351821),(1548,972894630654935133),(1549,1121499673590669476),(1550,65289853518031810517549203),(1551,1121500773102297238),(1552,15638249545),(1553,74357424264358147099336857),(1554,116561186119863),(1555,9445602264932722991264),(1556,871548477895258300936769241117),(1557,77379886400860856299806865),(1558,1153058409375260853),(1559,9076838516396282732703),(1560,59489889687644719326815724927050891286),(1561,14228570233),(1563,5192928284428498061084938158391454),(1564,968391031027835033),(1565,12986944727637813633049),(1566,981897982155882520),(1567,7969930299079226622021),(1568,1148524020133937318),(1569,2031721),(1570,9076811516241478590614),(1571,540425225560827177691266369660657860788228),(1572,103366240837765),(1573,4706053878899433496267874852995204),(1574,17047142521),(1575,98964167532596),(1576,124806717800596),(1577,77380661420849018577494191),(1578,17046642793),(1579,99135754527527676485861393),(1580,810733703222796349),(1581,4462664967282317123048100322132100),(1582,12080586869),(1583,5192923331761572835445961429524690),(1584,900818889641631796),(1585,6752319063033396625460),(1586,4990076947665602505177082419912866),(1587,1032480683002407281767987511332),(1588,99135754568064471178706952),(1589,15906472101),(1590,15906611365),(1591,9445872512251077296309),(1592,140754200223957),(1593,9445881522749001416894),(1594,9445872510600199241909),(1595,8633945523490613641361),(1596,15053020599039849799746),(1597,13208364209916567396407),(1598,9445881521099733065823),(1599,1657395038798020656),(1600,9150454357554480742416),(1601,9076667379610442522774),(1602,9076766464300138512543),(1603,968380035039142047),(1604,9445881522747390746814),(1605,106115690315806),(1606,77078171589914098054824056),(1607,62871780364728738858016908),(1608,41210571034729980558821460444955312248),(1609,11879620740),(1610,112163609419941),(1611,534855084371945943980223701127),(1612,77380587633871627382005948),(1613,9408812373322977894601),(1614,5192928284428571947151971013066872),(1615,1139528917520589001),(1616,73752592536779443454517381),(1617,981897982156210240),(1618,9408979023552426025150),(1620,633902378470239620021729198242),(1621,8117535783463566090397),(1622,114852675792886372512530491),(1623,114852675792886372512522269),(1624,9408965508355497582782),(1625,9408979022453853921468),(1626,1040453574143418569),(1627,1098981675453816980),(1628,77380661434359819607138463),(1629,9298127387684947132540),(1630,114852675792886372512440365),(1631,114852675792886372512571451),(1632,1148538315999994054),(1633,1139516820879220884),(1634,107598678076773038438522948),(1635,9445881522748330090677),(1636,1139516820879220900),(1637,9445881489759759950000),(1638,77380587498732848476881044),(1639,16443154556),(1640,99135754527527676485877785),(1641,812120101421584151194838286344),(1642,108312969494662),(1643,5172638446277990208748650128474302),(1644,968378385771700374),(1645,76170185763930494244798588),(1646,5111771402567281864138860839272596),(1647,579421832775745762476176982148),(1648,981902380337037398),(1649,21269757543346214512906990909785669640),(1650,21269757543346214365297005674463756296),(1651,9408947493957323702462),(1652,7969961829224622252167),(1653,959372835784401053),(1654,1148524020133838998),(1655,138005085380789),(1656,73752444949314404957192324),(1657,73752444949314404957462675),(1658,8486470648443270652055),(1659,1121499673590669484),(1660,42374132388117359129746980783915204754),(1661,4949487365123820263231097828606100),(1662,9187577547977144311956),(1663,9408979025203170214076),(1664,9187437916045448609925),(1665,111225898334035888522788912),(1666,1008921229187940551),(1667,140753999061214),(1668,134153036538019),(1669,1130537659036631188),(1670,66800973678358627643179140),(1671,74357461274957479163379847),(1672,959366236432547868),(1673,869294244891959444),(1674,126034796825896133218549828),(1675,9445687834975312003088),(1676,1098984424098521116),(1677,64382642513860942950875268),(1678,2596415855751549858124232447623200),(1680,114852675792886373586534491),(1681,8523395679932774949014),(1682,70125667485961969869062276),(1683,74357498236005667501949062),(1684,2865992886904154744104611022123294466082128004),(1685,73752444949314404689027219),(1686,138551351058529),(1687,77380661420849021262217422),(1688,633902378470293671467688763580),(1689,65289669010057028514799751),(1690,7859218286896569548936),(1691,871548476862227118710610714641),(1692,9002826357370961207429),(1693,66498484090639526938181777),(1694,77078356174458869278744738),(1695,604185469190841254758529122461),(1696,139654017458350),(1697,42374213577183544972308164667814297758),(1698,5030592243528567605032049909596305),(1699,7674638256168252850309),(1700,16040902799),(1701,1076488417469587590),(1702,122608969900183),(1703,1153058410180829337),(1704,7969898751338826858641),(1705,1148554810553540824),(1706,9187451443338951557268),(1707,7969898762884168753285),(1708,16712130595),(1709,13221855397),(1710,7969961814378463568020),(1711,1035941177416278153),(1712,115154907121677145612091424),(1713,74356907723996135383269511),(1714,103367696007569365969592342),(1715,9408979023553499766974),(1716,113643749955258445950812233),(1717,2596448046424512636449281830101024),(1718,7969714099905478402181),(1719,1139547611432943809),(1720,9371954918370355814558),(1721,111225898257474694588792849),(1722,63778253305456582278062212),(1723,2596415855751549849114833162862609),(1724,1035950523265114246),(1725,7969714103204348756103),(1726,972864940955279495),(1727,2596420807511706990635933766123552),(1728,1098994319703048329),(1729,106692426510490374966575192),(1730,7969961801733610020999),(1731,107901352330102255831973948),(1732,972865490711117959),(1733,636366469455831110559301009541),(1734,1427417853497886287820331148575534319357132822),(1735,959377234770362533),(1736,9002826357370424295556),(1737,1098977826827305092),(1738,1112489724482805894),(1739,21270102391354220583183144566752149535),(1740,959370086871089300),(1741,75264709141079201391853665),(1742,871548476862200096563560718367),(1743,124825944730198607066185750),(1744,5903665252851260727429),(1745,52896666541324006669254792),(1746,9076770979996407218326),(1747,631425893781167077472576381090),(1748,62870636553997930703454343),(1749,103366958029716727928528918),(1750,126455515504791),(1751,74357756485895458966003863),(1752,77379886400846562447302801),(1753,1148557007496159389),(1754,136903761535011),(1755,633900564823228753952791658648),(1756,19608344260406572436277187413438677014),(1757,633896029395852148002358796433),(1758,1148557009912316094),(1759,5192928282312435154896619734139042),(1760,1032491865676995744923000807516),(1761,9002898416614602219668),(1762,579414276066963901515499298961),(1763,77078245494001026708545726),(1764,9003024538847128756372),(1765,126455716831366),(1766,124825944703176459210506262),(1767,74356907868130567932797063),(1768,13134604257418516668452),(1769,871548476862218111512295505951),(1771,4990042282019735149658621567631494),(1772,8523368657784314970259),(1773,9003002018649834406021),(1774,9187469459386929922181),(1775,9002898420463094104198),(1776,604181237950603213443639181446),(1777,255046176938117856474140295190),(1778,1148557009912512728),(1780,21270041497080061025804663764105273366),(1781,8117540287063193264261),(1782,1148536116774953113),(1784,8043649714781443809426),(1785,8523368657784919343254),(1786,7969862721992052097172),(1788,7969898751338826875015),(1789,9076770979996205965462),(1790,9187478466036428849302),(1791,7969898763983680381063),(1793,9002984002601856114836),(1794,9408879927867479834831),(1795,77078208447372349211795606),(1796,1121499673456427156),(1797,6493907013966452818001),(1798,972885831676248197),(1800,9076798002144061571207),(1801,1121518367436087431),(1802,107599010154195162095173668),(1807,77380661420850670529659086),(1808,5213205739550802650680249638133908),(1811,1130525566757953671),(1813,968373436022988947),(1814,1153061706366836926),(1815,65289669010057028514816133),(1817,9076798003793396162695),(1818,1153058410315055285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743184,get4 s2743184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5020f0ccf505b1 0x1a7c16041f78952 0x417888d083f7 0x1b246da86ec8a37) (w 0x146c43286b71212 0x185e17888648a37 0x234428d82f31201 0xbbc480451b8002)) (q (w 0x23443ae875911aa 0x146e484851b0002 0x354a340c6b31a9d 0xbac46847898a06) (w 0x31c447247bd8002 0x24243de88d50ec2 0x2b3428f8616915b 0x234448482eb11aa))) (q (q (w 0x128a30bc6b30002 0x239428b80d91b02 0x1fdc3e483f70766 0x23c4354863f0b9e) (w 0x24140ff81f9009a 0x13942fd86b30a36 0x219423988ad11d2 0x23b400088d105e2)) (q (w 0x1fde30b88e100ea 0x239428b80d90285 0x19b414b884303ce 0x18fc2e789fd101a) (w 0x17ec0ff81f90d52 0x11cc28d89050e96 0x446882f110ca 0x185c470807511da)))) (q (q (q (w 0x23520fcc8f10fee 0x132a0fcc1f90f7a 0x1e020ffcae70d26 0x2354484851b8ec2) (w 0x7e60fc8d590f7a 0x307230bc6d10e79 0xbcc46847818936 0x60fc89010002)) (q (w 0x7e600082ff1199 0x374a3dec6510ccd 0xbdc46647f7835e 0xbf443248438002) (w 0x1b2400088cd0ba2 0x210c46a89090ec2 0x40fc89008003 0xaac16c400191ca))) (q (q (w 0x210e34b84b883f3 0x359a432c6fd1309 0x193a456c6d506c2 0x4046ec48cd84be) (w 0x23562848a6291a3 0x23860a0838f05ad 0x33fa022c04510dd 0x1ac467e486f8d5e)) (q (w 0x23a624b8dfc91cb 0x22da08ac5010229 0x1b246f248b781b2 0x23c635c892c91db) (w 0x234228dc6c90a35 0x17fc55c48d18a12 0x23d63658d9a8bff 0x2fa247cc6d9185d))))) (q (q (q (q (w 0x125c70348fb8d96 0x24163648dc69203 0x373a484c6b315b5 0x1ae4650492d8db6) (w 0x28663118aa092cf 0x288a4b1c6ad12c5 0x1bec3804a238c22 0x298e35c8cf28e03)) (q (w 0x34c23c0c0150f01 0x1a0c6374aa18df6 0x2c4606c8c5a9573 0x86a5f4c6b51939) (w 0x1ae469f421b851a 0x19de3388676983b 0x362a617c6b718e9 0x1ae46324c35805e))) (q (q (w 0x319635c8de098b7 0x2f6a55fc6d9157d 0x183c5784bdb8d86 0x5c619e817095e3) (w 0x2d622f4c6d90bd1 0x93c1284b598d52 0x9462788d6a849f 0x36fa506c74b1419)) (q (w 0x1b4466b4c6f8daa 0x2b963518ae498eb 0x123264ec6d51a51 0x1662246c48f0832) (w 0x31ea247c5950846 0x126c53145958c06 0x298e3ac8aa08b33 0x2afa10dc6070435)))) (q (q (q (w 0x1aa41274aa186e2 0x9463a88250849f 0xb4a55fc74915c9 0x3c68642d38d9e) (w 0x356c25c4ae5800e 0x3334264869704ca 0x155c06f834b1552 0x2c5c439434b8d6a)) (q (w 0x160439c405580aa 0x132634286830cb2 0x132a554c75b1629 0x1a4434984a31b86) (w 0x2c5e28b80d90dda 0x325263dc6d51971 0x18fc5834ca19c06 0xf342eb4ca788e6))) (q (q (w 0x1bec3ae86168baf 0x19264e686488c2f 0x1bec65cc6d50d41 0x27ac60788c8999b) (w 0x335e49388851286 0x2cd4679cc670fc5 0x4044144cf58c7e 0x15942d44cfd8216)) (q (w 0xf3426345658dbe 0x19042e64cff8d86 0x343633f8671076a 0x12d268dc0e11a35) (w 0xfe668d84b907f2 0x347e369849d09c1 0x6840d181cb02b5 0x34a606a8d6c8347)))))) (q (q (q (q (q (w 0x34c608080c50279 0x36435c8d910995 0x14440f581429a7f 0x35ae23a85649ab3) (w 0x35b6465856f1375 0x1a826c0c53f157d 0x24d2393c72d0e4e 0x2172396c6bf0d82)) (q (w 0x1d0a6c5c83f0a7e 0x3e43ea4d9b8cb6 0x1a9449c89b11186 0x1f9456286df0ce2) (w 0x1b1c4db48c38b46 0x25ea396c72d1282 0x361c6e84b2f965e 0x139c278898c9b0f))) (q (q (w 0x36fe3ac8b149b6b 0x9b613682730cd5 0x13626e1c7710ba1 0x13626e3c0470096) (w 0x30226e7c03b007e 0x32604c6d707ae 0x5126eac48308fe 0x400241458002)) (q (w 0x1df6000877c800b 0x1eaa3bbc0010eed 0x43d647ab8002 0x8e600082388f5b) (w 0x1f3a623c001188d 0x14a42c940018002 0x220c27f89b68f9f 0x13f428b88769bb3)))) (q (q (q (w 0xed42e64dd99bb2 0x142c43a4de18002 0x33c5584de5933a 0x43409f4de78186) (w 0x1b746ec8de49bdf 0x266423a885c9bcb 0x37f63648dbe9bef 0x19aa700c9451286)) (q (w 0x1b2c4ed4e0788e6 0x1d5c4e44e0f8d92 0x3400988de9c2f 0x105a70cc9c3002e) (w 0x7046144e1b8efa 0x312415488709853 0x1d1c6b44e1d857a 0xe6419f88689ad3))) (q (q (w 0x153443a4e2385d2 0x38a62738e2590f2 0x31cc294845f1879 0x294c21f875d1ace) (w 0x38c619f86b71966 0x388a71bc54510e9 0x32cc21f875d119a 0x1b54435833f0d6e)) (q (w 0x38c4364888314a6 0x21d46d988609c47 0x1d442b788c30356 0x21ec30786c10a6e) (w 0x21ac5298e29097a 0x388c1b3886306c2 0x389652988c39c4a 0x2c54294858b1879))))) (q (q (q (q (w 0x12b42ae4e298da6 0x5c415d85af1c63 0x36fc3768529073e 0x21dc71288830d92) (w 0x294c21f875d1c52 0x388c1ad826504be 0x1adc659888110ce 0x16dc71845af867e)) (q (w 0x1adc37681710576 0x230c4414e25867e 0x10fc37d875d1c4a 0x32cc132825f14a6) (w 0x219c1ad833f0d6e 0x388c2d787351102 0x347a461ca531c6e 0xaa4572811b1a96))) (q (q (w 0x2eac1cf82bd0576 0x1d7428d8e2518e2 0x32cc529843f0df6 0x159268fc33f0d6e) (w 0x108c0498e1d1c16 0x7c42ae8ae50ea2 0x138c2db84ad10f2 0x69434f82a919f2)) (q (w 0xe7c15e81710576 0x10fc29b86fb0eba 0x1b04134836514a6 0x220c30786a510d6) (w 0x1cdc46188771a3e 0x97c13285af0e6a 0xd9c19f86b71966 0x388c1ad887b06c2)))) (q (q (q (w 0x136a2d7c88110ce 0x16de24f86db0222 0x276a39ac435081d 0x43416d47378d7a) (w 0x2082461c69f0d22 0x1cc0504821821a 0xd3a572c06118ee 0x1f3267cc23b048a)) (q (w 0x1d0a68fc56d0ad2 0x1d1c4ae4d4b8ac6 0x14542594e1d8ea6 0x103a711c3bf01ae) (w 0x38961df84b30046 0x38a635c80e10971 0x30f2718c4fd134d 0x38e62e88e3785fa))) (q (q (w 0x1bb471dc6b1134d 0x38fe239859e9c7b 0x128a720c2ff13bd 0x362415f8ddf0d3e) (w 0x17c2721c6b901b2 0x12da722c5f30096 0xafc34f8e479ab6 0x392635c82410576)) (q (w 0x391631c86371c89 0x17e2725c2f313bd 0x18e431b82271526 0x393e06888809c9b) (w 0x269a728c517134d 0x32dc5404e5381b2 0x164a729c3851ca6 0x10944f28d0706ce))))))) (q (q (q (q (q (q (w 0x39447294d078852 0x394435c89a69ca3 0x394472189a69ca3 0x50a1c2c3850716) (w 0x248a1c5c141015a 0x4243dd4e5185fe 0xb9449f4e5381fe 0xe161c289230b06)) (q (w 0x24fa2c1c68909c1 0xe1461e836105ea 0x279420f84250852 0x31c45f68d06870b) (w 0xe344f286c9134e 0x1eea1c2c38513be 0x39561c581410216 0x1b3470984971bad))) (q (q (w 0x395e32280009baf 0x39663b086c90e75 0x1cec409c6d51025 0x18dc1c28e5913be) (w 0x8ac16c4e5b8c76 0x2ec415281131cbb 0x12f42c982f3127e 0x204c3a185d5048e)) (q (w 0x248c21484250ec6 0x207c4fe8dd1041a 0x1d1430186bd0dbe 0x1a943ae89e30c7e) (w 0x18dc1c28e5913be 0x397e72d89cd0c76 0x2a045d882a503c1 0x8344918e5f19c2)))) (q (q (q (w 0x1b7c40f89fd1ba2 0x1a9435e8603048e 0x278c31f85d50e8a 0x107c21288130eba) (w 0x39644ef8e5b0852 0x273431d8637070a 0x50c06b8e5483c3 0x33844d3899500ce)) (q (w 0x13d427384f11102 0xa8470c81e109c6 0x277c72d83950ec6 0x18dc31d82411cb2) (w 0x10a4212841f048e 0x36b416d41e1870a 0xa9472e439585b2 0xb62409c6cf05aa))) (q (q (w 0x395615289f51b5a 0x356246cc8d91a7d 0x279272dc06501ae 0x35c0a141e183c2) (w 0x39861e683f09cbf 0x18ec24b86db0d41 0x398e35c82a50c72 0x2792732cc71134d)) (q (w 0x18dc1c28e679cb2 0x1b4439d4e698c76 0x277a736c9e51cd7 0x30f47348e6f8612) (w 0x39c620f84250852 0x392e49f8e691c95 0x39ce352860f0dbd 0x18ec73ac7451cd9))))) (q (q (q (q (w 0x7844ea83850c6e 0x39e673989cc9cef 0x277a73bc6bf1cee 0x18dc31d8e771cce) (w 0x27d47284e67870a 0x338436b8e71021a 0x275420f84250852 0x1b0449f838503c2)) (q (w 0x399e7338e6913be 0x399c7348e7913bd 0xe1431b863b1cea 0x269a733c1e113aa) (w 0x39a47204e758a2a 0x159c3a189e49cef 0x394c5534e798986 0x3d42624aa78f76))) (q (q (w 0x359e3688d669cf7 0x50a734ce690c51 0xa8403381e71cea 0x35412382411cd2) (w 0x275436c89f51ca6 0x248c738838503c2 0xf1c73c4e539cee 0x4344da8e530be2)) (q (w 0x18ec36c89f501d2 0x27541c286390c6e 0x20745018e7103c2 0x394e73b89231cce) (w 0x1cec3a187630b25 0x18ec0c289e50da2 0x399e21484250c6e 0x39145904e69897a)))) (q (q (q (w 0x18dc36885f38be6 0x17ca722c639048e 0x394c31b8639048e 0x1eea2f9c1e113aa) (w 0x4f273ac0c501aa 0x68a73cc0c501fa 0x39f600780470086 0x27547298e4513c9)) (q (w 0x39e41d64e4583c2 0x138c7224e799aae 0x23fc31b85f51cf2 0x7844ea8639084a) (w 0x17ca2face7103aa 0x75447f8e7909c6 0x27542fa85ef1ce2 0x321c59045ef83c2))) (q (q (w 0x91c2fa85ef07c2 0x3140ad45ef884a 0x24404d813901a2 0x92c123819d0342) (w 0x7541c28429084a 0x34c41d640919ce2 0x41c04884cd1822 0x24673881d511fe)) (q (w 0x2441f084031cf1 0x75421288ff0bde 0x31c09e40919ce2 0x24473b89228137) (w 0xe2c03382a08123 0x27541c28e668807 0x24604888c503c2 0x13fc72483911cd9)))))) (q (q (q (q (q (w 0x39dc49189a7116e 0x39c41c286370c76 0x2460f089d50122 0x4e473481d51189) (w 0xe1473b892301b2 0x26d4024803f1ce2 0x7844ea809107be 0x1b2c5f74091934e)) (q (w 0x13ac27289df1386 0x11c0f38140899b 0x18dc12085f90542 0x7844ea8639048e) (w 0x17be738805f0122 0x1fc15084850145 0x35640a080d30082 0x277c27389c303d6))) (q (q (w 0x1c02f85ef0d96 0x39c420f82470482 0x2754266899509c6 0x100c3dd45ef83c2) (w 0x139c4e181eb1cb6 0x91c12086cb13be 0x13344ca84e31ce2 0x100e2f781e113aa)) (q (w 0x19c0f38e5f154d 0x100c2fc82a11642 0x90426689950bde 0xe1431c82470c6e) (w 0x2440f089d51ce2 0x11c590438589c6 0x125c2fc84dd021a 0x138c1c289b50dae)))) (q (q (q (w 0x39c431c82470c6e 0x24604881e113aa 0x2460488e531c95 0x269a0f0c0471531) (w 0x90414f40918122 0x4fa048c091048e 0x23121c2c101018e 0x159c2b7874306e6)) (q (w 0xeb2201c6370c76 0xeb2017c02f015e 0x77409d80cf0186 0x4ee1528d3e815f) (w 0x248c15d8e4f1149 0x376a266c1c1038e 0x17be2a686b5092e 0x95612a82570b9d))) (q (q (w 0xaf416080d106a1 0xb6212bc24b0482 0xf345f145f38d16 0xf4c07d8c308beb) (w 0x2a662718e3c87a7 0xb5a553c53f1a39 0x12c2194be3821a 0x280c41d85f48867)) (q (w 0x20263d688088beb 0x25f7c04b07c5 0x1b244f24c318caa 0x38f471d86ea9c7b) (w 0x39263b089e49c8b 0x2b9c4d34e459c8a 0x2562725c9e50d92 0x22047228e4f8606))))) (q (q (q (q (w 0xf0c2584e459c96 0x27946838e589c97 0x167425e86370c76 0x341c71889b49a0f) (w 0x2cec4524d078dda 0x38c629b853f134e 0x341e71d8e491a0d 0x1dac71dcbed134d)) (q (w 0x341e71e8d071386 0x2d8e2e68b6307e1 0x4f271ec6f70001 0xbac49f4e4981a6) (w 0x1cec2c983731ca7 0x18dc31d86c91c3e 0x25642ce8429084a 0x279472286231a0e))) (q (q (w 0x393e6838e4e9cb7 0x1f8c000820b18cd 0x11b437c86f70436 0x347450885a308e2) (w 0x18fc35489790c56 0x1fbc0748d9e8437 0x102424885cd027e 0x34c25984b50766)) (q (w 0x14fc45289a70bf6 0x1eea315c6a90a6e 0x19c6be83bd0716 0x70442c88c5114a) (w 0x1eee0d281c9036a 0x171c2fd862b0435 0x394a315c63f0d86 0x22043dd862b0806)))) (q (q (q (w 0xa543ac89e31c9e 0x273468389590eae 0x1b8431189d5136a 0x391472d86e70dc6) (w 0x156c427462b93ca 0x229462d80d103ba 0xc6419183251246 0x1d0c42c835506a6)) (q (w 0x86c5af856708f2 0xc0c44087bb1c62 0x18ec3ac89e30c7e 0x10a420f88ff0c6e) (w 0x27542ce82950bf6 0x1b3472289cd0c46 0x1d5c3158e650a0e 0x86e4f28d0712b2))) (q (q (w 0xd54711853706a5 0x33dc409813b0632 0xbac49f82f71246 0x188c14a82470482) (w 0x1eec4d38e45139a 0x86c27184e91102 0x2792315cd0712b2 0x18ac4f186e191da)) (q (w 0xd32315c21b09c6 0xa941a8825713ee 0xbac49f810d19ee 0x92c12082f71246) (w 0x18ac4da8e650dc6 0x138c72788811c8a 0x1b8468389590436 0x1ee210dc21b09c6)))))))) (q (q (q (q (q (q (q (w 0x12f4201859316ae 0x10a421286370c76 0x142c6f742578b3a 0x39d412b896b136a) (w 0xa9435983191c9a 0x24fc4918cf7181e 0xa5412082eb05ee 0x11cc68389590eae)) (q (w 0x1b247278881132a 0x90610d8e450c4e 0x1c6c0cb8179014d 0x1d645bf8dbf14ce) (w 0x18d431b863b0d5e 0xf0a048c6c90122 0x34c259814300c2 0x107c29b89a70a2e))) (q (q (w 0x29e72788810436 0xc6419182090999 0x282c053871318ce 0x1aa431f866d101a) (w 0x2314452809113c6 0x7240da81c110b2 0xa5472285fb034a 0x121c68389590eae)) (q (w 0x11cc212859d083e 0x350a048c21b132a 0x248c68e82a50ace 0x18fc17b8e310d42) (w 0x1b8c4f184971bda 0x2a6447689a7136a 0x24412084e309ca 0x92c12386370c76)))) (q (q (q (w 0xa5472285fb0c72 0x11cc68389590eae 0x393c440821b132a 0x2464f289cd0d92) (w 0x270c364875f1c75 0x3062048c9e50122 0x83470a40a78766 0x1c2a0bcc6ab0b8e)) (q (w 0x31e20cbc6f70a4e 0x86e2d185a70a72 0x1c32120c6f91c79 0x39ba123c6f9063e) (w 0x2dca125c8810122 0xa3c00042578a7e 0x18ec36a87b2851f 0x9c25944038c6e))) (q (q (w 0x133603a89c2883f 0x2562315c6790bb1 0x18d604889df060a 0x303c49180911c81) (w 0x109431a84030b26 0x12f42ce824b0852 0x24454089e5099a 0x3ee07d87768497)) (q (w 0x269a10fc21f07a5 0x92e12589b51cc6 0x2a021e9c0d7027d 0x277c72880910496) (w 0x77c72440918122 0x100e1568b968497 0x109602182810455 0x2ec44fa86d913b5))))) (q (q (q (q (w 0x13361b386168853 0x274230bc6f90e19 0x24a231ac9391986 0x276a31bc8b114ba) (w 0x18e616e86d90daa 0x230231dc3c9082d 0x80c54246e1981e 0x1b8e04882a50c72)) (q (w 0x28d411380c511bd 0xa9437186391a72 0x213a31cc9bf1392 0xcf442747b3868e) (w 0x34455b47b981a2 0x1b8637089368f77 0x24aa18dc31b0c2d 0x1fbe4ae88910f76))) (q (q (w 0x21a444285af110d 0x1ee60ef87b89027 0x21b242cc36105b5 0x2ec44a147ef8fde) (w 0x80c126488193d6 0xb6c16e835706ba 0xa9456548a58122 0x11242258666918b)) (q (w 0x112e3f7890e8893 0xb823f7c6d510b1 0x294c4e348598daa 0x251247fc9c91236) (w 0xaea491c9291986 0x248c4f5493f982a 0x684231874292b3 0x5460a880b892f3)))) (q (q (q (w 0x31e420b842f0cd9 0x1b541b08ca4932b 0x1da63b489c8934f 0x26d6102820305b1) (w 0x1d6e3ae875b12a1 0x1d6e3ad876912bd 0x1da64958c7b1169 0x270e36a83610e79)) (q (w 0x206a4e6c0431b29 0x1b8443c49d58212 0x243c37d89c28dc3 0x22d24efc929121a) (w 0x278e436895f181e 0x24a4487875d13bd 0x7ac0f2839a93bf 0x1bd439c49e58122))) (q (q (w 0xd6e048835a93ef 0xd62126c0910499 0x2443f843598122 0xce604883388fe3) (w 0x2d6a19ac0910669 0x2445d04a818122 0x2a2e0488a8a9533 0x30aa2b1c0910ac5)) (q (w 0x2444f94ab78122 0x2c6e0488b1a93e7 0x1dfa5adc0911825 0x2445f3477f8122) (w 0x2a160488a8496e7 0x2c025cbc0911799 0x2440064b018122 0xb1604882c4801b)))))) (q (q (q (q (q (w 0x2f72497c091125d 0x24463b4ba18122 0x4e0488012979b 0x33ea00bc091002d) (w 0x24460e4bdd8122 0x79604881e497cf 0x34f20c9c0910325 0x2446d34c138122)) (q (w 0x2fc60488bf09833 0x31ba60ec09119bd 0x2446e24c2b8122 0x31be0488db098b7) (w 0x36ea5a3c091168d 0x2441334c778122 0x104e048841284cf 0x3752654c0911951))) (q (q (w 0x2446a54cdf8122 0x2460488ae499ef 0x199c336826f0cad 0x24a4266891e95cb) (w 0xaea266c8b1121e 0x3f440d4cfb9502 0x278e4f1892a9a0f 0x1b541b08b190729)) (q (w 0xcf465b4d3d854a 0x27226a1c9451156 0x244a370c91b0dc2 0x27340d04d4b801a) (w 0x4141af82d705b6 0x303c45549cd854a 0x19b26cac88f1112 0x31044184d9f852a)))) (q (q (q (w 0x319c5b487129b4f 0x8e611c832c96d3 0x1adc162cd090589 0x23fc4a8432d867e) (w 0x36c64ef892691ff 0x36ee00680171061 0x2da26dfc747174d 0x18fc36f881f1416)) (q (w 0xcec1ad4b698e8e 0x8e637c82389b8b 0x352a6eac33d1155 0x369a6a5c0170026) (w 0x81400580110406 0x10bc3334da7802a 0x29ae0ea8a6a885f 0x40c04583150341))) (q (q (w 0xc563418a708117 0xb02538c0710065 0x31ca6f7c2050402 0x35240d04e1586ea) (w 0x1b441ba8d9a9c63 0x174e31f85d29b37 0x2f4e1018bd305b9 0x68a71dcda717e1)) (q (w 0x68e6a486610846 0x38f61b783690499 0x2982720c81310d9 0x22044934a619762) (w 0x2dfc22f85929103 0x4c00c4e4598e6 0x2982724c00d002e 0x2ec443680e9054a))))) (q (q (q (q (w 0x8242e74a6181d2 0x80c56588d29c9b 0x36c4384acb840a 0x250a727c8610192) (w 0x4c6dd49d593aa 0xd5e1ab824c9b77 0xd5a728c6550cd5 0x1b644fd435786ba)) (q (w 0x43c08988de9ca7 0x38f45a5824c9cb7 0x3996132824c9cc7 0x8044678b311205) (w 0x44c0878ab09ccf 0x33fc52c8ae09cd3 0x39b65ae866a94b3 0x39be607856f118d))) (q (q (w 0xa9451a88a50efd 0x1c08480e49ce3 0x2c6c5e040e5815a 0x346446b4e75857e) (w 0x29463ac8a509a33 0x2ac273bc63f1239 0x25ba73cc0fd0206 0x213273fc47f0906)) (q (w 0x1f52426c24d168a 0x4fc0a180e9034a 0x2c6c3498e149d03 0xaea70ac2bb0582) (w 0x30da741c0d1066a 0xcdc19f8def1c2a 0x385616086930576 0x3a16531864f10dd)))) (q (q (q (w 0x395a3eac1af0fa9 0x3f44894e578c86 0x3a26130839e9d0f 0x3a2e2a18551002d) (w 0x22c4746c3671209 0x1f562b787d49d1f 0x1d0a55ec6af1579 0x4d4291465d8cba)) (q (w 0x3a4e1688e0c9d23 0x3a3a74ac5290ab9 0x341a747c5670ade 0x11441f34d078206) (w 0x386a208c411082a 0x3f44144e1b879e 0x19cc59b4e978206 0x39363f98e4c9d33))) (q (q (w 0x103a74dca930759 0x2ebc4f74e9d88ba 0x11e42d44baf88e6 0xdb45a54e9f838a) (w 0x2d2e1b98b3886db 0x3a860ef8a99073d 0x17e2751c70514ad 0x1d5c6bb4ea587c2)) (q (w 0x3a9e14c8d729aef 0x1b4432d837516fd 0x159c63d89e89d53 0x201a755c56f118e) (w 0x36ea756c0fd0206 0x1c7a6ddc5890b1e 0x2d742d343398672 0x28644504eaf8cce))))))) (q (q (q (q (q (q (w 0x188c5c24eb1912e 0x24c2759c87310fa 0x1bcc375851f0d9e 0x3ade1a28a449d6b) (w 0x266c1ad825f14cd 0x77c28f839b11c6 0x3ac46b7834515c6 0x189a758c6af1c1e)) (q (w 0x35bc3758eb98a3e 0x3ac675885d50d5e 0x1c7c12f85590c9d 0x147c1a28ae31492) (w 0x1a34364899b1156 0x292635787051d62 0x31ca758c05716a1 0x31ce37d873b08be))) (q (q (w 0x14a413281351c29 0x15746098e85058a 0x294c19f8a6714c6 0x292453988e302be) (w 0x147c28e86af0dba 0x2f32162c6c91ade 0x764497839d0666 0xcfc55c4a4986be)) (q (w 0xa0c16b4a738ece 0x24a419f8e089c2b 0xd6a75dc6990df6 0x2b8c533839b04be) (w 0x175a571c34503be 0xa0c33045d78d86 0x359e32d8d669d7b 0x4a60ea81050251)))) (q (q (q (w 0x359a75fc0870145 0x359e4f9834306b6 0x1b541b088171ca9 0x4c3e94ec1854a) (w 0x25ba761c017001a 0x5fc0c1814f00f6 0x5fe0dc889c80f7 0x3ad2762c6cf0dd5)) (q (w 0x2dfa75aca951d72 0x1dc75f4ec78cc2 0x7346a0824d0cc6 0x350608281408cc7) (w 0x7741de8c630281 0x3b1e6398ec69d7f 0xd3a5e8c6c317a1 0x27fc6cf434f8616))) (q (q (w 0x30c63298c309d93 0xdcc0828e3106f1 0x2db60678b6c9c63 0x3a92299c53302b9) (w 0x2360468089050e 0x260a143c6af14c5 0x1404604498381a6 0x208627f882094c7)) (q (w 0x343227cc4f90bdd 0x13fc1c245ef8c22 0x30263a38d82870b 0x2c5a3fbc4e90fed) (w 0x1a8c6b44b178d62 0x33de36a8cf69a1b 0x30a26b4c4fd1bad 0x1aac5d64c298e9e))))) (q (q (q (q (w 0x5e62fe8178975b 0x2f4a6c1c6a51b7d 0x1aa42e94bd3840a 0x213619a884c8ba7) (w 0x2e9a6dfc2c71c75 0x1abc7424ba78d52 0xfe635c83f89baf 0x2422fac6c30be9)) (q (w 0x1b1c10f40918016 0x27963b189e4843f 0x35da045c00f0115 0x1d745714d778392) (w 0x18b63168e5695c7 0x232618c62f1861 0x37bc3bf408d8502 0x36e63618db88eff))) (q (q (w 0x2eba71dcdef1ce9 0x13a43ea4baf89ca 0x329e3a58ca68fab 0x265267ac61119e9) (w 0x1a945b443a38746 0x143c3488c5e932b 0x2fb4346854d0e36 0x2425b4c7650d5e)) (q (w 0x108c045409183ce 0x27360ea89cc8117 0x329a3eac0ed0fa9 0x1d2c67a4ca78d52) (w 0xe8e63f83a299eb 0x2f4a4cac60f1329 0xb1c7338acb025a 0x205c1ca83731826)))) (q (q (q (w 0x1b3c158875911da 0x7740a14acb854a 0x25143648d6e97a7 0x23341cf4c7f9256) (w 0x1a6417048cd8e3a 0x17747314e578d1a 0x326453345dd9c7a 0x299c5e78e649933)) (q (w 0xaf640b8b73057a 0x672404c8090cad 0xa9415e4e63829e 0x71c43042bd8d6e) (w 0xcdc5e74e658382 0x99415d43378d6e 0x163c1ba865c9ccf 0x19762b38d9a86eb))) (q (q (w 0x20a273ac30710d1 0x6e44554e858226 0x39d617d8e749d4b 0x1ba2743c1031d0d) (w 0x186448e4ecb8a26 0xbdc18188689d9b 0x25343b38b849d9f 0x39b673685a69da3)) (q (w 0x2ab6065849b1559 0x2cd2769c7051499 0xd846394ed58a6e 0x159c2b784cc9daf) (w 0x22c45248846899b 0x20276cc1af038a 0xa5c04a8e0704ea 0x1ddc524878d108e)))))) (q (q (q (q (q (w 0x49c07680eb1162 0xedc3cb87911022 0xf3c1e487ed0fce 0x13a458985a719ca) (w 0x16430988cf1222 0x35bc51c8ed908e6 0x243448784cd0ece 0x175417e891d119e)) (q (w 0x246a266c6cb1d9e 0x133417e891716d2 0x159c4d38886899b 0xd140df88608f1b) (w 0xd7c524839b107a 0x24ba703c1a510ce 0x6cc430883d068a 0x69470388630356))) (q (q (w 0x1e3c3d04e0790ce 0x9c422682210102 0x2547588237006e 0x292441e805502ee) (w 0x11cc30f886710c6 0x221a01bc86b1c0e 0x15142a98c3d1dae 0x19b431e8a3110ea)) (q (w 0x169c3f388110e0a 0x206239886d0f1a 0x1bc18e878b0f55 0x21840a2816302ca) (w 0x21fc02285370aae 0x5166b38a4480df 0xedc1da806f110e 0xa5c5898ce50792)))) (q (q (q (w 0x20411a828d0522 0x1e743c88b0d006e 0x169c3f687e5169e 0x21ec106878d1c0e) (w 0x144c43c861f08e6 0x1bb45b48eb309c6 0x219c43a886d0ece 0x1b2c266886910d6)) (q (w 0xde7678a870baa 0x2f0a037c02d0965 0x25f450e4037806e 0xb72040c6b50df6) (w 0x30f20b1c2050406 0x88676b85450aa6 0xdc138c6dd1785 0x1c406e8182806f))) (q (q (w 0x63c66f80a2863b 0x21c0d0444d829e 0x15142a9896e810f 0x1c40e8844c899b) (w 0x124c2f787cc83a3 0x36ea226c4c5188e 0x1b440a28ca50aa6 0x1ad446989451916)) (q (w 0x32c48945ef9166 0x1e363118b088f17 0x1e3e36586231d95 0xce23d0c2f1006d) (w 0x21a219cc6b50aae 0xdc3d087ab85ca 0xfd41da8e1a806f 0x143c50b47a187ee))))) (q (q (q (q (w 0x184c4c847658eca 0x3aa419c497d8c3e 0x163c6fe43398df6 0x10742c949918cb2) (w 0x30dc4c28a178832 0x2c2673a890e9463 0x352c2a98b4f828a 0x1b4463d8c730b12)) (q (w 0x245c4678a89124a 0x30de17e892906e6 0x24a461b875d1611 0x2432584c2fd124a) (w 0xbf44928b0905ea 0x30de2a98d4a9613 0x233c48b854d169d 0xbf449289291512))) (q (q (w 0x2a244678b4e987b 0x2d3e17e89251252 0x19c45628c4f0dbd 0x14dc3fb87d50fca) (w 0x249427786bf169e 0x2c244588c3d1236 0x18443334b0985fa 0x169c3f38811123a)) (q (w 0x2d6c5bf85670ca2 0x28cc04082670c7a 0x24a437d88cf0e0a 0x151461b4a3388e6) (w 0x22340dd8a33169f 0x233c4c88ea90672 0x1e3c48a86dd0da2 0x243a19cc9290eb2)))) (q (q (q (w 0x264646781451d9e 0x1f341f586410861 0x5840a386110f42 0xd543bb8187123a) (w 0x223472280bd017e 0x264429b85570a8a 0x1f8c3f2879f161a 0x169c1e783c90fda)) (q (w 0x248425e84731726 0x1e3c48a86d11222 0x6bc07689290eb2 0x13a419c88b10ade) (w 0x2c243b2891b1512 0xbf401b80bb122e 0x2f624a8e7a806f 0x51205fc037110d))) (q (q (w 0x1ad4433875d0442 0xba443541478da2 0x61e17b886c82c3 0xb944354147828e) (w 0x21d443481470443 0x131201bc0bf006e 0xd5c3f840bf8fb6 0x2fa476b837a828f)) (q (w 0x1b2c37643399ace 0xfae36a8ed6879f 0x75450b84cd1309 0x1b546df89a71dae) (w 0x1ad43a284bd17ee 0x1d5c4ad89e90df6 0x139c274859d1106 0x2a541728c7e8863))))))))) (q (q (q (q (q (q (q (q (w 0x133635a84e30e8a 0x10c23b2c8ed12bd 0xd6a218c757099a 0xaec18a8c7304ca) (w 0x27a419f8cb317d2 0x1ad43a2875712b6 0x1a4c46c44cd9206 0x2a0c266479f8d22)) (q (w 0x139c2748883124a 0x2c5c49447db8862 0x39023f8c74511da 0x1c143f888d98eae) (w 0x138c27484310fb6 0x39142a289848863 0x269c1b087db942e 0x1fc637d86b50daa))) (q (q (w 0x240c15886d10671 0x12f43f8837a8673 0x26463a282b10b3a 0x28ce2ca8ac71ba1) (w 0x26440ea8dbf06f5 0x26463a882b112b6 0x3b1a563c75113d1 0x1d5c4c84b098506)) (q (w 0x26463a88bfb158e 0x2d6e2fa87eb0985 0x30de348869f05b1 0x133261ec21d0be9) (w 0x3b045a044cd81b2 0x2d0263fc7450baa 0x31fc4eb86d11dae 0x1d5c4ad833f17d2)))) (q (q (q (w 0x1d4449284cd0e8a 0x35ba266cac71322 0xb9c43e49918a2e 0xec03f80a4958f) (w 0x7c41568bf5023a 0x285c5f88c4105ae 0x1f6c6de407f9b7a 0x1bec2ce86b5097a)) (q (w 0xb9c43347db8d92 0xb9417e886a98ff 0x1f6c364899106c2 0x3e4078886299bf) (w 0xd84178890c9b77 0x264466f88130fb6 0x21b266fc6c90e0a 0x1f6c2664e078eae))) (q (q (w 0xc2c51847db8e8a 0xc2e37d86b50e3e 0xdde11d823f06ed 0x375a518c7571255) (w 0xc2c2ab8377069e 0x1ad425e8517152a 0x133466f86c90b3a 0x381a185c7db0e8a)) (q (w 0x337c185837785fa 0x1c82185c745099a 0x243a390c7931406 0x337c18587db8eae) (w 0x28ca185c4cd0e8a 0x21ec43586ad041a 0x2b1c49d4a3385fa 0x31fc2f74a339466))))) (q (q (q (q (w 0x287431e8a33028a 0x51431345ef8d6a 0x23b455e89b50a26 0x1b244c886b50bde) (w 0x51637d8e590ca2 0x1a8425c80b1055d 0xd9c0c281448163 0x5142a98e36828b)) (q (w 0x16243648c731322 0x200a0a2c3671b7a 0x3c42ca8491017e 0x2c6361890d0162) (w 0x36f45f8818b14b5 0x172405880bf86ce 0xa0c48f843b123a 0xccc4f98d67143a))) (q (q (w 0x204c6a582870aa6 0x16243288145119e 0x36f472c8c730ace 0x1ad438283671322) (w 0x1742058c6c90df6 0x13343a281458d92 0x10ee3ab88d68667 0xc2c058833306ed)) (q (w 0x1f6c3a28431099a 0x10c4266830b0162 0x3a46f140b18e8a 0xc2e16c82db0432) (w 0x221c28b8a9515fd 0x2c426686b50e8a 0x2c6058892905fa 0x399a199c5130c4d)))) (q (q (q (w 0x23b44378dd7095a 0x23621bbc33f14a6 0xac42668b1705e2 0x10c63a280b10e0a) (w 0x10ec2188c131461 0xdde05884cd06ee 0x1c72218ca730dd9 0x3aec15d843b98d6)) (q (w 0xac46178553095a 0x17be35a8431067e 0x16741bb8e1712be 0x2c63a284cd0162) (w 0xdde15d86990875 0x24da21dce1712bd 0xecc4b144cd87d6 0x1f6e275898e8e3b))) (q (q (w 0x85246cc21d15c1 0xcfc1528cc915b6 0x287606c82be92c7 0x20ec26187eb15c1) (w 0x38623f5c3cd1406 0x243a518c5450aa6 0x23fa519c301060e 0x29ce4e2870505fe)) (q (w 0x24da49fc0d9127d 0x28c41f58ac785e6 0x1d4c4a8874514e6 0x29ce05889c51392) (w 0x19445e8867f0bad 0x29ce03a8a728baf 0x2612570c0ad01c5 0x1ad43a289c90df6)))))) (q (q (q (q (q (w 0xb9c49b49858162 0x2dfc43c8283017e 0xd6c4c88e4513e6 0x23fc3648081148a) (w 0x1d1425e87051392 0x2c44778a730d6a 0x23fe4c2841d06fa 0x3b3a4c2c5171529)) (q (w 0xbac49b89851832 0x254470b88ef0d6a 0x2c4539874511fe 0x2dfe36489c891ff) (w 0xfac4e44bd19322 0x2f4443c82f1126e 0x23fc5188a730e8a 0xc0c43c48ff8162))) (q (q (w 0x254470b814517a3 0x2c4539874511fe 0x51628b86f28163 0x264a47fc30312a1) (w 0x2c24c9c61f0c0e 0xaea058ca7316d2 0x10c6218832d1d22 0x245c1728ccb1265)) (q (w 0x375c132825f0862 0x2af43138d6710de 0x239c3a284bd135a 0x267c3a889a9150e) (w 0x1d5c4a644318162 0x2c44cf843114e7 0x159c261443180ea 0x2c43a8899e97e3)))) (q (q (q (w 0xb1417888749833 0x26a421883e905ca 0xb1605887451832 0x375c05f834500fd) (w 0x8ec141827d0816 0x39647638abd1a92 0x24cc54a83611d6a 0x239c25e85d5058a)) (q (w 0x1bec543843107d2 0x2c460c89a90d92 0x188c768407f8e8a 0xdf4218807f1346) (w 0x2c460c89a9150e 0x267c53980b1135a 0x1f6a03fc0750162 0x6ec43e40b189ce))) (q (q (w 0x6ec44542c59142 0x388c09d434590ce 0x22ac63d888e8817 0x1f6e0da8dd28863) (w 0x29ce06c8a5f0965 0x24a43f8812913e5 0x27ce1bd890f119e 0x235c14982bd12bd)) (q (w 0x1c1472089f3067e 0x1b7425e82ff0612 0xbfc617892893e7 0x2332522c6b5148a) (w 0x30660d286b50df6 0x6ac42f8ab71195 0x306448588ab08f2 0x36c260cc5a30b3e))))) (q (q (q (q (w 0x30642b382ff05e6 0x317436f88270fd2 0x139c35f807f0e0a 0x29142a985570a6e) (w 0x6941964c198c3a 0xcb629b807f0b46 0x1a9472080d90c69 0xac436f830905e6)) (q (w 0x36465289228c6b 0xbcc55c8e411916 0xcb42b3856f0612 0xac431a88270fd2) (w 0x1fc3828a451832 0xcb630e84e70d7e 0x119c4258c8f1169 0x167c0d281bf0356))) (q (q (w 0xbcc3b446358b46 0x328c31a85670ade 0x151412f87e91122 0x9a441385370aae) (w 0x1b7c38f843f0c9e 0x257c35286fb14ce 0x1ad403f832d12a6 0x27cc30e84e70d7e)) (q (w 0xe9c260432d860a 0x2a344ac43a5874a 0x96c14f43a792be 0x2fcc6b9885e8c6b) (w 0x1da611389868c9f 0x246a491cd09119d 0x12e24acc33f05fe 0xc144a8498781b2)))) (q (q (q (w 0x25424acc32d12b2 0x28c418282f3099a 0x1ad44e486fb0e3e 0x2872196c959065a) (w 0xdde35a80d906ee 0x133606c81051ce1 0x256602983b718d1 0x27ce32983d1146d)) (q (w 0xee2263c495098d 0x12ca029c3f100a6 0x1843e94a1d81a6 0x94438c8a728fa7) (w 0x1a9415f81ab0062 0x3644f184cb0276 0x243c2258953054a 0x1ad4382875d0526))) (q (q (w 0xc2418282ff0dba 0xc141d3444b85e6 0x112c17982ff0e0a 0x39042ce832d0d7e) (w 0xc2418282ff0e0a 0xe9c3ae89e28897 0x159c2b789df1c82 0xc24179844b0e0a)) (q (w 0x167419682ff060a 0x22ac0d588ca874f 0x278e06b89128897 0x3ea522c3c90899) (w 0x14c1fa40f581ea 0x22cc4d388b480a7 0x1ddc07a84c681f7 0xfc41db83b51a3e))))))) (q (q (q (q (q (q (w 0x20ec50183cd043e 0x3d641387c9103a 0x3a1210fc6a50dbd 0xdc43e44c7821e) (w 0x145450e4a7380fe 0xe9c3ad832c943b 0x2d82196c075060a 0x2a3444343a78932)) (q (w 0x103c10c8b8a8eb7 0x2d8607088709573 0x265a522ca450985 0xdea5c5c9c509ca) (w 0x3b1a60cc2c7028a 0x1b541b087f10252 0x5144ad894113d2 0xcb425e8ea31832))) (q (q (w 0x180c7648dd08253 0x2494073890c828b 0xcb409482f705d6 0x189c6db41298c4e) (w 0xbc43d546038d9e 0xbf4301886a8f57 0x2f0c1968ea3097a 0x24323f8c1290f56)) (q (w 0x2f0c3d587f10c06 0x4a419684bd1d46 0x1fc63138abc8c07 0x276a582cb051105) (w 0x1d644cd4c198eb2 0x4a4767860298d3 0x8bc1c1412980ea 0x3a41aa87b51bc6)))) (q (q (q (w 0x1a441f2830b0fd6 0xddc2a98c2e845f 0xaf41494377867e 0xcb4481837713d2) (w 0x2c4c75589408707 0x220c02c82f10376 0x2e2c45384730706 0xf34196807f138a)) (q (w 0x2cac436434b8696 0x4a461685ef162e 0x17bc6168b7b0c4e 0x4a44c986270696) (w 0x70411784b88697 0x229c01883190e32 0x1eec26582bf000e 0x1ad403f80d90276))) (q (q (w 0xa9419689cf1206 0x220a117c32d1cde 0x1dcc305822f0606 0xdf409489c51716) (w 0x8be196834b1d46 0x1a4418a87190969 0x1ad406c8517177e 0xe0c1818b048707)) (q (w 0xd2c7518627045e 0x2dea117c129065a 0xd2e31385ef185a 0x275c0948b1710fa) (w 0x275c60c822f065a 0x21ca117c32d045e 0x265c0948b170696 0x265c634822f065a))))) (q (q (q (q (w 0x4a603a832d045e 0x33241328a6713d1 0xdc5a0833f12c6 0xcb409486b500fe) (w 0x249419c89e8845f 0xcb4094822f06ee 0x249415e89e8845f 0x8bc4ad829305ee)) (q (w 0x932117c32d1206 0x2a0c51a85630b62 0xa4c19b8883054a 0x295c4f4837d0606) (w 0xcb448186b50e0a 0xbdc52b42bd8562 0x4a438282bd124a 0x304a117c22f065a))) (q (q (w 0xc0c435888710ce 0xaf603f803705d6 0x20fa19bc129045e 0xcda19cc1c10392) (w 0x4a411786cb0ba2 0x13942748872866f 0x1a7c65084a28697 0x36428b82bb1c12)) (q (w 0x1a7c6ad84ca86ef 0xd2438c8a470966 0x145c35a80d906ee 0xaf615e812886ef) (w 0x1d6417b83771251 0xaf61178337057a 0xcde15e8ed3045d 0x17bc46b8c1312bd)))) (q (q (q (w 0xdc2f7886d16f6 0x8bc19b82bd00fe 0x1b2c19b85d10252 0x198201bc129045e) (w 0x43446a412988b6 0xaf628186f2845f 0x4a219bc06507a5 0x135c39e873906e2)) (q (w 0x1d7c6a986850d12 0xf4e36d85030afa 0x306c437828718d5 0x1a2426b43e596e6) (w 0x180e3598a948bdf 0x2cda3b9c6230be1 0x1ed60dd853f0652 0x329a2b8c5710b49))) (q (q (w 0x19cc22647eb8a7e 0x280c40884490e1a 0x1f9c5c989fd1416 0x15bc00d87e30fc2) (w 0x3fc45e87df1b3a 0x269407481050212 0x1aa43a6861112ca 0x112627284730c7e)) (q (w 0x113631f86130cd1 0x582334c27f184d 0x81c35041618602 0x12c170470d840a) (w 0xb8634185f28097 0x1f7a2f9c5771385 0x2ec44d6486f865a 0x25961ea84d692c7)))))) (q (q (q (q (q (w 0x25924d2c9fd1989 0xb624b2c57b0a02 0x1b6c08f47798ef2 0x299e3698aa8823f) (w 0x2aa6228801307c5 0x17ba582c6af1a9d 0x1a9c48b45ef8d06 0x1c44337871296e7)) (q (w 0x137429885968cdf 0x1154243453189b2 0x151c1d347118e86 0x30663028e60874f) (w 0x309e08c81110755 0x12cc25b852b0ac1 0x19c48a4c2d8d72 0x3f44224c2f908e))) (q (q (w 0x31a603380651082 0x22ec42880fd0fa5 0x50c09e8d8918d2 0x1a2c34f8e028fa7) (w 0x1ae406f8dc890a3 0xab408880b898d3 0x1a7c26b40b9893e 0x8e43854c6b8d26)) (q (w 0x29bc15f42398cde 0x31fe1588319064a 0x323e35980031359 0x1ccc1c7818d05a5) (w 0x353c45b8dc703c2 0x43416e8c1f0d66 0x39c20c6c6cf054a 0x307c0c68a350ac6)))) (q (q (q (w 0x239c4ce8de5021a 0x1acc15281250d9e 0x11e40528852831b 0x8ac0a2828108ce) (w 0x262c31189a31846 0x2684354863f0892 0x6d43ef8029004a 0x22f44d580ff05b2)) (q (w 0x1d64542856315f2 0x323c4cf88e71696 0x180c3a28bbf031a 0x8243678d63146a) (w 0x382418c86b30582 0x2682169c9ad054a 0xa54192853f06a6 0x25344d687591356))) (q (q (w 0xd540f081a5071e 0x22dc07282d505ba 0x180c1698a6f01a2 0x267c15282b10d9e) (w 0x18145ad40e5991e 0x28d2169ca03079a 0xb6416e8563025a 0x2d0c6cf438f854a)) (q (w 0x169c3f388110c3e 0x2be44d581b508e6 0x11262b787450eb2 0x22dc51a856317d5) (w 0xa9411382250bca 0x25343928898844b 0x1f842cf8d9d0a7e 0xa943a5847305a6))))) (q (q (q (q (w 0x26ac11289a30ade 0xe3c2248ec507ca 0x1b3c4738b4b117a 0x323c4cf86b3054a) (w 0x1b7452084e3031a 0x3964d680e5024a 0x1cea0c6c2f715f1 0x89634c82cb0bca)) (q (w 0x1bb4342868b15f9 0x26b417b8af9129a 0xb2e07289170d9e 0x245c165818d0de5) (w 0x63437542cb81ca 0x63607289170d9e 0xe6c29f8a991131 0x1fbc1b08c670262))) (q (q (w 0xbdc333894d101a 0x19443d3820d0c7e 0x1a2c37285eb1342 0x26ac3a5818d0d0e) (w 0x245c36788e7157a 0x14744cf847301ca 0x1b741658a410c3e 0x2bf20c6c9ad024a)) (q (w 0x96c1268b45061a 0xd84550839d0736 0x239c0988b9904b7 0xd8411282d685a7) (w 0xb4c17b894d0fde 0x26b4165818d0dce 0x63607289170d9e 0x1c3c165c6f70c59)))) (q (q (q (w 0xb2a169c53f195e 0x39457942cb8df2 0x1df414a83a281cb 0x396422f8ebc861b) (w 0x1fbc16b8699120a 0x26b4072894d06c2 0x378c4d0438f831a 0x3a40c689a309ca)) (q (w 0x4344ce856f0432 0xe8e1c78105117a 0x2b342cd87a70455 0x63436789ad15f2) (w 0xe3c166894d0212 0xe8c09286dd1482 0x1dac611839c8747 0xb341d1899f1582))) (q (q (w 0xe3c0c686cf059e 0x31044d642cf929a 0x1dac1d1ca950d16 0xf96167894d0a3a) (w 0x11263a5807f1355 0x214c1ce82ab1799 0x26b40d983611882 0x4c41e684731726)) (q (w 0x3a409288e71482 0x112408288bd0ade 0x25322f5c10d133a 0x17aa1d1c2cf0746) (w 0x268c36e83a309c6 0xb3c4a6838f031a 0x39457c83e5133e 0x2f6c63e84c281cb)))))))) (q (q (q (q (q (q (q (w 0x1a6416d418d9406 0xe3e056811c859f 0x148c43a8603167d 0xe8e07284bd07d2) (w 0x2be4072830310e9 0x267a1d1c0750746 0x167421d43e5865a 0x162c2c28d4a8877)) (q (w 0x246419689168bd7 0x14dc2538e808dcb 0x24fc46744a78922 0x90c10086a30d4e) (w 0x1acc45b82c08487 0x24fe1008011040a 0x3b1a560c2e51225 0x2e4a579c6c90eb2))) (q (q (w 0x2bf61e6847309ca 0x24fc48982f7100d 0x5400580111206 0x1ad4386493f90ce) (w 0x14142e04b3f892e 0x2e6670183c296b7 0x81417d84cb119d 0x2c40387df0402)) (q (w 0x2cfa5f5c0150022 0x14dc3374b3f8df6 0x2fac49f4c7d8966 0x35e426e493f90ce) (w 0x125c36d810d1042 0x172c63e4beb89fe 0x1b4c59f45cb8766 0x31f61948018967f)))) (q (q (q (w 0x323e3588acd1215 0x242a652c45107c5 0x32be49f82e51b4e 0x233c19f86b71245) (w 0x233c26588e69997 0x8041028caf19bf 0x15f45ad4caf90ce 0x18fc4794b5b8ec6)) (q (w 0xdf4181893e9a13 0x347c5e288d69a3f 0x4400580151062 0x241c3a58666978b) (w 0x1b2c2fc80370ca2 0x11cc1f482070406 0x1d4436f42038c22 0x23dc32082031562))) (q (q (w 0xf24406881f0f9a 0x124c3ef83c7079a 0x130c62389fd0ce2 0x2c00a8a45098a) (w 0x1b1c47e88dd0022 0x87a103c611178a 0xdc473421f8ea2 0x2d4422e8b8c8c83)) (q (w 0x21141e383e108a2 0x1f7c14582970406 0x1904483863f0cda 0xfa4008800b002a) (w 0x20443e384bd08e6 0x207410f89030fb2 0x2f1436386111406 0x2e3446c88da971b))))) (q (q (q (q (w 0x2c00a85a7034a 0x1f6440084730022 0x20065e28a030fc2 0x2e363a5807f120d) (w 0x240c4fe880d0405 0x241c31f8af10b9a 0xf341db88f7006e 0x19c433f87df078e)) (q (w 0x200426284c3040e 0x4400580150c22 0x2e345e286c707d2 0x132c560420391e6) (w 0x440058201040a 0x3c443388e7002a 0x244a101cbc50406 0x167c29b88f105d2))) (q (q (w 0x90c36f88270fd2 0x1d4468f88d708e6 0x1f7c5e286c10c36 0x5400582031056) (w 0xcf44f042078022 0x81c1a282e9119e 0x167c29b87df092e 0x94441381a50fd2)) (q (w 0x1b043e886a5043e 0x11cc1f487510c36 0x20ac5e28d1f11ae 0x4400a800b0406) (w 0x282c684866e840f 0x1d2c29f859f0fc6 0x346449189070632 0x11cc46786b31996)))) (q (q (q (w 0x81c4818d1f11ae 0x392a121cbc505ce 0x2b34381841d0a5a 0x125c35883458e1a) (w 0x219c2858d6f0fbe 0x81c48186cd0486 0x2c00a82031056 0x235c1f482490022)) (q (w 0x323c46b42039a3e 0xc641cd42079a3e 0x282c445897b039e 0x199c516880d0a7e) (w 0x1cfc48286510dea 0x242c457876106ce 0x81c27e88eb0ade 0x159c68f88d708e6))) (q (q (w 0x1aa4308874b0406 0x2c00a87d10c7e 0x2e9a103c9070022 0x1d0c3bd86f50a7a) (w 0x195c1b386d1100a 0x15bc07a88af11ee 0x347c46b88fd11ba 0x282c0cb8567178a)) (q (w 0x113c32886a9103e 0x19b4333826f0406 0x1d2c30888251022 0x21c207ac63f08e6) (w 0x20ac27f824385ea 0x44005801501ea 0x242c5e286c11a1a 0x46c61c88ce8caf)))))) (q (q (q (q (q (w 0x15cc0008185048e 0xf1c1f883b3076a 0x125c50f86d309ae 0x195c48580f51056) (w 0x199c127844f04de 0x1f2440881970cda 0x209c41289fd1416 0x2ac43608d0d103e)) (q (w 0x1844354863f040e 0x4400580150fa2 0xb1c23988fd11ba 0x1d2c1018567178a) (w 0x190447540f5920e 0xfa407a890b167e 0x35bc1a240f591ce 0x20ac35886cd092e))) (q (q (w 0x139449f89030fbe 0x3d427184f309e2 0x44005801507d2 0xbfc48940f58492) (w 0x219c17f8cde832f 0x2c5588201040a 0x2ac41848011002a 0x80e00880150016)) (q (w 0x239a103c5391a41 0xe244da42498a26 0x248c41886030d9e 0x1ac417e82f1119e) (w 0x44005801511ce 0x238c1018caf0492 0xc0c40340f581ea 0x44005801501ea)))) (q (q (q (w 0x184c3e840f5995e 0x3d403a88ee8407 0x9262a784b281eb 0x132a127c57d1889) (w 0x1f7a102c201040a 0x153c63443458d72 0x15ce08b85dc889f 0x1acc30182a51939)) (q (w 0x190661c87de8bbb 0xebc2ee84fd0fbd 0x25bc1d682f71226 0x106c2138421060a) (w 0xbac41845dd81ea 0x1adc66645dd8bba 0x17744144657854a 0x19c627e8d548bbb))) (q (q (w 0x19fe1528a811c11 0x1c3619f832f0e05 0xe7e1cd8a8b073d 0x244a400c6b90961) (w 0x3d41d582ff0c82 0x1d8463887de8c83 0x1774651864112de 0x3d420d84270842)) (q (w 0x1d8463846419052 0x22be1848ab09117 0x190443887df1116 0x109c21085dd1946) (w 0x177641480f50836 0x1b241b082cf1385 0xe742f0839a859f 0x2fb43ef45e18e7e))))) (q (q (q (q (w 0x1d2c70c87450d92 0x206c414874712de 0x10842ee8ce100fe 0x190607a84270836) (w 0x19b246ec5130fbd 0x23ce23c88e3852e 0x158406982fd10e1 0x1d420d84270e0a)) (q (w 0xebc35884b11aaa 0x23743ef80f50756 0x23f63678d6e91ef 0xbdc1728ca31062) (w 0x3d421384210836 0x23de46e88f71036 0x3b0c47b82ff1561 0x3d420d8421084e))) (q (q (w 0x248e31f864891ef 0x14dc29f8d110971 0x139c70c49b58d72 0x278635f86df00ea) (w 0x21c2121c4a30485 0x1f7c76185150612 0x3d421384210836 0x2bc61528cb89583)) (q (w 0x2bc44188ac10485 0x1f445d386f51052 0x1f7c4f0881f1416 0xebc1d583b10d46) (w 0x109c32085dd19c2 0x244c07a841b0842 0x2374761424391ee 0x3d4213841b0842)))) (q (q (q (w 0xbac5668ca293c3 0x109c121896f13c2 0x278607a841b0842 0x20a2560c51f1599) (w 0x1c9c5c249e193c2 0x472393c7730c46 0x19c0b78169033e 0x8ec140840f06a2)) (q (w 0xb641ca884508ce 0x1cac7538d9f154a 0x2b3437688070e52 0x146470c86410bba) (w 0xeac67787030e4e 0x23dc48982a50d42 0x10842138ec30d9e 0x3d41d683af0836))) (q (q (w 0x2cc460d88dd0762 0x1c9c46d8dd10412 0x1fcc4088cef0e06 0x1bd45d38833106a) (w 0x20c436782a50d42 0x1f4431f86a913c2 0xeb41d8824312de 0x109c7618641075e)) (q (w 0x244c07a841b0842 0x12c20b4c70511ee 0x143470c416f8a26 0x14dc3ef84b1136a) (w 0x3b0c1d783ab02d2 0x3d420d8421084e 0x180a0b4c8f71226 0x90e36782a50e2a))))))) (q (q (q (q (q (w 0x90c381c2f11061 0x144c0b784a310e2 0x206c437866512de 0xebc1d583b102d2) (w 0x109c76185dd19c2 0x244c07a841b0842 0x23dc489834511ee 0x5a4309864882d3)) (q (w 0x3d420d8421084e 0x328c6758e4882d3 0x1c0c43842438376 0x3d41d583af00b6) (w 0x34446c88b54868b 0x199615286b31c92 0x3a40768c831171 0x1fb46518797024e))) (q (q (w 0x12e459a83030176 0xdc40d8561136a 0xa94332815f0376 0xfa432086cb068a) (w 0x21c427680590d66 0x5a41d583af00b6 0x1d470c85dd19c2 0x3d4213841b0842)) (q (w 0x2cd461d8242868b 0x2b2c3f3881b136a 0xfd441488310f8e 0xd1446d83cd05e2) (w 0x13b403a8e1908e6 0xeac02d887100b2 0x10842ee8ce1075e 0x190407a84270836)))) (q (q (q (w 0x1f7c10186dd02d2 0x328c3b08e388407 0x106c210842705ee 0x1f7c101891301ea) (w 0x22bc101c8290d92 0x18a42f8424390e2 0x14444c184b2868b 0x14e429d8e191c92)) (q (w 0x360c32444ed8a6e 0xeac37b84ed0a77 0x343440f8a0b0fbe 0x13ac35f886f1036) (w 0x106c21085dd19c2 0x80c55880f5084e 0x14ea276c24302d2 0x206c686881f1416))) (q (q (w 0x338427586bf10de 0x109c20d84210bba 0x5a41018ab101ea 0x30c41a288da8a77) (w 0x18fc33382470ca2 0x260c25c86830fa2 0x14fc4898e49175a 0x14ec29b853d136a)) (q (w 0xeac1d083b108e6 0xfa432083af075a 0x282c30d87df0d46 0x34344128811103e) (w 0x13ac35f886f1036 0x106c21085dd19c2 0x80c55880f5084e 0xec6276824302d2))))) (q (q (w 0x1f4400c832912f5 0x282c32084b301a6 0x21bc40d8d0d103e 0x128c48984eb0d7e) (w 0xebc1d88e190a22 0x2ac40b487df0486 0x10842ee8ce10406 0x3d41d584270836)) (w 0xa77 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262470492037476332793191841836),(1,1148554810553540761),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(23,7342691439533838475398),(27,139102516740183),(34,548888),(37,74356280566225577106915463),(41,6653432566578965880628686281580614),(42,109961364504585),(45,9187437930889862357145),(55,8117540287062857785477),(58,225),(61,41210530509533317509903960959219826808),(63,16979599447),(64,9445881522747256512685),(67,67103020796430335752716433),(69,67103020661321796974485639),(70,609136323133382041685091147919),(71,7600914342913118437519),(72,58337533764408135539343493),(77,7969952794534355320979),(83,972894627433259077),(87,4381493223491685054086858595696774),(88,1008916275814670423),(91,139654620700759),(92,968374535534575763),(94,103367511432038939214929939),(95,631425893780982409545748070559),(114,136903426236569),(115,1121523864859762841),(122,163),(125,77078356052819889910890526),(138,1013428127148531847),(143,7969961829224420925593),(148,131407076188334),(157,959367338091815044),(162,316947712890786820833831034916),(163,8523265057398753345686),(168,42207248647614553676782130088520089747),(176,100065759666229),(177,135252212474006),(180,80273342496840),(183,75264635273027666491023556),(184,77379406785511092500332701),(187,83572547788824),(188,1603350193733673013),(191,8264843959344669401113),(192,118209782243481),(195,105563317248024),(196,62871189992352237745176712),(198,562189010621888952253021714533380497391638),(201,9445602259984048185489),(203,810728206269186169),(204,77076142159802075190575246),(209,39715351877986009869311789911239737490),(232,557121078272726585324201902213),(237,69521204589670400959856793),(240,972869339471618183),(242,631417429234200762587020525716),(244,77681749056007523851034782),(251,65289927183388373549236359),(252,1107989974488637606),(253,1098994319703179412),(254,968391031363379333),(255,9187523500931043066009),(257,136898996650116),(258,117110136397977),(259,114852675792886373586575451),(264,98967590576260),(265,12081004709),(266,11544076420),(267,12080947332),(269,67797767510161627806150341515868127264),(271,113643491687322917547024472),(272,100065759109144),(274,633902378211962683342391238823),(276,12819161239),(277,126455515504774),(279,8523364151435908800665),(281,1121523314164293729),(284,4237315833064222378465502241844452529929551900),(286,1135011022027219100),(288,309522188201359284755134529580),(289,83572682702980),(291,114852675792886373586264117),(292,8302007727799953236116),(293,7969952812676565639318),(294,102266259734690),(295,9408947486809692741782),(296,36574359997414817386799136),(298,107598678058756990325727277),(299,871548477895258300936769216537),(301,633902377732338309335967088800),(307,633901773896676362166604251298),(310,13577380156182507151399),(312,12080840825),(316,74357129233564152391721113),(323,1148557009912176828),(327,2150158270771006118245676664365100),(329,16644571318),(343,837769598330101906),(348,886400735498763035596462563366),(349,103366241058964),(350,1153058409375604951),(354,8486204919017993150497),(357,4612240021110173220910),(359,77380661416332225011966102),(360,963870386419851397),(361,517250467903347458610676479592438683779101),(362,1121500773102297223),(363,104465886920854),(367,99517413433477),(368,134702926586022),(374,105565331554329),(389,40877614981350712287078843122203680841),(390,4103511358383429740324109640545808482853502980),(394,135802303979668),(397,114852675792886373586313275),(398,66498779238544706290983045),(406,139102516093015),(409,1121524415756706005),(410,851279847053607069),(411,7969952817074343690373),(412,702640713217089569),(418,74962477686174994006606022),(421,900803494868099159),(422,73752444805181621541191828),(423,7084410015749225414812),(425,309515538592784015738666352672),(427,869299743725289634),(428,869299742987010207),(429,1148524020670759074),(433,7969862721992052097160),(438,77077212197062438848536726),(442,9408965512752537133215),(443,77682819084254640134856857),(444,9408965508355497320607),(445,16644489396),(449,77682819084265086367735961),(450,968391028141875336),(453,972865490711109768),(455,7895918115861831000198),(458,9076834016645281628334),(463,9445602263833949544608),(464,80273342496835),(465,1121512867729432649),(466,12618104422856315822147),(467,1148538315798208669),(468,9408663734191356371094),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,657599221734522977),(476,1459221259950268420),(478,7969898751339095335045),(481,112163609419908),(482,116561924366468),(485,13208400238163494821961),(487,1153058410180960472),(489,9408961000358025027767),(494,21270102396309607776060447882545332256),(496,963883583378350214),(497,1035941177416278150),(498,1139533859148005463),(499,1035945575865442438),(501,9445881522746383933623),(508,544758000333999643855835906182),(513,63475357754257671850197139),(517,8117526769666033623193),(520,574473699433001609407595872390),(521,9187519004480523280566),(523,15053020595190753755202),(525,923326993851793540),(527,8117540287059636330629),(528,932334193106534532),(530,15436406927),(531,986377388634980484),(532,7121298996998549192806),(533,119860593524899),(535,111225898266481892702920773),(536,77380587507724103134396444),(537,9076770979996205637767),(541,139650862686305),(545,1067447680156934276),(548,116556890382423),(549,1144001177240477729),(550,13577380167729392951344),(551,1013428127954018461),(556,1135043458425167992),(571,2596448046424512685985578189455377),(582,123159329702032),(583,1144037465621446814),(593,7969952822025031950489),(595,2464526383797628903022645065403003313500913751),(596,7969961814377993674887),(601,990910679573102740),(605,9261364524272049627284),(609,12617996333166656798742),(611,1144014921337593988),(612,9445881518349948297423),(613,959366238378950809),(614,5152341179579186828503880605884569),(616,2843685336058163943334888858323959250065965078),(620,999917878962077846),(623,1013428127551529110),(630,80273342496859),(636,1139534415213011077),(652,1148554810553540809),(653,1148554809747972277),(664,5152341173534668555024111376777366),(665,1004404982089474194),(669,990872191364006010),(687,1135030266232471708),(689,1148522920622260386),(690,21270102396309607776060446783033704480),(696,871548476862218107113712123935),(697,4503227301542266204636248473313425),(705,9076901588234025877654),(714,1612349146651205687),(716,972894630923640979),(717,9445881518350417797303),(725,9039945046393288728726),(726,108203214782563847118823462),(727,9408978994412616089624),(728,1040435979809603759),(731,999917878961954963),(740,1884387),(741,63142711327665084437569634709119926309),(744,1153058410315030681),(745,13134644787616005259300),(747,7261949461331324320545016308752457),(750,118207298977924),(752,633902378396380563593334374560),(756,576949881743031782161245421718),(757,9408843898519966613556),(758,1040435979809628310),(759,1103503968993730758),(761,77380661420837475651690679),(762,1022569908321500267456127115302),(763,1491011),(767,13208413748962578186278),(769,1153058408301519029),(772,316949224343209240451831373846),(773,16644489281),(779,114852675792886373586272315),(789,108203399286036679835312166),(790,37782953658532082238308398),(792,13134604256868827963428),(793,14020660473501886275644),(794,105565801291950),(795,6752319076777224208414),(796,604182445769487560017512808544),(797,1010191111911895880212456988738),(800,80273342496897),(803,107599010100150317097787465),(804,119860593524836),(806,16913375404),(807,111230546999124050859327585),(811,9408979012556504359093),(814,9408965504504052310111),(815,139654017630382),(816,131407076245678),(817,5152323830887773508142472501534856),(820,1153027619224346784),(823,14020102025498287898684),(824,9187446939739324186772),(827,316950433453500798318284529724),(831,75262753538481367301767316),(832,1153058408234393753),(880,8264573720276410548248),(881,9408663735841026392166),(882,1139528365549494324),(888,9002984003701568995476),(889,140754200363224),(896,9408969986663605567636),(902,9372076512810643202229),(904,5172633493308021695802744696799422),(910,13134969048988400787509),(912,10367507066422076629017),(914,9002880402216092672153),(918,136353804632183),(922,66801121450496542247518344),(923,139653412757623),(927,1153061708313116862),(928,7896021713497137275014),(938,1135012667871666273),(941,139647976374296),(946,1139547609419481152),(948,1040435979809603719),(955,1787965337157812228),(956,633899656173320000190058741935),(957,14499618272979467206722),(958,1842008532686258180),(959,628947897897755379059177734292),(960,972894630990749843),(961,3121495),(962,3547445),(963,77077323035185857238147232),(964,1148554810553540823),(965,64381941429492603098791988),(966,1121531562649362633),(967,9445854496202428162249),(968,3547409),(970,136905640804404),(971,3547417),(973,2892061),(974,3547421),(975,1112506219439235225),(976,245448422574926069058715598029328151317532899547348996),(978,9298023808193663434908),(979,1108016912255041711),(980,3252549),(981,12080840759),(982,1842030525603495980),(983,21269757543345609902387198359876403208),(985,8117382639083251277972),(986,21270183535851542438757254739043524633),(987,7969817686545936883860),(988,990898033041580185),(989,1139511323186667673),(990,13577880068937164324944),(994,4722852920012812353553),(995,3481929),(996,3514697),(997,80273342496875),(998,14610298737421724516418),(999,8265145769249180598430),(1001,65287897906425674170875920),(1002,316948316947818711234459721753),(1005,871548476862218111512295776287),(1006,53199193175658590463164552),(1007,116558031536260),(1012,3514721),(1013,309515538777355045314505211933),(1015,1148524020133937302),(1016,1148557009912381640),(1017,3449189),(1018,3481957),(1019,106390194929469984247898137),(1021,2596457951153826584634148866457638),(1023,2596440616366130168563340597919782),(1024,8117540287063797563573),(1028,33551602663459632861003820),(1032,3481969),(1033,869278299288141848),(1035,9445881522744773197999),(1036,7969804170244596858910),(1037,1134987379439861884),(1040,999917329071923353),(1041,21270183520993844373979409911405576228),(1044,139647775719556),(1045,963850593599782998),(1047,115154538272371761660862534),(1048,819735405523927094),(1053,3383655),(1057,9261364524271848161428),(1058,657604719426961424),(1062,77075699505508196780597405),(1063,8117414168678689382548),(1064,972894631259168916),(1068,9408695262138332397718),(1074,9445872510600199495884),(1079,9334710100518767632471),(1080,684627416702812184),(1088,9298028290349390544948),(1093,1148554808607285441),(1098,1121499673590669445),(1106,9076667379610442629270),(1110,1148557009173881015),(1115,99516071190662),(1116,711649014467035166),(1121,968389931113570457),(1122,1148518522441482390),(1126,633901773896676353370645561504),(1128,1040449724912705683),(1130,8523364151435908554902),(1132,13208332683068834390071),(1135,1008886589873487968),(1136,636366469308212113727013699720),(1137,13577380158383141290001),(1138,1121517267924459668),(1140,1121518367436087446),(1142,140204713124056),(1144,990910129817165977),(1145,13577380158383141429265),(1146,9187550532977523703905),(1148,1040432131183337631),(1149,1121530463137751241),(1150,1139547609419489463),(1151,123158187999257),(1152,9408960992110882447510),(1154,9408965514402811355326),(1156,1121499673456427141),(1161,810728206269186100),(1169,981897982155661421),(1174,7969961830873688367239),(1175,77378373745326065200660625),(1183,12886237208),(1188,7084373967159050666048),(1196,99135754586083818497187845),(1201,954869236157030550),(1202,9076811512392852299977),(1203,8117540287063797440645),(1205,1098977826827305097),(1207,1117012568181407864),(1208,69823657410009289765077124),(1209,7268841412844082880644),(1210,633902378470266619079974944941),(1211,9150409303414520447096),(1212,5172633493307947841262007134445718),(1213,14020102025499227496508),(1214,1638505),(1216,103669226351082535891025928),(1217,86321931657350),(1218,9445854496201219956889),(1219,73752592523266994365440153),(1220,9445872497405791477908),(1224,9335174032858474356889),(1225,15436677225),(1226,448179029088864419653211619416),(1234,126034796825896133352792132),(1235,1148557008100139191),(1242,527425932573040667241065750621),(1249,9445881521098123124919),(1254,8191223664072585371801),(1258,76167972019532010070442038),(1263,9335052399374651277364),(1265,64381941411478205394632756),(1266,631417429234187251788138356884),(1270,954873080286290009),(1271,103366958043230825345597513),(1272,1008923978503233625),(1273,108203214755541699464454223),(1274,1107989974220185750),(1275,9445881518900173848699),(1276,6383316631413488566420),(1277,1107986125795221654),(1278,3416421),(1279,3023205),(1280,9408812373322977894598),(1281,3383639),(1282,7379161553578062700611),(1283,12138380987250208456726),(1284,255044061096568090692025499656),(1285,3416445),(1286,309520072249129060578009284633),(1287,21270183535851542844599138460688384080),(1288,21270183535851542844599138460688384032),(1289,1153061708313116883),(1290,544759509646406076895413289100),(1291,1008928926440464542),(1292,1139547610426187929),(1293,1148557009912430812),(1294,8117526769666905841817),(1295,9408839395470833500310),(1296,9408812373322977501337),(1297,13577366643733887983633),(1298,73752444949314405024301189),(1299,7969952822025367494789),(1300,9261238419633185661061),(1301,2596457951153752788651203925508144),(1302,2596457951153752797660603008909392),(1303,981885336094474395),(1304,9335061429123894853728),(1305,105565196853273),(1306,1098977826827509908),(1307,108203214782563847118823494),(1308,977380083239551028),(1309,977386680309317696),(1310,136903761535048),(1311,119307280253000),(1312,119305065267224),(1313,977380085454143540),(1314,3969998171224661886349172890817037147043971076),(1315,8117540287063797440665),(1316,77380587377132908483698833),(1317,1157565308677881920),(1318,141303955292224),(1319,7674552683927042113669),(1320,9408979025203170083004),(1321,1148557007965921461),(1322,21270041497080665636292930020198367264),(1323,141295566651456),(1324,255046176716752421241219235862),(1325,1148518521434792086),(1326,1148518522240098454),(1327,977386682523910208),(1328,77075773323998688860176407),(1329,1040455223679312073),(1330,73752777004220180550230217),(1331,9408979019154581078231),(1332,13134644787616139747396),(1333,869283249036443676),(1334,2231322579062941979623303044972566),(1335,84122639171612),(1336,59243416400319521383055493),(1337,9334863232799689334808),(1338,8117540287063462060180),(1339,16712130646),(1340,900804048113434676),(1341,136905640345652),(1342,106393699950458326626205728),(1343,819739254820618292),(1344,869298644079460514),(1345,1116976830227611700),(1346,9408663735841026490518),(1347,16980549752),(1348,16980549684),(1349,105015844151461),(1350,139648245604404),(1351,13171551788761531154480),(1352,124524082223690521447628832),(1353,1107994922022486151),(1354,1153058410180837559),(1355,1098995419684708499),(1356,869298643609600157),(1357,7933005284632488460420),(1358,9445872513898734166197),(1359,9445881489758954447001),(1360,9445881510650816422063),(1361,9076798003793396162710),(1362,1148522370866495638),(1363,21270183501185594561307758755961896989),(1364,8486484173537817460935),(1365,86321931657268),(1366,1139529467276009619),(1367,9076843046387410083975),(1368,1116972980930379896),(1369,977365239832690760),(1370,7969952819276588228755),(1371,9445602263832338882705),(1372,487320242805908981106987997876333402972258),(1373,83571273211928),(1374,140204713124072),(1375,2535600813381616266739538607964192),(1376,9408961008052995629209),(1377,7895931627206777421888),(1378,3449209),(1379,123157517115488),(1380,116010759012502),(1382,1148554810553467073),(1383,9408852906269715611798),(1384,9224371956933029240979),(1385,2596405950115430896283651307470856),(1386,7969862734086948462728),(1387,703187724824897537175839735820),(1388,968374537145335958),(1389,1098981675319574661),(1390,73752444949314401467441285),(1391,103367622126017478889357334),(1392,6641530511650326749316),(1393,77078356151918329744040089),(1394,911234490349387549706092675150),(1395,1121531562716471449),(1396,74357940935342691024781490),(1397,7969952819276588228756),(1398,12654903332112018489352),(1399,871548476862227120910103715857),(1400,77078245471472032650027189),(1401,9408979025202230313134),(1402,106390194929471083826978848),(1403,1040432131183132807),(1404,141303956013120),(1405,14228570165),(1406,316943783476004163573705342998),(1407,17047142580),(1408,9408663734191759048854),(1409,6494006103054195196039),(1410,1153060609539629209),(1411,21270183520993844115684454984462073888),(1412,633902378470275651570681495719),(1413,711652310518341665),(1414,3449161),(1415,2892105),(1416,544758907138954726934582444164),(1417,21269757543346214365297005674597974024),(1418,9445881522749001547998),(1419,1153058408100176025),(1420,77380329122715877623849120),(1421,1139514621721690274),(1422,9002970490152766570589),(1423,9408947493956987895987),(1424,100067236438150),(1425,126035239624324992524320828),(1426,106692426510490925729022012),(1427,21270183535851542438748247541600976928),(1428,105562780467249),(1429,100065759207448),(1430,11990861078954968186946),(1431,63145550654552837226653139162414678052),(1432,1121496924677243028),(1433,100063947628598),(1435,21270183535851542438757256940415844384),(1436,9187334333253817720985),(1437,9187469458837173674137),(1438,17047142465),(1440,136351656902776),(1441,14228103277),(1442,1148555905367113890),(1443,77380661294719090073788573),(1444,106390194929471083826634769),(1445,9408960974516347199641),(1446,1098981675453816996),(1447,9335047913926496256052),(1448,12101501009900731940872),(1449,1477234008990990361),(1450,9187437916045448609949),(1451,9408965512754617892927),(1452,7708197101385844351988185782845500),(1453,77077323003654061233012889),(1454,3023201),(1455,2596415855751549849114834169626656),(1456,64381978300462753186365464),(1457,19275996696640531701773554442528407620),(1458,100067638714433),(1459,900810645385060486),(1460,139104932864213),(1461,109960827248721),(1462,66497856775238581711151237),(1463,711647912471830561),(1464,864776896871931929),(1465,116560313131125),(1466,105564995960997),(1467,77078245480485829578571935),(1468,117659958689817),(1469,12886392857),(1470,1135017065582633065),(1471,136905775382624),(1472,139654688612553),(1473,1121515618589810774),(1474,1153058410180968679),(1475,136904768676053),(1476,1157562006385377334),(1477,9150593976835685163095),(1479,62870636653085369849487502),(1480,17046675565),(1481,2596388618048038957796489825615894),(1482,75566940623001156706558099),(1483,77378373754332164943773841),(1484,604180029024783605412607983748),(1485,9408947493956987871391),(1486,1139528917520195737),(1487,62870046267194771252543621),(1488,77380661164111952100982929),(1489,9187586568371679338649),(1490,972861642084778017),(1491,14020102025499227496540),(1492,113260906135695),(1493,1153058408234557621),(1495,316943783476004166323424346185),(1496,1148524020133961878),(1497,8302021240249378193558),(1498,113260906021007),(1499,7084252354570109820981),(1500,9297978754048064987190),(1501,1121523866067968153),(1502,136905775038518),(1503,1121531562716496053),(1504,623995531359238162279860240532),(1505,16644472984),(1507,77380661402805482539974800),(1508,16712114228),(1509,9113664467040757555333),(1510,869296994543485073),(1511,134153036587189),(1512,123155503644737),(1513,7969700589106596290696),(1514,9187577550725990326455),(1515,614092010897345138692159750264),(1516,108203214782563847118676038),(1517,1022571721747150195846537592854),(1518,604180633598387393466497302676),(1519,136351656640565),(1520,8486403092793753395252),(1521,968378385771577497),(1522,17047224373),(1523,7859128224801036189853),(1524,633902378470284644474674446456),(1525,69521167687169556727668870),(1526,1153058410315129045),(1527,1035941177416278183),(1528,12618577297518587592726),(1529,17046831153),(1530,963857191877664901),(1531,16644489269),(1532,1121530462735098049),(1533,136349643374645),(1534,73752444805181622010978437),(1535,74357239914028594649227462),(1536,3121509),(1537,14228258865),(1538,9408965501208202059959),(1539,633902378359595183829956673735),(1540,13023964332519596982360),(1541,16644243509),(1542,972895730301067411),(1543,1148518522441425049),(1544,972865490711134341),(1545,9408979025199076122786),(1546,869298644079460476),(1547,1351821),(1548,99135717634043377827258436),(1549,1121499673590669476),(1550,65894390187793823386845316),(1551,1121500773102297238),(1552,15638249545),(1553,74357424264358147099336857),(1554,116561186119863),(1555,7932987261437885997188),(1556,106390084249006641569603613),(1557,77380661294713593589498018),(1558,5111721882547674288205326105936020),(1559,6641516992599805034512),(1560,33551491928950896100589612),(1561,14228570233),(1562,77681453790995008613195909),(1563,116011228913830),(1564,968391031027835033),(1565,12986944727637813633049),(1566,1022569908321500267456127115319),(1567,7969930299079226622021),(1568,1148524020133937318),(1569,2031721),(1570,9076811516241478590614),(1572,103366240837765),(1573,4706053878899433496267874852995204),(1574,17047142521),(1575,98964167532596),(1576,124806717800596),(1577,77380661420849018577494191),(1578,17046642793),(1579,99135754527527676485861393),(1580,810733703222796349),(1581,58337681405932862709162129),(1582,12080586869),(1583,5192923331761572835445961429524690),(1584,900818889641631796),(1585,6752319063033396625460),(1586,66498779337639292866560134),(1587,1032480683002407281767987511332),(1589,999917878962077875),(1590,15906611365),(1591,9445602249538486378641),(1592,140754200223957),(1593,9445881522749001294014),(1594,5172638446277990141194655717916862),(1595,77378373745327714468077713),(1596,15053020599039849799746),(1597,9445881522747390484639),(1598,47153494017794987226800181),(1599,73751153519571917215375421),(1600,9150454357554480742416),(1602,9076766464300138512543),(1603,968380035039142047),(1604,9445881522747390746814),(1605,106115690315806),(1606,77078171589914098054824056),(1608,41210571034729980558821460444955312248),(1609,11879620740),(1610,112163609419941),(1611,534855084371945943980223701127),(1612,77380661434362020106969276),(1613,9408812373322977894601),(1615,1139528917520589001),(1616,604180029024783605412608123028),(1618,1035942826683719814),(1619,309515538777373067960224546848),(1620,77380661434355418943291554),(1621,8117535783463566090397),(1622,114852675792886372512530491),(1623,1335320),(1624,9408965508355497582782),(1625,9408979022453853921468),(1626,1040453574143418569),(1627,1098981675453816980),(1629,9298127387684947132540),(1630,114852675792886372512440365),(1631,114852675792886372512571451),(1632,1148538315999994054),(1633,1139516820879220884),(1634,107598678076773038438522948),(1635,9445881522748330090677),(1636,1139516820879220900),(1637,139101174259764),(1639,16443154556),(1640,99135754527527676485877785),(1641,812120101421584151194838286344),(1642,108312969494662),(1643,9297717489193711812632),(1644,968378385771700374),(1645,76170185763930494244798588),(1646,5111771402567281864138860839272596),(1648,981902380337037398),(1649,21269757543346214512906990909785669640),(1650,21269757543346214365297005674463756296),(1651,9408947493957323702462),(1652,7969961829224622252167),(1653,959372835784401053),(1654,1148524020133838998),(1655,138005085380789),(1656,73752444949314404957192324),(1657,874024357973878606580899610660),(1658,309515538777373059711404081177),(1659,77078245444448234050519202),(1660,864795044384989340),(1661,7121258459652959781012),(1662,1144032513120985220),(1663,103366958002694580072947734),(1664,9187437916045448609925),(1665,111225898334035888522788912),(1666,1008921229187940551),(1667,9297875169613139968124),(1669,1130537659036631188),(1670,13872514559911377174601),(1671,74357461274957479163379847),(1673,869294244891959444),(1674,126034796825896133218549828),(1675,9445687834975312003088),(1677,7859209291242790887558),(1678,2596415855751549858124232447623200),(1681,8523395679932774949014),(1682,70125667485961969869062276),(1683,74357498236005667501949062),(1684,7969808679346279424133),(1685,73752444949314404689027219),(1686,138551351058529),(1687,77380661420849021262217422),(1688,7969961813278951940243),(1689,65289669010057028514799751),(1690,7859218286896569548936),(1691,871548476862227118710610714641),(1692,9002826357370961207429),(1693,66498484090639526938181777),(1694,77380661330747888502218912),(1695,959366238378860676),(1696,7969817686545936883848),(1697,76775792425931166672404508),(1698,5030592243528567605032049909596305),(1699,7674638256168252850309),(1700,16040902799),(1701,981897982156111924),(1702,122608969900183),(1703,1153058410180829337),(1704,7969898751338826858641),(1705,1148554810553540824),(1706,9187451443338951557268),(1707,7969898762884168753285),(1708,8301994206003069091976),(1709,13221855397),(1710,7969961814378463568020),(1711,1035941177416278153),(1712,115154907121677145612091424),(1713,74356907723996135383269511),(1714,103367696007569365969592342),(1715,9408979015304142626978),(1716,75264118773201901591314632),(1717,174244678830568306901487180046611637338129),(1718,1144031963700273247),(1719,1139547611432943809),(1720,9371954918370355814558),(1721,111225898257474694588792849),(1722,63778253305456582278062212),(1723,32644834489262066599731217),(1725,7969714103204348756103),(1726,972864940955279495),(1727,2596420807511706990635933766123552),(1728,2535600813381616266737337705431069),(1729,14020088513051010834524),(1730,7969961801733610020999),(1731,2596457949340068888804433406165028),(1732,972865490711117959),(1733,9297861653862831333392),(1734,1427417853497886287820331148575534319357132822),(1735,959377234770362533),(1737,1098977826827305092),(1738,6678424000340991131676),(1739,21270102391354220583183144566752149535),(1740,959370086871089300),(1741,9408965504507206557855),(1742,871548476862200096563560718367),(1743,13577380158383141290049),(1744,5903665252851260727429),(1745,52896666541324006669254792),(1746,9076770979996407218326),(1748,62870636553997930703454343),(1749,103366958029716727928528918),(1750,126455515504791),(1751,74357756485895458966003863),(1753,1148557007496159389),(1754,963880279541031001),(1755,633900564823228753952791658648),(1756,2231322579063310946033274303594518),(1757,711652309847171095),(1759,1148557006153900192),(1760,1032491865676995744923000807516),(1761,628949711471195458662049513625),(1762,9408708777335999340706),(1765,126455716831366),(1766,124825944703176459210506262),(1767,999917878961578119),(1768,13134604257418516668452),(1770,1144020420909244444),(1771,1148557009912037548),(1772,977398225181523992),(1773,9003002018649834406021),(1774,9187469459386929922181),(1775,9002898420463094104198),(1776,266401423530833523479219857332663364526229284976967724),(1778,136903760986136),(1779,9150292209824074612856),(1780,21270041497080061025804663764105273366),(1781,8117540287063193264261),(1782,1148536116774953113),(1783,134152566628500),(1784,8043649714781443809426),(1785,8523368657784919343254),(1786,7969862721992052097172),(1787,9298059812248247607377),(1788,7969898751338826875015),(1789,9076770979996205965462),(1790,1148557009912447198),(1791,7969898763983680381063),(1792,9187550527476676395062),(1793,9002984002601856114836),(1794,9408879927867479834831),(1796,1121499673456427156),(1797,6493907013966452818001),(1798,972885831676248197),(1799,16712130662),(1800,9076798002144061571207),(1801,1121518367436087431),(1802,1076464776828543126),(1804,1008926177124515936),(1806,138551351058553),(1807,77380661420850670529659086),(1808,5213205739550802650680249638133908),(1809,990909029500002437),(1810,66498890031625530464845957),(1811,1130525566757953671),(1812,8117526774614708363397),(1813,968373436022988947),(1814,1153061706366836926),(1815,65289669010057028514816133),(1816,631424986385772028161695146137),(1817,9076798003793396162695),(1818,1153058410315055285),(1821,604172774658078561908974387348),(1822,860288145685758111),(1823,106390194929471084095537225),(1825,7969952809929397239961),(1827,73752444949314403078283412),(1830,127245530462460982172885090),(1831,6678405983748827086872),(1832,111225898239459745182646319),(1833,1040432131384664214),(1834,9076834016645281652910),(1835,1130507972356915350),(1836,9408965514403885097150),(1837,8264965591174996852832),(1838,74357424264358147099312262),(1839,7969952794534355206277),(1841,67103463518288104782012566),(1842,702645111263600673),(1844,9150409306713055330424),(1845,9445881521099197178046),(1846,2596420807511706999643133020864544),(1848,628947897897714845561744703636),(1849,13872528070710259392600),(1850,98966248038465),(1851,98964436000820),(1852,9150301217023463555192),(1854,549711270910478348705445650567),(1855,9150598490336890331256),(1857,6678505071188846551193),(1859,6641544022998964535348),(1860,9445602257236007362720),(1861,1013431426018943123),(1862,9408965514402811355295),(1863,5172633494213572173168382269120564),(1865,65289890352962715876794501),(1866,8265145769249046364316),(1867,1144001726795407492),(1868,21270183528423902203044975291021099040),(1869,74356280534697629862477956),(1870,65289669037080275546398856),(1871,106390194929469984314957841),(1872,77378373691277921869865113),(1874,1144000071621419033),(1875,111225898257474694588932113),(1878,7084265880767993774144),(1879,2596420808720891087188892083421216),(1883,9408979022452780179613),(1884,1121524415756705945),(1886,131407076245671),(1887,4381498181599551316828199775698996),(1891,77380661434359820144066734),(1894,98963093528628),(1895,12080840769),(1898,106393626163482030512537625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743184 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14dc2a78c7d0e1d 0x144425189130a76 0xebc1d583b11c32 0x282c3ef86a30c82) (w 0x21bc40d8d0d103e 0x177467084eb0d7e 0x3d4213841b0842 0x90c0b482031562)) (q (w 0x14ee491866e8763 0x282c32080190652 0x21bc40d8d0d103e 0x177467084eb0d7e) (w 0x3d4213841b0842 0x17c60b482031562 0x343440f8a0b0a75 0x13ac35f886f1036))) (q (q (w 0x177467082031562 0x3d4213841b0842 0x1922332c64102d2 0x19b413780010c8e) (w 0x199438383270cce 0x1f2c239859f0ada 0x27f430d86410742 0x204441387e9103e)) (q (w 0x13ac35f8d0d104a 0x1be433c84ed02d2 0x2ac4437881b0762 0x10842ee8ce10406) (w 0xe8607a84270836 0xe8470c85110491 0x1f7c1d585f11306 0x3d4213841b0842)))) (q (q (q (w 0xe0411c43a18486 0x199c3368cbd04de 0x16a40af853b0e0e 0x144470c856108e6) (w 0x1ae425180d90972 0xeac3e583a11226 0x1f7c3518641075e 0x1fa440f8a0b0c36)) (q (w 0x34344128811104e 0x90c0b484eb0d7e 0x2ac4437881b0762 0x10842ee8ce10406) (w 0x8e607a84270836 0x14dc0cb86b9130d 0x2ac43ef82430472 0x3d41d583af0406))) (q (q (w 0x8e62bd8e10832f 0x1e1a121c5751c21 0x1fc4f3426f83d6 0xe8627a8e9e8703) (w 0x31021d8c0d7096d 0x109e1528bb1008e 0x13b607f81091055 0x19ba29dc0d91b31)) (q (w 0x79c6a845f19416 0x2512320c51f0c9e 0x193e367864985e2 0xaec7018c951aa9) (w 0x1b2c3c646658d66 0xdc19689e90e07 0xafa383c9ad13d6 0x1ade35b86990e2e))))) (q (q (q (q (w 0x3a5c020848f08c9 0x4c32f813f19fa 0x101c1fd84090a8a 0x1c8c6ef88511432) (w 0xd241328a3506ee 0x38846ad80310476 0x2da458b86b70706 0x19021a4c5170d62)) (q (w 0x274c31f85d313fe 0x16ec1d989c90ee2 0x291c02d86650bf6 0x14ec18a869f0dde) (w 0x145c35882091c86 0x2c5c3a2834913d6 0xe4c2dd877086ef 0x145c3588d9317fa))) (q (q (w 0xddc15a8b170692 0xd246ad84b28693 0xd2628b837704c2 0x145c3588b9900b5) (w 0x26b4546834886ef 0x14fc45543499252 0x257c52b833d19ea 0x14fc5f388aa8707)) (q (w 0x27ac5fa8cf511f2 0x272401b89d3042a 0x8246388bed1376 0x266c15a8261110e) (w 0x1ac44858e710e06 0xe0a1fdc2b70d96 0x221c10483838606 0xfec381899b13a6)))) (q (q (q (w 0x27a444382f1128a 0x101e03a89c887f7 0x92445543fb87f6 0x143c4af81b91ab6) (w 0x37544af42498ed6 0x2fb2232c1c70376 0xfec23289c90492 0x98444389e90d96)) (q (w 0x1a4472343fb856e 0x143c124848f8dda 0x98435884651392 0x1ac42474249856e) (w 0x22416c812088cb 0x16440cf819d0502 0xcf46f88c2d0832 0x1dc454083890726))) (q (q (w 0x26ec36187d51196 0x126c24c85370e32 0x12cc3488491092e 0x221c358890b096e) (w 0x1d46ad87451392 0x22613082b7056a 0x144c4cd838313a5 0x1d44e482090112)) (q (w 0xfec4ed88870492 0x14b4386408993d2 0xc0c71486a112be 0x274c2e48a590922) (w 0x38f426382d90432 0xbc44a28e7101d2 0x364a124c90b13b6 0x39c4124838397ea)))))) (q (q (q (q (q (w 0x193c17889451ab6 0x26ec27185131336 0xfec0448c7108ca 0x242c13082b7056a) (w 0x22644389e90d62 0x131c09387211195 0x1e4c093424981d2 0x232c6b680ed0bea)) (q (w 0xc0c4af42b79376 0x86415b835f07f7 0xb540dd824905ba 0x2ec06f88291156) (w 0xa9444a82bf152e 0xf3432782f1128a 0x272427186b10c1a 0x16427e89bb0a1e))) (q (q (w 0x33d2124c5131336 0x274c01b89eb0a7e 0x37c455899b1392 0x26ec28785130412) (w 0xa9432442b789fa 0xadc232c6b1057e 0x14f42d442b7910e 0x198c5578b66891f)) (q (w 0xa9c47a8c5b050a 0x37c15f86e70d3a 0x257c455885f156e 0xadc0e381bb038a) (w 0x272428986b11216 0x92470789db0a1e 0xbc46a142b7910e 0x1c1a263c8ab01be)))) (q (q (q (w 0x1e5c3f685a10a7e 0x131c23280bb024e 0x1ac407681af00b2 0x276c4e483fb08e6) (w 0x92415b88cb1ada 0x13f44cd89c91376 0x221c27185130a1e 0x14fc67987f68493)) (q (w 0x257c52b8c8b0c7e 0x24b44dd89d30e8a 0x22ac2fd82d51526 0x2a5467586ef1052) (w 0x257c36782a5112a 0x2a5c1788303128a 0x92444386b10412 0x27a449483490112))) (q (q (w 0x328425b4089935a 0x22604484068493 0x221a15bc031042d 0xc4037434985fa) (w 0x2ac22b80a080df 0x35c10b440783c6 0x35bc34882b7096e 0x3a2215bc5170d62)) (q (w 0x17445e5821104b2 0x84628b876b03d6 0x3472232c2b1042d 0x1d145f984791722) (w 0x17446b6885f0bf6 0x6940ea81e715ce 0x50c29b8691092e 0x94018806f096e))))) (q (q (q (q (w 0x8444e4846501ae 0xac435882b713d6 0x161c55142118a2e 0xd241088be4856f) (w 0x15bc57e421193d2 0x131e33e897a88cb 0x19c22c3c4970ce1 0xb624b8031005a)) (q (w 0x2264d682110111 0x84645282ab0499 0x164635d8d0f0e6d 0x16ee2aa85470019) (w 0x190636b83db17fd 0xc24443813b1899 0x85e4d68089042e 0x193e1848c39110d))) (q (q (w 0xc432782ff1251 0x85e4d68089042e 0x2afa327c6b91a55 0xc24044465f9ada) (w 0x2b405a817a8cc7 0x1ade297815c8ce3 0x35aa327c49b0c9d 0x222373c6a30a7e)) (q (w 0x17d440e4707860a 0x197a2fac2190dbe 0x350c18c853f0356 0x251435c8cb718aa) (w 0x27ac17f82f31252 0x232c4dd84e7065a 0x26b4383895f0cbf 0x1b9a386c2170112)))) (q (q (q (w 0x17d2373c749037e 0x10a416b899b0ace 0x322c28a89cd18aa 0xbcc09e8929128a) (w 0x1afc386818505fe 0x257c33188870d46 0xcb44f587490e0e 0x2244e484e7135a)) (q (w 0x1d6a214c2171376 0x17d6331808905fe 0x315429f86771bd1 0x32dc6a188cb0632) (w 0x24a44a286b9020a 0x10a407482ff05e6 0x257c33188870d7e 0xcb44f587490e0e))) (q (q (w 0x26ec04484e7135a 0x10a64e485f5042e 0x17d421481d50cbd 0x2244d682171392) (w 0x1c1c4af8663110e 0x15d4551408980ea 0x10a62858bbe842f 0x6ec27980591625)) (q (w 0x20d426382b28beb 0x37443fc87f50f0a 0xec2263c63f0d56 0x34c45543b1877e) (w 0x198e2a384b48cbf 0x12d2383c5170279 0x1c3635c849b019a 0x1e243428c070bdd))))))) (q (q (q (q (q (q (w 0x140c3af86cf07a6 0x108c2b043d38afa 0x114c24547158832 0x30741ea800c8e2f) (w 0x114c21a8d4a8e33 0x29bc6aa47218a52 0x1fa42e68c290766 0x367c406881513fa)) (q (w 0x171434d863f0d52 0x29bc25a47238e96 0x24a2393c5370a7e 0x1394391890f159a) (w 0x24a2391c6b108e6 0x352a001c6b10006 0xda394c48308fe 0x1cde48c89171c46))) (q (q (w 0x244a001c003122d 0x17e23b9c10b0202 0x12402388110f7a 0x18fc3a589130fb2) (w 0x124434d849b098a 0x33c423984e5124e 0x17ec3118915006e 0x1b2c074891d1776)) (q (w 0x243436386b10a2e 0x1dcc48c856f18c6 0xc48d8e871162 0x1e2650089288f0f) (w 0x211c3b08d77121d 0x1c544948a4f1426 0xf846a6845d08a2 0x14dc2fd80070bc6)))) (q (q (q (w 0x188c48a891909ca 0x249c31f80031236 0x35dc423478d923a 0x11844878a4f0f2f) (w 0x17e411487431cb2 0x118636580031236 0x118411487210e21 0x106438a86590bf2)) (q (w 0x118629b86cb0006 0x243c0c58b9f0f2d 0x1d0c72c8a17032a 0xc48d85f90452) (w 0x3a3c48741958d96 0x280c33784c518b2 0x203440586731416 0x6543288667145a))) (q (q (w 0x352c2aa8441086a 0x18fc3c6892908c2 0x139449386a90e96 0x124434d8499006e) (w 0x161c6aa89190d2e 0x17ec3c3851701d2 0x188c48a8473123a 0x14dc001891b1776)) (q (w 0x203433c8d14832b 0x18fc3548667145a 0x17e42b787228883 0x1d0c0c482291162) (w 0x2f74243852d0a52 0xac01383c10d96 0x211c3c38929094a 0x1944272863f0f8a))))) (q (q (q (q (w 0xdc493874b0882 0x6541d986b10a2e 0x188c48a84730a6e 0x17ec48e80031236) (w 0x2f4c38a41899776 0x211c3c380270312 0x1d2c272863f0f8a 0x145c48c8037124e)) (q (w 0x188c48a81950766 0x2eec48e80031236 0x117452787148313 0x6241f08d050883) (w 0x1d2c31f87c5108e 0x246401b84e5124e 0x247400380031236 0xecc5dd8623122a))) (q (q (w 0x6263c381950782 0xabc18987431251 0x35345ee852d0d42 0xabe2ef83db0bc6) (w 0x135c294878917b9 0x12940c4810d055e 0x1ac428b86cb032a 0x2eec31187870012)) (q (w 0x36745ae8d9e8313 0x39642c7890f1162 0x19d46e641958e86 0xf1c1f88b630f82) (w 0x19640ca82290bf2 0x1aa43a5863f1252 0xf044938d4b09ca 0x1a6c24c89190766)))) (q (q (q (w 0x12cc39b86970922 0x11cc0c484b511ca 0x17ec311891d122a 0x246c36587871776) (w 0x145c35880e90006 0x211c22083e68313 0x246c2338479081e 0x293a0cac065000e)) (q (w 0x8a6032847d1d3a 0x82401981730285 0xa5c336880d18ce 0x17f438a8229108e) (w 0xc48d874b0e0a 0xce03285370c7e 0x352c0b9c3e70e69 0x1c03281950066))) (q (q (w 0xce382891f0006 0x211c14b81b31a39 0x119c21a8d4b08fa 0x12401d856f081e) (w 0xcc74381691162 0x246428b8537094a 0x1d2c0c4891f0bfa 0x126c31f80031236)) (q (w 0x243a019c9150932 0x5a628b86b1159a 0x388c4b982eb1219 0x308448a80330966) (w 0x5a40c48517119e 0x308461781428067 0x19bc4238c5903ba 0x1fd440688351d4e)))))) (q (q (q (q (q (w 0x1c9c1d98cc513fa 0x145c35880331aaa 0x1aa40c4891f0bfa 0x18fc001891b0e96) (w 0x24a43648ae702d2 0x249c3ac8c708067 0x8a64768926832b 0x249c1148513006d)) (q (w 0x1f520cac1951232 0x65448b42298922 0x150448b41959252 0x1b6c08b8c44855f) (w 0x16845878c568627 0xecc05684b887cf 0x62c5fa82030a6e 0xb6c3b48a0f19ca))) (q (q (w 0x1a5c34c86f50ace 0x96c39d873f034a 0x1eac02c890d06c2 0x245c445816910d2) (w 0x233c354863f0c4e 0x11cc30f83e906fa 0x1b2437581950e96 0x1d843ca8acd09c6)) (q (w 0x5a648e80751236 0x80e3d585d1122d 0x31043d385e51b59 0xb3c34286990dd6) (w 0xfc63b086c91386 0x3a42678afd1231 0xa0c1ce82d7034a 0x159c48f866104fa)))) (q (q (q (w 0x18fc757444188be 0x110412d891d034a 0x233c56686eb09c6 0x1d2c23987610d92) (w 0x159c1b08651032a 0x80c48683f10f2a 0x1b243b0861f02d2 0x249449480751236)) (q (w 0x80e2d588fa82d3 0x35c0d58e871161 0x2b321f8c91714de 0x5a449487951472) (w 0x1c0c48b4169924a 0x1186592859e8883 0x9ac38982cb0e1d 0x1702165c3191532))) (q (q (w 0x1ac43c745ab9c5a 0x1a863678c848bbf 0xa4630f82910cd9 0x2c8a373c4f10dcd) (w 0x139c48d47138ce6 0xf7c3b984dc8e47 0x1cd636b891301c6 0x287a39bc4ff04e1)) (q (w 0x38cc1f147698bd6 0x1b6c27047879982 0x13c3bb478d822e 0x1004652477780a2) (w 0x3c004897109b2 0x5540a585608803 0x367a0aace870336 0x1f9c408878f9cee))))) (q (q (q (q (w 0x1d3c29b84670fb6 0x24940ca8169121e 0x1e5648d891509ca 0x27c02e81551225) (w 0x10d4390809d00c2 0x2743ca88b0813b 0x24940ca8705091a 0x142c3b98400813f)) (q (w 0x1740308913119e 0x2464766809e82ab 0x2454390892502aa 0x54c05c837a82ab) (w 0x4dc27f855f0ab6 0x365c48c87730802 0x13c435187490c42 0x244c45881550dba))) (q (q (w 0x233c030805d013a 0x10d4390853708ce 0x276493891b122a 0x24a449386d31629) (w 0x245a05cc7450e92 0x71c45888691bda 0x2c543ae890f036a 0x135a09bc4550e42)) (q (w 0xdea0a9c49709fe 0x1b7428484d9021a 0x1c8437286dd1786 0x13e43b9415588a2) (w 0x1364434891b122e 0x1b9427184f709e2 0x1e5653389288803 0x1e5e22a86e50e42)))) (q (q (q (w 0x6ac4468557122d 0x100429b84670aca 0x2e40aa8c61122a 0x22c422a87971236) (w 0x43448686c1020e 0x1b94390845109b2 0x1b4c09b47bd98ba 0x119c2b289290dca)) (q (w 0x318448a84010a6e 0x115405c845102aa 0xde209bc7210dca 0x1b04494890d0df6) (w 0x4dc3ca891a8f97 0x1b9422a87210f96 0x15940a98b72826f 0x1d7448781b51cea))) (q (q (w 0x119c49486d3162a 0x318448a84010a6e 0x246c05c845102aa 0x1c8437284550f2e) (w 0x1b0418289de8173 0x1ef205cc7210172 0x243417a886909fe 0x4dc5b984970f1a)) (q (w 0x1c8422880b91162 0x1b6c13c40b98dca 0x2e45a78916826f 0x55628481368173) (w 0x1a1434b8a251d0d 0x1b441b387430342 0x243c52180d31252 0x7140e488b110d2)))))))) (q (q (q (q (q (q (q (w 0x139c2b28d97034a 0x11f448d8561108e 0x352c22a845708f6 0x1a8c21a853708ce) (w 0xfa462780b9124e 0x1c8465a89190d7e 0x194473b866684f3 0x24a436883670e86)) (q (w 0x22c4412890f1022 0x15946cb86df0382 0x14b448d888d09ce 0x1afc13c85410a8e) (w 0x14dc2338cb51232 0x1d1c62786a30e42 0x9e648b80b9124e 0x156c24b873709ad))) (q (q (w 0x1c842438d050846 0x1b5c13c80b9086a 0x1cde1578d4a8803 0x125c48b46418c82) (w 0x10042d986418c82 0x9c0354401886a 0x101c2fc84b71606 0x1a5434b816b02da)) (q (w 0x1c440cf8bcd0d0a 0x24a436883671736 0x115c38a81a5121e 0x14942b28c3b08aa) (w 0x246c2438d05091a 0x1b7c41387e900ea 0x100448c86bf122e 0x1c8429b8467119e)))) (q (q (q (w 0x313c35186dd086a 0x13dc05c89270e8e 0x1ae13c891510d2 0x6bc2d48c091239) (w 0x1d1c29b84671236 0x21a427b80b9124e 0x1ac4588279122a 0x54c48c406b80ea)) (q (w 0x66a0b5c6bb0d7e 0x774038816d1d0e 0xa2c73b866c8337 0x365c458819b0142) (w 0x115c48d853708ce 0x1c5424681dd013a 0x5ac36f88251022 0x341424384230ab6))) (q (q (w 0x1ac21a827900ea 0x1a8c3a38c4f0e42 0x54a04ec0b9124e 0x156c04e89190dae) (w 0x1d42438d050846 0x9e405c84350e42 0x190448d406b80d6 0x138c27584f11232)) (q (w 0x10d413c891500d6 0x352c64d892880d7 0x50a04ec497086a 0x1dcc3ba80d703ce) (w 0x24a436987691a5e 0x10d4390848b00ce 0x125c03580b90dba 0x16740a9c52d0846))))) (q (q (q (q (w 0x246448a8917013a 0x13d427384f110d2 0x125c3c4409d89c6 0x2454275891902d7) (w 0x15046a5845108f6 0x27448d84e3086a 0x66e6608928813b 0x9e626a8d2f1251)) (q (w 0x24a204ec09d122d 0xef2200c5090ed2 0x54c2b2855f034a 0x142435184671236) (w 0x14ac20087470ee6 0x27421a88cf0e32 0x313c035891f0d7a 0x54e05c89270a6e))) (q (q (w 0x10040a985b904f1 0x114438c852d0a56 0x1ac21a8721119e 0x11ec0cd8d4a82a7) (w 0x66e2848153086a 0x211c660847d1a95 0x246c2b281b31252 0x41c45887470336)) (q (w 0x119c284815309b2 0x1a8c21a87210a6e 0x1af462780b9124e 0x54e04e806b123e) (w 0x11f46a58547122d 0xe840dd8847111a 0x10d429b84670aca 0x209c3f4815310d2)))) (q (q (q (w 0x27462787470dbe 0x1af405c89270d46 0x1cda0a9c06b123e 0x10d40a9891b08f6) (w 0x66e5098a0082a7 0x352c55484551252 0x10d439085b9055e 0x156a13cc06b02a6)) (q (w 0x121c682842302d6 0x2e40a9843504f2 0x2e6c1b38c5a82d7 0xb2c45889290da6) (w 0x13fc4348a33035e 0x111c22a87150ab6 0x123424385650846 0x282c0b585b31236))) (q (q (w 0x24543a38d0d103e 0x119c467891102a6 0x1a8c21a87210a6e 0x1af462780b9124e) (w 0x54e04e806b123e 0x211c01d8bcd0141 0x233c09281c50242 0x14541de4121834a)) (q (w 0x21a47438c5b091a 0x246c48788cf0242 0x2472090c8b1034a 0x4841bc86f51b06) (w 0x67c05a814d02da 0x22c416583670342 0x111c22a8457034a 0x246c6a585651b2e)))))) (q (q (q (q (q (w 0x233c488854f0a8e 0x10d4390853708ce 0x282c0a98919122e 0x313c3a386df103e) (w 0x2e449386a3013a 0x243c035891f0d7a 0x14b471888688243 0x15840d281bb1162)) (q (w 0x14dc2ce85651b2e 0x1d1c48f86bd0d46 0x352a0b5c88d124e 0x16e42a0816d9c5a) (w 0x119c1b0816b1236 0x1ac05c84350e42 0x54c48c8917013a 0x9e6090890f189e))) (q (q (w 0x24545f0805707e9 0x352c394847b108e 0x245c21a84670a82 0x209c3e481531232) (w 0x1a8c04e8c4f0dbe 0x247c35e80b9124e 0x1a0c25b42cb80d6 0x3a1c1f88743077e)) (q (w 0xd9c0cf819d1a92 0x69445888690a2a 0x14b4297852b090e 0x1c542b28d9705ea) (w 0x2434165891b0ac2 0x119c487812104f2 0x1a8c21a87210a6e 0x274035891f0d7a)))) (q (q (q (w 0x313c0a98919122e 0x48605c89270e8e 0x11544fb427996ca 0x150462c8d4b0e1e) (w 0x1c8429b85b90a9e 0x207c5058917086a 0x27462787470dbe 0x1af405c89270d46)) (q (w 0x1b54090806b123e 0xdcc0b642cb84f2 0x365c0b588b10a8e 0x9e4165891b0eea) (w 0x119c3a3812106fa 0x1b7421a87210a6e 0x1ac05c89270d46 0x54c48c8917013a))) (q (q (w 0x246a035c929189e 0x1a14376409d855e 0x2746a584550e72 0x16cc2dc84350e42) (w 0x249448d89290d92 0x11440cd409d80d6 0x125c26b40b988aa 0x367a090c6cd09fa)) (q (w 0x17ec3c741538c7e 0x65404e874f08ce 0x1ac0b4890f124a 0x2474309815282d7) (w 0x13a42d487e71022 0x1d3c0e384670a6e 0x243c4928195013a 0x12320b6c06b02d2))))) (q (q (q (q (w 0x34c28b809f17a6 0x156c07385fb0e2a 0x10d404e859d0846 0x1ac49281950e0a) (w 0x27e0b68869121a 0x103448e8033027d 0x145c06980e7013e 0x10d421187150ab6)) (q (w 0x2742ce81950e0a 0x5b4434890d097a 0x3afa019c06b124a 0x20440b5409f80ce) (w 0x3164073866f106a 0x247431f809f0abe 0x14dc243848b0a3e 0x1d3c2ce8705086a))) (q (q (w 0x5a44878195013a 0x21a4019806b124a 0x243a019c90d02da 0xcc035816905d6) (w 0x5ae090855a8067 0x10d42438d050846 0x108c228816a82db 0x5b448c416b886a)) (q (w 0x65438287210066 0x2742ce806b124a 0xffc5c3891682db 0x14ac366850709ae) (w 0x16740b58d4b02da 0x246421a81950e0a 0x1ac492809d0066 0x39dc33740338e42)))) (q (q (q (w 0x27650e888c80d7 0x2bba0b5c7130fc5 0x1b4c494416d88f2 0x138213cc4dd0337) (w 0x103a157c69f059a 0x1946ba42cb80be 0xe8620c8d70859b 0x16fa1f8c1cd0ae5)) (q (w 0x37ca200c5c10066 0x44416e440787be 0x9e2206c6db055a 0x111e24b84fb07b2) (w 0x12c435882f51249 0x17ac1dd840f0066 0xec0cd8e111252 0x24341ec8869088e))) (q (q (w 0x125c48a84fb19d2 0x66c08582788337 0x245427d849707b2 0x111e06b8adc8337) (w 0x107a228c2ef121d 0x1d8c228441f81ae 0x4bc0868401121a 0x125c4948acf0afa)) (q (w 0x161c1bd440189fe 0x1dcc086812b004e 0x114636e837a8257 0x244c22882ad03b5) (w 0x24540cd806511aa 0x2afa23ec4ff092e 0x155448781b518b2 0x165c6a589270fde))))))) (q (q (q (q (q (q (w 0xf6c2b38529169e 0x2fac41082ad181a 0x313c27f853708a2 0x13c41f4859d030a) (w 0xc1448743db88fa 0x34dc423813d03ce 0x1d241f987c70fce 0x136c49383c70ace)) (q (w 0x1a0c35a83b309ba 0x31c1ed84b50966 0x13427f84971226 0xf6e23e84f1189e) (w 0x13fc24b803f04f1 0x159c3a48b1284f3 0x137426d8927078e 0x1a0c35a84750366))) (q (q (w 0xf6c0308447108e 0x125c23e84f104f2 0x9e6627804d09fe 0x206413c84011235) (w 0xf0a13cc4ff097a 0x31c2c38e0307fa 0x111c26e803f1226 0x9e449286b10d9a)) (q (w 0x4ae09584ff092e 0x288c31f89a51019 0x293c42386a90c02 0x42c1f1871508ba) (w 0x62448f83b30e0a 0x13fc24b8ddd0066 0xc0b4890f032a 0x161c1df8915123a)))) (q (q (q (w 0xce3b980d7124a 0xcc26b85eb1251 0x249435886cd1c06 0x1dcc06b84ff092e) (w 0x2e9a019c10d08a2 0x12cc12a85370482 0xecc50589fd0b96 0x6ac128819a8483)) (q (w 0x35c53780c70bba 0x2b3c48d84bd1032 0x125c27f8a1f0ace 0x9046e842798066) (w 0x1ad4493863f198a 0x244432982791c06 0x1da42168c4f1242 0x27f427f8033092e))) (q (q (w 0x17fc13985c70d7a 0xf1c62786bd146e 0xcc27f86d309ba 0x207441d881f092e) (w 0x22340d58af48483 0x13c469b8847015e 0x247c1eb83df122a 0x206409588cf0482)) (q (w 0x246c36984dd097a 0x13fc50f8567159e 0x209c3f48033092e 0x34c39a40af923a) (w 0xe1409f891f01ae 0x13fc24b86df0d7a 0x90662780330256 0x66c1c289e3027d))))) (q (q (q (q (w 0x4ac057824109e2 0x125c0198acf1236 0x2be4948c5d09fe 0x1d444948acf1235) (w 0xcc27f8497015e 0x1f8c505806a815f 0xc940cd84730b4a 0x35c53780c7075a)) (q (w 0x20643b481b51c06 0x137425e88cf1252 0xcc47485670d9a 0x125c27f86b10e4e) (w 0x654001891b0e9e 0x2bc0b4890f124a 0xce06e878a8007 0x384c47480ad0759))) (q (q (w 0xbc29a406b8242 0x1bfc697402f8962 0x5a40018270815f 0xc17688688257) (w 0x1ac40b7419b8256 0x1bb439982d682df 0x12c40198c270866 0x1ac427e8ddd11ca)) (q (w 0x14dc0cd86d3119e 0x246c29f888d092e 0x2492019c9290afa 0x4ac019819b9466) (w 0x66a019c00310d2 0xc4348033032a 0xa1458a40338256 0x90637d873d04ce)))) (q (q (q (w 0x13f46ee806b11c9 0x4ac019819b092e 0xc43488cf0a6e 0x66e6ec84b48067) (w 0x99e4fe8a0b16b1 0x357a138c0b502f9 0x9ce6fd84dd080a 0x1b7a05bc0b71375)) (q (w 0x1aa410342798c2a 0xa162508ae8840f 0xbb6441830510d9 0x11621edc10915ed) (w 0x2c043bf43df9c3a 0x2ca21f9c2a5146a 0xd841cb4401852a 0x215c0d888c0880b))) (q (q (w 0x187430f8996885b 0x116605281f488a3 0x133222ec0cd16c1 0xcda23ec6b9181e) (w 0x35c0cb43378a2a 0x7541cb448b818e 0x128652087d2891b 0x93a266c0f506b5)) (q (w 0x5340cf424f8da6 0x2de36e80b6833f 0x28c21f5c75d07d5 0x1ac44c244d58a9a) (w 0x2c60588b8a89c3 0x10a2274c7671609 0x43427644298d9a 0x149635c8a9689db)))))) (q (q (q (q (q (w 0x1172189c57f0625 0x8fc048445d81b2 0x14ae0ee8b6c8123 0x299205ec6c70179) (w 0x7ac5ad454d8a1a 0x15fe37f85f28ae7 0x90a123c6ab048d 0x1d841674243893a)) (q (w 0x80e2838202859f 0x2e224ec68519dd 0x7546a040b98b16 0x16ce36189f28b2f) (w 0x89210fc60f043d 0x4240fb42258bce 0x2de2c880b683ef 0x25622c8cdef1ce1))) (q (q (w 0x3641bb45b98c32 0xfce6f783f286ef 0xd122eec6ab0f69 0x49425043458db2) (w 0xb4e3a582d28943 0x24a1d2c3a51489 0x179e05580a304f6 0x158a0fcc56303f1)) (q (w 0x340cb45eb81ea 0x52e0a7814b0be7 0x20c22ffc23b0f49 0x47e1d683af023e) (w 0x149e37b85270e1d 0x8fc122866119ed 0x18561ab82d88c03 0x1906080810b11bd)))) (q (q (q (w 0xf8a35dc0d50575 0x16f471384d70902 0x1b6634b868d0832 0x1c4603380d91a69) (w 0x11e40d9856f07b9 0xa7a1eec6bf09ce 0x26aa122c23f048a 0x29ec376429f8a22)) (q (w 0xf4c3af82bc8e27 0xb742f4822a857b 0x31021e9c4d31526 0x96c58c87218456) (w 0x8ec1e947278212 0x37aa1e9c4dd114a 0x150c29a454f8a9e 0x18244ec414f829e))) (q (q (w 0x1ca62848d228c13 0x349a39ac2ad1671 0x188c5d143e187c2 0x3fc4ea47378d96) (w 0xac417988808e73 0x16c20482488ed3 0xc5415d869f15ce 0x4f409f83930a76)) (q (w 0x1da44f38517162e 0x2c5a3b4cccf1356 0xdf43b9c9e714ae 0x1e2617989428eff) (w 0x26ac667877f196e 0x1e3639e89ea8f17 0x3374294852d0f3e 0x1e3e4d58ccf148e))))) (q (q (q (q (w 0x363c2598751094d 0xe1c3c7869f0582 0x4bc3c583930676 0x15bc3bf84e70d7e) (w 0x1da409881d51192 0x7ac4e389ab199e 0x315c05385a0894f 0x1f6450187c70fc2)) (q (w 0xecc29b83e6814f 0x131424884a3148e 0x26645be8df7014e 0x1dfc35f84e7094e) (w 0x271c42e88c90ade 0x7ac09881e703aa 0x1da407489ab034a 0x6143a0896a814f))) (q (q (w 0x36243b48ccf097a 0x2ff21f3c0a70286 0x341c248c4470d3e 0x26ac0a183e71192) (w 0xf9e0538769199e 0x27aa253c2a50f11 0x2ea416884c59882 0x2ac0508457010a)) (q (w 0xb4625e8907179a 0x15bc1e6898115bd 0xd5c2d888c913b2 0x13ac0748907020a) (w 0x21746fb80570f12 0x3054197802905a2 0x129c51a82bf0582 0x26645be80a7199e)))) (q (q (q (w 0xa7c4e387690266 0x1ce44a1429f87ce 0x1da414f82f305a3 0x355c6c4881a853f) (w 0x1dca1f3c5150f02 0xdf405383e7053e 0xc144ae40a79356 0x42c080881a853f)) (q (w 0xddc34f8d3e894f 0x1d44e343778e06 0x1ce617989e68b43 0xecc50489d906ee) (w 0x193c464856f09ca 0x206c1688d071372 0x1342488999094e 0x36240a183e701d2))) (q (q (w 0x168435c80d9027a 0x1da606c876887cf 0x1da43b9c2eb12b9 0x250c152834c8ed3) (w 0x1da635c80d90ed2 0x24c21a82450149 0x7d42ff8351185a 0x1bc0ba8715014e)) (q (w 0x132c51a8cd5182e 0x3fc0848adb1372 0x250c168810d054a 0x16842ce86b901b2) (w 0x1dcc1f38769025e 0xe1c349878c814b 0x377c160852d0a52 0x129c61a803119ba))))))))) (q (q (q (q (q (q (q (q (w 0x23c461c84970216 0x29456a80a71372 0x16842ce86b901b2 0x2961f38769025e) (w 0x364223802503f5 0x7543b941f58d72 0x279a122c3e7014a 0x250c23e86cf053e)) (q (w 0x2940ea8907048a 0x145c39c40a587ce 0x15bc3044245814a 0x335c07485b10d4a) (w 0x27ac580856313a2 0x241c3928be70eaa 0x279c2d082b1024a 0x26e428a89990a2e))) (q (q (w 0xa9451a80a509fe 0x1ae406c82451286 0x914053829e848b 0x145c27f89e71372) (w 0x3a6a052c0d9014a 0x29e15280d5018a 0x7ea122c6851a15 0x14246fc429f8d12)) (q (w 0xa9456c42d18216 0x29605289aa86a3 0xb0418c82091b0d 0x1c9a1f3c63f057e) (w 0x1b5456686eb0262 0x2672253c7ef0ec2 0x1b54296c7610ba2 0xd0e1a189748c13)))) (q (q (q (w 0x15a420b8c79091d 0x1c8a10dc21b0ada 0x246220bce7300ea 0x139c43489170006) (w 0x6cc2d4448f89ea 0x138448b472388f2 0x243c175890d1d9e 0x247a392c6dd02d2)) (q (w 0x18da393c5c70882 0x62434f84e51b3a 0x1fa453784b51232 0x14fc35880330a2e) (w 0x28ac48b88150a6e 0x1c9c48a84730cda 0x184c33c85c7123e 0x6543a5863f0d52))) (q (q (w 0x3b3c14a80751236 0x5a448782eb121a 0x278c6aa40338dba 0x296c39a869f044e) (w 0x22c408283731696 0x173427283b31b3a 0x145c4fe87e91232 0x245c40688150006)) (q (w 0x1aa430984730cda 0xa5448d874b0c7e 0x243c175890d1d9e 0x1d439287710066) (w 0x1b740b481950e0a 0x62422089148313 0xf1c61f8cc48313 0x19bc419882f0fe6))))) (q (q (q (q (w 0x27c4468c590a7e 0x35cc2338847185e 0x18fc35486130cda 0x1d448d81950e96) (w 0xfa4175890d052a 0xc48c86c30a3e 0x5a44878ecf122e 0x11060c4891f0dba)) (q (w 0x11c410d84bf1a39 0x19bc00087ad06fe 0x27210dc74b197e 0x195410d85370a7e) (w 0x8b41d985ad0bb6 0x331410385b30416 0x282c41d87e91ba2 0x2034405881513fa))) (q (q (w 0xc48c86c30882 0x184c4888921122e 0x6543a5863f0d52 0x3b3c14a80751236) (w 0xcc36e8169121e 0x245a001c189123e 0x624001862715ce 0x3b3c175890d0d9e)) (q (w 0xe36e8169121e 0x171448f83c70689 0x8d42e78dd107ea 0x199c33686510462) (w 0x20944fe87c91022 0x1afc20b881f104e 0x11cc48b812b1232 0x1a941bd8613122a)))) (q (q (q (w 0x1d448d8751091e 0xc4928305121e 0x27c44640338c7e 0xa5c63388470a7e) (w 0x290c31f837b0462 0x207c5e1803307d2 0x24643a886bf082e 0x1d448d89170256)) (q (w 0xc4928305121e 0x278c0a1409d8c26 0x30bc0f38dff0716 0x204404e8d73108e) (w 0x246435f8417104a 0x184c48b8a430256 0x246c3a88bc306f6 0x2494182890f00ea))) (q (q (w 0xcc1f4863f0006 0x1b9409589168067 0xc144878033124e 0x174a001c003124a) (w 0x2a3c32340338766 0x334a04ec63f08de 0xc48e409f8792 0x4ae1e084b28007)) (q (w 0x156a0b4c7a70729 0x1faa0c4c4190846 0x370a0cac1c1064a 0x19ec591421b8d96) (w 0x11a41e48b12845b 0x15a42498a548463 0xdee3b1857e868b 0xa421bfc4251cad)))))) (q (q (q (q (q (w 0x9a422142918c8a 0x2be21180ae84d3 0x316a1fac42b0e31 0x22a0a6c17b029a) (w 0x28421b848708a6 0x22e041805d0152 0x105e15480c51c11 0x26ba212ca810005)) (q (w 0xa215c75100ea 0x20446b94437867e 0x1fc3a489aa8883 0x11a621389ea8887) (w 0x11c605283091109 0xe0a247c0cd19b5 0x29425e82a50d72 0x62c1ce4383891e))) (q (q (w 0xdf44f58a571856 0x88c13b8383120e 0xa9411d835d13f6 0x123a1c1c9e70d9e) (w 0x241c1c1867f08d2 0xa9423884c513ce 0x32ec1e943839286 0xe2451a889500d6)) (q (w 0xa9448386b906ae 0x2e1c63886db092e 0xe0c4dc84fd1286 0xb040fe824880d7) (w 0xb5460f848f1976 0xa9435c84fd00d6 0xe0c4dc84971286 0x1ac18489e680d7)))) (q (q (q (w 0x4a035c0a5110a 0x221211cc2430472 0x1ae03580a505e2 0x1b44121c6ff0e79) (w 0xe0e56689ea8493 0xe26344869107e5 0x2f3414e8359033d 0xd662c58c8c833f)) (q (w 0xf4e35f84eb0dbd 0x159c0d28af512a1 0x43409b8c11159e 0x3434360892b12be) (w 0x207c1e9894f0fc6 0x125c27f86a30c36 0x186c40f83d3129e 0x101c0cb44698d46))) (q (q (w 0x4ae2a5812a88e3 0x1242247c10b080d 0x4be35c8133025e 0x184c14b84411069) (w 0x34b415f83190cde 0x2544425869f0a6e 0x75c0e984b70966 0x1ae475680d50262)) (q (w 0x257a0ebc95d0c7e 0x1a7c1d28be70cba 0x27f450188910d2e 0x11a440e853f136a) (w 0xf7c4a883d3132a 0x145c288861112b6 0x75c0a184e314be 0x40c07488d712ae))))) (q (q (q (q (w 0x41449586c70036 0x254c3548107129e 0x75e4ae8ead01aa 0x35ea1e9c2a50995) (w 0x3f40cb43df80be 0x65a220c3df01fb 0x2ba234cd93018a 0x1a1c20944918b0a)) (q (w 0x53e2bc814e8827 0x1bfc2c28ad11535 0x1c2438e84b2897f 0xb2c0cb44c58a6e) (w 0xb2e28488d107ae 0x29d22bcc05f032d 0xb440cb45ad8a96 0x65a2d9cd571a62))) (q (q (w 0x14242d945cd9b12 0x1ae46ef86f08b67 0x294c63682ba8b9f 0x76a2edc33f1966) (w 0x65c15688d1093e 0x43428482d11822 0xf5c312841483b7 0x152c0958e250046)) (q (w 0xb461df85010902 0x105608c8111032d 0x26ca30dc0ff032d 0xb5a31bc6bf0d7a) (w 0x1c62323c03d0076 0x14040888c0d042e 0x14342d6465d8db6 0x16b667580028a1b)))) (q (q (q (w 0x12d4386806f075d 0x1ac4d543af8d72 0x1a1e052888480d7 0x1aea372c8d10455) (w 0x14fc44c420f841e 0x1b96372811e8de3 0x26b404486b91699 0x108601184208e13)) (q (w 0x24ca1f2c3e5135d 0x39443a471d8a26 0x16262c48e628e4b 0x2a92124c5770491) (w 0x3d44b98197055a 0x1ce61df81968e4f 0x1d5637b85691421 0x1dc2209c41311f5))) (q (q (w 0x77c5ce85bb1c0a 0x54c4954769892e 0x184c4768acd1286 0x1f9c408894502a7) (w 0x50c29b81a50b4a 0x47c22380d71bba 0x24e407a810b0202 0x24c449b84730d62)) (q (w 0x17443a285170e06 0x1dce49984970d96 0x125c67880c7023d 0x383406b85868eff) (w 0x1c0c35884070efe 0x17c22c3c4970a2e 0x24ac406863f064a 0x2b340a98e01111e))))))) (q (q (q (q (q (q (w 0x14dc4a285e30ed2 0x35c6ee81210286 0x1dcc3bf8567088e 0x3d424b85870216) (w 0x24dc23986b11272 0x145c57387031262 0x24cc36585d10e8a 0x50c0e988488243)) (q (w 0xecc2238e930f8a 0x54e49884b719e2 0x24ac2f1cacd1289 0x145c3588a7f05ee) (w 0x1ac42f145f19266 0x5d403747698a2e 0xddc265853b17fa 0xbdc0ca8003111e))) (q (q (w 0x54c34f87691256 0x13944a1863f0be2 0x1d140908935006e 0x24e436585170ba2) (w 0x1c0c49889370d62 0x178c5bd41219266 0x24cc090886b0d62 0xc84146800082a7)) (q (w 0x2d7c1da83c90656 0x1ebc5698b070eaa 0x11cc309853f0376 0x1aa431f84f300b2) (w 0xecc58e432b8e96 0xa5c0e287c516be 0xcf45e78c771092 0x1d8417e800301be)))) (q (q (q (w 0x11cc3588613128a 0x223c3a5863f09e6 0x17dc49e89390656 0x251474688b28bc7) (w 0x2b922f8c5670ade 0x1f9c3bd8811100a 0x11cc58985a70792 0x22ca3aac4f300b2)) (q (w 0x7140d7884918de 0x1d545058206838b 0x33942d383b50fc6 0x1a5c2f88b89038a) (w 0x2dec195888f0bc6 0xdc4a1863f0e96 0x13cc0a984fd126a 0x11cc090886b00b2))) (q (q (w 0x17dc07a85d5126e 0x24c449c8613127a 0x2512090c9330e06 0x484358850f1aa6) (w 0x2bdc0cb41219266 0xa9406a80c509da 0x143c3588bd482a7 0xed617b8890838b)) (q (w 0x19fc39f818b071d 0x2a84620825b0bca 0x1d8428d842706c2 0x16c21c7c2a51762) (w 0xd742d8450f86e2 0x178e38180368b63 0x161a238c41508e1 0x161e09080f5021a))))) (q (q (q (q (w 0x155c5568ddd08e1 0x11c415685e88eab 0x27c3d045e9882a 0x13f43aa476989ca) (w 0x159c5894755892e 0x136e26e84db078e 0xb5c34f823309b9 0x65c1138ac88ee7)) (q (w 0x161c392447188e2 0x14a40f445878242 0x17a41198ddd05ae 0x2e1c47484dd1bf6) (w 0x7a6365849718e2 0x61403a81210e4a 0xd0e1b083428467 0x8ce25e8de50465))) (q (q (w 0x221a3bdc45d1661 0xc17b886d1116 0x1054392802d0ef6 0x484119810d0232) (w 0x2bdc22e87248467 0x218c08b8c8707e6 0x1dee35982a50d96 0x54c4fd867f07e5)) (q (w 0x1b2c359877b021a 0xa33fc4bd01ea 0x161c090867f030e 0xd7c3b941878466) (w 0xd7e08b86cb0d42 0x127e238849f0bd1 0x8cc431835f030d 0x12f46f285870242)))) (q (q (q (w 0x8ce17e8002830f 0x2e122c3c4fd12c6 0x2a9416b868b044a 0x61a112c76106c2) (w 0x26b22c3c1210b0e 0x8942c3835f03d2 0x2532112c0750242 0x6140f4835f8606)) (q (w 0x7a60f488bc8b0f 0x125c3aa8b7109b5 0x1b2c2398059135a 0x154c006443b8876) (w 0x262c24b8ddd1bf6 0x1bbc24f843b09b7 0x25f436586af11da 0x16343b8443b8406))) (q (q (w 0x19fe1af8c7111d2 0x1bbc27984db093d 0xadc33f86af0876 0x80c365858703d2) (w 0x8940c380750242 0x7a427e835e83d3 0x34020f4c187044a 0xc0c4a68203805a)) (q (w 0x7a420a81870466 0x16c454042258242 0x8cc15bc2a5112a 0x7a407a8415044a) (w 0x2e7a0c3c1870242 0x2b344cd41e983ce 0x21cc3928a3d0d62 0x10ee01b8724844b)))))) (q (q (q (q (q (w 0x89424fc2f71295 0x379447689ba844b 0x253a26dc725006e 0x2c7c5a5458785ee) (w 0x22d42b3865106e6 0x20340d5859f0cce 0x14fc6338ca70fc6 0x329a333c63f08e6)) (q (w 0x33c429b8447174a 0x184425467f896a 0x1a860d281b30286 0x1f8c25989fd0065) (w 0x1a8465385a70a6e 0x2d2c0cb88b50ade 0x19fc34f849b07b6 0x1b2c333889101a6))) (q (q (w 0x145c27286b108e6 0x27f42628c668ccf 0x1844a444c5841a 0x212c0ee87070286) (w 0x1314406866d052e 0x199c194889101a6 0x257428b821b0c7e 0x34b42c382f710da)) (q (w 0x11cc4be820d09b6 0x1c9403a8187044a 0x65a262c12105fa 0x50c6c480ff00c2) (w 0x145c0ee870709b7 0xbdc4a9466781a6 0x136c09e44c5898a 0x221452b84e089b7)))) (q (q (q (w 0xb5c11381968cff 0x26aa350c7351822 0x10ec1be86dd0cfe 0x238c6c5467f8242) (w 0x1f8c3f38c671022 0x79c0ef8d6d0b4e 0x18fc3a581a503aa 0x8d404f80008e0f)) (q (w 0x14f4148866d051a 0x20443188207048e 0x27f45058c67161a 0x11cc3f187e50fce) (w 0x1d2c27286ad041a 0x199c5f942358c7e 0x14fc31f866d1156 0x139423982350b3e))) (q (q (w 0x197c25942478e96 0x20344fe85d30766 0x167c29b853f048e 0x1d2c272820d08e6) (w 0x1a82123c517046a 0x15bc6b68c8b020a 0x145c5668707048e 0x1394239804512fa)) (q (w 0x19fc39286b10876 0x61c11284c5041a 0x36da123c12105fa 0x96e365876104b6) (w 0x14fc43181cf10c1 0x6942d385a90ade 0xa4412d88868523 0x19fc3a58235048e))))) (q (q (q (q (w 0x1144be80f509ca 0xbf4262822508e6 0x8d60908075030e 0x8d443b86091375) (w 0x1314090818705fa 0x1d8427083a2846b 0x8d443d89b113a6 0x48417e8225098a)) (q (w 0xbf43924225830e 0x89609082250e06 0xa942d88a810e11 0x8d644380f507f6) (w 0xf6c23482b70435 0x8d415286b301ea 0x26b44dd8703006e 0xe3c1af421b8006))) (q (q (w 0x8d607a872501ca 0xe3a123c673164d 0x96e15286b3094e 0xade4a9830310f5) (w 0x21cc43084e50329 0xcac448438f8606 0x21b44a3894b12ae 0x1d0a15bc2b7071e)) (q (w 0xb6438a87cf0bca 0x39c71d870100de 0x36409d847d0a2e 0x1c0c5f382b707a6) (w 0x143c35986cb046a 0x3d4609825b054a 0x1a1c181895c81cf 0x3d4609825b01ce)))) (q (q (q (w 0x14fc633880c81cf 0xcd4239889b1b3e 0x2cc415f898d0412 0x18fc43b81530e6e) (w 0x26c44dc83030c26 0x96c69680e7129e 0xa9410d8c130a1e 0x61c11280030d66)) (q (w 0x39e03a812101ea 0x1aa44fe8a0b165d 0x2fc43a1413b8c7e 0x367c32883ef07da) (w 0x1f5c4068237089a 0x82410c813b0f46 0x158c5a28b3105b2 0x225469c80d50632))) (q (q (w 0xf6c31c846901d2 0x184c07a86cb0baa 0x143c4de863f0d66 0x2f443a68295054a) (w 0x263c381899e830f 0x3d412d8951030e 0x267a0c3c9c9135e 0x26bc0c389c70bc6)) (q (w 0x2e1c10185e8830f 0x61c4cf84fd092e 0x80e3b089c8830f 0xc27082f712a2) (w 0x1d4090899f030e 0x1adc0bd421b81ce 0x21e40c38232844b 0x39c03a81210436)))))))) (q (q (q (q (q (w 0x48635489a081cf 0x8c20c3c3350305 0x16ec6ed421b89ca 0xaa406682c28463) (w 0x8d638189ac8467 0x8de07382eb12bd 0x1ac428b829f0969 0xade17b800284b7)) (q (w 0x96a161c2e501cd 0xc17888870eb6 0x2244d680e70586 0x221c61a8afe84b7) (w 0x33c407382c705e2 0x12ac25284af0d62 0x8dc11a89ad04b6 0x8de61a8002846b))) (q (q (w 0x1ac436582350dd9 0x8d64d6825b0956 0x1ac424b84fd0961 0xe3e17880e684b7) (w 0xc546829f00b5 0x221c04489ad05ca 0x16e1c780e7046a 0x4f2118c23119e1)) (q (w 0x1bdc23040fd81fa 0x42c0cb42358a72 0xfb6573899e8747 0x145c1f7cacd00b5) (w 0x1d443c899f0d62 0x10ee03a887887f7 0x2c5c226c2e50005 0x1186073875f129a)))) (q (q (q (w 0x1d7c2308e35056d 0x254215bc6cb0a3a 0x16c15b846185d6 0xade21d83fb01ce) (w 0x65a12ac2551bc1 0xe8c4b843fb9b0a 0x257435783ce8747 0x31c24783aa879f)) (q (w 0x125c472825b1bba 0x11a62e7800284b7 0xf3e36e8a57079d 0x1b2c3118bbf0899) (w 0x74c749447d81ce 0x1f14001884b1a52 0xb1c31f82e50786 0x252c272874b01ce))) (q (q (w 0x11f44a983b3129e 0xa1e1c2b7079e 0xf0c1e082e506ee 0x48a1e0c94d01ce) (w 0x25ac003813f03ae 0x3642cc83770d3e 0x1acc07382c70946 0xf041618003129a)) (q (w 0x75e1e7870508fa 0xa1e0cc391299 0x75c1e083c38586 0x121c22c81428783) (w 0x18d4003802b0126 0x381411884470bfe 0x19941bb8ded0872 0x167412d849701b2))))) (q (q (q (q (w 0x2534359893f056e 0xf3c38282c30006 0xfa41e081d700b6 0xe8c08089708057) (w 0xac209894a8463 0xae07382c703ae 0xae01585171299 0x75e29b87b90de1)) (q (w 0xcf46988c490b99 0x3460ef8ad501a2 0x35bc4d58a570ba1 0x96e01586cb0dba) (w 0x1bec14381351199 0x1abc19f805b0bb6 0x145c4d5844d0ece 0x96e01580e704b6))) (q (q (w 0xb0e5d08dc5172d 0x6940f38c0316bd 0x29bc1048d12867f 0x20340df8c671132) (w 0x214c6018d7316be 0xac43a5851709c6 0x2be416143778c7e 0x18fc19f837700b6)) (q (w 0x138c0eb89a112fa 0x1d2c07a85170a3e 0xadc015825b08e6 0x16a0ebca3d0786) (w 0x38d41e1425b8ec2 0xac0eb86cb0ec2 0xfbc436402b80b6 0xac3d580e683af)))) (q (q (w 0xd9c2f08e8c867f 0x2f42b3856f10c6 0x280c58682070ed2 0x2034405880f1416) (w 0x1543e2866d076e 0x17dc161883d02ee 0xfa4433887f058e 0x1d2c239861909ca)) (w 0x558c7e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,262470492037476332793191841836),(1,1474612),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,1121523311076442136),(22,1121514519010779269),(23,2787925302296982284059550938786404027631575174),(25,13134969058334249623588),(27,139102516740183),(34,548888),(37,74356280566225577106915463),(41,6653432566578965880628686281580614),(42,191585238067286573841406761777661206868853406183120920),(45,17047691495),(53,138551418593404),(55,990910679572848773),(58,225),(61,41210530509533317509903960959219826808),(63,16979599447),(64,9445881522747256512685),(67,67103020796430335752716433),(68,2080933),(69,4543754980432328064379527609065607),(70,609136323133382041685091147919),(71,7600914342913118437519),(72,7121222419309793493125),(77,7969952794534355320979),(78,316950432826297992311074267184),(79,812120101421584155593287475208),(82,138550613057660),(83,74356280534699279129976981),(87,9445881518899636977883),(88,1117015866312695895),(91,76774759484807189300715639),(92,9445881502405955821775),(95,631425893780982409545748070559),(104,7969961819877431025817),(114,136903426236569),(115,16711999542),(122,163),(125,77078356052819889910890526),(126,65287897933450025815294084),(138,1013428127148531847),(143,534855082711522775972787028022),(144,14228103285),(148,131407076188334),(149,8302007727800557142149),(151,7859128211055597133957),(155,8191327264458147291289),(157,126035239624315095912775716),(162,316947712890786820833831034916),(163,8523265057398753345686),(165,7600977380114030616710),(166,32071479521650211421856533400058470540),(167,9224385467181551575197),(168,42207248647614553676782130088520089747),(169,8523220020301692837974),(170,8191322758109136871577),(176,100065759666229),(177,135252212474006),(180,9076874571032630321330),(181,106692426510489276461580348),(182,106390194929471084095053841),(183,9187469457737461080260),(184,77379406785511092500332701),(185,38219787826193520468763713548881821830),(187,83572547788824),(188,1603350193733673013),(191,8264843959344669401113),(192,118209782243481),(195,544748327599101491687795622028),(196,1135030266232471759),(198,562189010621888952253021714533380497391638),(201,9445602259984048185489),(202,37782658542157598305034269),(203,9798992004),(204,77076142159802075190575246),(205,604181237950603191449312477208),(207,4503172830366779974592985813885070),(209,39715351877986009869311789911239737490),(226,1121520016569147575),(232,557121078272726585324201902213),(235,75264635322568907766104088),(237,968384433085481113),(240,972869339471618183),(242,631417429234200762587020525716),(244,62871263752303636082950277),(250,7969952806079227306117),(251,7969961814378463568007),(252,77078097640790622163222690),(253,1098994319703179412),(254,968391031363379333),(255,9187523500931043066009),(257,1157562008465842272),(258,117110136397977),(259,114852675792881975070302299),(263,846776247359053957),(264,74356059173766546995822742),(265,12081004709),(266,11544076420),(267,9076811514592278274198),(269,2596405950115504678759645254516744),(271,13872496543862459474008),(272,100065759109144),(274,4482878044082744748514611005898892),(276,522449386558526645283703742489),(277,126455515504774),(278,126035239624321692378751036),(279,8523364151435908800665),(280,69823657410009289765101700),(281,9002970478057132163219),(282,2596457949339663019896917323284540),(283,77681453790995006733983796),(284,74357239914028594649202823),(286,1135011022027219100),(288,633902378470275654318923940002),(289,9445881518899100082366),(290,138000857333908),(291,21270183528423902203035965892206231584),(292,9445881510652964200638),(293,7969952812676565639318),(294,102266259734690),(295,1148541614467752086),(296,36574359997414817386799136),(298,266401423530833523479219857332663364526229285178392622),(299,871548477895258300936769216537),(301,141303956168897),(307,1032480683002407281767987314748),(308,130302598029444),(310,13577380156182507151399),(311,77077323035185857238147225),(312,66496823744056356223737996),(313,609136927743874817037295599753),(316,930969599633477189229926350921),(322,74357940935342691024519315),(323,1148557009912176828),(327,2150158270771006118245676664365100),(328,479149643515923986301965296052444880044056),(329,16644571318),(335,116010624778388),(343,74357129229051205103542439),(347,136904700592152),(348,886400735498763035596462563366),(349,103366241058964),(350,1148554809278390455),(354,8486204919017993150497),(357,69823399119555766512722052),(358,7785431311701242953865),(359,9408960995957830770838),(360,74961702819331209761988741),(361,63140865388218996343546218549833220125),(362,1121500773102297223),(363,104465886920854),(367,99517413433477),(368,134702926586022),(374,136352327991320),(389,40877614981350712287078843122203680841),(390,4103511358383429740324109640545808482853502980),(393,1013428127954034847),(394,135802303979668),(397,114852675792886373586313275),(398,66498779238544706290983045),(405,2535563674273743309084675524501529),(406,139102516093015),(409,1121524415756706005),(410,851279847053607069),(411,959377231817392261),(412,702640713217089569),(415,1121523312888381464),(417,77380661434358718149353645),(418,2596440612436530900450394843430944),(420,17046896693),(421,900803494868099159),(422,73752444805181621541191828),(423,7084410015749225414812),(424,968374537346662550),(425,309515538592784015738666352672),(427,869299743725289634),(428,9408956492909435781240),(429,1148524020670759074),(431,14228652057),(433,7969862721992052097160),(438,77077212197062438848536726),(442,9408965512752537133215),(444,9408965508355497320607),(445,1148541614736023735),(447,9261301457382376915087),(448,1116963634410356823),(449,9298280543611744952444),(450,968391028141875336),(452,7785390790851347792020),(453,972865490711109768),(455,16711999513),(458,9076834016645281628334),(463,9445602263833949544608),(464,1144037465621373086),(466,484618917385822984173483018898564104503300),(467,1148538315798208669),(468,9408663734191356371094),(469,887298196832829572),(470,896305396087570564),(471,544758907138954728584453980294),(472,73752444949314405024342149),(474,105563585683484),(476,1459221259950268420),(478,7969898751339095335045),(482,116561924366468),(485,13208400238163494821961),(489,959367338091905177),(493,1040432131183157383),(494,316949224343213745700725841937),(495,7969898751339229552775),(496,4990047236500344315688311944822918),(497,1035941177416278150),(498,1139533865389334624),(499,40545125428329584039763465536239607900),(501,1148557007093506231),(502,9187586561774072307808),(504,549710363957796167558068674705),(505,74357940782199410422628500),(506,8043748803320638677191),(508,544758000333999643855835906182),(509,65289927079801733359214724),(512,12886081585),(513,63475357754257671850197139),(514,9408708775686329204896),(515,8523368657784918950023),(517,8117526769666033623193),(518,118209782268051),(520,574473699433001609407595872390),(522,118209782145156),(523,1121499673456222355),(525,923326993851793540),(527,8117540287059971874949),(528,7637681711578803675270),(530,869298643609600052),(531,1148524020133961863),(532,1121523864993964185),(533,117656402206806),(534,8264852992934283845665),(535,111225898266481892702920773),(536,77380587507724103134396444),(537,9076770979996205637767),(539,139101174472756),(541,10201333784),(544,65289410570970968496464004),(545,954834047623503959),(547,73752444949314401802985605),(548,116556890382423),(549,1144001177240477729),(551,1013428127954018461),(552,16644636777),(558,959366236432547864),(560,123158187999287),(562,316943783475972630676980883478),(564,65289927318511755197464628),(568,69823436044559212631703684),(571,2596448046424512685985578189455377),(581,117108257235078),(582,7121298999746992791705),(583,8523368657784918974599),(584,9445881518899636953303),(590,16845856949),(591,109964048269365),(592,48362678154870442491625488),(593,7969952822025031950489),(595,631424684670695354180283154585),(596,7969961814377993674887),(601,990910679573102740),(605,9261364524272049627284),(607,5172559208745083154613084496306308),(609,12617996333166656798742),(611,316950432789404483271323320340),(612,9445881518349948297423),(613,959366238378950809),(614,140200686117036),(616,2843685336058163943334888858323959250065965078),(618,1139532216055480416),(620,999917878962077846),(621,7969817686545534189713),(623,1013428127551529110),(624,1153058408100192409),(628,1139547609352380569),(630,824242854582845526),(636,1139534415213011077),(646,1013427027905683604),(647,1148544910854865071),(652,1148554810553540809),(653,1148554809747972277),(658,117110606307475),(659,114852675792886372714111036),(661,8117414155484079988869),(662,77078208586984486274801750),(664,5152341173534668555024111376777366),(665,1004404982089474194),(669,959370086871089305),(678,9003024534998502449353),(679,8302007727800288780421),(687,1135030266232471708),(689,1148522920622260386),(690,21270102396309607776060446783033704480),(696,871548476862218107113712123935),(697,9408852905719489896601),(700,905307647540011140),(703,9445881507354026451127),(705,9076901588234025877654),(707,117660629778485),(708,77077101530108795473338518),(712,76775866442592144233513108),(714,1612349146651205687),(715,7969862735186594308232),(717,9445881518350417797303),(720,16912449632),(725,633902377437149884405962490016),(726,959372835784204340),(727,9408978994412616089624),(728,1040437629077045423),(729,968384432951263385),(731,999917878961954963),(732,12101519029248050405381),(733,995412629462950021),(740,1884387),(741,63142711327665084437569634709119926309),(744,1153058410315030681),(747,7261949461331324320545016308752457),(749,9408979022450968141972),(750,2596457951153051749317209468674073),(751,1153058409308397769),(752,633902378396380563593334374560),(755,515045321926098099812703469702),(757,140200551833772),(758,1040435979809628310),(759,1103503968993730758),(760,619045282396224069032445927478),(761,981897982155833478),(762,2596405950115504647231149126688793),(763,1491011),(767,1135012671898640540),(768,631424986385772040807891001506),(769,1153058408301519029),(773,16644489281),(778,74356059173768746019111074),(779,114852675792886373586272315),(781,824242854582861956),(789,108203399286036679835312166),(790,37782953658532082238308398),(793,14020660473501886275644),(795,126458199482487),(797,1010191111911895880212456988738),(800,8265109703064537825376),(803,104465886683271),(804,17047142425),(806,16913375404),(807,972894630655205523),(811,9408979012556504359093),(814,68010010372119423368839315),(816,131407076245678),(817,73752555643291296035217556),(819,9187437916043837907089),(820,1153027619224346784),(823,14020102025498287898684),(824,6936696433976968110220),(827,316950433453500798318284529724),(832,1153058408234393753),(835,138550612819992),(859,995397782834733202),(861,846776246755074181),(876,5192918373956085552022920585994445),(880,8264573720276410548248),(881,9408663735841026392166),(882,35893517101962003905362234045400907830),(883,309521584181288440345229762577),(888,954848891298914397),(889,140754200363224),(902,990910679572979859),(904,7859218298441911443601),(905,9445854497300932427828),(906,1135030266232430748),(907,1008928926104912016),(908,8043748802220925706402),(910,1121515617717239862),(912,77077507372001861624512646),(913,106390194929469984315006993),(914,136903426236440),(915,77076289873382196233945220),(916,8523395679382079217814),(918,136353804632183),(922,9187334333252542603411),(924,959377234770149510),(927,1153061708313116862),(928,7896021713497137275014),(941,139647976374296),(946,1139547609419481152),(955,14647043593583743614985),(956,633899656173320000190058741935),(958,1842008532686258180),(960,972894630990749843),(961,3121495),(962,3547445),(963,5172623584951930333818784113606856),(968,3547409),(973,2892061),(974,3547421),(975,1112506219439235225),(979,1108016912255041711),(980,3252549),(985,8117382639083251277972),(987,7969817686545936883860),(988,990898033041580185),(989,1139511323186667673),(996,3514697),(998,14610298737421724516418),(999,8265145769249180598430),(1006,53199193175658590463164552),(1012,3514721),(1013,309515538777355045314505211933),(1015,1148524020133937302),(1016,1148557009912381640),(1017,3449189),(1018,3481957),(1021,2596457951153826584634148866457638),(1023,2596440616366130168563340597919782),(1024,8117540287063797563573),(1028,33551602663459632861003820),(1032,3481969),(1033,869278299288141848),(1035,9445881522744773197999),(1040,999917329071923353),(1041,21270183520993844373979409911405576228),(1044,139647775719556),(1048,819735405523927094),(1053,3383655),(1057,9261364524271848161428),(1058,657604719426961424),(1062,77075699505508196780597405),(1063,8117414168678689382548),(1068,9408695262138332397718),(1074,9445872510600199495884),(1080,684627416702812184),(1093,1148554808607285441),(1098,1121499673590669445),(1110,1148557009173881015),(1115,99516071190662),(1116,711649014467035166),(1121,968389931113570457),(1122,1148518522441482390),(1126,633901773896676353370645561504),(1128,1040449724912705683),(1132,13208332683068834390071),(1135,1008886589873487968),(1136,636366469308212113727013699720),(1142,140204713124056),(1144,990910129817165977),(1145,13577380158383141429265),(1150,1139547609419489463),(1151,123158187999257),(1152,9408960992110882447510),(1154,9408965514402811355326),(1156,1121499673456427141),(1174,7969961830873688367239),(1175,77378373745326065200660625),(1183,12886237208),(1202,9076811512392852299977),(1203,8117540287063797440645),(1205,1098977826827305097),(1207,1117012568181407864),(1211,9150409303414520447096),(1212,5172633493307947841262007134445718),(1220,9445872497405791477908),(1224,9335174032858474356889),(1225,15436677225),(1226,448179029088864419653211619416),(1235,1148557008100139191),(1249,9445881521098123124919),(1266,631417429234187251788138356884),(1270,954873080286290009),(1271,103366958043230825345597513),(1272,1008923978503233625),(1274,1107989974220185750),(1276,6383316631413488566420),(1277,1107986125795221654),(1278,3416421),(1280,9408812373322977894598),(1281,3383639),(1282,7379161553578062700611),(1283,12138380987250208456726),(1285,3416445),(1286,309520072249129060578009284633),(1290,544759509646406076895413289100),(1291,1008928926440464542),(1293,1148557009912430812),(1295,9408839395470833500310),(1296,9408812373322977501337),(1299,7969952822025367494789),(1300,9261238419633185661061),(1303,981885336094474395),(1306,1098977826827509908),(1309,977386680309317696),(1311,119307280253000),(1312,119305065267224),(1316,77380587377132908483698833),(1317,1157565308677881920),(1318,141303955292224),(1320,9408979025203170083004),(1321,1148557007965921461),(1323,141295566651456),(1324,255046176716752421241219235862),(1326,1148518522240098454),(1327,977386682523910208),(1328,77075773323998688860176407),(1329,1040455223679312073),(1332,13134644787616139747396),(1333,869283249036443676),(1334,2231322579062941979623303044972566),(1335,84122639171612),(1336,59243416400319521383055493),(1337,9334863232799689334808),(1339,16712130646),(1340,900804048113434676),(1342,106393699950458326626205728),(1343,819739254820618292),(1345,1116976830227611700),(1346,9408663735841026490518),(1347,16980549752),(1348,16980549684),(1349,105015844151461),(1352,124524082223690521447628832),(1353,1107994922022486151),(1354,1153058410180837559),(1356,869298643609600157),(1357,7933005284632488460420),(1358,9445872513898734166197),(1359,9445881489758954447001),(1361,9076798003793396162710),(1362,1148522370866495638),(1363,21270183501185594561307758755961896989),(1364,8486484173537817460935),(1365,86321931657268),(1368,1116972980930379896),(1369,977365239832690760),(1370,7969952819276588228755),(1372,487320242805908981106987997876333402972258),(1373,83571273211928),(1374,140204713124072),(1375,2535600813381616266739538607964192),(1376,9408961008052995629209),(1377,7895931627206777421888),(1378,3449209),(1379,123157517115488),(1382,1148554810553467073),(1383,9408852906269715611798),(1385,2596405950115430896283651307470856),(1386,7969862734086948462728),(1387,703187724824897537175839735820),(1389,1098981675319574661),(1392,6641530511650326749316),(1393,77078356151918329744040089),(1395,1121531562716471449),(1397,7969952819276588228756),(1398,12654903332112018489352),(1400,77078245471472032650027189),(1401,9408979025202230313134),(1404,141303956013120),(1405,14228570165),(1406,316943783476004163573705342998),(1409,6494006103054195196039),(1411,21270183520993844115684454984462073888),(1412,633902378470275651570681495719),(1413,711652310518341665),(1414,3449161),(1416,544758907138954726934582444164),(1417,21269757543346214365297005674597974024),(1418,9445881522749001547998),(1419,1153058408100176025),(1421,1139514621721690274),(1424,100067236438150),(1427,21270183535851542438748247541600976928),(1429,100065759207448),(1430,11990861078954968186946),(1432,1121496924677243028),(1433,100063947628598),(1435,21270183535851542438757256940415844384),(1437,9187469458837173674137),(1438,17047142465),(1440,136351656902776),(1441,14228103277),(1443,77380661294719090073788573),(1444,106390194929471083826634769),(1445,9408960974516347199641),(1446,1098981675453816996),(1448,12101501009900731940872),(1449,1477234008990990361),(1450,9187437916045448609949),(1451,9408965512754617892927),(1461,109960827248721),(1463,711647912471830561),(1464,864776896871931929),(1466,105564995960997),(1467,77078245480485829578571935),(1468,117659958689817),(1471,136905775382624),(1472,139654688612553),(1473,1121515618589810774),(1475,136904768676053),(1479,62870636653085369849487502),(1481,2596388618048038957796489825615894),(1482,75566940623001156706558099),(1485,9408947493956987871391),(1492,113260906135695),(1493,1153058408234557621),(1495,316943783476004166323424346185),(1496,1148524020133961878),(1497,8302021240249378193558),(1498,113260906021007),(1499,7084252354570109820981),(1500,9297978754048064987190),(1502,136905775038518),(1503,1121531562716496053),(1504,623995531359238162279860240532),(1507,77380661402805482539974800),(1508,16712114228),(1510,869296994543485073),(1512,123155503644737),(1515,614092010897345138692159750264),(1516,108203214782563847118676038),(1517,1022571721747150195846537592854),(1519,136351656640565),(1521,968378385771577497),(1523,7859128224801036189853),(1524,633902378470284644474674446456),(1527,1035941177416278183),(1530,963857191877664901),(1531,16644489269),(1532,1121530462735098049),(1533,136349643374645),(1534,73752444805181622010978437),(1536,3121509),(1538,9408965501208202059959),(1540,13023964332519596982360),(1541,16644243509),(1543,1148518522441425049),(1544,972865490711134341),(1545,9408979025199076122786),(1547,1351821),(1548,99135717634043377827258436),(1549,1121499673590669476),(1551,1121500773102297238),(1552,15638249545),(1553,74357424264358147099336857),(1554,116561186119863),(1558,5111721882547674288205326105936020),(1560,33551491928950896100589612),(1561,14228570233),(1563,116011228913830),(1564,968391031027835033),(1566,1022569908321500267456127115319),(1568,1148524020133937318),(1569,2031721),(1572,103366240837765),(1573,4706053878899433496267874852995204),(1576,124806717800596),(1577,77380661420849018577494191),(1581,58337681405932862709162129),(1583,5192923331761572835445961429524690),(1586,66498779337639292866560134),(1587,1032480683002407281767987511332),(1589,999917878962077875),(1593,9445881522749001294014),(1594,5172638446277990141194655717916862),(1597,9445881522747390484639),(1599,73751153519571917215375421),(1600,9150454357554480742416),(1603,968380035039142047),(1604,9445881522747390746814),(1605,106115690315806),(1608,41210571034729980558821460444955312248),(1609,11879620740),(1611,534855084371945943980223701127),(1612,77380661434362020106969276),(1613,9408812373322977894601),(1615,1139528917520589001),(1619,309515538777373067960224546848),(1620,77380661434355418943291554),(1621,8117535783463566090397),(1622,114852675792886372512530491),(1623,1335320),(1624,9408965508355497582782),(1625,9408979022453853921468),(1626,1040453574143418569),(1632,1148538315999994054),(1633,1139516820879220884),(1635,9445881522748330090677),(1636,1139516820879220900),(1637,139101174259764),(1640,99135754527527676485877785),(1642,108312969494662),(1644,968378385771700374),(1646,5111771402567281864138860839272596),(1649,21269757543346214512906990909785669640),(1650,21269757543346214365297005674463756296),(1651,9408947493957323702462),(1652,7969961829224622252167),(1654,1148524020133838998),(1656,73752444949314404957192324),(1659,77078245444448234050519202),(1660,864795044384989340),(1661,7121258459652959781012),(1662,1144032513120985220),(1663,103366958002694580072947734),(1665,111225898334035888522788912),(1675,9445687834975312003088),(1677,7859209291242790887558),(1682,70125667485961969869062276),(1684,7969808679346279424133),(1686,138551351058529),(1688,7969961813278951940243),(1689,65289669010057028514799751),(1692,9002826357370961207429),(1693,66498484090639526938181777),(1694,77380661330747888502218912),(1696,7969817686545936883848),(1698,5030592243528567605032049909596305),(1699,7674638256168252850309),(1700,16040902799),(1703,1153058410180829337),(1707,7969898762884168753285),(1708,8301994206003069091976),(1710,7969961814378463568020),(1712,115154907121677145612091424),(1713,74356907723996135383269511),(1714,103367696007569365969592342),(1715,9408979015304142626978),(1716,75264118773201901591314632),(1718,1144031963700273247),(1721,111225898257474694588792849),(1726,972864940955279495),(1727,2596420807511706990635933766123552),(1728,2535600813381616266737337705431069),(1729,14020088513051010834524),(1732,972865490711117959),(1733,9297861653862831333392),(1734,1427417853497886287820331148575534319357132822),(1735,959377234770362533),(1737,1098977826827305092),(1738,6678424000340991131676),(1741,9408965504507206557855),(1744,5903665252851260727429),(1745,52896666541324006669254792),(1746,9076770979996407218326),(1748,62870636553997930703454343),(1749,103366958029716727928528918),(1751,74357756485895458966003863),(1753,1148557007496159389),(1754,963880279541031001),(1756,2231322579063310946033274303594518),(1757,711652309847171095),(1759,1148557006153900192),(1760,1032491865676995744923000807516),(1765,126455716831366),(1767,999917878961578119),(1768,13134604257418516668452),(1771,1148557009912037548),(1772,977398225181523992),(1773,9003002018649834406021),(1774,9187469459386929922181),(1775,9002898420463094104198),(1778,136903760986136),(1779,9150292209824074612856),(1781,8117540287063193264261),(1782,1148536116774953113),(1786,7969862721992052097172),(1790,1148557009912447198),(1791,7969898763983680381063),(1793,9002984002601856114836),(1796,1121499673456427156),(1797,6493907013966452818001),(1798,972885831676248197),(1800,9076798002144061571207),(1802,1076464776828543126),(1804,1008926177124515936),(1807,77380661420850670529659086),(1809,990909029500002437),(1813,968373436022988947),(1815,65289669010057028514816133),(1816,631424986385772028161695146137),(1818,1153058410315055285),(1822,860288145685758111),(1823,106390194929471084095537225),(1830,127245530462460982172885090),(1831,6678405983748827086872),(1832,111225898239459745182646319),(1833,1040432131384664214),(1834,9076834016645281652910),(1836,9408965514403885097150),(1837,8264965591174996852832),(1838,74357424264358147099312262),(1839,7969952794534355206277),(1842,702645111263600673),(1844,9150409306713055330424),(1845,9445881521099197178046),(1846,2596420807511706999643133020864544),(1852,9150301217023463555192),(1854,549711270910478348705445650567),(1855,9150598490336890331256),(1857,6678505071188846551193),(1861,1013431426018943123),(1862,9408965514402811355295),(1866,8265145769249046364316),(1868,21270183528423902203044975291021099040),(1869,74356280534697629862477956),(1872,77378373691277921869865113),(1874,1144000071621419033),(1879,2596420808720891087188892083421216),(1883,9408979022452780179613),(1884,1121524415756705945),(1886,131407076245671),(1891,77380661434359820144066734),(1898,106393626163482030512537625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743184 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c2b780f90749 0x16e4336817703b2 0x27f45018b0d1022 0x1f8c3f087e50fce) (w 0x1394363887f0522 0x18fc3a584730c32 0x2f43b08054817b 0xdc442833f00b6)) (q (w 0x21b4073887510f6 0xde15b83e90056 0x21d43588de503ad 0x21d201bc02b006e) (w 0xac01b88730bbe 0xae015886d04b6 0x4ea01bc4990cc5 0x282c31f82670b96))) (q (q (w 0x16e704800280ab 0x74c6be8d2901f9 0x39c175802a817b 0x39e3ac82408057) (w 0x7ea015c38f0055 0x1be4b380e100de 0x150c07ec0130be5 0x3f20bbc5511d16)) (q (w 0x1c424440fd802e 0x52e003814b02fa 0x74e32c858b1629 0x35ca0ebc13b1379) (w 0x227c41f874b0c7e 0xf24503809e83f7 0x13f44c6409f8ada 0x141c4ce42418a26)))) (q (q (q (w 0x3f2120c2411316 0x3f212dc5490ab2 0x3f2133c5450aa6 0x15dc07e42918902) (w 0x7b42e185bf0906 0xade01589a283db 0xb0e0e681051b41 0x2ba19fc3bf0821)) (q (w 0xbc25a43778da6 0xe3e37e85450d6a 0x259219ec33d0005 0x21921d1c6cd092e) (w 0x15dc05743a5883a 0x14a057c02b0d92 0xa1dbc63f0c86 0x17f453443c1962e))) (q (q (w 0x1c542948d688787 0xe962a283a48793 0x162c500845b1629 0x15b42cf43cf8da6) (w 0x1bfc66e43ef88da 0x41c6fa44118d2e 0x113656d80028827 0x21a22cc58f12f1)) (q (w 0x1a5c25b40878b1e 0x1a14421445b8d0a 0xf561ea8c9688fb 0xa227c44f0005) (w 0xf9c001449981be 0xd1629c834487cf 0x1e1a252cc1f0005 0xa262c4230b0a))))) (q (q (q (q (w 0x1bc6c942a98552 0x147635884b50d3e 0x151637b8539166d 0x61a2a4c8950005) (w 0x35c09540df81be 0x1d8c05c412b8a22 0x2b456741878ae6 0xd1c00140b38166)) (q (w 0xb061608002868f 0xa16fc2df0005 0xafc001455193ea 0xcbe1978002857f) (w 0xa19dc33b0005 0xaec00140d981b2 0x38e15880e28577 0xa06dc0db0005))) (q (q (w 0x31400140c98192 0x3360668002818b 0xa06ac0d50005 0x1ae400140e181c2) (w 0xa9615280028aa7 0xa15ac2b50005 0x28a400142a7854e 0x84e15882128ab3)) (q (w 0xa2bbcad50005 0xcd400145999836 0x16e65988002866b 0xa2e1cbbf0005) (w 0x312400145cb9762 0x173e60780028b9b 0xa251c4a30005 0x28d400145d39872)))) (q (q (q (w 0x178e5e080028bbf 0xa2f2cb1b0005 0x2a1400145e997ae 0x17f64fd80028be7) (w 0xa304cbfd0005 0xac411e461998a2 0x188e5888002847b 0xa318c7410005)) (q (w 0x3364001463592d6 0x197e66180028c73 0xa331ccc90005 0x1e040014665969a) (w 0x1a8664380028cff 0xa359ca270005 0x2f9c00146b994a6 0x1b2e68b80028d8f))) (q (q (w 0xa0f2c1e50005 0xb5400141938326 0x1bf6427800285ab 0xa37fcd570005) (w 0x319400147019956 0x1c1e48480028e07 0xa384cddf0005 0x38ac0014737953a)) (q (w 0x1a0634080028e83 0xa3aacbab0005 0x132c0014769916e 0xd361a680028997) (w 0xa3b8cd390005 0x23c400141fd83fa 0x5c60b880028ee7 0xa3bdcb550005)))))) (q (q (q (q (q (w 0x7fc00143f987f2 0x1dfe698800283ff 0xa3c0cd290005 0x146c00147879a36) (w 0x16be2d780028a37 0x33e23c4ce550005 0x1eec001478b8562 0x1b8e37180028f1b)) (q (w 0xa3c7c9e50005 0x231400147958f72 0x1e864ca80028f2f 0xa2c8c5910005) (w 0x34f400145ed8bda 0x1e9653080028f47 0xa3d5ce4f0005 0x213400147ad9ca6))) (q (q (w 0x1ed667d80028f5f 0xa3d9c7b30005 0xc5400147b99b2a 0x1eee7418002862b) (w 0xd3a29dc53b0005 0x1e7c001434f8562 0x102e20580028f3f 0xa3dec2b114e5)) (q (w 0x304c00147c598fe 0x180e30180028f8f 0x2b82102c2050005 0x30b400142b18562) (w 0x10a621480028f97 0xa386c70d0005 0x2bc400147d19002 0x1f566c980028fa7)))) (q (q (q (w 0xa327c64f0005 0x109c00145258a4a 0x195e32b8002884f 0xa24ec49d0005) (w 0x117400143f387e6 0x1c46388800288bb 0xa1a8c3510005 0x91400140a5814a)) (q (w 0xa7e14f8002848b 0xa35dc6bb0005 0x7d400140a7814e 0xf4e1e9800283eb) (w 0xa0a9c1530005 0x1a1c00145b38b66 0x1ae03580028d0f 0xa1c4c3890005))) (q (q (w 0x83c00142338466 0x4be0978002841f 0xa1d7c3af0005 0x105c00147d7998e) (w 0x176e2ed8002882f 0xa3ecce350005 0x2f400140d181a2 0x1be0378002817b)) (q (w 0xa28ec51d0005 0xadc4d4400381be 0xade28284c481bf 0x13162a3855501f9) (w 0x16041b087630b55 0x152c0f68bc68b03 0x1d8c2c0857f01fa 0x26744dd85110daa))))) (q (q (q (q (w 0x7b61be8ac3135e 0x252148c47b0521 0x14dc6e040958f22 0x4ea23dc6fd0576) (w 0x18fc23d857f8632 0x16ae297815888f7 0x17041488a6306ed 0x1aa44e743778afa)) (q (w 0x18ae339862a8b83 0xb2e1eb8e2f0595 0x1f6e24b84fb1935 0x125c1dd816f05a1) (w 0x106c059895e8fbf 0x143467488d70fbe 0x27a2059c4970a02 0xeec3e8816f05fe))) (q (q (w 0x125c2a68685180a 0xbfc0fe47f78a02 0x140424b8ce9032e 0x30143428dda8ff3) (w 0x71424b89e91562 0x140424b8ce90ff2 0x543fb865c838b 0xbec4f441c5838a)) (q (w 0x15f41dd80b302de 0x5438685b70cba 0x2ce0e284970a02 0x33a4168c2d1032d) (w 0xeec0b780b30a02 0x18043b742fb892e 0x1dbc2df45b78b7a 0x16dc242860103de)))) (q (q (q (w 0x1a142ba853502ae 0x388c6ed84f9001a 0xc4c0058ddd0a9e 0x125c36d89650a02) (w 0x65c17d80b3038a 0x2cc280849719d2 0x3453180fc801b 0x125c36d896505f6)) (q (w 0x2ce6998da4801b 0x2b416841c587b2 0x1a0c0e2816f0a1a 0x12041dd84970a9a) (w 0x5844f441ef8a02 0x1f7c1d680c705a3 0x3d40f7824f09ba 0x14343e8816f001a))) (q (q (w 0x125c2a68683038a 0x5be28084810776 0x136400a802f002d 0x376c15880e309be) (w 0x125c28086830d1a 0xb9c4a0402f82de 0xbd444341c59106 0x85c1fa84dc83df)) (q (w 0x14044b282390236 0x137c5d980128237 0x2512009c3d90a02 0x85e4f481ef83de) (w 0x125c08d86cd0da6 0x2a8a08dc16f001a 0x137c00b8575005e 0x1404007870d015a))))))) (q (q (q (q (q (q (w 0x7f40cb402f82de 0x5840e240ad822a 0x46c05680e31bba 0x3424b8501005e) (w 0x2b611c8196805f 0x388c0b784970a02 0x42c00940e3818e 0x38c34184b10756)) (q (w 0x49471180c7195e 0x4e0b784970a02 0x113c36686d305a1 0x2b40068013005e) (w 0x4c0178deb0196 0x360b784970a02 0x1a0c11c87390965 0x5bc24b800d096a))) (q (q (w 0x2d429a40138a02 0x4c00b85751546 0x12d4341868512ca 0x125c280816f001a) (w 0x137c0808216801b 0x197400b83a30fb6 0x342a58541002a 0x563ed89e88027)) (q (w 0x12bc2078dcf0841 0x1f6c0f78014802f 0x12dc1df81970216 0x25942f786db002e) (w 0x1c641d184df0af6 0x140407a80fd0522 0x342a58541092e 0x1a9413c400d8026)))) (q (q (q (w 0x11043b4813c8027 0x560ea86ff07be 0x5e34186930581 0xd04017c2250305) (w 0x1d741a140ad847e 0x15cc21a826e816b 0xa403e40cb8afa 0x38e3578a5080fb)) (q (w 0xe5a08ac4ed0b95 0x179a08dc29b03ce 0x2854211841d090e 0x1c06782c300e2) (w 0x1fc2067c1dd0012 0x26dc01589bb07d2 0x2a54172893482c3 0x2a1c0b08ab30e26))) (q (q (w 0x26e44dd875914ee 0x1b242964161936e 0x161c5e4416f936e 0x7be0b78586838b) (w 0xf9c15282eb1269 0x147429b89b10d52 0x1d3c0928dd901b2 0x26cc03a89af129e)) (q (w 0x26744db81c50056 0x26ec0b0816f03de 0x5be31386ee82c3 0x250a0e2c2f302c1) (w 0x15820f7c88f0652 0xa347284217886a 0x126024804a844b 0xbb2025c68f19cd))))) (q (q (q (q (w 0x1a8c38542398612 0x9e62b1873a84df 0xa943c482230c29 0xac63a583808537) (w 0x1302161c4150c71 0xf44501883b17b2 0x592168c56d0ca6 0x29720b2c5a30f36)) (q (w 0x155469d42fb8d32 0x39e36480e68627 0x18aa1a1c6cf0b85 0x1b64554438184da) (w 0xe8e34b84d70b7a 0xeb61ff84450e31 0xf464cb8dab136d 0xd321fac6270dd1))) (q (q (w 0x1c7a1ffc0d9054a 0x107637d8ec70f16 0x14a11cc6dd0471 0xcb443a44218f52) (w 0x4e2758012888b 0x16a2227c6f11355 0x1572240c479037e 0xe7220cc4190846)) (q (w 0x189a211cbcd03b2 0x26ec55e88ed1706 0x388c31144878056 0x12be2718db513e2) (w 0x173c258c1c51269 0x302439144b79376 0xe4c3e789c289bf 0x12bc29d85590e2a)))) (q (q (q (w 0x14fc26f899d1b6a 0x354098865f1372 0xa9408a85cb084e 0x26c40b0842b11d6) (w 0x77c44d81eb117e 0x2b0c25881e710aa 0x4c64a789bb096e 0x14fc4ce85ad1135)) (q (w 0x20cc72687b4895f 0x19d431b826f0b62 0x12c615286a50ce6 0x1e8427186ff1b69) (w 0x35431f84af0962 0x7b46df81151372 0x23ac0e2860f126a 0x253c4d881610856))) (q (q (w 0xdf4098c9bb0262 0x19041ec8da4838b 0x19fc359800d0756 0x13fc2e982050f3e) (w 0x1cf44e441ed892e 0x10dc1c385610a52 0x35642bb8245002e 0xc411b87090286)) (q (w 0x154c6788007088e 0x10e424b84ff01b2 0x7140f687730ba6 0xcbc2d5874083db) (w 0x81438483ab067a 0x104c2e987730aa6 0x15821d5c0d909fe 0x36942948315086e)))))) (q (q (q (q (q (w 0x92c0f5803f1b9e 0x3640858d89027e 0x1dcc2e9843909fe 0x10ae54485da807f) (w 0x267a21cc7610d01 0x79439e44af83da 0x5c4d6857d0ec6 0x14140a18025048a)) (q (w 0x2c06a84af03d6 0x65a005c1ed038a 0x7960f585050efe 0xafa258c33d0575) (w 0x90a25bca89086e 0x7944cf42438da6 0x2e00581c503da 0x32ca0f2c3c507a9))) (q (q (w 0x2a2421b86b9087e 0x373c2be89ac878b 0x12bc0f585050282 0x7140f6800b0216) (w 0x7b60fa83aa8017 0x91a1eacaab0961 0x223c23a86e7037e 0xc642e988490de2)) (q (w 0x1734013806107aa 0x13c43518749004a 0xf561d58932848f 0x91e30e8931048e) (w 0x1a40f3876d125d 0xd5c1b0833b0b9a 0x91c0c0810d0c72 0x91e38286dd0b3a)))) (q (q (q (w 0xfc01e83511265 0xf52123c2470216 0x1b921eac05f00ca 0x4341a8863906ba) (w 0x142402f83d50302 0x714179824700ca 0x189469242478016 0x35406c80a702a6)) (q (w 0x60436d810d027e 0x29e0e285090dba 0x54e2848a7f027d 0x24ca107c33b041d) (w 0x404085811f03fa 0xbcc28488d302a6 0x29e12381c5014e 0x54e2b387491c7d))) (q (q (w 0x1b044d681151265 0x54c3f28ac50dbe 0x1a8c3a4898b0c42 0x36437889ed01aa) (w 0x456053800b1556 0x20c045838d0341 0x15940d588bd0d96 0x262c4f6859d08e6)) (q (w 0x1b04373885303ce 0x2aac37886a30e92 0x262c310876914de 0xd843ad415381b2) (w 0x42c0a989330c72 0x49406c81150ed2 0x29e053800b038a 0xd8474d85830b21))))) (q (q (q (q (w 0x24cc15286db0c72 0x44003810b007e 0x309431c4011801e 0x251208ac933021a) (w 0xe1c00b82450e7a 0xeac4108031046e 0x13fc2e9801108d2 0x15dc0a18cdd0a52)) (q (w 0x154c3b984ff092e 0xbcc382859d022a 0x2c0e28247014e 0x71401f89ac8023) (w 0x45604482ba814f 0x29421b80a70ed2 0xfc23440a78022 0x8c20a9c0d909fe))) (q (q (w 0x10ac466820f026a 0x3a542488c89099a 0xf14571841901fa 0x1b4c3ae86b90df6) (w 0x10dc6658153014e 0x71400880a51512 0xeaa008c00b0b3a 0x42c558403f807e)) (q (w 0x444f440a78202 0x1dfc3c083fa8203 0x189a09ac50b03ce 0x1a7c13942478b66) (w 0x142c015805b027e 0x7921a8c4290d9a 0x2a6c26c85310742 0x105c0cb810b0c4e)))) (q (q (q (w 0xfc12381d50726 0x10a4366850b0b3a 0x1a04092802b195e 0xe8438b840e807f) (w 0x14d41d641e589a6 0x305c0ab81e518d6 0x1a7c15386270c9a 0x1aec2e683510d32)) (q (w 0xac65784290e0e 0x83c0048135024a 0x174c2af80d50826 0x1a0406884e9046e) (w 0xe4c12340d18a16 0x1a04214803f01a2 0x16740e281010056 0x174c4d4403f8016))) (q (q (w 0x20cc3f983c30766 0xc644e7863f0cde 0x10e44eb8437014a 0xcf4453853f0e96) (w 0x34621b80a50872 0x5040f080390511 0xe61c883930e5e 0x39ac34284111351)) (q (w 0xd6c2ce81430726 0x196c21b833d0676 0x10e4481842501a2 0x7b44d4410181aa) (w 0x40600384390202 0x101c01c86971cd5 0x1d0408080a70836 0x16342c2835902b2)))))))) (q (q (q (q (q (q (q (w 0xcec1ad832f067a 0x240c21280d10cb6 0xe4c30440398872 0x1d0c39f86850d32) (w 0x34432d80390462 0xcec1ad84250da6 0x26a201cc4391206 0x2c01c80a789fe)) (q (w 0x440e2803f0872 0x2c0a989a88017 0x714008803f0872 0xd9c64983968017) (w 0x4615d81d5022a 0x127418b818f03d1 0x216c6408467054e 0x1f8c40684810cda))) (q (q (w 0xe5c145853f18ce 0x310c0ea839b0e8a 0x216a01cc9cf0c7e 0x11ec0a6880d1ae6) (w 0x18fc2718039114e 0x273c62181390286 0x271400885cd0052 0xa2c15d82010412)) (q (w 0x1d740528745072e 0x4540ea83670736 0x1a1434c82be8023 0x268422787a08053) (w 0x27c435f8039933e 0x11ec40f403f897a 0x1afc104821f0c1e 0x77c00584bd13e2)))) (q (q (q (w 0x1e3c4d0899f0e8e 0x29429d82bb0402 0x1afc4f88039096e 0x8043c7800b097a) (w 0x12dc052853b0576 0x934629839881a3 0x3ae4566410186b6 0x4d6345802b0a36)) (q (w 0xa5c052863f154d 0x10ac4e78c4308f2 0x77c0f388a710b6 0xac4153839f034a) (w 0x2c00888c70ade 0x8043c78135138a 0x79c38841538576 0x5b42d1885b0162))) (q (q (w 0x6ac29f8c670fc6 0x2714005856f0562 0x55e4e7863f1886 0x77c0bd86b70f29) (w 0x82460b8157114e 0x295c00888c70576 0xaa409a89a902a6 0x8043c7837d054e)) (q (w 0x14ec4d440118576 0x24e2008c01100b6 0xcc25c405b85e6 0x1e8440f853713fa) (w 0x2b1c35f84e7043e 0x82430e805b007e 0x1a7c15280338e0a 0x344005878f0d16))))) (q (q (q (q (w 0xfe15d82010022 0x5ec4fc8bcd00f9 0x1ccc50b8533072e 0x2b202dc39f0402) (w 0x16c3a184cd04c6 0xc5400584bd03be 0xaec100878f0052 0x4406882a9054e)) (q (w 0x2c1b3803300b7 0x294152869f0f1e 0x44068868b0bb6 0xfa03ec2bb0402) (w 0x1a2c2ed80a500b6 0x2cca02dc01101a2 0x14dc505826f05e6 0x1344381881f0cf6))) (q (q (w 0x50c27180390dbe 0x40c0cb85cd0c3a 0x1afc0ad819901d2 0xaa4152869f0016) (w 0x1a2c2ed80a50d46 0x2ddc0ea873b0e8a 0xa8413d8029062a 0x80462d878f04b2)) (q (w 0x4406882a70576 0xe603e805b091a 0x17340bd81910271 0x96401c8215182e) (w 0x1d0c02d81d5091a 0xaec014831500fa 0x267c2b788bc8073 0x2940ef803e80b7)))) (q (q (q (w 0x40413e875d072e 0x8040148315049a 0x4406882a70576 0x77c019403f8072) (w 0x9642158397014a 0x8043c7800b007e 0xa9434f868b0576 0x29201fc01101a2)) (q (w 0x1cc4750842b0066 0xe401f83651516 0x1a2c34f82a7054a 0x2c3c7801101a2) (w 0x4608a82bb0402 0x36240a18025032d 0xe65e48ac08067 0x19ba01fc20511cd))) (q (q (w 0x5b43f18a0b1686 0x1f642986f10e96 0x2c4cf889900b6 0x10dc052833d0632) (w 0x362c1ee888880b7 0x1a8c2738abf0a7e 0x363c14f40d18e8e 0x4062a984b3096a)) (q (w 0x34630e80d1158d 0x2c4208879f0e79 0x40e1e0855309c6 0x29ac420853f0901) (w 0x209c3f48ac70ade 0x3442b381030dbe 0xc6435187470c3a 0x1cb421b80a5067a)))))) (q (q (q (q (q (w 0x6940f3805b0782 0xcec01f835b073a 0x12f403a8011153e 0x18fc4e740d18016) (w 0x40e3f18a0b0cde 0x14fc2b7811582da 0x229c463885b0e96 0x16c1e080d1138a)) (q (w 0x2c54f839d03ce 0x10dc052833d0632 0xfc19d835b00ea 0xfbc169405b8022) (w 0x7ec068c53f0cde 0x209450587e91022 0x139c36f881f104e 0x1143a3861d158e))) (q (q (w 0xc6400586a3024a 0x1d421b80a5067a 0x4401f842504d6 0x1d2c29f8114826b) (w 0x4d44e288a710b6 0x2c25e83c10e5a 0x10dc052833d0632 0xcbc5e6828b00ea)) (q (w 0x16c13e873f0ace 0xcec01f835b084a 0x1f444c41158022 0x1cfc2b38115133e) (w 0xd6c02d8bcd04fa 0xcf418c803f084a 0x10dc052832f0676 0x159202dc0750022)))) (q (q (q (w 0x1d2c35184e70c3a 0x1cb423c81bf13d2 0x29429f800b097a 0xf04455885f086e) (w 0x1d44e4833d135a 0x262a03ec01100b6 0x50c03380b10782 0x26b208ac4e309ca)) (q (w 0x36044f441358782 0x1c4422888ab0896 0xcf418c8135135a 0x35b40f38437014a) (w 0x2c25e80f50326 0x1f40f389c9022a 0x16c03a80110016 0x1d8456389c480b7))) (q (q (w 0x1d403ec05b1392 0x4d6179888e822b 0x209c50587e901a2 0x11430e86df103e) (w 0xc6427386a3024a 0x1d1421b80a5067a 0x12f43b0872d022a 0x3d4212826b0016)) (q (w 0x2c20a9c01100b6 0x5b42d1885b0e22 0x6ac4d481030016 0x231c453856f0a7e) (w 0xc64005876102a6 0x1d421b80a5067a 0x4402d83930e8a 0x2242654103822a))))) (q (q (q (q (w 0x145c6c4813d0c62 0x1db400584bd0726 0x10dc081805b00ea 0x40e08189ad0022) (w 0x14dc37885170a39 0x50c0fa8068822b 0x145c00a80bd1b12 0x16c08180110726)) (q (w 0x282c3f480d0802b 0x26a2034c81f104e 0x1a436f40bd9866 0x9ac27386a30c3a) (w 0x2f41028069884a 0x16c3a284bd0e5a 0x4418c8437014a 0x54e09280450016))) (q (q (w 0x4d20abc0310fa9 0x4d6008833d02a6 0x54e30c869d02ad 0x208a0abcc010cdd) (w 0x11444e785c10c7e 0x8240a984a30a2a 0xc6434d85c50c32 0x14fc05e85530e8a)) (q (w 0x10dc052833d114e 0x54e09a805b0022 0x1b4404680a110b5 0x1f8c4eb85150902) (w 0x1aa409d83e70c12 0x273c10a8c170c6a 0x12f410482b51886 0x14fc2a987450632)))) (q (q (q (w 0xf844eb4159914e 0x1c4404588d90c52 0x1fa4240885b0942 0x19bc41688371076) (w 0xc6425e89cf0c7e 0x14fc4a081850e8a 0x5c1228375114e 0xe441c9815302b2)) (q (w 0xcec21b80a500b6 0x814212800b067a 0x1d409a89e9017a 0x1102045c1030022) (w 0x138c058813d0dfe 0xe4c03a800b0116 0x22e081801100b6 0x22c3b080151359))) (q (q (w 0x5603a807d00b6 0x5409287251351 0xfc034889880b7 0x1afc18c8125008a) (w 0x10dc052800b0e92 0x267c02d8011067a 0x3a43d384d080b7 0x22437a85cb0daa)) (q (w 0x282c15286770e1e 0x1a8c27386df103e 0x1f32034c6bf0e92 0xb4423983cd0842) (w 0x102c45088970276 0x14dc29f853d0a72 0x282c3e4863300d2 0x1b7c40f881d104e))))))) (q (q (q (q (q (q (w 0x494022874909ce 0xcec1ab833d0632 0x2c35f83d30412 0x187421b80a50d46) (w 0x16c10284250b62 0x1a600a82a50022 0xc6436f81d7103d 0x2c35f83d30412)) (q (w 0x5402d861d0d46 0x10dc05280690e8e 0x14dc1f3407d8022 0x138c0588101137a) (w 0x1a44df874700fa 0x16c42a9833b0016 0xa9402d8205084a 0x29435186dd002a))) (q (q (w 0x130a034c011086e 0x173c07488c70ade 0xa9400584a70b96 0x14fc08a88a680fb) (w 0x86452c89ce8117 0x27a42e58c4101d2 0x54152800b0cf6 0x280c03e8088817b)) (q (w 0xc6405e870f105a 0x541e98553040a 0x29402d80690116 0x1394008833d086e) (w 0xca03ec00b079a 0x129428b839301fe 0x8141ab83d30782 0x54008833b00b6)))) (q (q (q (w 0xa6c38a81728117 0x4046c787cb0c6a 0x4944cb8a410f3e 0xcf421b800b097a) (w 0xcec1ab83d30aa6 0x16c10284250b62 0x1a400a82a50022 0x170405240bd8116)) (q (w 0x1a4008808b086e 0x294158807c814b 0x16c404589d70016 0x4402d8205084a) (w 0x2f40348015054a 0x16e034808b138a 0x3562034c7630f45 0x3fc0848197025e))) (q (q (w 0x144409e805b002a 0x1a44d6805b03d6 0x7ac01f84250b62 0x4400a82a500b6) (w 0x560ea83de8023 0x4406c80391359 0x3646198a828073 0x3140cb84270072)) (q (w 0x3644d6801101aa 0x20ec46c40398022 0x110c3618013103a 0x2a0c0058075133e) (w 0x109c499803914f2 0x2e00880d90ed2 0x2c00880d91341 0x2e00880d9135a))))) (q (q (q (q (w 0x2c4d686270a35 0xe42ea801101b2 0x4e15283da8017 0x37c4d187691866) (w 0x2e00880d90016 0x463b085e11209 0x24405584570125 0x1840f3823b053a)) (q (w 0xfe3b582028073 0x26ac35885170705 0x1a662f871a80b7 0x1d9c4c884e11779) (w 0xb94005407d80b6 0x2af203ec07d0117 0xac4d688ed1d72 0x2bea02dc07d00b6))) (q (q (w 0x186a03ec00b01ca 0x77c12583bd1bfe 0x20a2048c07d0a2e 0x350439a8c110c8e) (w 0x232c64581d5020a 0x1ac428b8acd128a 0x199c225409380fa 0x15bc5a485a710be)) (q (w 0x11cc2728093030a 0x25142708745007e 0x1f43588517159a 0xca429f866e8127) (w 0xfc04888ab014b 0x24c270899b0e8a 0x274c31f808b128a 0x16c00588350fce)))) (q (q (q (w 0x1f43588517159a 0x16c0bc89d2807f 0x2b3401589db0016 0x1fd403e86b10a2e) (w 0x111c67e403f807e 0x1582048c49704e6 0x50c70181df0792 0x1c1406b83b11bb6)) (q (w 0x24424b8bf900b6 0xfc0b08a77170e 0x1ac428b8acd0dba 0x251202dc02b00fa) (w 0x20a4045843311c2 0x2441c2805b19fa 0x29dc6a78497170e 0x145c566803f02c2))) (q (q (w 0xac36e807d0d62 0x159c128899a807f 0x2dc353882119d2 0x2c4f489451392) (w 0x94202dc10b007e 0x24dc49886bd0d4e 0x33b454d89411276 0x287c2198da50ace)) (q (w 0x42c01f800b0da6 0x16c0928caf023e 0x42c0a081a503d6 0xe140928caf023e) (w 0x20c40c0811e80b7 0x1f4247805a80fb 0x16e00582e5070a 0x1c6203ec10d0be5)))))) (q (q (q (q (q (w 0xf6424b8c9f071e 0x24628281868117 0x22e403880610141 0xb6408480ff0502) (w 0xcd42f585f31846 0x173c36a82a5068e 0x24c29d88bc8127 0x1ee42e78841054a)) (q (w 0x18d2049c93f058e 0x9dc05088750aa6 0xb7c03887af010a 0x44c08787ab10e2) (w 0x1b541528a5d05b2 0x20c11540ab86e6 0x16341f881a10476 0x1dd439d408386e6))) (q (q (w 0x155417d80030506 0x20f40558e648007 0x6d40e480931616 0xdf449f81a50382) (w 0xba055c43b0127 0x8fc1a380770ce2 0x2de28888bc805f 0x17f43cb822b03c2)) (q (w 0x1e0205ec5cf0daa 0x42407f88b9016e 0x6a44608841017a 0x173c04981a5037a) (w 0x1d446040b78156 0x1f741ca40bd8b9e 0x1842b18c2305b2 0x237c5558071005e)))) (q (q (q (w 0x3fc03a889d10ae 0x24fc36a82a50212 0x2f40d885cf06fa 0x69404980ab016e) (w 0xf45378138805f 0xbc2fe87970456 0x1b540d280ab016e 0x1e4001899e805f)) (q (w 0x20c4e28e1907ca 0xea42c484a5010e 0x23bc42b88c106e6 0xdf41528075113a) (w 0x71c0e186d5034a 0xe01781b9035a 0x2c467b85670615 0x18c3428bc9131e))) (q (q (w 0x2144de80a10c6a 0x372c11582df02d2 0x26fc47786d5054a 0x1c406d811306e6) (w 0xb6408b89af1cb6 0x23041b986d5054a 0xc03a889d10ae 0x70c0e381ad0372)) (q (w 0x21e2001c1a5005e 0xbe58588c1035a 0xbb2031c10d022e 0xc015837d0606) (w 0x31d41b586b680f3 0x62460b87cf02f6 0x1b1c3dd80290dfa 0x1e34555850f066a))))) (q (q (q (q (w 0x1e42e780f501fe 0xac0d2837d054a 0xa603a80630006 0x18e0e081b51111) (w 0x18c37081a91139 0xb1c09285cf0107 0x21e2043c02900ea 0xa40438e6502fe)) (q (w 0x6c4370402980ea 0x10d45c78b6f10ae 0x6242978ba90ab6 0x1eec3d98a8b13f2) (w 0x20c3c68aab0d8e 0x4940d282a5058e 0x1e5c07a87ad0b9e 0x1e4371823f0bda))) (q (q (w 0x20e00185d50052 0x16d40ae84c91d15 0xfcc09e89f90a86 0x1b5455587bb0f66) (w 0x8fc07a87ad0b9e 0x22e2043c5d50dc6 0x35406280190352 0x22640d488bc8033)) (q (w 0x21c00c83f30aa6 0x1e42e783db0106 0xa9436a80030052 0x177a001c1a506fa) (w 0xf471e82dd0d06 0x272200cc2a50c8e 0xa603a8003036a 0x232a03ccb6f0859)))) (q (q (q (w 0xa600181050052 0xce442b81bd1139 0x9400b85fd0f76 0x69406a813900c2) (w 0x1d41be8125127e 0x1b3c2c840178052 0xc4e440839792 0x704537408780ea)) (q (w 0x21c0e088aa8127 0x2241e940ab8006 0x54441440b78006 0x351436d85fd0aa2) (w 0xe2409c82a500ba 0x100c422405d8106 0x2dc02e80790032 0x24c09c83890156))) (q (q (w 0xc0d280870392 0x1d41be8125127e 0x221a00bc0170052 0x5ea00cc0170006) (w 0xa603885cd03a2 0x5c0018307110d 0x20f40e3885680bb 0x70c0e4887880f3)) (q (w 0x16645458b02810f 0x32419a807711be 0x17f471e836901b6 0x1b3c252808305ba) (w 0x24e15288ef138a 0x1dc5818c930b31 0x38f406d87ab066a 0x129404182dd0bfa))))))))) (q (q (q (q (q (q (q (q (w 0x71c49f88830d9e 0x6941be82a50126 0xbc02e815f0006 0x1de00b808700f2) (w 0xcd40128da305b1 0xafc16080711c7a 0x2f2436780258bbe 0x24fc44187ab10e2)) (q (w 0x92049c15f054a 0x396c5e486cf01b6 0x24c0e388ef138a 0x1e403b8113021e) (w 0xdf4152802f010e 0x9602e8017034a 0x120c24281770295 0x21406d8d4708fe))) (q (q (w 0x43c0898277032e 0x1c431a80a2805f 0x53c7348e7f01b6 0xb8461b868d0d9e) (w 0xdbc042802f05b2 0x36c014402f854a 0x43c0898335032e 0x232a014c02f01ea)) (q (w 0xc0128029035a 0xc443805d034a 0x70c42f4025802e 0xc01280190053) (w 0x9600180288033 0x220c04184990e49 0x17400b8003004a 0x305c05040258032)))) (q (q (q (w 0x65c01e804316ea 0x32406d81a506fa 0xb742fe83350b32 0xa94367808302c6) (w 0x27a401280190006 0x3a9200cc00300ba 0xc44380190006 0x1bec64c4003802e)) (q (w 0x24d41968932802f 0x16142c580fc8033 0xa603f8486804b 0x204a017c00b0b5d) (w 0x154c119403d8016 0x1763ae87d68087 0xac203bc75f015d 0xac57940798ea2))) (q (q (w 0x20e34982ae80ff 0x74a042c6d30921 0x1ad41d240878da2 0x1be2a9806e8127) (w 0x39a050c50106ed 0x141406540ab8d5e 0x2de0158e1e815f 0xeba05ec2a50c29)) (q (w 0x58c10840c98402 0x36e36982b68197 0x8c204fc4e5013d 0x18bc40440df81ea) (w 0x4063678d6281cf 0x9e2081c5090595 0x181c11241138daa 0xe60038038822b))))) (q (q (q (q (w 0x1f1208bc02b18e9 0x183461e411f8646 0x276308809c825f 0x86a09ac1cf033d) (w 0x1b0c168413d8ada 0x53e1ad82428297 0x1a20a8c41508e1 0x94c14740698d6a)) (q (w 0x5360e6814c82a7 0xf9a0acc68d0745 0xa9429d415b8d52 0x21f401f895482bb) (w 0x1d2c681415f8056 0x5a6236857082c7 0x5ce0038515067d 0x1f343df846b00a5))) (q (q (w 0x14402787770efa 0x5040848196809f 0x191c0cb40518716 0x1114442405380a2) (w 0x7dc061819682ef 0x4340ef8d5d1822 0x5ee6608e188187 0x5fe0fe864f11bd)) (q (w 0x38620c0c5bb1bd5 0x154c24c8aeb006e 0x13bc4d787db0602 0x138c4cf84f7131e) (w 0x33042a384be806f 0xca0c2c7db0302 0x358c07f80c902ea 0xf4c0ae82a507fe)))) (q (q (q (w 0xce2a980d30daa 0x254401982ef126d 0x21e427182ff0016 0xdc41154037806e) (w 0x2344156840d154a 0x4fc032805f032e 0xdc4cf40c9821a 0x61e1758936806f)) (q (w 0xb5c34587330dd9 0x13741f18bef1526 0x1b24015810d026e 0x62601583f4826f) (w 0x3af20c7c2090afd 0x1a2c2cd8c411936 0xac56687610d12 0xbdc56689508323))) (q (q (w 0x2b3447f41938d62 0x138c43c899f0d62 0x61a0cfc037138a 0x67c01f89510066) (w 0xce01b89c509c6 0x61e3fe84671571 0x2542019c033133d 0xcc0d4c03f05ee)) (q (w 0xce01b89c5033e 0x65a01bc02b0c4d 0x67e34f849b0202 0x6a617f81a91389) (w 0x39720d6c00b08c1 0x4040d8c5e30bfe 0x6b449b82a502ba 0xac36487d90eb2)))))) (q (q (q (q (q (w 0x4062a980d90016 0xa940ae8d630361 0x154c06c800b0daa 0x6c618289c4835b) (w 0x6a400589510202 0x4064cf803309c6 0xeec3e88217081d 0x125c6608e19193e)) (q (w 0x172414241a98fb6 0x13541548cdd07ae 0xf641fc8a9b0f0e 0x23bc2a986b30352) (w 0x6a63ed84970da6 0x1f6c1dd83fd02f5 0xf6401d8da482f7 0x1b4c0bd82fd02fe))) (q (q (w 0x5ec17f81a882f7 0x5ee4a8888b138a 0x263c27b888b1389 0xcc271895102f6) (w 0x2f42019c10110f2 0xce019817b8202 0x1ac4566817b12a1 0xcc4d784ef138a)) (q (w 0x267c080887909c6 0x1c254805a8067 0xcc4e44007892e 0x14672f80508067) (w 0x16e74d892d032d 0xb6070802d0b71 0x40616d827f0455 0x4461568111081a)))) (q (q (q (w 0x3fc156810105b9 0xac02f806511be 0x15440641018d9e 0x5fe5bf83ec82f7) (w 0x5120d4c03f08c1 0xc409d82d9030e 0xb0418c85630412 0xa9406a85490ee2)) (q (w 0xbdc3a6863f1792 0x23bc47689c70d52 0x171c28f803f12a2 0x2724367802b137e) (w 0x24dc08480ff11be 0xac4df86c30352 0xc60bf89bd0bf6 0x4fc17b80d9133d))) (q (q (w 0x147c01f89510062 0x4040d489368063 0x189c57340318062 0x1b24018802b133e) (w 0x25440d880319392 0xe6039803881ab 0x2714039c2ff0015 0x1fba018c0d50062)) (q (w 0x7e206ac0ff055a 0xc45e841018daa 0x5c35a899e8213 0x21c4d385851c32) (w 0x5e1f288ef1ace 0x5e00b82e9126d 0x5c39b84d5133d 0x272437d8745010e))))) (q (q (q (q (w 0x271c1f2875312a2 0xbd449b40178e8e 0xbc1e28e1907d6 0xf9404282e9005f) (w 0x1d1c4e389c9002e 0x21e3a2875312a2 0xd844568b0917c5 0x25443a28087126e)) (q (w 0x271c1f286d30ea6 0x21e00b89c90e8e 0xbc043830110f1 0x27241f28017010a) (w 0x1d4c3a38951138e 0x5e03a87510e8a 0x9240a783670071 0x2bc06f80fd0912))) (q (q (w 0x3d404885050ae6 0x4ac07e402f8afa 0x7ac06a858100a6 0xe61bd83610a22) (w 0x2bc04880db01f9 0x3fc06283f2810b 0x21e401889ae810f 0x2be2b78b488123)) (q (w 0x8ec1b88e1519ed 0x32c40948082818b 0x20e06282d7154a 0x36e4568ebd19d9) (w 0x8aa041c6990105 0x1243a188590506 0x28401740498d3e 0x11da017c76303d6)))) (q (q (q (w 0x28600b82971576 0x1b4c0aa804909b1 0xc2443a4049821a 0x1ce182894d00e6) (w 0x38c206fcc1100a5 0x3fe08281a106fe 0x4a6495800b10d5 0x32b2095c00b10f5)) (q (w 0x4ac4a9414f863e 0x9404584d68257 0x3d424b86d3193e 0x20c16d408b89f6) (w 0xf3a041c0f50da6 0x13d44394155895a 0x2ad438c417f89e2 0x13ec0c081851536))) (q (q (w 0x33720c0c0f50fb6 0x1b741494185850a 0x6a61848872830f 0x61c03988210471) (w 0x6c4184803c8363 0xbcc09441bd85fe 0xc2417f818706fa 0xaa42e48184830f)) (q (w 0x2a6c0c0878707f2 0x32d40fe8e1109ae 0x154c24b86d309f6 0x30242d4418181ea) (w 0x11cc29f81ab10f6 0x16b4350886110c6 0x20840bf80170362 0x6f43828181030e))))))) (q (q (q (q (q (q (w 0x6a4184807305fe 0x1c140c081871042 0x5fe17f8073037a 0xc2443c4181958e) (w 0x5fc0c080731042 0x364701417f80ea 0x6062a9849709fe 0x3f403982ff0472)) (q (w 0x6160bf858b0b0a 0x109c267845d1c05 0x161407e84970b96 0xc4a0c3c5530b16) (w 0x20f44308499067a 0x94405081a50356 0x1a8c0c3886b0d82 0x16342b3803d10c6))) (q (q (w 0xbfc0c0818509e2 0x5fc2c5858501fa 0x60201ec30900e6 0x3f4039887905fe) (w 0x15f401e858b0b0a 0x2eda01ec30902fe 0x6ac45a40a18646 0x2ca0c2c0631122)) (q (w 0x126422e8a9b042e 0xeec701864f0fa2 0x21cc27d81fd193e 0x1b4c17f85530302) (w 0x3f42be8073092e 0xf40bf858b0b0a 0x3aba01ec30901ea 0x192c1a740b38c7a)))) (q (q (q (w 0x38c3ac8025083a 0x1b340158a1b0156 0x2da012c0f50d5e 0x16f414880b902b2) (w 0x1de3af80770afa 0x1b34015800f0221 0x140c0158076801f 0x2e61ae877880ef)) (q (w 0x1c82071c2e51289 0x1cfc08c86990f4e 0x1b3401580831386 0x1cea041c3610ec2) (w 0x2a9416b86991d7a 0x1bcc0c8862681fb 0x20c2c580fd099e 0x1d84366802b06c2))) (q (q (w 0x1d8454a82208107 0x21d444384fd0d62 0x44617b82fd10da 0x14cc0be411997f6) (w 0x78c18e80710662 0x1d0a004c0dd0012 0x1c632883b308fa 0x257a06ec1111815)) (q (w 0x1c5fb407780ee 0x66c6ed80c7032e 0x26a454384971bb2 0x3740928537097a) (w 0x1e4f382f712b6 0x26a46ec80c317ed 0x14fc45384bd024a 0x256c06e89c5000e))))) (q (q (q (q (w 0x2144f4400785ee 0x1e03a8006810b 0x14fc4ae802512bd 0xbdc4a885371122) (w 0x9606e8007007e 0x2532088c2e51255 0xfc29b80251676 0x1dc17b80dd000e)) (q (w 0xbdc06e8007007e 0x22c4f440078a6e 0x1de07a824c804b 0x2a6206ec0f50849) (w 0x3d42f2415981ea 0x5fe07a8c4a82fb 0x1b1a0c0c0f5125d 0x3d462d418781ea))) (q (q (w 0x66e07a8b468323 0x29220d4c0f51951 0x3d405f41b181ea 0x51e07a8146817f) (w 0xb320dec0f50f8d 0x3d405e41bf81ea 0x53607a814c817b 0x44a09ac0f50269)) (q (w 0x3d4055411381ea 0x70e07a8a9a8157 0x108a008c0f50021 0x3d403e41c581ea) (w 0x16e07a805a80fb 0x312080c0f50201 0x344d440c581ea 0x1a41e78266801b)))) (q (q (q (w 0x12f424b8dd900d3 0x27a452b89a90df6 0x3d660581250e0a 0x2fdc3f18a7d1041) (w 0x273c106863f18ce 0x1c6f688c70356 0x1d2c23988a71816 0x265c30f89c513ce)) (q (w 0x3d607a89a913d2 0x9607a80251351 0x75400a8c11032d 0x40a083c509020e) (w 0x1ca42988e0d08a6 0x1b5c284810d02a2 0x322081c8d107ae 0x8342638bf70176))) (q (q (w 0x27a44e783290a12 0x1d2c60588a713ae 0x2fdc08381028193 0x8ba081cc0b11a2) (w 0x40c5fb83611186 0x3d401289e70192 0x964e28c0b12b6 0x92053c0a71815)) (q (w 0x1a5c024402585ee 0x14242c683731442 0x2160428c0a8093 0x256c042802f13d1) (w 0x250401282e31816 0x9412789a8805f 0x27a4605802f021a 0x2f7a006c025001a)))))) (q (q (q (q (q (w 0x29c605800d0186 0x18b2006c2f712b6 0x5a408a85a50ad6 0x6cc14b84791ae6) (w 0x13f44d640258c0e 0xd7c6f2402f801a 0x20c27e8afa810b 0xbc27e84bd010a)) (q (w 0x125c034402f801a 0x1ac40b740698df6 0xbf443a802b0d9a 0x4da017c02f001a) (w 0x125c285810d1202 0x21607289328107 0xbdc053c03f12bd 0x326006802f0187))) (q (q (w 0xb9449580831299 0xbc06482f7007e 0xfc24f402f801a 0x2574034894c8107) (w 0x212a034c03f1496 0x19bc050802503ba 0x319c3f1880d029e 0x8343038125008a)) (q (w 0x1fd441a863f0d5a 0x22d44a88d2d02f2 0x24ac02481db057a 0x254c034870505ca) (w 0x141c015815f014e 0x46417b803f024a 0x1e003800d005e 0x1f24405842f1831)))) (q (q (q (w 0x3623788031076 0x25ba012c6850975 0x56432c8183087a 0x12cc0128d9b0e86) (w 0x73c1d383670da2 0xbe0d78464804b 0x1260a5846d1521 0x124c293878319fd)) (q (w 0x73c0ac839680d3 0x3266398be8814f 0xd8c0a180d71cf1 0x7542c940f583aa) (w 0x36fc4d383eb0126 0xb944a089e914ae 0x26a44ad859d1816 0x232049c00713ce))) (q (q (w 0x2363688d9b0d2a 0x19ac1db86531659 0x359438741038cda 0x1f8c3f08a0b1406) (w 0x11e46b041079c7e 0x229c42d853f014a 0x302c0d281df03ce 0x43600389b700f2)) (q (w 0x1b423380a310b5 0x1fa456b85a502da 0x29441c88370f3a 0x229c020853f0356) (w 0xe2c05d80d30246 0x4340a180510282 0x273c463863f0ade 0x1e4605851501ea))))) (q (q (q (q (w 0x3d2028c007136e 0x3632051c9a9147e 0x3fc5ef40bb9d32 0x4b464840ff9816) (w 0x23a086c0c701ae 0x148434c810d08b2 0x165c3f781390342 0x1b441728941020a)) (q (w 0x7541b3856701fe 0x27a42ce80071816 0x14bc25c408f92b6 0x1a2c34f8521145e) (w 0x37c0ce8023004e 0x41432381970fde 0x23c172894101aa 0x302c0ea83670ace))) (q (q (w 0x1674003895b13d2 0x4e406985208047 0xb944a081050b2e 0x302c0ea859d000e) (w 0x1dc12e8182811f 0xdb40468159014e 0x75401281330342 0x2c82012c0d306ce)) (q (w 0x4cc3f781a1011a 0xecc2fc845b1cfa 0x2c345a883f7078e 0x1a6437a870f1066) (w 0x19645cd804b0e86 0x34c0128537098a 0x26dc0588079074e 0x265c30f84730b3a)))) (q (q (q (w 0x134368836703aa 0x8c04789a9004b 0x1c355856701fe 0x27a41b38c0b03aa) (w 0x167a011c95b0126 0x12e239810702d6 0x1c355802501fd 0x27a41b38c0b03aa)) (q (w 0xf3457683d0804b 0x16744db80b1132e 0x51c1a0807a80ef 0x275c1728941020a) (w 0x134012858f00ee 0x26a445380d3011e 0x8c02585370a7e 0x1e43558c0b03aa))) (q (q (w 0x167400389b70162 0x256c04989e9132e 0x250406789768047 0x2bf40d982e510b6) (w 0x265c2ce80791816 0x9600389b70ade 0x6cc67280711cd9 0x33c42d8057052e)) (q (w 0xb944a0836112ee 0x275c368861f08e6 0x26a40698139004a 0x14fc4538c0b03be) (w 0x2c42b7804b0a6e 0x1aac03c89970b3a 0x27a44638007136e 0x1ea40b183b8804b)))))))) (q (q (q (q (q (q (w 0x33943f387cd1022 0xa5c0d98b49013e 0x6c004885b00ae 0x94172894112ee) (w 0x187c4ee897f0272 0x14f429b8473046a 0x229c0ef89a901a6 0x231c2b7804b0a7e)) (q (w 0x1e44cb859d0162 0x302c00389b70d56 0x2b409981468013 0x191c0cb8021083e) (w 0xb944a080d506c2 0x24026807713ae 0x26a445380d303be 0x15bc02585370a7e))) (q (q (w 0x2c44f48023118e 0x256c2ce8c0b132e 0x26dc03c80930d56 0x28c6054009800e) (w 0x3545fb402187d2 0x17c0cb8c0b13d2 0x86605802100ca 0x9c2011c0511351)) (q (w 0x34c0ef824b00da 0x26a451f88a7012e 0x1fb429b853f0f22 0x15bc03c8b490176) (w 0x58a012c1b308f2 0x31c4e78c4302f6 0xa5c01284e31352 0x17c42d819708f2)))) (q (q (q (w 0x8c026806700ca 0x241f48021118e 0x302c00389b700f2 0x2604986ab12b6) (w 0x19473c809b1561 0x560ea80f5002a 0x167c5d7822d0fc5 0x18ec260402188e6)) (q (w 0x8e33d86430efa 0x2d41f5814701b5 0x2a1c172894113d2 0x24074895b13ce) (w 0x191c0138726804b 0x77c06981390972 0x14dc29f89a9114e 0x1fbc34f868b06c2))) (q (q (w 0x38c42b380208097 0x2c44cb89d700bf 0x28ba032c0790b3a 0x6640d085290b76) (w 0x1840138bb50972 0x89c0cb80d70272 0x3540ea845900ca 0x1a641b086d519da)) (q (w 0x12c3f7869f0d16 0x6c3398022804f 0x280c0cb870f0cde 0x1f8c3f082271416) (w 0x8d40108e3f13ae 0x25fc2b780f301ee 0x1e42ce80b113ba 0x37a00dc99708e6))))) (q (q (q (q (w 0x231c0ea80270a42 0x33b41b0804b0036 0xb944a089e901aa 0x1c4db80250d56) (w 0x3a44ad859d1816 0x1834589401b8012 0x51c07e4023879a 0x1b541b080b507d6)) (q (w 0x5446380f91282 0x295c4d48a87147e 0x3a44ad89b713ce 0xcdc2bc401587d2) (w 0x3544d48c0b00a2 0x1c00a82e51282 0x24074895b1816 0x532004c9e90036))) (q (q (w 0xdb402080991bce 0xd9c1cb8191026a 0x1a6422c401583be 0xb5c3f781a1176a) (w 0xb944a086d5020a 0x15bc4638367002a 0xc6400389b70ace 0xca445381df13d2)) (q (w 0x302c4ad80090126 0x34c26284b8802b 0x1a7c29083b308b2 0x37c67186990d16) (w 0x2c4082804b0fde 0x26dc03c81df0b3a 0x1b5406a899708e6 0x9d404a401b86c2)))) (q (q (q (w 0x8c73687ed01ce 0x231c0d980af027a 0x167405880570036 0x187c23989b700f2) (w 0x84c538401b932e 0x18426d89a90956 0x11c4bb8de70a56 0x46c14e81010196)) (q (w 0xa2c00d885b1902 0x250436a8361080a 0xc64003801505ca 0x77c193831f13d2) (w 0x240498329114e 0x14a00acc0b12b6 0x3541b08a3f077a 0x77c4f482e51282))) (q (q (w 0x302c0498329114e 0x541f4800912b6 0x15c23a80228013 0x2617b8008802b) (w 0x27a401c82f712b5 0x2f7c00489c51816 0x14fc59340099352 0x24ea00dc6ab0652)) (q (w 0x8e015815f05ce 0xd2c4c684f310ed 0x240618348804b 0xe602c8ad2804f) (w 0x218a011c37d0045 0x159c2b78e8d05ce 0x175c72c40418df6 0x1f841b38a031076)))))) (q (q (q (q (w 0x10457e85a71b76 0x11cc37d80230c0a 0xf3430285f48047 0x8c435893b0be2) (w 0x8e23986fb0056 0xac3de82f912a9 0x21b2023c0230083 0x14dc1738d7f052a)) (q (w 0x11cc6fe80ab0ca2 0x4bc3f0404b8c0a 0x11c02585670b4e 0x24aa023c02308e6) (w 0x8c023886b05f2 0x940048029090e 0x2cc50d4023800e 0x1bac13386510bf6))) (q (q (w 0xfac45685230ace 0xa43648acd1386 0x9437d87590d5e 0x1c0208486808f) (w 0x31ec07d40418012 0x12e16385670ade 0xf343ac886d0bea 0x134054884080a3)) (q (w 0x35fc569828b0532 0x118c29b81f308aa 0x2ac63d80b70ca2 0x1d642b3856f1bfa) (w 0xc32026c4730df6 0x30642498495003a 0x280c586881113de 0x1f843f287e7006a)))) (q (q (q (w 0x281457e80491626 0x1814028804d0b4e 0x11cc0238041079a 0x940048029090e) (w 0x760138023000e 0x2e4c0f8803b1c15 0x62c5fa811d04d2 0x9f41568a1b01d2)) (q (w 0x205c13380fd1a92 0x22b4025807f1b7e 0xdf44e1836107d6 0xa424386c90056) (w 0x1072011c6fb0eb2 0x88201ac58f04ce 0x1fc72c8283017e 0x6ac436886306ce))) (q (w 0x2400e81bb0382 0x2aa00ec0270df6 0x6342b387e11daa 0x1bec3ac86c915fa) (w 0x1dc605079a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,262470492037476332793191841836),(1,100609676443681),(2,1805979735667294212),(3,14429388853),(4,16643981365),(5,12953264180),(6,7281701993610304165636217248522313),(7,136903627563155),(8,9408960995957830828192),(9,1040432129505288244),(10,2596403474235426112507093130149905),(11,1056889),(12,1139528365683712054),(13,2596457951153051722291213657964573),(14,42041379121672351884225626657318674461),(16,174245343403969191595368006425057524523068),(17,190836766541310685682060447902562028314553229844725792),(18,963880281621405785),(19,17046634549),(20,139104932774017),(21,2040039),(22,9187446939737511731252),(23,316943783475972630676913725462),(24,123155570753623),(25,15033172057),(26,23386869886713893380047077430119665424792384929845),(27,16712016072),(28,2596405950115430896283651307470873),(29,2843689419942796212550570763743448702323466262),(30,17114521721),(31,16711688345),(33,959370085729984564),(34,548888),(35,2843689419944743598726343759562289845606416416),(39,29961965646353113760894517460776064230585767444489),(42,8458299659200478558319060548624444),(45,609131789255725604258800877700),(46,1148557009039663156),(47,104913471142730507619725553762771893169784639237254745261620142140),(49,711654509541597217),(52,174245343403969190990794398138351474933782),(53,138551418126388),(55,990910679572586548),(57,1736825),(58,225),(60,136348099682391),(62,9408807852128613900340),(63,1148557009912053934),(64,9445881522747256512685),(65,1121506268646277173),(66,136903425990710),(67,74357940782199408543555636),(68,2080933),(69,1148557007630541001),(72,123159664394264),(78,38690238368604004580663344),(80,864776898751209525),(82,114852675792881974801506333),(85,1148557009912316124),(91,9445881521099935301838),(92,77380329122718626738487471),(93,174245343403954335408128412159541938225174),(94,9076667379610039926836),(95,77078356174436329290252447),(98,9408965499556786987158),(100,5192928284428571956159169194066040),(102,117107988783156),(104,4237620726563626599238862140867043949130661917),(108,117108257234996),(110,106115557081140),(112,117107988668468),(113,17047142453),(114,136903426236569),(126,633902378211949158800083574934),(129,2256078886586962241535095415291304201446135652629399224368),(132,123151745474625),(136,105565330604085),(137,9445881521099196784812),(139,631425591586592153365460287678),(143,9002812832824961802301),(144,14228103285),(148,819690320177823768),(149,54979876782104),(152,963854438668697652),(157,126035239624315095912775716),(162,316947712890786820833831034916),(169,2211045117290069552543044051877937),(170,5192928284427575692367601772126357),(171,13171551798107648524348),(173,4949348694679971434051727560245300),(174,959370087005102132),(175,136896043286552),(176,117658012811350),(177,111225787558994204554821680),(178,21269615559050744104891854544569581588),(184,77379406785508342915899444),(185,574473699359210129510244614277),(187,684615321202122776),(188,1603350193733673013),(190,139100905914420),(191,574469467639090998014450401412),(192,9445602263833748177041),(194,864778000343506977),(195,959364588843016244),(196,9445854497302812229832),(199,126037490307249269323399269),(201,77078208487906395325988917),(202,37782658542157598305034269),(203,9798992004),(205,9445881505703013900445),(207,616559429417641902412424970372),(209,39715351877986009869311789911239737490),(212,9445881522748464226476),(214,5172638440232180370413454722539572),(216,9445872482560169468049),(222,1148557009911996468),(223,950370032562618505),(225,968384434159108228),(226,9445602264933461123217),(247,9297978754047796494389),(254,968391031362986036),(255,9187523500929902125108),(259,114852675792881975070302299),(266,11544076420),(276,522449386558526645283703742489),(277,126455515504774),(286,1135011021691519029),(288,136903760986184),(298,266401423530833523479219857332663364526229285178392622),(299,871548477895258300936769216537),(301,139103053660317),(307,139103053717710),(308,130302598029444),(310,13577380156182507151399),(323,1148557009912176828),(329,16644571318),(335,116009483796532),(338,12282388532),(340,12013690932),(348,886400735498763035596462563366),(349,103365100077108),(352,1098976176620339252),(353,968378385771298868),(354,8486204919017993150497),(359,9408960995957830770838),(362,1121500773101920308),(389,40877614981350712287078843122203680841),(394,135802303709236),(397,114852675792886373586313275),(405,2535563674273743309084675524501529),(406,139102516093015),(409,1121524415756706005),(412,702640713217089569),(413,106115557072948),(414,106115556941876),(417,1121523865061089332),(418,2596457949944125916191783693893664),(422,73752444791657078562390068),(425,309515538592784015738666352672),(442,9408965512752537133215),(444,9408965508355497320607),(448,7464813137902107670452822914760751),(474,105563585683484),(478,7969898751339095335045),(481,1603350193733673028),(485,13208400238163494821961),(489,959367336950964276),(501,1148557007093506231),(503,106390194929469984315465807),(505,74357940782199408342237236),(512,12886081585),(524,1008927826794635420),(531,1148524020133584948),(533,1148557006153613364),(536,77380587507724103134396444),(539,139101174472756),(548,116556890382423),(550,1098981675117879348),(551,1135023664799686749),(557,1130522268021588116),(562,316943783475972630676980883478),(579,139104932773974),(581,117108257235078),(588,117108525670452),(593,7969952822025031721012),(601,990910679573102740),(610,121510330744989),(621,7969817686545534189713),(624,1153058408100192409),(647,1148544910854865071),(652,1148554810553540809),(653,1148554809747972148),(658,117110606028852),(674,2596457949339663019896917323120672),(676,1121499673590276148),(681,16443416628),(684,9261238419633185267764),(714,1612349146651205687),(716,1121499673590530100),(720,16912449632),(725,995397782834741403),(726,959372835784204340),(728,1040437629077045423),(732,1121496923536261172),(737,1121531562716495924),(740,1884387),(741,1148524020133707828),(743,1148518520964980788),(744,1153058410315030681),(747,7261949461331324320545016308752457),(750,2596457951153051749317209468674073),(751,1098976177224319028),(756,614092010897345122198344368180),(757,140200551833772),(763,1491011),(767,1135012671898640540),(769,1153058408301518900),(773,16644489281),(779,114852675792886373586272315),(790,37782953658532082238308398),(804,17047142425),(811,9408979012556504358964),(816,131407076245678),(817,1139516820879081524),(818,1098981675453677620),(819,9187437916043837907089),(820,1153027619224346784),(823,14020102025498287898684),(835,138546787024920),(857,7969952822025367101492),(860,1148557007965921332),(888,954848891298914397),(896,8117535783463565893684),(910,1121515617717239862),(927,1153061708313116862),(928,968358592548855860),(938,1153058408234557492),(946,1139547609419481152),(953,990910129816936500),(957,9187437916044307701812),(960,7969714099905276977204),(962,3547445),(974,3547421),(978,77075773193358563994927127),(987,7969817686545936883860),(997,5111721882547674288205324428148788),(1001,77078245471472032650027060),(1004,1153058410315055156),(1005,1148536116775346377),(1012,3514721),(1013,309515538777355045314505211933),(1021,2596457951153826584634148866457638),(1023,2596440616366130168563340597919782),(1032,3481969),(1035,9445881522744773197999),(1053,3383655),(1093,1148554808607285441),(1110,1148557009173881015),(1142,140204713124056),(1145,13577380158383141429265),(1150,1139547609419489463),(1151,123158187999257),(1220,9445872497405791477908),(1225,15436677225),(1249,9445881521098123124919),(1278,3416421),(1281,3383639),(1285,3416445),(1286,309520072249129060578009284633),(1291,1008928926440464542),(1293,1148557009912430812),(1309,977386680309317696),(1312,119305065267224),(1318,141303955292224),(1323,141295566651456),(1326,1148518522240098454),(1327,977386682523910208),(1334,2231322579062941979623303044972566),(1339,16712130646),(1365,86321931657268),(1374,140204713124072),(1382,1148554810553467073),(1395,1121531562716471449),(1404,141303956013120),(1405,14228570165),(1411,21270183520993844115684454984462073888),(1414,3449161),(1429,100065759207448),(1438,17047142465),(1440,136351656902776),(1445,9408960974516347199641),(1449,1477234008990990361),(1451,9408965512754617892927),(1461,109960827248721),(1464,864776896871931929),(1468,117659958689817),(1472,139654688612553),(1482,75566940623001156706558099),(1500,9297978754048064987190),(1508,16712114228),(1517,1022571721747150195846537592854),(1524,633902378470284644474674446456),(1530,963857191877664901),(1536,3121509),(1552,15638249545),(1560,33551491928950896100589612),(1568,1148524020133937318),(1569,2031721),(1587,1032480683002407281767987511332),(1619,309515538777373067960224546848),(1640,99135754527527676485877785),(1642,108312969494662),(1646,5111771402567281864138860839272596),(1686,138551351058529),(1700,16040902799),(1721,111225898257474694588792849),(1726,972864940955279495),(1729,14020088513051010834524),(1732,972865490711117959),(1748,62870636553997930703454343),(1751,74357756485895458966003863),(1753,1148557007496159389),(1756,2231322579063310946033274303594518),(1768,13134604257418516668452),(1771,1148557009912037548),(1778,136903760986136),(1781,8117540287063193264261),(1782,1148536116774953113),(1809,990909029500002437),(1836,9408965514403885097150),(1862,9408965514402811355295),(1866,8265145769249046364316),(1883,9408979022452780179613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743184 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8c21883730069 0x3c4076888f1112 0x1abc01486c90076 0xf3443088990eb2) (w 0x1c243802b1142 0x2fc44740238012 0x1fc72c82f10506 0x2dc40d7888906ce)) (q (w 0x2400e88610046 0x1c01280270df6 0x4741348da8803b 0x6c41568a1b17ea) (w 0x99c07e8d4904fa 0x119c5b5807f102e 0x11c1b083eb115a 0x8e3ac86c90056))) (q (q (w 0x8c01ac2f91295 0x262c0dd82e71262 0x9c00e8873112e 0x62200ec009000e) (w 0x1abc364894d0a2e 0xb8c004803f0eb2 0x24ca011c01d004e 0x1d6436480230ba2)) (q (w 0x8e013801d0012 0x7401184e101c9 0x7600480270eb2 0x7400382fd0121) (w 0x21dc1738934803b 0x254a011c00702c2 0x2574194853f194e 0xe201dc03f09ca)))) (q (q (q (w 0x18141e684e50376 0x19aa01cc74b0a7e 0x190c0a988111862 0x2c1c3f386f90c8a) (w 0x24ac0e085a90036 0x15b401c886b007e 0x14fc3a580210ad2 0x7bc23986050d56)) (q (w 0xb9449e893b1286 0xac2fb802309ca 0xe02011c01d0012 0x20441e5862d1862) (w 0x1bdc37c86451076 0x1f843f386730cf2 0x16a400d8b07141a 0x1aac194853f0e96))) (q (q (w 0x11cc01286050376 0x25a44d988771372 0x24015800702c2 0x14fc65389ca8073) (w 0x10601589d90652 0x117c6dc80e901f9 0x1a644e18e590ca2 0x9b42ec40478616)) (q (w 0x18b4618883b1022 0x190c3f087e70ada 0x8433c86f90c8a 0x6c1a28b070b52) (w 0x1aac194853f0e96 0x181417e8045110a 0x139402086c3079a 0x159c008404188e6))))) (q (q (q (q (w 0x14fc3a583610042 0x221443686ab0652 0x6940dd81c1058a 0x9c272802b0082) (w 0x7401c80230012 0x57c0ca89ca8083 0x494272802b13b2 0xe417b803a8093)) (q (w 0xee0048041003a 0xca429f869900bd 0x6144ae8b4b0d56 0x12401d81a50382) (w 0x139401180270056 0x10401f8d2d0072 0x44a011c01d0012 0x163c14e83110cc2))) (q (q (w 0x441ce81c5047a 0xb8c44840398302 0xde201dc861007e 0xaac15680c50346) (w 0x2d2c1b981050d32 0xac2b3856f1112 0x204414a81028083 0x169c3f287e7161a)) (q (w 0x1b0c23984e5068a 0x1263a58605079a 0x18c26d8d7d0915 0x145c02481a50672) (w 0x104010844f0a7a 0x2244050803b111e 0x1d2c17e8861007e 0x224c45184e50d56)))) (q (q (q (w 0x8c44d88a11152 0x9c004802b000e 0xb9c4394021803a 0xfc171894a8047) (w 0x8e01080090046 0x1bd40ec8b6b0035 0xd41b98e8d0022 0x1d2c2b3856f1176)) (q (w 0x7c00240118376 0x1e743cc82b302ce 0x3bc07681490f0a 0x1fb433e86f901d6) (w 0x15142ee80bb02ca 0x3040dd801104ae 0x2584004802510e6 0xca43558007131a))) (q (q (w 0x24c4041874b0a7e 0x844cc88970046 0x1600e80270012 0x49c24a800d009d) (w 0x1f0453687fb0572 0x31045ed82190f26 0x1a6437a865100d2 0xb3c4e1873f01d2)) (q (w 0x1b0c060876106c2 0xca43558605079a 0xcc4b688ff0ace 0x24dc01589bf1382) (w 0x227400e85a105e2 0x1c048898f135e 0x360028009004e 0x1b2401585c7008d)))))) (q (q (q (q (q (w 0x461b08761079a 0x18140198951137a 0xbc449b802b137e 0x36bc620401b8212) (w 0xb3c4e1873f0d32 0x1d143a6895106c2 0x1b2400d8567001a 0x168417889370056)) (q (w 0x2444c789af003a 0x140048027000e 0x1d841b08038801b 0x69c4a888571182) (w 0x340d281b9036e 0x24444e82f1126e 0x1c013801d000a 0x2b32002c0090056))) (q (q (w 0x364ce82410d62 0x6e4af803f110d 0x76442803f12b9 0xb9c4a1871d11d9) (w 0xfc4a9401f8012 0x23b400e402190f6 0xfa452082e30047 0xbdc49540278012)) (q (w 0x7c013886b007e 0x7e00280e30012 0x257c4f58b8111f9 0x8a013c2f70012) (w 0x9c17e8a4105ee 0x1400f83e90012 0x21d401f894c803f 0x5e460080a48047)))) (q (q (q (w 0x57c3a580210c7e 0x7c17b800905fa 0x144c56688aa803f 0xbe444888990d62) (w 0x218401f83b48043 0x7c00280090042 0x144c0c989c8803f 0x1400f8009133e)) (q (w 0x58443b400580ea 0x8601589ca803f 0x6a013c4871371 0x1417e801d1b66) (w 0x20ec2eb401d8012 0x24ac3e081a91406 0xce1e682f119a2 0x21b406985171311))) (q (q (w 0x2ac04085670066 0x11cc2728a4d0aae 0x252c4aa895d12be 0xac4c9801d12a2) (w 0x1c0048027000a 0x242898764804f 0x7600e895d004e 0x3adc12d83eb15f5)) (q (w 0x26ac4a686af135a 0x760048005003a 0x67a013c1cb0f6d 0x34c35884b51bd6) (w 0xbdc00e40338a2e 0x1d840cd401d80ea 0x159c2b7886d10c6 0x560d98014806b))))) (q (q (q (q (w 0xb94435801110f5 0x21f4443886d006a 0x290417b80118056 0x1400484e30a2e) (w 0x1c17e8091003e 0x21cc0128010806b 0xbf4048801f000a 0x240158993000e)) (q (w 0x22d401381108023 0x544254027807e 0x15bc172892b0cce 0x34c4a584e5004e) (w 0x140af8011007e 0x24400e874b003e 0x264c01a800705fa 0x4617b80090056))) (q (q (w 0x1ac400d8acd10d9 0x20346b940158a26 0x212c200853718ce 0x199c019863f041a) (w 0x5401f892b12a6 0x240af860705ca 0x24400e874b000a 0xbdc008800705fa)) (q (w 0xbf4011400580ea 0x1617b80050012 0x2512003c08510e9 0x253a004c935007a) (w 0x2722008c95f007a 0x250a00ac9af007a 0xbfc00240198032 0x3e007805a800b)))) (q (q (q (w 0x65a00ec1b508c9 0xdcc52e810f05aa 0x3a00fc005054a 0x1415286cf09fa) (w 0x7c01788b4801f 0xac4aa895f0f4a 0x42c26e401f800a 0x21da011c1970386)) (q (w 0x65a013c0050262 0x2aac0ee8d890f02 0x14160402f800a 0xd6002833a8067) (w 0x126201cc0050575 0x14066403b800a 0x10600280e0807f 0x2f22023c0050551))) (q (q (w 0x142a94049800a 0x13600282a48097 0x10da027c0050ab1 0x142cc4051800a) (w 0x15e00285b880a7 0x37202cc0050a91 0x142e1405b800a 0x18600285ca80bf)) (q (w 0x128a031c0050b9d 0x142ef4065800a 0x1a6002817c80cf 0x198a036c0050bd1) (w 0x143324071800a 0x1ee00286b280ef 0x61a03fc0050d71 0x1416a4081800a))))))) (q (q (q (q (q (q (w 0x216002844c8107 0x1d02046c0050e01 0x143aa408f800a 0x256002834c8127) (w 0x1dca04bc00503f9 0x140b84099800a 0x27e002877a8137 0x146a050c00503fd)) (q (w 0x143d240a3800a 0x29e0028314814b 0x180a054c0050379 0x143e540ab800a) (w 0x2be00287d2815b 0x109a058c0050a49 0x1432b40b3800a 0x2fe00283f2816b))) (q (q (w 0x56a05ec0050179 0x1414f40c1800a 0x31600283d28187 0x1a1a063c0050685) (w 0x1403540cb800a 0x10e002804280d7 0x10aa02ec00500b9 0x142d640cd800a)) (q (w 0x34e00287d8819f 0x1ba06ac00501b1 0x1419e406f800a 0x36600282c281af) (w 0x4a005c0050015 0x140014013800a 0x1f6002807c8007 0x21a06dc00502b9)))) (q (q (q (w 0x140d64087800a 0xb6002802c81bb 0x4a206fc0050255 0x1cc4d44005800a) (w 0xc400a89c480e7 0x444ad401590f2 0xc62ff822a8023 0x3864a6800b10e9)) (q (w 0x8fc18782150085 0x10e04c808f0b56 0x12c0588085032d 0xfc0208196810b) (w 0x1060498626807f 0x23e4ad832d12b9 0x1be1de817500dd 0x30c049c0670429))) (q (q (w 0x26671184b50d3e 0x852053c0a715cd 0x29c348826100f6 0x3542898ae70142) (w 0x1ee28980c710d6 0x2502053c1771105 0x2c44840198032 0x2c4ab40b190c2)) (q (w 0x24c01940c390fe 0x256c00588828067 0xb6401880848127 0x1b3c026802b0106) (w 0x36c067886c8063 0x232041c0e10162 0x55c1e1408d898a 0x2363ed808c818f))))) (q (q (q (q (w 0x4fa050c0890141 0x2da071c0d50a2e 0x1c7c14384191d2a 0x2de3ac86fb0092) (w 0x116c25983750989 0x1fc0aa8be881cb 0x295c4f38051019a 0xe2066c49712b6)) (q (w 0x1546e883190412 0x185a01cc63f13fa 0x10c01140e78642 0x125c04680971bda) (w 0x10e28a806e8047 0x1be06d80dd0066 0x24d44a0888b1255 0x34b2046c2f10606))) (q (q (w 0x3945fa40298052 0x20401980bf077e 0x1b54026804b0076 0x3e016800e8103) (w 0x26b404480c5110d 0x221c005895e805b 0x265c01b8ae68017 0x8c595403790e6)) (q (w 0xda06ec6d3006e 0x31a01bc9970d92 0x19401783b31772 0x23cc34f80471092) (w 0xe429b880d0182 0x354354863f0132 0x21ac065893b0bf6 0x23b4015807b1272)))) (q (q (q (w 0x1d5c01b829305d6 0xc1452080dd0122 0x1ee59e804b06fa 0x310c30986070041) (w 0x2540b9817e8043 0x18945ca81bf01aa 0x1bec04580b51106 0x1b54026804b0152)) (q (w 0x354037408b8b92 0xd4a037c04d0096 0x21841aa853f064a 0x220c00780810062) (w 0x32c037887b10f2 0xc14a837d0116 0x2b450b81168007 0x10c02785eb00d2))) (q (q (w 0xcc033850f19aa 0x21c06d80130046 0x220c06a80c500c6 0x290401b80030056) (w 0x13401686d5060a 0xe1be804b00f6 0xc03982eb000d 0x2502001c30300ea)) (q (w 0x28444340098012 0xac3138abd0027 0xc1f480cb0c16 0x19c03e40338606) (w 0xc1444189b701aa 0x275a01bc04d0096 0x1a4074850f003a 0x18c06d80bf118e)))))) (q (q (q (q (q (w 0xdc19680a701aa 0x2a436a80150eae 0xc1be80cb005a 0xc0c019804d0096) (w 0x47c09d880c803b 0x273c06281630412 0x182c02683051106 0xa54010801508e6)) (q (w 0x743a6804b0006 0xc6c1038000805b 0x82c50586530caa 0x514406809d0ffe) (w 0x58c2e3821d0d8a 0x21ac43e863f0d52 0xa54010887b10fe 0x623980450e9a))) (q (q (w 0x9404f819510c1 0x11cc0a2800f0412 0x21f4000863f0d52 0x1b24573887b10f2) (w 0xb401586270026 0x743a6800307d2 0xc0c00340018606 0x1d4000807305d6)) (q (w 0x24c17980048003 0x297c02a40038002 0x33c01d831910da 0x37c01080b10106) (w 0xc6403b40078002 0x14fc633866f0412 0x18fc0258003000e 0x282c039832d0196)))) (q (q (q (w 0x5427386df103e 0x37c35280170042 0x2c01e80270d7e 0x24a001c0010126) (w 0x312003c00105e6 0xc64436813b0412 0x840588083019e 0x952009c00101be)) (q (w 0x3446c183ef0cf2 0x14009853f01ce 0x11cc0b1828d000e 0x1fa440882070006) (w 0x209c41289fd1416 0x5427386df103e 0x5c06180450042 0x32c31f86bf0d4a))) (q (q (w 0x2c01e8027065a 0x406f80730126 0xbc4004400380ea 0x12f41788018800b) (w 0x26da002c003000a 0x418489e9019a 0x212003c00300e6 0x1c402880890166)) (q (w 0x134003808f00d6 0x160398001000a 0x2d04003c3090005 0x362004c003024a) (w 0x265c4db8361012e 0x4008830913d2 0x46004800300e6 0x16c06085b113ad))))) (q (q (q (q (w 0x229c036803f0a7e 0x33c03080b300f2 0x256c4f489c5139e 0x240268011000e) (w 0x1cc0258001000a 0x279c02880c8800b 0x464f4895b14ae 0x4418c81bb0fd5)) (q (w 0xd842798085114e 0x273c06786d50166 0x1c4ad89e9138a 0x40028009009a) (w 0xe03a800300e6 0x21b402f80230c4d 0x3840138de5159a 0x12401580010036))) (q (q (w 0x232002c00314ee 0x257c4a6894f001e 0x1400186dd0002 0x1245668648800f) (w 0x2600380050006 0xc00484fd16f1 0x30840514005800a 0xac00789bb001a)) (q (w 0x1600280070006 0x2be44ce80410145 0x40038005135a 0xb22002c0030056) (w 0x3374074852916ae 0x212c204802f01c6 0x165447980650ca2 0xa8c34c869f008e)))) (q (q (q (w 0x3043d887fd101a 0x1aa431f85370072 0x23b43138a570132 0x35428b805f01a6) (w 0x254c02486dd0042 0xa4361895f0d92 0x87400284bd12a2 0x4001802b12aa)) (q (w 0x1c178886c800f 0x189a003c0011256 0xac28b805f00de 0x2600180a90d92) (w 0x1cac45a8229015d 0x2244018853f06e6 0x252c51d80810156 0x1b0c2e480490dba))) (q (q (w 0x2544014802b12aa 0x2a44ae8005097a 0x1c004886d0006 0x27a006c00112be) (w 0x224402c87c3031e 0xf34195801f16a6 0x2574004886d001a 0x254401480070152)) (q (w 0x257c00284bd0042 0x25544ab8953128e 0x1d400080030056 0x4324800a800f) (w 0xfc11180bc8013 0x14c02b803500b6 0xc04480090d9e 0xccc0514009800e)))))))) (q (q (q (w 0x1c024802b159a 0x26a003c0090006 0x375c05b826504be 0x2be4028805d00fe) (w 0xac05186270a32 0xc000894d0092 0x382004c007135a 0x2e003800105e2)) (q (w 0x35c2b386f10175 0x2e40d2873f0632 0x29411586690506 0x13405983611882) (w 0x26ac090800b1266 0x14644cf84490012 0x28c09284e30c4e 0x253457c86c9159a))) (w 0x1400389ad01c2 0x4001802b0092 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h42 h56 h63 h114
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743184 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R u65 Z862 65) 85),Z1851,Z2650⟩,⟨⟨(R Z326 u5 5),Z3935,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1167 85),Z2048,(R u57 Z2929 57)⟩,⟨⟨Z542,Z4011,Z542,Z542⟩,(R u28 Z1410 28),Z2254,(R u121 Z3144 121)⟩,⟨⟨Z721,Z4098,Z721,Z721⟩,Z1620,Z2416,Z3331⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,Z962,(R u101 Z1894 101),(R u20 Z2667 20)⟩,⟨⟨Z400,Z3954,Z400,Z400⟩,(R (R Z1231 u84 84) u120 120),(R u121 Z2109 121),(R u121 Z2945 121)⟩,⟨⟨Z562,Z4044,Z562,Z562⟩,Z1510,Z2270,Z3208⟩,⟨⟨Z775,(R (R Z4116 u42 42) u114 114),Z775,Z775⟩,Z1659,Z2457,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3897,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1064 85),(R u101 Z1940 101),(R u56 Z2765 56)⟩,⟨⟨Z471,Z3972,Z471,Z471⟩,(R Z1338 u92 92),Z2191,(R u57 Z3003 57)⟩,⟨⟨(R Z616 u92 92),Z4062,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1540,Z2356,Z3262⟩,⟨⟨Z793,Z4135,Z793,Z793⟩,Z1756,Z2486,Z3652⟩⟩,⟨⟨⟨Z178,Z3918,Z178,Z178⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R Z2855 u120 120)⟩,⟨⟨Z505,Z3993,Z505,Z505⟩,Z1393,Z2222,Z3083⟩,⟨⟨Z676,Z4079,Z676,Z676⟩,Z1586,Z2379,Z3297⟩,⟨⟨Z816,Z4158,Z816,Z816⟩,Z1813,Z2624,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,Z1860,Z2655⟩,⟨⟨Z343,Z3940,Z343,Z343⟩,Z1180,(R Z2060 u120 120),(R u121 Z2933 121)⟩,⟨⟨Z546,(R Z4015 u63 63),Z546,Z546⟩,(R u28 (R u20 Z1414 20) 28),Z2258,Z3178⟩,⟨⟨Z756,(R Z4102 u63 63),Z756,Z756⟩,Z1636,Z2424,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z983 u84 84),(R u101 Z1901 101),(R (R (R Z2699 u84 84) u114 114) u120 120)⟩,⟨⟨Z404,Z3959,Z404,Z404⟩,(R u121 Z1271 121),Z2152,(R u57 Z2951 57)⟩,⟨⟨Z592,(R Z4049 u63 63),Z592,Z592⟩,Z1519,(R u101 Z2304 101),Z3240⟩,⟨⟨Z780,(R Z4121 u42 42),Z780,Z780⟩,(R u37 (R u1 Z1678 1) 37),Z2461,Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),(R u37 Z1959 37),Z2771⟩,⟨⟨Z491,Z3979,Z491,Z491⟩,Z1367,Z2195,(R u121 Z3026 121)⟩,⟨⟨(R Z644 u5 5),Z4066,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1544,Z2365,Z3276⟩,⟨⟨Z797,(R Z4140 u63 63),Z797,Z797⟩,Z1770,(R Z2537 u114 114),Z3658⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3923,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u85 Z1112 85),Z2016,(R u56 Z2881 56)⟩,⟨⟨Z512,Z3997,Z512,Z512⟩,(R u28 Z1398 28),Z2230,Z3099⟩,⟨⟨Z703,Z4083,Z703,Z703⟩,Z1591,Z2383,Z3306⟩,⟨⟨Z821,(R Z4166 u63 63),Z821,Z821⟩,Z1818,Z2630,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z930 u84 84),Z1868,(R u56 Z2659 56)⟩,⟨⟨(R Z349 u69 69),Z3946,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u56 (R u20 Z1195 20) 56),Z2064,(R u121 Z2937 121)⟩,⟨⟨Z554,Z4036,Z554,Z554⟩,(R u85 Z1482 85),Z2262,Z3182⟩,⟨⟨Z763,(R Z4106 u114 114),Z763,Z763⟩,Z1647,Z2429,Z3399⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 (R u20 Z1000 20) 28),Z1931,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3964,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2164,(R u121 Z2975 121)⟩,⟨⟨Z598,Z4053,Z598,Z598⟩,Z1529,(R u101 Z2313 101),Z3246⟩,⟨⟨Z785,(R Z4125 u114 114),Z785,Z785⟩,(R u101 (R u65 Z1704 65) 101),Z2470,Z3574⟩⟩,⟨⟨⟨Z156,Z3906,Z156,Z156⟩,(R u21 Z1078 21),(R u101 Z1985 101),Z2806⟩,⟨⟨Z497,Z3985,Z497,Z497⟩,Z1385,Z2211,(R u121 Z3036 121)⟩,⟨⟨Z650,Z4070,Z650,Z650⟩,Z1550,Z2370,(R u56 Z3281 56)⟩,⟨⟨Z807,(R Z4146 u114 114),Z807,Z807⟩,Z1782,Z2565,Z3670⟩⟩,⟨⟨⟨Z284,Z3927,Z284,Z284⟩,(R u21 Z1141 21),(R u56 Z2025 56),(R u57 Z2917 57)⟩,⟨⟨Z522,(R Z4001 u114 114),Z522,Z522⟩,(R u28 (R u20 Z1402 20) 28),Z2240,(R Z3103 u92 92)⟩,⟨⟨Z710,(R Z4087 u114 114),Z710,Z710⟩,Z1597,Z2391,(R Z3314 u120 120)⟩,⟨Z825,Z1839,Z2641,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,(R u101 Z1889 101),(R u20 Z2663 20)⟩,⟨⟨Z382,(R Z3950 u42 42),Z382,Z382⟩,(R u56 Z1202 56),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨⟨Z558,Z4040,Z558,Z558⟩,Z1500,Z2266,Z3200⟩,⟨⟨Z771,Z4112,Z771,Z771⟩,(R Z1654 u92 92),Z2433,Z3446⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z455,Z3968,Z455,Z455⟩,Z1333,Z2168,(R u121 Z2982 121)⟩,⟨⟨(R Z612 u92 92),(R Z4057 u114 114),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1536,Z2332,Z3258⟩,⟨⟨Z789,Z4131,Z789,Z789⟩,(R Z1737 u42 42),Z2475,Z3618⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3913,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 Z1103 85),(R u101 Z1995 101),Z2849⟩,⟨⟨Z501,Z3989,Z501,Z501⟩,(R Z1389 u92 92),Z2218,(R u121 Z3040 121)⟩,⟨⟨(R Z668 u69 69),Z4074,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1582,Z2375,Z3291⟩,⟨⟨Z811,Z4152,Z811,Z811⟩,Z1800,Z2616,Z3721⟩⟩,⟨⟨⟨Z288,Z3931,Z288,Z288⟩,(R u85 Z1157 85),(R u56 Z2031 56),(R u57 Z2923 57)⟩,⟨⟨Z531,Z4005,Z531,Z531⟩,(R u28 Z1406 28),Z2250,(R u57 Z3112 57)⟩,⟨⟨Z717,Z4092,Z717,Z717⟩,Z1603,Z2412,Z3322⟩,⟨(R u21 (R u1 Z836 1) 21),Z1846,Z2646,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3791,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R u65 Z868 65) 85),Z1852,(R u20 Z2651 20)⟩,⟨⟨Z331,Z3937,Z331,Z331⟩,(R u85 Z1168 85),Z2052,(R u121 Z2930 121)⟩,⟨⟨Z543,Z4012,Z543,Z543⟩,(R u28 (R u20 Z1411 20) 28),Z2255,Z3155⟩,⟨⟨Z723,Z4099,Z723,Z723⟩,Z1630,Z2418,Z3333⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,Z979,(R u101 Z1895 101),Z2681⟩,⟨⟨Z401,Z3955,Z401,Z401⟩,Z1235,Z2112,(R u57 Z2947 57)⟩,⟨⟨Z564,Z4045,Z564,Z564⟩,Z1513,Z2271,Z3209⟩,⟨⟨Z776,(R Z4117 u42 42),Z776,Z776⟩,(R u37 (R u1 Z1666 1) 37),Z2458,Z3509⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3898,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),(R u101 Z1941 101),(R u56 Z2767 56)⟩,⟨⟨Z486,(R Z3973 u114 114),Z486,Z486⟩,Z1339,Z2192,(R u57 Z3013 57)⟩,⟨⟨(R Z617 u92 92),Z4063,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1541,Z2359,Z3263⟩,⟨⟨Z794,Z4136,Z794,Z794⟩,(R Z1761 u114 114),Z2487,Z3653⟩⟩,⟨⟨⟨Z180,Z3919,Z180,Z180⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R Z2856 u120 120)⟩,⟨⟨Z506,Z3994,Z506,Z506⟩,(R u28 Z1395 28),Z2223,Z3089⟩,⟨⟨Z693,Z4080,Z693,Z693⟩,Z1587,Z2380,Z3300⟩,⟨⟨Z817,Z4159,Z817,Z817⟩,Z1814,Z2626,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z896 20),Z1861,(R u20 Z2656 20)⟩,⟨⟨Z344,Z3942,Z344,Z344⟩,Z1182,(R Z2061 u120 120),(R u121 Z2934 121)⟩,⟨⟨Z547,(R Z4016 u63 63),Z547,Z547⟩,(R u85 Z1475 85),Z2259,Z3179⟩,⟨⟨Z757,(R Z4103 u42 42),Z757,Z757⟩,Z1640,Z2425,Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z985 u84 84),(R u101 (R Z1904 u69 69) 101),Z2700⟩,⟨⟨Z405,(R Z3960 u63 63),Z405,Z405⟩,(R u121 Z1274 121),Z2154,(R u57 Z2953 57)⟩,⟨⟨Z593,Z4050,Z593,Z593⟩,Z1520,(R u101 Z2307 101),Z3241⟩,⟨⟨Z781,(R Z4122 u42 42),Z781,Z781⟩,(R u101 (R u65 Z1692 65) 101),Z2464,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u37 Z1970 37),Z2799⟩,⟨⟨Z492,(R Z3980 u63 63),Z492,Z492⟩,Z1378,Z2196,(R u121 Z3027 121)⟩,⟨⟨Z645,Z4067,Z645,Z645⟩,Z1545,Z2366,(R u56 Z3278 56)⟩,⟨⟨Z804,(R Z4141 u114 114),Z804,Z804⟩,Z1771,Z2560,Z3663⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3924,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1129,(R u56 Z2017 56),(R u56 Z2884 56)⟩,⟨⟨Z516,Z3998,Z516,Z516⟩,(R u28 (R u20 Z1399 20) 28),Z2231,(R Z3100 u92 92)⟩,⟨⟨Z704,Z4084,Z704,Z704⟩,Z1592,Z2386,Z3309⟩,⟨⟨Z822,(R Z4167 u63 63),Z822,Z822⟩,Z1822,Z2636,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z931 u84 84) u114 114),Z1869,(R u56 (R u20 Z2660 20) 56)⟩,⟨⟨(R Z352 u69 69),Z3947,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u20 Z1199 20),(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z555,Z4037,Z555,Z555⟩,(R u85 Z1484 85),Z2263,Z3184⟩,⟨⟨Z767,Z4107,Z767,Z767⟩,Z1648,Z2430,Z3432⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,(R u28 (R u20 Z1003 20) 28),(R u101 Z1932 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z441 65),Z3965,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1313,Z2165,(R u121 Z2976 121)⟩,⟨⟨Z600,(R Z4054 u42 42),Z600,Z600⟩,Z1530,(R u101 Z2317 101),Z3247⟩,⟨⟨Z786,Z4126,Z786,Z786⟩,Z1712,Z2472,Z3598⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z3907 u42 42),(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u56 Z2812 56)⟩,⟨⟨Z498,Z3986,Z498,Z498⟩,Z1386,Z2214,(R u121 Z3037 121)⟩,⟨⟨Z651,(R Z4071 u114 114),Z651,Z651⟩,Z1551,Z2372,(R u56 Z3282 56)⟩,⟨⟨Z808,(R (R Z4147 u63 63) u114 114),Z808,Z808⟩,Z1785,Z2567,Z3672⟩⟩,⟨⟨⟨Z285,Z3928,Z285,Z285⟩,(R u21 Z1142 21),(R u56 Z2028 56),(R u57 Z2919 57)⟩,⟨⟨Z525,(R Z4002 u114 114),Z525,Z525⟩,(R u28 (R u20 Z1403 20) 28),Z2241,(R Z3104 u92 92)⟩,⟨⟨Z712,(R Z4088 u114 114),Z712,Z712⟩,Z1598,(R Z2408 u63 63),(R Z3315 u120 120)⟩,⟨Z826,Z1842,Z2642,Z3778⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,(R u20 Z943 20),(R u101 Z1890 101),(R u56 Z2664 56)⟩,⟨⟨Z385,Z3951,Z385,Z385⟩,Z1216,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨⟨Z559,Z4041,Z559,Z559⟩,Z1504,Z2267,Z3205⟩,⟨⟨Z772,(R Z4113 u63 63),Z772,Z772⟩,(R Z1655 u92 92),Z2434,Z3452⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),(R u101 Z1937 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z459,Z3969,Z459,Z459⟩,(R Z1335 u92 92),Z2169,Z2999⟩,⟨⟨Z613,Z4058,Z613,Z613⟩,Z1537,Z2339,Z3259⟩,⟨⟨Z790,(R Z4132 u63 63),Z790,Z790⟩,Z1749,Z2477,Z3620⟩⟩,⟨⟨⟨Z163,Z3915,Z163,Z163⟩,(R u85 Z1104 85),(R u101 Z1996 101),Z2850⟩,⟨⟨Z502,Z3990,Z502,Z502⟩,(R Z1390 u92 92),Z2219,(R u121 Z3041 121)⟩,⟨⟨(R Z669 u69 69),Z4076,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1583,Z2376,Z3293⟩,⟨⟨Z813,(R Z4153 u63 63),Z813,Z813⟩,Z1808,Z2618,Z3722⟩⟩,⟨⟨⟨Z293,(R Z3932 u114 114),Z293,Z293⟩,(R u85 Z1158 85),Z2042,(R u57 Z2924 57)⟩,⟨⟨Z532,Z4006,Z532,Z532⟩,(R u28 Z1407 28),Z2251,(R u121 Z3132 121)⟩,⟨⟨Z718,Z4093,Z718,Z718⟩,Z1605,Z2413,Z3323⟩,⟨(R u21 (R u1 Z842 1) 21),Z1847,Z2647,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z873 65) 85),Z1854,(R u56 Z2653 56)⟩,⟨⟨Z334,Z3938,Z334,Z334⟩,(R u85 Z1170 85),Z2055,(R u121 Z2931 121)⟩,⟨⟨Z544,Z4013,Z544,Z544⟩,(R u28 (R u20 Z1412 20) 28),Z2256,Z3158⟩,⟨⟨Z724,Z4100,Z724,Z724⟩,Z1634,Z2420,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,(R u101 Z1896 101),(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,⟨⟨Z402,Z3956,Z402,Z402⟩,(R u121 Z1265 121),Z2148,(R u57 Z2948 57)⟩,⟨⟨Z565,Z4047,Z565,Z565⟩,Z1516,Z2274,Z3210⟩,⟨⟨Z777,(R Z4118 u42 42),Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),Z2459,Z3512⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3899,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),Z1957,(R u56 Z2768 56)⟩,⟨⟨Z488,Z3976,Z488,Z488⟩,(R Z1340 u92 92),Z2193,(R u57 Z3014 57)⟩,⟨⟨Z621,(R Z4064 u63 63),Z621,Z621⟩,Z1542,Z2361,Z3264⟩,⟨⟨Z795,Z4138,Z795,Z795⟩,(R Z1763 u114 114),Z2488,Z3654⟩⟩,⟨⟨⟨Z182,Z3920,Z182,Z182⟩,(R u85 Z1109 85),Z2009,(R u56 Z2873 56)⟩,⟨⟨Z507,(R Z3995 u42 42),Z507,Z507⟩,(R u28 (R u20 Z1396 20) 28),Z2228,Z3090⟩,⟨⟨Z694,(R Z4081 u42 42),Z694,Z694⟩,Z1588,Z2381,Z3302⟩,⟨⟨Z819,(R Z4161 u63 63),Z819,Z819⟩,Z1815,Z2627,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z898 20),Z1863,(R u20 Z2657 20)⟩,⟨⟨Z346,Z3944,Z346,Z346⟩,(R u56 (R u20 Z1189 20) 56),(R Z2062 u120 120),(R u121 Z2935 121)⟩,⟨⟨Z548,Z4034,Z548,Z548⟩,(R u85 Z1478 85),Z2260,Z3180⟩,⟨⟨Z760,Z4104,Z760,Z760⟩,Z1641,Z2427,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 (R u20 Z991 20) 28),Z1905,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3961,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1277 121),Z2156,(R u57 Z2955 57)⟩,⟨⟨Z595,Z4051,Z595,Z595⟩,Z1521,(R u101 Z2310 101),Z3242⟩,⟨⟨Z783,(R (R Z4123 u42 42) u63 63),Z783,Z783⟩,(R u101 (R u65 Z1698 65) 101),Z2465,Z3525⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z495,Z3983,Z495,Z495⟩,Z1381,Z2201,(R u121 Z3028 121)⟩,⟨⟨Z647,(R Z4068 u42 42),Z647,Z647⟩,Z1546,Z2367,(R u56 Z3279 56)⟩,⟨⟨Z805,(R Z4143 u114 114),Z805,Z805⟩,Z1773,Z2562,Z3665⟩⟩,⟨⟨⟨Z247,Z3925,Z247,Z247⟩,(R u21 Z1130 21),(R u56 Z2019 56),(R u56 Z2885 56)⟩,⟨⟨Z519,Z3999,Z519,Z519⟩,(R u28 Z1400 28),Z2232,(R Z3101 u92 92)⟩,⟨⟨Z706,Z4085,Z706,Z706⟩,Z1595,Z2387,(R Z3311 u120 120)⟩,⟨Z823,Z1825,Z2639,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z932 u84 84) u114 114),Z1870,Z2661⟩,⟨⟨Z378,Z3948,Z378,Z378⟩,(R u56 (R u20 Z1200 20) 56),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨Z556,Z4038,Z556,Z556⟩,(R u85 Z1487 85),Z2264,Z3187⟩,⟨⟨Z768,Z4109,Z768,Z768⟩,Z1652,Z2431,Z3436⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u28 (R u20 Z1006 20) 28),(R u101 Z1933 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3966,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1319,Z2166,(R u121 Z2978 121)⟩,⟨⟨Z604,Z4055,Z604,Z604⟩,Z1532,Z2325,Z3255⟩,⟨⟨Z787,Z4128,Z787,Z787⟩,Z1724,Z2473,Z3614⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3908,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R u56 Z2813 56)⟩,⟨⟨Z499,Z3987,Z499,Z499⟩,Z1387,Z2216,(R u121 Z3038 121)⟩,⟨⟨Z657,Z4072,Z657,Z657⟩,Z1553,Z2373,Z3283⟩,⟨⟨Z809,Z4149,Z809,Z809⟩,Z1796,Z2594,Z3716⟩⟩,⟨⟨⟨Z286,(R Z3929 u42 42),Z286,Z286⟩,(R u21 Z1145 21),Z2029,(R u57 Z2920 57)⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,(R u28 Z1404 28),Z2242,Z3105⟩,⟨⟨Z713,Z4089,Z713,Z713⟩,Z1599,Z2409,(R Z3316 u120 120)⟩,⟨Z827,Z1843,Z2643,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u20 Z945 20),(R u101 Z1891 101),(R u56 (R u20 Z2665 20) 56)⟩,⟨⟨Z386,Z3952,Z386,Z386⟩,Z1222,(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨Z560,(R Z4042 u114 114),Z560,Z560⟩,Z1506,Z2268,Z3206⟩,⟨⟨Z773,(R Z4114 u42 42),Z773,Z773⟩,(R Z1657 u92 92),Z2435,Z3458⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1061 85),(R u101 Z1938 101),Z2753⟩,⟨⟨Z460,(R Z3970 u42 42),Z460,Z460⟩,(R Z1336 u92 92),Z2170,(R u57 Z3001 57)⟩,⟨⟨(R Z614 u92 92),Z4059,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1538,Z2343,Z3260⟩,⟨⟨Z791,(R Z4133 u114 114),Z791,Z791⟩,Z1751,Z2482,Z3635⟩⟩,⟨⟨⟨Z172,Z3916,Z172,Z172⟩,(R u85 Z1105 85),(R u101 Z1997 101),Z2852⟩,⟨⟨Z503,Z3991,Z503,Z503⟩,(R Z1391 u92 92),Z2220,Z3052⟩,⟨⟨(R Z670 u69 69),Z4077,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1584,Z2377,Z3294⟩,⟨⟨Z814,Z4156,Z814,Z814⟩,Z1809,Z2619,Z3752⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3933,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),Z2044,(R u57 Z2925 57)⟩,⟨⟨Z539,Z4007,Z539,Z539⟩,(R u28 (R u20 Z1408 20) 28),Z2252,(R u121 Z3137 121)⟩,⟨⟨Z719,Z4094,Z719,Z719⟩,Z1606,Z2414,Z3327⟩,⟨(R u21 (R u1 Z847 1) 21),Z1848,(R u56 Z2648 56),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z875 65) 85),Z1856,(R u56 (R u20 Z2654 20) 56)⟩,⟨⟨Z335,(R Z3939 u63 63),Z335,Z335⟩,(R u85 Z1171 85),(R Z2058 u120 120),(R u121 Z2932 121)⟩,⟨⟨Z545,Z4014,Z545,Z545⟩,(R u28 Z1413 28),Z2257,Z3167⟩,⟨⟨Z747,(R Z4101 u63 63),Z747,Z747⟩,Z1635,Z2421,Z3341⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u101 Z1898 101),(R (R (R Z2696 u84 84) u114 114) u120 120)⟩,⟨⟨Z403,Z3958,Z403,Z403⟩,(R u121 Z1268 121),Z2150,(R u57 Z2950 57)⟩,⟨⟨Z587,Z4048,Z587,Z587⟩,Z1518,(R u37 Z2278 37),Z3239⟩,⟨⟨Z778,(R Z4119 u42 42),Z778,Z778⟩,(R u37 (R u1 Z1677 1) 37),Z2460,Z3515⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),Z1958,Z2770⟩,⟨⟨Z489,Z3978,Z489,Z489⟩,Z1341,Z2194,(R u57 Z3015 57)⟩,⟨⟨Z622,Z4065,Z622,Z622⟩,Z1543,Z2362,(R u56 Z3275 56)⟩,⟨⟨Z796,Z4139,Z796,Z796⟩,Z1765,(R u57 Z2490 57),Z3656⟩⟩,⟨⟨⟨Z185,Z3921,Z185,Z185⟩,(R u85 Z1111 85),Z2011,(R u56 Z2880 56)⟩,⟨⟨Z510,(R Z3996 u42 42),Z510,Z510⟩,(R u28 Z1397 28),Z2229,Z3095⟩,⟨⟨Z697,(R Z4082 u42 42),Z697,Z697⟩,Z1589,Z2382,Z3303⟩,⟨⟨Z820,Z4165,Z820,Z820⟩,Z1817,Z2629,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z1866,(R u56 Z2658 56)⟩,⟨⟨(R Z348 u69 69),Z3945,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u56 Z1191 56),(R Z2063 u120 120),(R u121 Z2936 121)⟩,⟨⟨Z550,Z4035,Z550,Z550⟩,(R u85 Z1481 85),Z2261,Z3181⟩,⟨⟨Z761,Z4105,Z761,Z761⟩,Z1642,Z2428,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 (R u20 Z994 20) 28),(R u37 Z1911 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3962,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,Z2161,(R u121 Z2973 121)⟩,⟨⟨Z596,Z4052,Z596,Z596⟩,Z1527,(R u101 Z2311 101),Z3245⟩,⟨⟨Z784,Z4124,Z784,Z784⟩,(R u101 (R u65 Z1703 65) 101),Z2468,Z3570⟩⟩,⟨⟨⟨Z150,Z3905,Z150,Z150⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z496,Z3984,Z496,Z496⟩,Z1384,Z2203,(R u121 Z3029 121)⟩,⟨⟨Z648,Z4069,Z648,Z648⟩,Z1547,Z2368,Z3280⟩,⟨⟨Z806,(R Z4145 u114 114),Z806,Z806⟩,Z1774,Z2563,Z3668⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3926,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1133 21),(R u56 Z2023 56),(R u57 Z2915 57)⟩,⟨⟨Z521,Z4000,Z521,Z521⟩,(R u28 Z1401 28),Z2233,(R Z3102 u92 92)⟩,⟨⟨Z709,Z4086,Z709,Z709⟩,Z1596,Z2389,(R Z3312 u120 120)⟩,⟨Z824,Z1836,Z2640,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z933 u84 84) u114 114),(R u37 (R Z1888 u5 5) 37),(R u20 Z2662 20)⟩,⟨⟨Z379,Z3949,Z379,Z379⟩,(R u56 (R u20 Z1201 20) 56),(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨⟨Z557,(R Z4039 u42 42),Z557,Z557⟩,Z1496,Z2265,Z3188⟩,⟨⟨Z770,Z4111,Z770,Z770⟩,(R Z1653 u92 92),Z2432,Z3439⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u20 Z1012 20),(R u101 Z1935 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z447 65),Z3967,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1331,Z2167,(R u121 Z2979 121)⟩,⟨⟨Z606,Z4056,Z606,Z606⟩,Z1533,Z2329,Z3257⟩,⟨⟨Z788,Z4130,Z788,Z788⟩,Z1728,Z2474,Z3615⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3909,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u21 Z1085 21),(R u101 Z1988 101),(R Z2832 u63 63)⟩,⟨⟨Z500,Z3988,Z500,Z500⟩,(R Z1388 u92 92),Z2217,(R u121 Z3039 121)⟩,⟨⟨(R Z665 u69 69),Z4073,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1580,Z2374,(R u56 Z3284 56)⟩,⟨⟨Z810,Z4151,Z810,Z810⟩,Z1799,Z2615,Z3718⟩⟩,⟨⟨⟨Z287,Z3930,Z287,Z287⟩,(R u85 Z1156 85),(R u56 Z2030 56),(R u57 Z2921 57)⟩,⟨⟨Z530,Z4004,Z530,Z530⟩,(R u28 (R u20 Z1405 20) 28),Z2243,(R u57 Z3111 57)⟩,⟨⟨Z716,Z4090,Z716,Z716⟩,Z1600,Z2411,Z3321⟩,⟨Z830,Z1844,Z2644,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,Z956,(R u101 Z1892 101),(R u56 (R u20 Z2666 20) 56)⟩,⟨⟨Z397,(R Z3953 u114 114),Z397,Z397⟩,(R (R Z1230 u84 84) u120 120),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨Z561,Z4043,Z561,Z561⟩,Z1507,Z2269,Z3207⟩,⟨⟨Z774,(R Z4115 u42 42),Z774,Z774⟩,(R Z1658 u92 92),Z2456,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R u56 Z2764 56)⟩,⟨⟨Z470,Z3971,Z470,Z470⟩,(R Z1337 u92 92),Z2175,(R u57 Z3002 57)⟩,⟨⟨(R Z615 u92 92),Z4060,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1539,Z2345,Z3261⟩,⟨⟨Z792,Z4134,Z792,Z792⟩,Z1753,Z2484,Z3641⟩⟩,⟨⟨⟨Z176,(R Z3917 u63 63),Z176,Z176⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R Z2854 u120 120)⟩,⟨⟨Z504,Z3992,Z504,Z504⟩,(R Z1392 u92 92),Z2221,Z3073⟩,⟨⟨Z671,(R Z4078 u63 63),Z671,Z671⟩,Z1585,Z2378,Z3296⟩,⟨⟨Z815,Z4157,Z815,Z815⟩,Z1811,Z2623,Z3756⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3934,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),Z2046,(R u57 Z2926 57)⟩,⟨⟨Z541,Z4008,Z541,Z541⟩,(R u28 (R u20 Z1409 20) 28),Z2253,(R u121 Z3143 121)⟩,⟨⟨Z720,Z4097,Z720,Z720⟩,(R u28 Z1618 28),Z2415,Z3328⟩,⟨(R u21 (R u1 Z849 1) 21),Z1850,Z2649,Z3787⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
