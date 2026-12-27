import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2337835 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 55530236715013) (lf 140202699612375) (lf 17249050865)) (node (lf 237589) (lf 1679437) (lf 7047274597) (lf 3424585)) (node (lf 123705863938193) (lf 8855446076609906933904) (lf 62129722499121) (lf 3391869)) (node (lf 3288702993) (lf 15101272265) (lf 2105589) (lf 139652339056726))) (node (node (lf 1543577607) (lf 1026937276964839556) (lf 70925010313249) (lf 3547567)) (node (lf 5838725143) (lf 8707854109071898083468) (lf 1080992019110461640) (lf 3359063)) (node (lf 6912598055) (lf 102762974726248130400632900) (lf 958547) (lf 116557896908816)) (node (lf 1387172460931465252) (lf 68725718605909) (lf 2072701) (lf 1387172460931465252))) (node (node (lf 4899020805) (lf 127008023109831) (lf 6913040483) (lf 3375401)) (node (lf 102815008792731) (lf 13893165199) (lf 139104396091565) (lf 3424613)) (node (lf 12483674284) (lf 103366625961301253300994070) (lf 2007251) (lf 117658348077086)) (node (lf 12685107357) (lf 139103322218709) (lf 115457138711704186634616894) (lf 12685107357))) (node (node (lf 7674638256168252850316) (lf 119310502125705) (lf 61029808136231) (lf 3473717)) (node (lf 8191210140627843072142) (lf 62128917192721) (lf 13503521126143398363182) (lf 3342703)) (node (lf 1433647) (lf 5973401685) (lf 2007269) (lf 123158724870216)) (node (lf 140200551768223) (lf 69825498701911) (lf 70927023743073) (lf 140200551768223)))) (node (node (node (lf 9798992004) (lf 11953940561512800755716) (lf 122609976598687) (lf 2105569)) (node (lf 696341) (lf 6241755205) (lf 62129454227529) (lf 3162443)) (node (lf 368677) (lf 6107603027) (lf 111225898279995991730552880) (lf 3506557)) (node (lf 11879702673) (lf 6376087635) (lf 2056315) (lf 138553498501216))) (node (node (lf 10134560903) (lf 56630687899719) (lf 106390194929471083827036192) (lf 3375385)) (node (lf 86871553228934) (lf 7449747535) (lf 62129722662957) (lf 3490135)) (node (lf 11678310534) (lf 102762974726248130400518164) (lf 974931) (lf 138548129792016)) (node (lf 4228358203) (lf 68725987057741) (lf 114852675792889672658419772) (lf 4228358203))) (node (node (lf 598025) (lf 1035941177416278150) (lf 107598678076773038304280644) (lf 3506473)) (node (lf 981886983952621714) (lf 1712209) (lf 139104127393965) (lf 3359079)) (node (lf 7315267629) (lf 122610110882003) (lf 2056419) (lf 139648580960286)) (node (lf 16980091053) (lf 139103322218653) (lf 141304358985967) (lf 16980091053))) (node (node (lf 82814444134824463330082835) (lf 8560262142083443769540) (lf 108203214782563847118569510) (lf 3211583)) (node (lf 2214846481) (lf 123709085573265) (lf 132507192058031) (lf 3457393)) (node (lf 7449600047) (lf 6510288981) (lf 16443547861) (lf 139651399532616)) (node (lf 1564833) (lf 69825364451415) (lf 141304359002337) (lf 1564833)))) (node (node (node (lf 11074084997) (lf 125908377215173) (lf 8265145767599913156766) (lf 3227907)) (node (lf 85771907383428) (lf 14832771277) (lf 132506789404901) (lf 3342667)) (node (lf 6778298373) (lf 14430150867) (lf 132507192074417) (lf 3408255)) (node (lf 16174686381) (lf 14967070875) (lf 8523833435) (lf 138553766936676))) (node (node (lf 13355835527) (lf 56630687883271) (lf 123709890961569) (lf 3490073)) (node (lf 2214780937) (lf 7449731087) (lf 68726792429613) (lf 3408225)) (node (lf 1333122667527847972) (lf 8117540287063797563540) (lf 1007667) (lf 109961632350236)) (node (lf 16845856923) (lf 68725718556701) (lf 9445872513900345131228) (lf 16845856923))) (node (node (lf 86321394720901) (lf 40136939708425) (lf 130307766132933) (lf 3244331)) (node (lf 8117288054694580748428) (lf 62128917192783) (lf 1957999) (lf 3506535)) (node (lf 11879686309) (lf 9076798002144061571270) (lf 2007157) (lf 1835104)) (node (lf 69823216607263) (lf 139103053652125) (lf 9445881521099734106334) (lf 69823216607263))) (node (node (lf 14161191059) (lf 8560262142083443753096) (lf 9076870068535266394310) (lf 3178821)) (node (lf 6509830161) (lf 114912724066449) (lf 140203773452463) (lf 3359091)) (node (lf 12819226791) (lf 119311441764553) (lf 7986798679) (lf 126458065109076)) (node (lf 2105521) (lf 140202833862875) (lf 2105599) (lf 2105521)))) (node (node (node (lf 11074183301) (lf 125907840311429) (lf 53332690051153) (lf 3350935)) (node (lf 1237015) (lf 13758931085) (lf 15638257865) (lf 3424597)) (node (lf 11544076420) (lf 14430134419) (lf 9445818464107209818288) (lf 3539327)) (node (lf 483379) (lf 1810525) (lf 16980598971) (lf 139653412798566))) (node (node (lf 1122313) (lf 127007486189767) (lf 9445746397716005126304) (lf 3244321)) (node (lf 1261056275651919880) (lf 16040730831) (lf 139104396091621) (lf 3514795)) (node (lf 163831125229612) (lf 9003002018649834291348) (lf 111830139851395718072385586) (lf 125354795368476)) (node (lf 4094009373) (lf 139103053766869) (lf 9445872510601273245884) (lf 4094009373))) (node (node (lf 113810124972175) (lf 99135754527527676485877768) (lf 9003056068993060733092) (lf 3211569)) (node (lf 8117414157133615890572) (lf 53331750395921) (lf 69826572574799) (lf 3342701)) (node (lf 15906218149) (lf 9076798002144061472918) (lf 7852564565) (lf 2064508)) (node (lf 12819226783) (lf 1826911) (lf 9445881518900173848766) (lf 12819226783))) (node (node (lf 14161240211) (lf 1695949) (lf 9076870068535266164902) (lf 3227975)) (node (lf 123705863954589) (lf 132506252353737) (lf 1144045712428351662) (lf 3449251)) (node (lf 16040452239) (lf 14564384969) (lf 17114783975) (lf 125358687682646)) (node (lf 46734412161093) (lf 123710025162911) (lf 17249050865) (lf 46734412161093))))) (node (node (node (node (lf 1106053) (lf 55531042086981) (lf 122610245099679) (lf 17249050849)) (node (lf 5704491029) (lf 5436448837) (lf 62129454243913) (lf 3457353)) (node (lf 15100813469) (lf 8855446076609772716176) (lf 111225898279995991999184976) (lf 3416479)) (node (lf 7583703085) (lf 1008925627905638600) (lf 2105561) (lf 125359358771296))) (node (node (lf 4764803079) (lf 1630279) (lf 106390194929471084095537232) (lf 3383707)) (node (lf 5838659591) (lf 1695823) (lf 1941613) (lf 3408215)) (node (lf 6912532487) (lf 102762089264516544363790356) (lf 958515) (lf 117657408552976)) (node (lf 1387172460931465236) (lf 53332555767885) (lf 70926889361469) (lf 1387172460931465236))) (node (node (lf 139273) (lf 118211393151111) (lf 15504023779) (lf 3408169)) (node (lf 120407060603027) (lf 16040845519) (lf 139104127590605) (lf 3457381)) (node (lf 1417261) (lf 103367511432038939215151126) (lf 2056439) (lf 123155906297886)) (node (lf 16980091067) (lf 123709890928797) (lf 115457138711704186097745982) (lf 16980091067))) (node (node (lf 7674638256168252850312) (lf 119311039013061) (lf 108203214782563847118798918) (lf 3506485)) (node (lf 8191210140077751713934) (lf 123709085573321) (lf 13503584177088541343790) (lf 3375473)) (node (lf 3288719399) (lf 53332287348809) (lf 2007253) (lf 125357748158536)) (node (lf 1144019321196232862) (lf 53332690001951) (lf 70926889525345) (lf 1144019321196232862)))) (node (node (node (lf 4630585349) (lf 11953940565911115702276) (lf 140202699579551) (lf 3162371)) (node (lf 5704491029) (lf 7315497029) (lf 7584161893) (lf 3195211)) (node (lf 6778363941) (lf 5704933395) (lf 111225898279994892218925104) (lf 3539325)) (node (lf 16174686383) (lf 14967087323) (lf 8523849851) (lf 139653010145376))) (node (node (lf 11208302727) (lf 47833655336967) (lf 106390194929469984315408416) (lf 3408153)) (node (lf 117657878806662) (lf 6375989319) (lf 68727060930637) (lf 3539287)) (node (lf 3288653861) (lf 121510599237829) (lf 974899) (lf 139647641436176)) (node (lf 4094124059) (lf 53332555702301) (lf 114852675792889672658288700) (lf 4094124059))) (node (node (lf 110510650499207) (lf 1035945575865442438) (lf 107598678076773038304280612) (lf 3522857)) (node (lf 1286173) (lf 53331750412361) (lf 1080994217999302828) (lf 3408231)) (node (lf 4094009381) (lf 119311441748167) (lf 2056403) (lf 1638472)) (node (lf 16980091037) (lf 139103053717709) (lf 141304358953199) (lf 16980091037))) (node (node (lf 10134659219) (lf 7969930299079227113608) (lf 128108608413863) (lf 3326271)) (node (lf 6509830175) (lf 132505178595473) (lf 140203907735759) (lf 3482023)) (node (lf 11879702695) (lf 5973385289) (lf 2023543) (lf 117661971955796)) (node (lf 1548465) (lf 69825364418639) (lf 17249067261) (lf 1548465)))) (node (node (node (lf 13221568645) (lf 117111478853765) (lf 9371954918371161129118) (lf 3252619)) (node (lf 116558702747794) (lf 15906513101) (lf 15638257893) (lf 3359055)) (node (lf 6778363941) (lf 14698586323) (lf 9445818464107210014928) (lf 3441023)) (node (lf 132503030833297) (lf 14698569883) (lf 8523833403) (lf 139653278580836))) (node (node (lf 11208417415) (lf 12027664488512367419398) (lf 123709622460577) (lf 3522841)) (node (lf 2214764553) (lf 100949364644900102929432590) (lf 13429734148748914294828) (lf 3440993)) (node (lf 1333122666856742920) (lf 9003002018649834406036) (lf 811091) (lf 116558702215196)) (node (lf 1548349) (lf 123709890978005) (lf 9445872513900345131196) (lf 1548349))) (node (node (lf 95118293082253) (lf 99135754527527676485877828) (lf 9003074085041039229124) (lf 3260715)) (node (lf 8117414157133615939732) (lf 53331750395977) (lf 69826572574823) (lf 3539303)) (node (lf 15906250925) (lf 8191327264458147414166) (lf 8389566565) (lf 1867876)) (node (lf 1432179320012783646) (lf 9298167940976811344076) (lf 9445881521099734106302) (lf 1432179320012783646))) (node (node (lf 10403111059) (lf 647245) (lf 9076870068535266394278) (lf 3227973)) (node (lf 10625756950164884652048) (lf 132506252353741) (lf 131407143362735) (lf 3391859)) (node (lf 11745419407) (lf 14564384981) (lf 2089207) (lf 131955623329876)) (node (lf 2105505) (lf 123710025195679) (lf 141304358904033) (lf 2105505)))) (node (node (node (lf 13221666949) (lf 125908377182341) (lf 53332690051105) (lf 3416479)) (node (lf 2080563219) (lf 15906611405) (lf 16175145189) (lf 3473749)) (node (lf 125355869642884) (lf 14698569875) (lf 9445818464106941382832) (lf 85771570872336)) (node (lf 417811) (lf 53332555817045) (lf 17114816731) (lf 138554572243056))) (node (node (lf 73735) (lf 127008023060679) (lf 9445746397715736690848) (lf 3211559)) (node (lf 1261056276323024904) (lf 14027448463) (lf 132507057823949) (lf 3539297)) (node (lf 1433773) (lf 1761367) (lf 2023669) (lf 126454307012636)) (node (lf 8389107757) (lf 121510733455517) (lf 2089087) (lf 8389107757))) (node (node (lf 6493974569610265067656) (lf 99135754527527676485861384) (lf 9003074083391570215076) (lf 3375413)) (node (lf 105014166282391) (lf 62128917192777) (lf 69826572574767) (lf 3211631)) (node (lf 15906349229) (lf 1777753) (lf 958565) (lf 2080894)) (node (lf 17114325167) (lf 53332690034775) (lf 2105473) (lf 17114325167))) (node (node (lf 1220629) (lf 1794253) (lf 1908841) (lf 3342663)) (node (lf 10805829777) (lf 123709085524113) (lf 1974385) (lf 3187075)) (node (lf 1450033) (lf 123709622493385) (lf 17114783959) (lf 126458199326806)) (node (lf 55530505183301) (lf 140202833862863) (lf 17249050849) (lf 55530505183301))))) (node (node (node (node (lf 1204357) (lf 55531042021381) (lf 140202699612319) (lf 17248952545)) (node (lf 172037) (lf 6241787981) (lf 7584161895) (lf 3490121)) (node (lf 15100813457) (lf 1728595) (lf 111225898279995991999184944) (lf 3441021)) (node (lf 7583703057) (lf 1794139) (lf 1908953) (lf 126458870415456))) (node (node (lf 2617434119) (lf 47834058006599) (lf 106389051217826615441096736) (lf 3244301)) (node (lf 118208171532435) (lf 5436465223) (lf 68727060930661) (lf 3424599)) (node (lf 1324114368627269638) (lf 102762974726248130400632852) (lf 1007735) (lf 125353990062096)) (node (lf 1387172460260261908) (lf 68725987057749) (lf 68726792364093) (lf 1387172460260261908))) (node (node (lf 4899086345) (lf 127008023044231) (lf 15436906723) (lf 3424553)) (node (lf 120409073885339) (lf 16040714383) (lf 139104127590573) (lf 3506533)) (node (lf 3288703013) (lf 103367511405016791359471638) (lf 2023651) (lf 125354929586206)) (node (lf 139100906021021) (lf 139103322218701) (lf 115457138711701987074490430) (lf 139100906021021))) (node (node (lf 7674638256168252833928) (lf 128107132035269) (lf 108203214782563847118798886) (lf 3522869)) (node (lf 1318945) (lf 132505178595529) (lf 140203907735783) (lf 3408241)) (node (lf 4228243495) (lf 6510288983) (lf 16980549861) (lf 126457259802696)) (node (lf 1564861) (lf 69825498701903) (lf 17249067261) (lf 1564861)))) (node (node (node (lf 4630683653) (lf 117111747322053) (lf 140202699514015) (lf 3187075)) (node (lf 117108525670547) (lf 7315496973) (lf 7047258185) (lf 3244363)) (node (lf 303109) (lf 6107619411) (lf 141303419363565) (lf 3359103)) (node (lf 132503030849681) (lf 16846135515) (lf 8389615707) (lf 126459138850916))) (node (node (lf 13355786375) (lf 56629748359175) (lf 123710025212065) (lf 3424537)) (node (lf 2214780949) (lf 7449731143) (lf 68727060930605) (lf 3318163)) (node (lf 2617548809) (lf 119311307415701) (lf 1007715) (lf 86871887822876)) (node (lf 12819325083) (lf 68725987057693) (lf 114852565098911132447113276) (lf 12819325083))) (node (node (lf 110510650499205) (lf 1646665) (lf 107598678058756990325784612) (lf 3162411)) (node (lf 85837127663781805736230924) (lf 62127843434569) (lf 1135039063399170220) (lf 3424615)) (node (lf 7315365933) (lf 122610110881991) (lf 1859795) (lf 1736788)) (node (lf 139100905906333) (lf 121510330736797) (lf 140204578824415) (lf 139100905906333))) (node (node (lf 10403094675) (lf 8560262138234951729288) (lf 127008828350631) (lf 3350935)) (node (lf 2214830097) (lf 123709085556937) (lf 140203907735727) (lf 3506545)) (node (lf 11879702671) (lf 6510288969) (lf 8523800679) (lf 123159530176596)) (node (lf 1548449) (lf 69825364418591) (lf 17249067249) (lf 1548449)))) (node (node (node (lf 11074117765) (lf 125907571875973) (lf 9371950412022486253726) (lf 3293443)) (node (lf 116558232961156) (lf 14832738501) (lf 16175145191) (lf 3375445)) (node (lf 6778298373) (lf 14295916691) (lf 9445818464107210014896) (lf 3473791)) (node (lf 16174686353) (lf 16846119067) (lf 17114833147) (lf 131956831289446))) (node (node (lf 13355901063) (lf 12027736550504854511622) (lf 9445746397716005191888) (lf 3162395)) (node (lf 1261025489326342152) (lf 14027448519) (lf 13429788193594314162220) (lf 3473761)) (node (lf 1333122667527847944) (lf 9002984002601856041108) (lf 811059) (lf 117658213859356)) (node (lf 4094124061) (lf 139103322218715) (lf 9445872513900345000124) (lf 4094124061))) (node (node (lf 112710479126669) (lf 99135164195684672269221896) (lf 9003074085041039229092) (lf 3309867)) (node (lf 8117414157133615939724) (lf 62127843418185) (lf 62129856897103) (lf 3244397)) (node (lf 12684992677) (lf 9076798002144061571222) (lf 8389566549) (lf 1884262)) (node (lf 12819325087) (lf 8265136760400524181660) (lf 9445881521099733975230) (lf 12819325087))) (node (node (lf 12013723795) (lf 745549) (lf 8781695141208057757862) (lf 3342661)) (node (lf 88521357631633) (lf 123709085556881) (lf 1080995317645164718) (lf 3539315)) (node (lf 16040452263) (lf 123709622509769) (lf 2023655) (lf 138552693194836)) (node (lf 1153025970829394080) (lf 123710025162959) (lf 17249067249) (lf 1153025970829394080)))) (node (node (node (lf 13221798021) (lf 954875284611965060) (lf 53332555800657) (lf 3449251)) (node (lf 5838659603) (lf 14832738445) (lf 15638241481) (lf 3490133)) (node (lf 15302172804) (lf 981902380739747986) (lf 9445818463007429755056) (lf 1179664)) (node (lf 12483715218) (lf 68725987057755) (lf 17114816699) (lf 139654083887216))) (node (node (lf 4899020807) (lf 118210990497927) (lf 9445746396616225063072) (lf 3227943)) (node (lf 1261056276323008520) (lf 14966972615) (lf 132507057823917) (lf 3375461)) (node (lf 1532077) (lf 52232641372183) (lf 2056437) (lf 131951865233436)) (node (lf 8389107741) (lf 139103053766813) (lf 115457138711704186634747998) (lf 8389107741))) (node (node (lf 7674566190327676371080) (lf 119310502125765) (lf 9003074085041038983332) (lf 3391797)) (node (lf 7010483411371519295630) (lf 53331750363153) (lf 69826438291535) (lf 3244399)) (node (lf 15906218125) (lf 53332287348821) (lf 958549) (lf 116561655005256)) (node (lf 17114325151) (lf 69825498701915) (lf 70927023841393) (lf 17114325151))) (node (node (lf 172051) (lf 1794255) (lf 62129454243941) (lf 3375433)) (node (lf 15100813471) (lf 132505178546321) (lf 62129856946257) (lf 3219847)) (node (lf 3288719377) (lf 15101272277) (lf 16577781975) (lf 131955757547606)) (node (lf 55531042054213) (lf 123710025097375) (lf 2105597) (lf 55531042054213))))) (node (node (node (node (lf 1204359) (lf 11953868503918762827780) (lf 140202699579599) (lf 2105585)) (node (lf 5704425477) (lf 7315529805) (lf 7047274569) (lf 3539273)) (node (lf 1351717) (lf 5839167571) (lf 111225344864161882050265136) (lf 3473789)) (node (lf 11216124826914795126800) (lf 6376104027) (lf 1153056760913527000) (lf 131956428636256))) (node (node (lf 4765048839) (lf 56630151028807) (lf 106390194929471084095537184) (lf 3522835)) (node (lf 118208171532423) (lf 6376005711) (lf 62129722662989) (lf 3473751)) (node (lf 127005338427527) (lf 102762974708232082422267924) (lf 974947) (lf 126453501706256)) (node (lf 1387172460931350548) (lf 53332555767837) (lf 114852675792889672658419804) (lf 1387172460931350548))) (node (node (lf 4899086345) (lf 963883583378350214) (lf 1876069) (lf 3457321)) (node (lf 981886983818403986) (lf 8781650092566125265038) (lf 130307497500845) (lf 3539301)) (node (lf 4094042157) (lf 103367511432038939215052822) (lf 2023635) (lf 126454441230366)) (node (lf 12684992669) (lf 123709890863261) (lf 115457101795695841518534718) (lf 12684992669))) (node (node (lf 1543675923) (lf 128106595131529) (lf 108203214755541699262988326) (lf 3277117)) (node (lf 2214846493) (lf 132506252353743) (lf 132507192058063) (lf 3441009)) (node (lf 7449468967) (lf 5973401673) (lf 16980549845) (lf 131954818023496)) (node (lf 1564849) (lf 69825498701855) (lf 141304359002353) (lf 1564849)))) (node (node (node (lf 10000343173) (lf 125907840344261) (lf 9371954918371161194702) (lf 3195139)) (node (lf 117108525670533) (lf 14027432133) (lf 7584161865) (lf 3293515)) (node (lf 827429) (lf 5839151123) (lf 132507192107185) (lf 3383707)) (node (lf 11879686289) (lf 16846151899) (lf 8389615675) (lf 131956697071716))) (node (node (lf 11208351879) (lf 56630687948871) (lf 123709890961617) (lf 3473689)) (node (lf 1543675913) (lf 5302181903) (lf 68726792429645) (lf 3375457)) (node (lf 1333091880531165192) (lf 9003002018649834406084) (lf 1007699) (lf 1277980)) (node (lf 12550824091) (lf 68725718556749) (lf 141304224653533) (lf 12550824091))) (node (node (lf 9887797121270329483268) (lf 44535120453701) (lf 107598678076773038304034852) (lf 3195179)) (node (lf 88521223397525) (lf 44535523123217) (lf 1135037413527748780) (lf 3457383)) (node (lf 7315234829) (lf 119311441649815) (lf 9224480056518695862450) (lf 1753174)) (node (lf 1564735) (lf 139103053717661) (lf 140203773386943) (lf 1564735))) (node (node (lf 12013707411) (lf 8560262142083443769480) (lf 131407143297191) (lf 3547567)) (node (lf 6509830173) (lf 132505178579145) (lf 140203773452495) (lf 3539313)) (node (lf 16040468655) (lf 123709622509781) (lf 8523800663) (lf 125358553464916)) (node (lf 1450145) (lf 123710025195735) (lf 17249067233) (lf 1450145)))) (node (node (node (lf 13221601413) (lf 125908377247941) (lf 1843297) (lf 3326211)) (node (lf 116558702747780) (lf 15906480325) (lf 132506789404873) (lf 3391829)) (node (lf 125905692565637) (lf 14698602707) (lf 8892402629997261095088) (lf 3506559)) (node (lf 1466419) (lf 9224371956933029675162) (lf 16980599003) (lf 138553901154406))) (node (node (lf 13356032135) (lf 118211393167559) (lf 9445746397716005191840) (lf 3490077)) (node (lf 1261056276323024916) (lf 14966989007) (lf 13429788191944442740780) (lf 3490145)) (node (lf 1333122667527831560) (lf 9003002017000365523092) (lf 679987) (lf 123155772080156)) (node (lf 8389107771) (lf 123709890977949) (lf 9445872513899808129212) (lf 8389107771))) (node (node (lf 96217938927759) (lf 99135754527523827993837576) (lf 8707908163813707907236) (lf 3178801)) (node (lf 8117414155484147122316) (lf 62128917192781) (lf 62129856897071) (lf 3309933)) (node (lf 11611185293) (lf 9076770979996205891734) (lf 1024117) (lf 1966192)) (node (lf 17114325179) (lf 9298167940976811278492) (lf 9445881521099197104318) (lf 17114325179))) (node (node (lf 12013756563) (lf 181425459019852) (lf 9076843046387410583718) (lf 3211591)) (node (lf 10805829789) (lf 132505178579089) (lf 1144046262788145326) (lf 3252619)) (node (lf 16040583343) (lf 15101272279) (lf 2023639) (lf 139652204838996)) (node (lf 1613893) (lf 140202833862871) (lf 17249067233) (lf 1613893)))) (node (node (node (lf 1105927) (lf 1026932878649892996) (lf 53332555735073) (lf 3514795)) (node (lf 2080563207) (lf 15906480269) (lf 16175145161) (lf 3539285)) (node (lf 1368103) (lf 1744981) (lf 974965) (lf 109960827043856)) (node (lf 1387141673934684180) (lf 53332555816989) (lf 1144052860663316666) (lf 139654889193596))) (node (node (lf 73733) (lf 127007083520135) (lf 1859683) (lf 3309863)) (node (lf 10404369013426501156891) (lf 16040714439) (lf 139104396091597) (lf 3391845)) (node (lf 1532079) (lf 103367511432038939215151174) (lf 2007267) (lf 1294366)) (node (lf 11658900734477227884572) (lf 123709890928845) (lf 115457138711704186634747966) (lf 11658900734477227884572))) (node (node (lf 7674638247921714299016) (lf 119311039013063) (lf 1892455) (lf 3424565)) (node (lf 8191210140627843104910) (lf 62127843385361) (lf 69826438291503) (lf 3285391)) (node (lf 8707709976289488437388) (lf 48934106603593) (lf 2072821) (lf 117661166649416)) (node (lf 140200551866527) (lf 53332690001999) (lf 70927023841377) (lf 140200551866527))) (node (node (lf 1946329093) (lf 14631420108) (lf 57731273498697) (lf 3408201)) (node (lf 10805813393) (lf 132506252353681) (lf 70926084186161) (lf 3375485)) (node (lf 7583703087) (lf 14564368585) (lf 2023641) (lf 138552827412566)) (node (lf 46734143692805) (lf 140202833862815) (lf 141304224686305) (lf 46734143692805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e861148363067d 0x1e8e31686f90d65 0x162c2e047a5884e 0x1ea618383428f4f) (w 0x1eae2d3852f0641 0x1eb60eb81db0281 0x1ebe294852f0b81 0x1afa3d8c5f70879)) (q (w 0x14a41a046bf8e06 0x188c3508341868e 0xd941a3c0bb0c52 0x14f42db47b387c6) (w 0xd941a045b78b72 0x2240d145b987c6 0x15ec20383508f6b 0x1ee638786a08f6f))) (q (q (w 0x1c0c38047bb8cfa 0x169c3dfc6b10f7b 0x12bc1d487c1884e 0x115c29f845c8f87) (w 0x117626985be88af 0x1f162a3854b0ba1 0xccc25c801b043d 0x159c2cb85b1065e)) (q (w 0x1ee431447c78626 0xd9c05d83430f93 0x14dc1a147cb808a 0x23400447cd8a56) (w 0xcbc199801b0f9f 0xce42a083308fa3 0xce62a583328663 0x16c23e9c5670b62)))) (q (q (q (w 0x1f5e2b387d58b2a 0xc1c1afc35f0649 0x1f6e2bd83548fb3 0xd4c1aa857d0491) (w 0x1f7e387870c8fbb 0x151c1ac47e18dfe 0xfd411b835386a6 0x169c3de86e486b3)) (q (w 0x2040d147e38a06 0x16e605085b88fcb 0x1f562af85e50fa9 0x1f9e2fe86090f11) (w 0x5023f4c5430b61 0x118a0eac1d503b2 0x17ac2da47eb8882 0x1c3c34a47ed8b2a))) (q (q (w 0x1bf434547ef8d42 0x1fce38786ae8fe3 0x1fde21487f58e1a 0x1bc631186f10a71) (w 0x161a3fcc55f0b0d 0x17dc21b47fb8ac6 0x161a3fec0fd07fe 0x1e242ba84990bca)) (q (w 0x1e263c2878b0ec2 0x17523ffc6f90cbd 0x1a9a400c40b03ba 0x1a5a401c6cf0dd6) (w 0x201e35888058e06 0xcfc3f9c7f30d41 0x1ade35c86b69013 0x16f2405c6f90d31))))) (q (q (q (q (w 0x203e19f880d8a5e 0x16ca408c20d065d 0x148c0cf48138b2a 0x1c3c371419f834e) (w 0x16da40ac6c9034f 0x187c31b48178972 0x206635784288c6f 0x9dc32a86ad0d1d)) (q (w 0xac4407481b8272 0x8f400442af855e 0xc8c29083288563 0xe640d985b48647) (w 0x20762a08356901f 0x113240fc1dd01c1 0x16640a048218a6a 0xf3c2b383329047))) (q (q (w 0xeec1e6827e904b 0x9b4147826e904f 0x20ae381865c9053 0x20b61e884bf0b6d) (w 0x1a74417c6b90cc5 0xc9c419c1a51063 0x1b0c375869a906b 0x20e62268327106f)) (q (w 0xd5a41dc8070855 0x20ec194483d847a 0x20fe35c869c9077 0x16da420c55d1069) (w 0x1c3c36448438946 0x21161de827e8d93 0x1c3232ac6550271 0xa5413f41a7834e)))) (q (q (q (w 0xaf4424c38b108f 0xe5a425c43b087a 0x207a061c31b0186 0x33218dc0fd07fe) (w 0x8e43af40cd875a 0x4fc0ce481f8482 0x1ffc382484d8252 0x6f42d581a30fff)) (q (w 0x213e2ab8081075a 0x16aa3e8c8270fa1 0x16aa428c19f0ffe 0x1dfc2c58853875a) (w 0x1c142f885fd0f02 0x43c0cf865f0c3a 0x1dfa42ac55b0bb6 0x9fa42bc1bd0bfa))) (q (q (w 0xcd419883130536 0x11640ac81190032 0x21543bc821108a6 0x158c2c3808110ae) (w 0x23c19848558aea 0x9fc00483cd041a 0x215e3e88313062a 0x1dac2b188550e6a)) (q (w 0xda440f874b0476 0x11b4235803706da 0x2124199481f86b6 0x103a3eec7dd066a) (w 0x37415e83918722 0x84422c440f81c2 0x207e1b2881e9093 0x161a42ac5370345)))))) (q (q (q (q (q (w 0x1ac00448598bfa 0xccc1aa801b10b7 0xc441c6838f065e 0x1d403787dc90bb) (w 0x1f761888563109a 0x4a42f8813f0b3d 0x9dc3f886da909b 0x1be435247f189c2)) (q (w 0xcfc42fc7130d4b 0x218e37c868090c3 0x219e12c88658d66 0x16542e848698852) (w 0x21b637b861090d7 0x1332437c0010ca2 0x21c6229845902b2 0x191637386f90c89))) (q (q (w 0x9dc000886d0d19 0x1efe3df85aa8dcf 0x112a436c6f70d19 0xf8419f48738a5a) (w 0x19fa43bc56f10eb 0x94c43cc6970e06 0x21f6261845490f7 0x7160e281cd0281)) (q (w 0x185a0e6c3d11089 0x1adc21146178c32 0x1ac421346198e2e 0x1ae435448458c36) (w 0x4c608781308d53 0xc9243fc5970a9d 0x22062ae83a70116 0x1454441c16b0251)))) (q (q (q (w 0x221e0b88128910b 0x222601b853d0ba6 0xd34445c8870bb1 0x4a2444c8890b0e) (w 0x223e0b8888d806e 0x109a404c809084d 0x3c44224891900e 0x1df4391865d0bc6)) (q (w 0x155429b8307034a 0x1d5a391c089074a 0x187438285a70bc6 0x17c39183250d32) (w 0x12ec094817302d6 0x114c08384a3053e 0x2241d2855508b2 0x14ac19f874e908b))) (q (q (w 0x69408787529127 0x187c35086631126 0xc9434a869d0c46 0x18a449c0890aaa) (w 0x43c28d872301f6 0x1de4094817302d6 0xe944228893060e 0x1d4c25287568e47)) (q (w 0x97c3918410908b 0xd341c1826104ba 0x16242cd827f0b0e 0xaf444785d30a7a) (w 0x105c2ba822307b2 0x11b4237846b006e 0x10aa130c31f103e 0x984445472385b6))))) (q (q (q (q (w 0x98623780370aea 0x109a447c3070649 0x54c28947bf8f7e 0xaf444548938a36) (w 0x158c2c3837f048e 0x161a445c0370ed6 0x17642e9834d0a7a 0xdc444888a912b)) (q (w 0x158c1b985869113 0xaf40ee85d89117 0x222419d8037048e 0x225c1bf874c912f) (w 0x15d4235846f0b0e 0x14f40ee85d2912f 0x225e2ba846f112e 0x174c15e859b0821))) (q (q (w 0xcec44b88870bb2 0xdc20b85751112 0x133a444c46f08d6 0x1dca449c5131126) (w 0x97e1bf825f0a36 0x502130c2611111 0x43c3bc48898b3a 0x1924099810708aa)) (q (w 0xb6c12c86850c3e 0x1df42668049091e 0x4a409d816b0a36 0x91c3af8279056a) (w 0x47c111876b06fe 0x207c236846f006e 0x11ac2ba85870b42 0x394207873e8ed7)))) (q (q (q (w 0x16e41a084290132 0x188c30e86a10d66 0x123c12c867d0d02 0x105c11182db0092) (w 0x1d341bf874a912f 0x22663ad83e1112e 0x146c3ab489b8bc6 0x227612f8247056a)) (q (w 0x5cc0b8816b1136 0x1eca44dc0370252 0x1ae434247b38142 0x207c237889a913f) (w 0x1dac23585750b0e 0x18ce31086328ed7 0x2286385889b817a 0x15d43b5888b0e99))) (q (q (w 0x158c3a6476b88d6 0x10a23b5c2610ed6 0x8ec3a548a385c2 0xc1c0fe874f114b) (w 0x1c12453c3250646 0x169c191880b9016 0x115422c84a303ee 0x14bc19248a98aaa)) (q (w 0x187c382869d0b56 0x22ae32f86630c3a 0x2453c8a70ea5 0x22aa308c6130c22) (w 0x158445446138aaa 0x187434c83249157 0x16ac0d187050a6e 0x114a456c5550c26))))))) (q (q (q (q (q (q (w 0x21e412a48af8ac2 0x18ac05e48b18646 0x986130875a9167 0x1d3a442c0371109) (w 0x1a5431186a110ea 0x88c2958537064a 0x1de245ac3a50aaa 0x1294083845710ee)) (q (w 0x198c2d381a50946 0x187430f86a10e0a 0x1a5434c869d0c46 0x177c1d28555064a) (w 0x22bc3bc48b78b16 0x1de245cc4a3094a 0x1de6083810f1156 0x1c1430e865f034a))) (q (q (w 0x22dc18388b90b4e 0x162c2ef83a50aaa 0xc943f78874916f 0x1df243ac3070ade) (w 0x128c0fb8885116e 0x1c1434e85a70652 0x197c331861d0c3e 0x8ec45a8779034a)) (q (w 0x21d4236846f08d6 0x177c2c582230aaa 0x228230fc81f074a 0x128c0fa85a701ca) (w 0x197e0b8816b0a2a 0xc9234ec88703e9 0x1a5c0d287798a6e 0x5ec34e48858cba)))) (q (q (q (w 0x47c05e812f01ca 0x5c40b581f4825f 0x1c7c07f81290d3b 0x4bc02180490e62) (w 0x221430d862b0c86 0x6f40d98555006e 0xe942ef858b115a 0x224130861f103e)) (q (w 0x1e9405e412f8ed6 0xb6c22b878e8f4b 0x169c21581f70946 0x1a5c38086b30652) (w 0x18ac316861b0c3a 0x1554024865f017a 0x4a434e80e5074a 0x41c08788ab0ec6))) (q (q (w 0x22b40d9861f025e 0x11b4237846b006e 0x1dac04483a5103e 0x4be130858b0bbe) (w 0x145428d8293099d 0x133e164851a84c3 0x2da30fc0430175 0x7f43a5462d8132)) (q (w 0x1884325465f8ea6 0xb6c24782588c97 0x19923b5c0490d2f 0x1c142d346218c42) (w 0x181c34c88450c3a 0x1a662aa85db114e 0x4e2443c2db1161 0xe9434c486f90de))))) (q (q (q (q (w 0x207c097858b0112 0xa6c06c872e8d33 0x6400a88af10e2 0x4a409d8119003a) (w 0x16042d0860703e6 0x22b445581b3037a 0x1a642c585db0112 0x207c236846b006e)) (q (w 0x169a2c0c3a5025e 0x41c44246998946 0x19fc0fb861b08b2 0x181c3ce8697110e) (w 0x15543b480490112 0x68a442c561074a 0x17c444246138c26 0x221e2aa8612910b))) (q (q (w 0x11ac11185811109 0x4bc11d881f08da 0x7f443d8328910b 0x1e743c9848905b6) (w 0x160430385f10ed2 0x8ec40f82230112 0x221409783a50aaa 0x160632881388653)) (q (w 0x169c328c80b0649 0x155429885370f27 0x2216296844890f7 0x1e3a450c04904ad) (w 0x1a3413b478f891a 0x1ba637586e88d1b 0x146a453c86504a5 0x1c0c31548ab9106)))) (q (q (q (w 0x22de05e88b58cba 0x19fa45cc1550231 0x1afc32148bb8d7e 0x157404481a4917b) (w 0x1a0e3758682917f 0x1dc0ce48c18c5e 0x230e46080bc80ef 0x1c7a462c879064d)) (q (w 0x1a5a463c2db05c2 0x1a5e04480491186 0x1a7407081cb0e59 0x1a5c07280ef01d6) (w 0xd3c094817302e2 0x88c2fe8587069a 0x207c23580370aea 0x1e8c21546978abe))) (q (q (w 0x131422a48c3817a 0x8ec34b874a9193 0x12432f88b08d2f 0x1dc1cb83990112) (w 0xdc094813f0446 0x9fc2cb854f0b2e 0x145416484bf0972 0xd342c187571156)) (q (w 0x90411d846f0aea 0xdc094816b0abe 0x11b440f8697114a 0x11ac2ba885908d6) (w 0xd2c42c416b8abe 0x11ac2ba855f02d6 0xd2e402862a82d7 0xd36306860b0001)))))) (q (q (q (q (q (w 0x5ae194816b0eb1 0x18bc194c6eb0c8d 0x18363e483448c17 0x1c2c323c621117d) (w 0x1d6a34bc5a710f6 0x22443a887b8be2 0x2da452c3a50aaa 0x2292455c3250696)) (q (w 0x4bc3a7881f0446 0x1eca452c75902d6 0x17f445247b381d6 0x232e2ca85d29163) (w 0x232a466c30710ed 0x233e094875b02e2 0x2dc468c0a10e7d 0x72c34e80e501ee))) (q (q (w 0x4a404488810e5e 0x1a8431186290d2a 0x233c3a78307119a 0x15d401b846f103e) (w 0x5ac45288b10446 0x97c15a824682d7 0x227212fc4fb0a36 0x22762af85870676)) (q (w 0x1c740fb804504a9 0x33e06780f5066e 0x161c44e825f0ef9 0x178444b425f8abe) (w 0x226244bc75b07c2 0x1d3c44b87690bc2 0x161c1b9837f04be 0x5c43a688cb0abe)))) (q (q (q (w 0x15d4441812902e6 0x207c237846b006e 0x33c071417382d6 0x1ebc04c81cf081e) (w 0x21dc1a0873f060a 0x1a8438686810b72 0x1abc35986230c3a 0x1d2c3ab82db0852)) (q (w 0x33e20b82230e9e 0x1162071c5fd02e5 0x5ac3a641738436 0x43c246813282d7) (w 0x153c42e884c84bf 0xdcc2b180370fba 0x15d411d82410622 0x18760b580e308da))) (q (q (w 0x7dc16d848f04a5 0x9e411c88710e96 0x1a0633e84fb0446 0x1cbc25181bd0b51) (w 0xdfc1088857115e 0xdc37f8681048e 0x38c40f846d08d6 0x11b62ab816b0ac6)) (q (w 0xb04123837f0fa1 0x213c39780f7081e 0xc1429b8099039e 0x21dc1a087a70e7e) (w 0x88c350870d0b72 0x162c2dd8563082e 0x103e3a783e10ade 0xdc123837f10ad))))) (q (q (q (q (w 0xe403145b98ac6 0x142c12c871d02f6 0xb6c24480e501e2 0x8e415e874b019e) (w 0x1cbc2dc82c1056a 0x16a42d381bd0732 0x1bfc2368753108a 0x103c311867d0dc6)) (q (w 0x5ac2b1803709f6 0x162c2ab85bb0bb6 0x88c40f80e30eb2 0x33e30e874f07c2) (w 0x33c0b5c6070ead 0x103e0298060819f 0x68c236c5310b55 0x186c32e87010b73))) (q (q (w 0x187637d86348c37 0x68a067c0cf10f5 0x147e28f8631105e 0x97a311c8c10175) (w 0x4bc3ac46358092 0x1aea067c0e3019e 0x198c2dc40e39136 0x21d2097c5570e12)) (q (w 0x16e6045855d074e 0x184a32ec5f90a35 0x184e2ab81bd0116 0x1a0622588370649) (w 0x153a350c4a50b4d 0x16a20d8c1b1035e 0x1412380c4ad0376 0x5fc384c5bd034e)))) (q (q (q (w 0xe043a844db89b6 0xaf42c382470e1b 0x22542e985d90a7a 0x15d401b812902e2) (w 0x1d6c067846f08d6 0x11ae0fb833082e3 0x5c406786090f15 0x4d6322813488df)) (q (w 0x184a3e8c3110669 0x17c423746138762 0x14d4225417182e2 0x1b043eec1a508df) (w 0x1c1433786f90cca 0x8e41c146658e16 0x14b42e3481f8482 0x14cc231482f88c6))) (q (q (w 0x16f2426c345106f 0xec4192485789a6 0x16f40d3850890bb 0x110c23b48958bba) (w 0x96a44bc5750926 0xfbc1a8489990f2 0x1fbc192489b862e 0x10c38f47ef8f52)) (q (w 0x1ae4368489d8092 0x7040e38140914b 0x23061ff85d49163 0x16aa467c559064d) (w 0x15542c583b10ca2 0x229434246518bba 0x20e04186508d0b 0x95a328c2bf09ed)))))))) (q (q (q (q (q (q (q (w 0x137c40d48a59176 0x205423148d389ba 0x1eec12b48d58a0a 0x235e29684628f77) (w 0xf1446cc2ed0879 0x237640585ac91b7 0x1b12360c6f90d81 0x162c44a48df8d72)) (q (w 0x1b3e37586ce912b 0x10ea470c2e70875 0xfd421d48e387f2 0xedc21b48e585ce) (w 0x12942d448e787de 0x1b0e37586c291d3 0x16ca375c0c101a5 0x134c3b848eb8972))) (q (q (w 0xb423b48ed8ee6 0x23c62a485d291df 0x96a479c1f704b5 0xa4c21e48f585be) (w 0x185e30b800091ef 0x96a47cc3f706a5 0x110423248fb808e 0x23fe462825691fb)) (q (w 0x15c4114844108cd 0x240e44485d29203 0x1c8639081850ee5 0x20a46fc8df0c61) (w 0x1be43664083860e 0x1be61e083328d9b 0x502482c3d9086d 0x2172483c1c90386)))) (q (q (q (w 0x1fba484c55d0116 0x8a419f47ef860e 0x24161cc89049217 0x2222486c4510b61) (w 0x243e2ec85d509da 0x82413b886d0ce5 0x21b625284ab0ce7 0x16c4488c54908b5)) (q (w 0x5040ef85d49227 0x150c2ec49159112 0xdd41ac45d78bae 0x17662bb888a86b3) (w 0x21f203bc1af00ed 0x15a442441af8aca 0x21f62b288c89093 0x5ca445c35d1199))) (q (q (w 0x11fc48041738ad2 0x1e862b887a09193 0x244a3b5c36d0ed5 0x155442e48cd8aca) (w 0x21d61ae887490bb 0x20a332c55b0cc9 0x154c3e1408386c2 0xabe1f582ae8f87)) (q (w 0x20ba3c9c5550f25 0x1854000482f8ada 0x630780008c2b 0x4e2034c62700d1) (w 0x193c09c460f8c9a 0x4e632981388c4f 0x9da326c68904ed 0x1a3c13b464f8d16))))) (q (q (q (q (w 0x9de34882768ca7 0x14e2159c6930565 0x1bd429c46898de6 0xace38782b28a73) (w 0x18c2344c7030d11 0x19bc03446318d72 0x183e37d860e80d3 0x2326c6fb0c99)) (q (w 0x1bf431340018dfa 0x193e37e864e8c4f 0x19e231ec6f70c79 0x1b7c09c466f8dee) (w 0x185635686148273 0x19aa329c6ad0ca5 0xd742dc466b8cda 0x19b613d87c68b73))) (q (q (w 0x1f72157c56f055d 0x43c2274679821e 0x43c41081a0889f 0x66c0cc886e8d17) (w 0x67c0d1810d0d1f 0x20ac35f868a8d23 0x11bc0d0468b8ab6 0x1c2c38286210d82)) (q (w 0x43c24584a50b52 0x154c474446f8aae 0x132c0ad85b48d27 0xcc414b854b0d5b) (w 0xf043e985670666 0xc3c11586108d73 0x16c236fc3430682 0xcbc14b86ad8d5a)))) (q (q (q (w 0xf042b387d70b2a 0x1bd6322850a8de7 0x61402182e1026e 0x1984361844a8def) (w 0x68437ec52d0df7 0x43c2ad848b08de 0xf3c2db4703894a 0xbc617880648e1f)) (q (w 0x11be23785310e05 0x81a381c36d0e45 0x14b42d347238ce2 0x154c35f87bd0896) (w 0xc2c18486e68f8f 0x208616d825a8fbb 0xd2e05e834b0645 0x16dc2da81531045))) (q (q (w 0x22b429888869047 0x484091886e910f 0x22b62ca85d490df 0x23a60c781890281) (w 0x240616882d704ed 0x2f2489c54b06ad 0x18cc377407f80fe 0x2466474871c922f)) (q (w 0x246e38e80ff0e5d 0x12de32986d7096d 0x1cfa48ec57b1159 0x247248fc75b03ba) (w 0x24862f5840b03ba 0x1eda491c29b0b69 0xf2c4084925846e 0x1440268064924f)))))) (q (q (q (q (q (w 0x24a60ee81f4809b 0x24ae22084d308c5 0x10aa496c0490175 0x29c41e492f874a) (w 0x24c62c785aa907b 0x24a2499c5eb1025 0x17d4494493581ee 0x61c30786569253)) (q (w 0x81c30b86748c1f 0x3ec494400d801a 0xa0c44285a68caf 0x139428d4283895e) (w 0x24de26081d4910b 0x96249cc43f0895 0x51c2d4493b8092 0xb2c12c493d8962))) (q (q (w 0x12c4439893c927f 0x2f430581368963 0x250604c835290e7 0x26411183d906a5) (w 0x1d5c0ca871c9287 0x1b7636e84e0928b 0x1ca638d83cf0e51 0x3dc487819103e9)) (q (w 0x12ca4a3c5f503ba 0x1472329c6530dae 0x96a36bc1f5126e 0x219c215493790ca) (w 0x2526091846690cf 0x170e2e285250b85 0x1eb448745c58fbe 0x14b42d6494b8bea)))) (q (q (q (w 0x5240a281470896 0x25363de86bf0aa6 0x6440c587ad1205 0x22f409949038bea) (w 0x65407d81f4917b 0xbf407d86d6929f 0x112a36bc601032a 0x13442de49518292)) (q (w 0x11c40ba814092a7 0x13042a4859908ee 0x87a4aac5b70b6a 0x255e1998335052a) (w 0xbac1eb80f500b9 0x2f207ac27d00b2 0x162c3df42eb91be 0x25661f385df07af))) (q (q (w 0x211e19988470669 0x1a324adc1e1121d 0x1aba4aec3e507ba 0xdcc19945c58b8a) (w 0x17b42ec495f8622 0x1e3e247878e92c3 0x109a305c60b0175 0x62c0a049638732)) (q (w 0x1e8c21449658322 0x1d624b4c0bd12cf 0x24dc211496b874a 0x25b611b827e926f) (w 0xd422c6c58d0b4d 0x9ba4b7c2370812 0x88413649718096 0x5d409449739052))))) (q (q (q (q (w 0x9a2094c47708e2 0x9a24bac26f0026 0x201c19249778442 0x5dc27a4979884e) (w 0x247648e886b12f7 0x1412491c9231265 0x1ba422588fd0256 0x25fe18c800892fb)) (q (w 0x260621387f50b79 0x1f5a4c1c58b0b79 0x1824c2c4bf0796 0x174a030c18d00ae) (w 0x161a0c6c4ed03c2 0x13da4c3c5730bda 0x12bc22449898572 0xd42257c55303f6))) (q (q (w 0xa5c10f498b8446 0x8ce0138232931b 0xaa615482a508c5 0xd42271c6db09c5) (w 0x5c423946db8802 0x15cc2dd847102e3 0x264615f8248931f 0x46a4c9c16f03e9)) (q (w 0xb74214411b8422 0xb8c21d499581e2 0x1f8a4ccc3fd132f 0x266e2ee84d30b16) (w 0x134c2ee858b0e11 0xaf412547098ada 0x26762b183348497 0xcc24cfc5ff0b61)))) (q (q (q (w 0x12e42d849a18782 0x269622886ac9347 0x269e2bc84e51205 0xd0a477c02b11dd) (w 0x232a3f9c4270fe6 0xb8428549a98bd6 0xd5415e82489357 0x13541138462935b)) (q (w 0x26c626985c2935f 0x82208dc2130235 0x11ca4d9c34d0ce2 0x1152067c471019e) (w 0x110c45749b58886 0x15bc3d349b78926 0x26ee18883569373 0xcc24dec5710f51))) (q (q (w 0x1fb208dc37f0236 0x33a4dfc1cb079e 0x27062ba84930886 0x270e04e80a30c2d) (w 0x271634682770dbe 0x136411282af0565 0x118a157c7df0f72 0x13661a082b39006)) (q (w 0x140a401c56d10ad 0x134c40181a7834e 0x271e188832e90af 0x22b24e4c56f0fdd) (w 0x7f441c49cb8ae6 0x273e2f885d4939b 0xdec4e8c211065d 0x1ee4364884c93a7))))))) (q (q (q (q (q (q (w 0x275633e8258909b 0x14724ebc3c10b6d 0x11f422549d985f2 0xc343f949db8882) (w 0x10ea3f9c39d07b6 0x277e1ba89dd85f2 0xe1e1c383890649 0xcca4f0c609086d)) (q (w 0x158c4f1c32f0036 0x279e077842a93cb 0x2da4f4c633016d 0x20c40d149eb8102) (w 0x27be27685d693db 0x27c62eb817901c1 0x27ce17c83750869 0x27d604782130661))) (q (q (w 0x27de27583fb0bad 0x16da4fcc1590231 0x72c2da49fb8396 0x27fe108833493fb) (w 0x175a500c3ff0bad 0x25da275c4eb081a 0x7242d9497792ea 0x280e26285650b2a)) (q (w 0x10ea502c5670df1 0x18843634a0785d2 0xd5415e83569413 0x15dc1b983549417) (w 0x283e07280d8941b 0x161a4e5c5e51395 0x284e24c8a118aea 0x1be250ac643026d)))) (q (q (q (w 0xcd237cc55f06fa 0x283250bc333052a 0x17c42c34a19880e 0x15d424a85869437) (w 0x287e2498a10943b 0xd61a8803506a9 0xd4a510c2970995 0xd2511c0a70486)) (q (w 0x28962bb831106e6 0x11c409382c309ed 0xc5c13f4a2788ee 0x20a41ab8353056e) (w 0xcc2bb837904de 0x18142c3402b8056 0x1152414c57706ee 0xcc1ab4a298972))) (q (q (w 0x131c08c403388ee 0x158447789729457 0x8fc2c3853f0ac6 0x23be2ba80030932) (w 0x161a07cc0f9086d 0x1f4c4d0854708a2 0x17444bd85d492e7 0x27fa4bdc5730ba3)) (q (w 0x159c49349a18ad2 0x27fe1888371124f 0x268a516c0eb084d 0x152c01a49a38aca) (w 0x23dc2db4a2f8a86 0x28c618a833291ef 0x2682519c15d0999 0x15944754a35862a))))) (q (q (q (q (w 0x26fe2b389be946f 0xcbc51cc54b0b61 0x28ee2b3828f0526 0x16d251ec3170069) (w 0xac23b4a3f83da 0x126411d85770252 0x1762520c4430057 0x1540324a438c0e)) (q (w 0x291e1088268948b 0x271a524c3e3084d 0xc5c1aa49c78422 0x11644fc84529497) (w 0x9c2526c54d13f3 0x17fc40b4a4f85f2 0xf042b3832e94a3 0x295613d841294a7))) (q (q (w 0x88252bc63d0249 0x29661348975052e 0xd4c1aa824512fd 0x8bc445497f8afa) (w 0x1fee1be87fa9117 0x462451c5e11145 0x22bc0aa8a5b803a 0x205c2d8854908aa)) (q (w 0x1c0a52ec5f90972 0x120c4d74a5f8bc2 0x72c30085b6935f 0x298e176827e94c3) (w 0x39c4f54a6585c6 0x1a3e34781a293d7 0x1b6a4e3c569138d 0x214a36dc57b062e)))) (q (q (q (w 0x16ca429c58b037a 0x299e29f85490396 0x13d2534c3bf1021 0x1eca535c179058a) (w 0x219a536c0490452 0x1294225486785b6 0x2036406834294df 0x2682538c0430179)) (q (w 0x232a539c31106e2 0x87253ac4e50af2 0xf644014a77852e 0x162c1f085bc94f3) (w 0x223e1d2888e94f7 0x292253ec0ed0179 0x15cc50d4a4981d6 0x263a50dc56306fe))) (q (q (w 0xe042c34a7f89ca 0x210e0d988429503 0x57614f815d0995 0x26da265c3c90b69) (w 0x1ec2354a838656 0x2a16276890688d7 0x10f2543c2b70879 0x29fa544c2f906f6)) (q (w 0xe944434a7f892a 0x147415c84f89517 0x7410e4a8d8a2a 0x23de1e288f6951f) (w 0x28ca416c1cb1059 0x157c4994a33853e 0x257e2b1895e9523 0x280a506c3111419)))))) (q (q (q (q (q (w 0x179c53a4a038bd6 0x271e1b889c694eb 0x195a416c6011059 0x15d40674657832a) (w 0x28661888a18819f 0x28ea4e9c56913a5 0x15cc4e74a3b8522 0x19b61dc866c939f)) (q (w 0x113a495c47d1255 0x154c49e444f8ab6 0x248e2ca8922927b 0x214a4cac36d1329) (w 0x177c53d48538aae 0x1bce2f486f294f7 0x213248ec57b1239 0x158452e484d8ae2))) (q (q (w 0x19e62ad867894bb 0x12c2141c5530505 0x9e407a4145828a 0xabe1f582ae81eb) (w 0xc02258c56f1019 0x25a180c30304f2 0x11e2049c093000a 0x24aa04bc4750a8a)) (q (w 0x179449143038ada 0x11e62ef885288eb 0x2972406c56f14f5 0xa1414148538936) (w 0x5162a981448507 0x352142c2cd055d 0x9da157c2950532 0x1132495c39b0746)))) (q (q (q (w 0x2976220810f0ab6 0x29ee0db81bb0c1d 0x2a4e2db815d01b1 0x4ca08ac1150349) (w 0x21aa54ac1230076 0x64c28e4a978bd2 0x20c40cf41938982 0x16cc1cc81b3064a)) (q (w 0xa5c2db48318b62 0x2a6e17d843c9533 0x115454ec295151d 0xc3c04e8344953f) (w 0x2a862b8822906ce 0x156c0d28a090899 0x2dc3e487a89547 0x16ac405885c8f93))) (q (q (w 0x202e2aa85310a6e 0x110442ec22908c5 0x2ec033800c954b 0x2741a14067817a) (w 0x2aa6081843c954f 0x274555c22f0dcd 0xd124dec9bd067e 0x1122556c5710452)) (q (w 0x14cc29081fb094e 0xf9c1f18780894f 0x1d041f087488f03 0x17242a747418f02) (w 0x2a1c21b45c98b96 0x1e062f2886a8b97 0x19e2460c1dd1181 0x2abe3108a878d7e))))) (q (q (q (q (w 0x2ac6014802d06a5 0x2ace2be823b1135 0x2ad62c883e90b79 0x9fa3dac1990f69) (w 0x1fe2174c2f505d2 0x1d523fcc5770bf2 0xe2c2094ab78aea 0x119a209c357057a)) (q (w 0x15cc3c04ab9845a 0xf6c1cd89788f03 0x273622089cc9577 0x1e662b985750f31) (w 0x2a6255ec0ff03e9 0x43c0d24a99852a 0x2a1654289a8957f 0x2b0604480810e65))) (q (q (w 0x31a452c8a50891 0x1ea2063c0790726 0x54c0fa4ac386c2 0xf6c346415b82b6) (w 0x7e43734ac587be 0xcc4007826a958f 0x2841a142138426 0x4da564c56f07da)) (q (w 0x43c09b46458c8a 0x11762c5845c9597 0x2b364578a5b08a9 0x2e2567c0890171) (w 0x12b440d4ad18c66 0x17c42b985d295a7 0x23ce02488f295ab 0x1a2256bca5b08a5)))) (q (q (q (w 0x15e44d44689861e 0x6c03680089353 0x159c18889e295b3 0x66c4374adb8782) (w 0x18444ae4add8332 0x2b86024813695bf 0x26f2571c4d71035 0x14c43234ae5840a)) (q (w 0xda421389810d76 0x18fe30a863e95cf 0x25f2574c107033d 0x1c1438386c90d82) (w 0x21724bec4410dfe 0x1a9436687a10a66 0x15b41f0880d0e26 0x2bb60c2889495d7))) (q (q (w 0xd8c577c3e10845 0x21844014af185b6 0x1b3442e48618ada 0x200c43087130a66) (w 0x2bce11484d30ada 0x2bd6087855b0341 0x29ba018c0310491 0x29be2ab8441021e)) (q (w 0x68257bc0190231 0x29ec3078af98332 0xf9426e85bc94f7 0x2bee437846689bb) (w 0x1ed257ec04904b5 0xe7448047b58352 0x16a257fc4270852 0x206a2c7c58f036e))))))))) (q (q (q (q (q (q (q (q (w 0x200a580c39d05a2 0x5242814b038b16 0x14b423241498a12 0x1192582c4d31006) (w 0x872583c16502d2 0xb6c2114b098026 0xec05180b89617 0x2c3e2f488ac961b)) (q (w 0x4cc09b81630249 0x2c460218136824b 0x4ca495c9c31255 0x16242de4b13804e) (w 0x3dc0818742962b 0x2c12886728e87 0xe1c1a280b90556 0xc9419382891586))) (q (q (w 0x4e43334251860e 0x71c4874139837e 0x19ac0e941bf928e 0x4ae09588fc8557) (w 0x16021c3ca570b01 0x51c0cf417d82fa 0x164413b46678212 0x67c0a684b48cd7)) (q (w 0x1cba0a6c10f0cf2 0x5fc2c044b58396 0xe8434646738306 0x6040be4947875e) (w 0x6060db8af882fb 0xc9419382891365 0x295e29885a69367 0x17fc0d98ae91199)))) (q (q (q (w 0x2c4a528c4b914a2 0x8409940238046 0x860118345004a 0x67a011c86f08c9) (w 0x114a012c1090372 0x12442294ac38a92 0x2be6262811895d3 0x1c6a574c44315d1)) (q (w 0x1cb238dc0fb01ee 0x1d0e3a1873701fa 0x112a4f7c1e113dd 0x29ac0704b138882) (w 0x5042bc81df0bae 0x7844f841df922a 0x2844f541df83be 0x15e607e873e83c3))) (q (q (w 0x22b446582c30821 0x2c5e0aa85b693e3 0x1d4a284c4d70a11 0x15e43a84ae595ca) (w 0x2c660e780e08af3 0x1a061cc84a30d01 0xcfa563c1ff158d 0x13e23ddc2290f76)) (q (w 0x25940fa42e585ca 0xec40de88dc9637 0x17ec26548dd9212 0x2c7627484728997) (w 0x275217fc2ff0879 0x235a4eac285044a 0x13140a048d789a6 0x2b4656886aa963f))))) (q (q (q (q (w 0x116422a801b14ed 0x2b4e2558ad294ef 0x2c861db83c704fd 0x161a591c1dd139d) (w 0x21c2592c5730bde 0x1a0c12c4b27843a 0x256e4ad89149653 0x982595c38b07a9)) (q (w 0x71e45881c709da 0x9da130c223067d 0x8ac3734b2d9386 0x18c441f8250965f) (w 0x94632d86630f72 0x206a598c8b5016d 0xaca599c3af0742 0xb8421542b38a5a))) (q (q (w 0x3bc44842e181e2 0x872448c881074e 0x201c2114b3585e6 0xbcc21e4807864a) (w 0x27761c089dc966f 0x3e259cc5710ea9 0x8c455540f987fe 0x2aae462882087ff)) (q (w 0x95c16a80411659 0xc9c34d868304a6 0x94e04e8307158e 0xc9c19282051255) (w 0x2b0c2d84257860e 0x24ae2b284c3041e 0x4e60d4814b0271 0x52e1d380ef1155)))) (q (q (q (w 0x8a443082b3067d 0x29420d4c56f09a6 0xc940fb865f0732 0x15744158805064e) (w 0x213431480b68567 0x9fa426c0a30462 0x9fa528c3b5078a 0x33a561c405081a)) (q (w 0x7f441a495392a6 0xc9241ac55d021e 0x1ee441f8343120a 0x2416183865b0cc6) (w 0x20ce08788330649 0x2cb6331883f1101 0x2cee15e82b50871 0x27362ae810f1399))) (q (q (w 0x2cf63aa84930ea5 0x1d5a47dc2dd11f5 0x150c25a875311d6 0x126c3ab48eb8abe) (w 0x12d42654b3f8ea6 0x157c2a187510e5e 0x1d2c24e87528997 0x2d0e50187ac9683)) (q (w 0x22b2288c5111205 0x2d162ca85d30586 0x5f2210c4211391 0x49409b81990c7a) (w 0x18bc4158329117e 0x1f2405e80a30c56 0x5f604480f10086 0xe6405080eb1155)))))) (q (q (q (q (q (w 0x166436b85b50e7e 0x19742748141120e 0x1c744a282fd0326 0x2243a9810f02fa) (w 0x17f42af83070aba 0x126422f83e10ade 0x64e078861e82fb 0x187e05080eb0f91)) (q (w 0x98c52d81910a39 0x98e22188af08aa 0x12642fe855f0972 0x5f63ab817d168f) (w 0xe6438b8b150b69 0x15bc3d489c90d52 0x19e42808422962b 0x188436186b1026e))) (q (q (w 0x1a7c34d88050c96 0x178457383250162 0x2c608780890aba 0x16f438c8aaf0e21) (w 0x16d42db85890946 0xc1c58a80b10732 0x15742f083e10ade 0x1a042da40b18112)) (q (w 0x33c2a4843f14ce 0xc1c08780b109a2 0x2242ae85fd0abe 0x289c0178b188d03) (w 0x1f7c44b81290b86 0xc9443a86950446 0x110c1f085bb060e 0x502017c9c109a2)))) (q (q (q (w 0x166426281d51326 0xbc1cc85b50b6e 0x27042688b150132 0x1cbc39f86810ea6) (w 0x224448861f096a 0xf842b783070aba 0x178427d85fd0abe 0x12642af858702fa)) (q (w 0x17840be45c38bfa 0x1a0607b872e82fb 0x5f430f88910e7e 0x12642c385c30112) (w 0x15bc2fe855f060e 0x17843ab417d87c2 0x1d5c0248aaa8b87 0x1574044874b0cbe))) (q (q (w 0x161c2498495060e 0xcec18f817d0706 0x5f620b85fd0abe 0xf842b784210f91) (w 0x532210c0890aba 0x53243ac82b0d7e 0x1a7c34d86210d86 0x21d4351888b04ae)) (q (w 0x80c10289c30db2 0xc1c220810f1072 0x10842f080890aba 0x95e0788a70829b) (w 0xe0c210c2fd0a39 0x251459f86d98b0e 0x1a7c31982570e3a 0x12e44298399064a))))) (q (q (q (q (w 0x17842e1814d0ea6 0x1684183833b063e 0x157420b85fd0abe 0x2b9419348758112) (w 0x28c40287b910a6 0x18ac31483990746 0x95c55d89790f92 0xc1c36b871d01e2)) (q (w 0x95a445c61f0e7e 0x264e07888a30f46 0x4842c982ab1201 0x200c4d88ab50846) (w 0x1b243ef86b1160a 0xc1c1928695100a 0xaae26983e10ade 0x131448c81d503e9))) (q (q (w 0xe642da85b70b32 0x2c43a989930556 0x3dc25a855d09a6 0x1cfc18388910e5e) (w 0x15bc1f080890c3e 0x161c44583828163 0x17f42af833b063e 0x27343a542ab882e)) (q (w 0x1d5c155849f167e 0x21d444884b50162 0xf842b783070eaa 0x17f40be80890aba) (w 0x14d441c417d8abe 0x1d2c08782ab906a 0x157418387530cbe 0xf1454745938112)))) (q (q (q (w 0x12e442989b708aa 0xe0c2c984430cbf 0x157c19d831f0e1a 0x157c24a8587092a) (w 0x1c342c948358bfa 0x1ea656887a890eb 0x4cc111811f112d 0x19843dc8329067e)) (q (w 0x18f433949198cb6 0x141a31ec125026e 0x11c4251867309a2 0x88c12785b70c22) (w 0xc9c19f839903fe 0x20143dc86ef0fb2 0x18f432186410c96 0x22fc0cf81990366))) (q (q (w 0x117c2ae83071232 0x1ea404e80a30886 0x982283c0890092 0xc34a81290f72) (w 0x6bc0fb821d064e 0x1d5c283810708b2 0x110c3a883810e96 0x15bc183831f10ea)) (q (w 0x161c41a80890aba 0x26220d7c5fd0abe 0x10e444b847102ea 0x1f641a283990446) (w 0x18ac31488050f72 0x15bc2dd83070172 0x98622180890aba 0x984051833d04a5))))))) (q (q (q (q (q (q (w 0x1d2c3ab85790092 0xfa443a870d0706 0x6bc1ec83ed07d6 0x157c19d831f0b0e) (w 0x20d4044855d0bfa 0x12642498592835f 0x126454041af835e 0x43c0fe82aa84a7)) (q (w 0xbec38e42618aba 0xe4021822304d6 0x9fa155c7a909b2 0xbec21d833d87e6) (w 0xbee4cc80430e3a 0x4dc45f81990ce5 0x9fa21cc64b0c42 0x10e435589bd070a))) (q (q (w 0x1cfc46d899905f6 0x27405086110af2 0x80c10282ab0146 0x1104269883903ee) (w 0x1d545a08757021e 0x15742b785fd060e 0x1d441c0824d0112 0xed413f4203893e)) (q (w 0x1cfc46d84371332 0xf641f682ab8af2 0x157c1c085870406 0x80e0d787510bfa) (w 0x116217dc2610e95 0x134c083885d087e 0x1b3c30887570872 0x7fc051809d0566)))) (q (q (q (w 0x1aac35186a703ee 0xc1c19f87bb0f52 0x12411480890ade 0x2b4455642b38e96) (w 0x20bc3da886e870b 0x1c5c269810908d2 0x2cfc31084390d9e 0xacc35586a70d52)) (q (w 0x1d4c2b7855f067e 0x8a447f81ff0c22 0xe1404e80a30aba 0xc1c044874b0092) (w 0x10e61f48ac68567 0x23fc15984d987d6 0x1241c280a3013a 0x1d54159c74b0452))) (q (q (w 0xc1c3a8820305f6 0x6be0d780890aba 0x6ba101c69d1639 0x222c3ab417d82fa) (w 0xc1c44880b1096a 0x2242ae83e10ade 0x157c2fe85750eaa 0x72452d41af82fa)) (q (w 0xe1651b88af08aa 0x5343a985078972 0x150c2d081af0b86 0x17f42ba87550a8a) (w 0x2c20a6c17d0abe 0x532058c7570b86 0x15d43aa80b1093e 0x5362af85fd02fa))))) (q (q (q (q (w 0xbec11485b911d5 0x2c427d814d0e96 0x157c18380890eaa 0x2c60be85750bfa) (w 0x20fc0cf880f0649 0x112c36386c50c42 0x43c22088310946 0x157418387550ea6)) (q (w 0x266439f414d8112 0xcf415541af8af2 0x1f220d7c73f035e 0x2841f682ab81ce) (w 0x236c0d742fb8ade 0x157418382b2835f 0xe040d742b38112 0x1d5417d82b30af2))) (q (q (w 0x1d440a684470996 0x15d42a185fd0abe 0x2c604480b102fa 0x19e20a6c0e50875) (w 0x1a7c34d86210d86 0x6be25a87ec82fb 0x5f444083250732 0x165408788310946)) (q (w 0xace2ae875b0ea6 0xaca17dc3e30c3d 0x2c42fe855f060e 0xe2c13f42b38112) (w 0xcf62af85b508ea 0x9434845938b2a 0x28c34f8621004b 0x241c0a5888102c2)))) (q (q (q (w 0x2d142c981b3096a 0x1d6c50187ad115a 0x2242ae85fd060e 0xace05882b30297) (w 0xacc2c9c5730eb5 0x5f43a942b38162 0x1fb42518399064a 0x2242ae83071026)) (q (w 0x2841c089048b73 0x1cfc0cf874b1672 0x2304087826109e2 0x1d443a985d3120e) (w 0x17f418381ed03ca 0x6cc2ca80890aba 0x17f42af875b0b72 0xed45a2827e84c3))) (q (q (w 0x11d43f687510f5a 0xaaa2dcc5fd0abe 0x13c439f8b390142 0x22b448388c107b2) (w 0x7943a884b50ba6 0x280c2dc85950bfa 0x2c404482610eb6 0x2c605885930566)) (q (w 0x68c0d5861d017d 0x8240cd80690ce2 0xec40283271366 0x1aac3518049007e) (w 0x1ea412883a30736 0x157418389c90686 0x2242b782fb07c2 0x67c421867880d3)))))) (q (q (q (q (q (w 0x6ae24e8a80817f 0x25520f2c57110b9 0xc9443b82230732 0x18ac31488050f72) (w 0xc1c36b871d04ae 0x8262b782fb0e7e 0x6cc25a8b2d033d 0x43c24587570412)) (q (w 0xe0c18387550ea6 0x105c19d831f0b0e 0x2c423d855f0bfa 0x502104c0890aba) (w 0x1664262827f09e6 0x16d42db892b0b2e 0x1a404c802f0732 0x264c448871b096a))) (q (q (w 0x27045a387570b86 0x824223873f0eaa 0xc7c2c38383060e 0x15741f084170676) (w 0x157c2fe808905f6 0xbe2b780b108f6 0x95c38e89450db1 0xe64192869f0c66)) (q (w 0x1d4c3ab84b910a6 0x2240178481090a 0xc1c19d831f0aba 0x11ec2af85fd082e) (w 0x13043d6402f8162 0x20c43ab8a7500d3 0x1d4c2ca810f0916 0xc1c0a5875b0eaa)))) (q (q (q (w 0x157c01780890aba 0x1d4a104c0b10bfa 0xbc0a582090902 0xe043a5402f8162) (w 0x826246814b8ea2 0x1d2c247865f0ead 0x1d543a983810886 0x11ec2af831f0ea2)) (q (w 0xbc2fe85870412 0x826058847b0abe 0x161c10484870295 0x11ec2af802f0bfa) (w 0x120455b802f8162 0x141c3ab42098162 0x15142a1855f0ea6 0x2adc23d84850bfa))) (q (q (w 0xbe01780b10412 0x15942298af908b1 0x29d403485148163 0x28a2034c9a709ca) (w 0x13c44d442098aca 0x986358842284a3 0xaae36487df1609 0x942159c0070251)) (q (w 0x94648381c90f5a 0x15e217dc1d51635 0x22d40cf439b8142 0x141e1de85b48747) (w 0x166406784e90281 0x5022c9c4c10a92 0x120458945b98982 0x147230ec6c30ba7))))) (q (q (q (q (w 0x126c131461f82a2 0x110c4db8a11153e 0x15141c242638936 0x17e425c85650a86) (w 0x187c22a43858936 0x54422a461f959a 0x1f7c2de4151959a 0x66c0cc8afa8cbf)) (q (w 0x1a7608f80968cf3 0x22bc22a8a99151d 0x17e42af8a370a92 0x26d2367c49b0972) (w 0x16244a946d78922 0x1b9428246d98a92 0x1c3627a88ca8ddf 0x82129c57504a5))) (q (q (w 0x2c7a38dc6430d46 0xf442d847a98b32 0xec05d47b58986 0x203e14986ac8f77) (w 0x7142da87a90b6d 0x1c365a2870c8f53 0x16c2409c5711215 0x874058480f901e)) (q (w 0x131458b887c905f 0x20d626a8ae29063 0xc72421c1090341 0x11d203cc0790726) (w 0xdd4559431d8abe 0x11d61b78ada8727 0x297242ec561143d 0x122425348758902)))) (q (q (q (w 0x129e2fb88c08913 0x6aa43ec5dd1605 0x18144ee41ab8ac2 0x1ed62b287b49103) (w 0x452445c3651491 0x15c455241158ab6 0x11762b6845c9123 0x1c0244bc5e115e1)) (q (w 0x11f453747018aae 0x13762b684dc9183 0x1a2350c5530d41 0x12542c940698bea) (w 0x1ea62b287a88b27 0x2372405c3b11015 0x15b415548dd8aae 0x1f261b087c88557))) (q (q (w 0x6fa41cc5591071 0x120c57941bf83ba 0x6a624181a891d7 0x25f247fc2cd13a9) (w 0x17d40e34905890a 0x242e1b389c4838f 0x1172448c47f1121 0x17d40df445d8bba)) (q (w 0x71e0e581c6837f 0x24662af85fb04a5 0x9a2467c1fd119d 0x121c3ca492b8446) (w 0x16642dc4795891e 0x7142dcc5b50b6e 0x187630e8660838b 0x692017c361005d)))))))) (q (q (q (q (q (q (q (w 0x13bc4c74953821a 0x28724aac4430926 0x554566497d8bf2 0x16d24c7c4430dae) (w 0x9fa4c9c5490a7e 0xdfc2c349a987e2 0x20ac35f80be9363 0x2cc40d240bf821e)) (q (w 0x2a1a4d9c19b013a 0x122c37789b59056 0x26f648c876c8ddf 0x1ab24e2c5fb0ff5) (w 0x6408d49cd8b2e 0x22bc05881590b5e 0x2c610888491362 0x12e44298a830705))) (q (q (w 0x1fec131411b92fa 0x17e425c88530236 0x209208dc4930aea 0x26c2131c08d062a) (w 0x157c24c874d0bfa 0x258a2d7c575005e 0x18cc1f080bf0d76 0x12343ad80bd0c56)) (q (w 0x1d5c3a580690092 0x258e1b285fd0ea6 0xf3c0e289930405 0x17f43ab872f096a) (w 0x15d44b180e501de 0x716017855f0e9a 0x1aec101c3990e05 0x18ac381c633017e)))) (q (q (q (w 0x1d2c2458049017a 0x258e1b285fd0ea6 0x49404e82010c7d 0x19fc58680b91042) (w 0x1241b2862b0c86 0x264e1e780bf0c7f 0x1d2c397810f0916 0x258c07785fd0ea6)) (q (w 0xbc3a6845f038a 0x18fc38180bc838b 0x1d4c3a5810f0092 0x264a31fc3650bfa) (w 0x1d4c3a5872f021e 0x18fc07785fd0e9a 0x125423d802f0eae 0x71622f85af038a))) (q (q (w 0x157c24c89b11379 0x1fec3a845af8aea 0x16843f385750e9a 0x1c0e05f88b28c7f) (w 0x1d2c1e083670092 0xbc3a9874d0ea2 0x28ec4e6827e9167 0xdf41e0843d0b96)) (q (w 0x22cc072874d0ea2 0x125401785a10fce 0x1f9c2d7863f08f6 0xbc2af85a1038a) (w 0x10a43d180b6838b 0x272a2d7c3e30142 0xf641f0875b123e 0x16be1b285af12d2))))) (q (q (q (q (w 0x165c459c4c304fd 0x1ea42da85b709e6 0x3bc39784b5079e 0x1d2c02482db0b5e) (w 0x270408d85fd0eae 0x124c3a6863f0162 0x157c19d81c50886 0x27ea058c575005e)) (q (w 0x9443f641c5879e 0x12416d896889e7 0x5cc00c83308b5f 0x62441149638436) (w 0x6640d2482383ea 0x25a6310864b0c7a 0x146028808f01b1 0x16407082b700c5))) (q (q (w 0x164e2c985b480c7 0x9fa4c9cb290c5d 0x1a324eac3b90796 0xd0c36f830d0912) (w 0xa163dc83e1050a 0x68a244c28f043d 0x156c55f49dd8332 0x15d424c89b093f7)) (q (w 0x284610b827e9407 0x96c12c81fb165d 0x1b7c15686dc83f7 0x1b762b783410962) (w 0xf601e822b068d 0x23ca50ec10f0249 0xc34346833705aa 0xb561a186df060a)))) (q (q (q (w 0xf219bc0a30f75 0x217435c403d8146 0x1d8a346c5fb06fa 0x1b7e3c787670916) (w 0x19c431d8a1d0415 0x8ac144834d0002 0x123c3b58821112e 0x1abc33e86410092)) (q (w 0x43c24681248417 0xa263468750824b 0x1b7c16a88bb0509 0x280c3978753079e) (w 0xab42b7855f0bfa 0x12c426889c10682 0xa243ef87b907c2 0x17f4501874a850b))) (q (q (w 0xa1436e42ad8abe 0x12c43d78169055a 0xf842b7845f0686 0xa1614487b90fbe) (w 0x4942da8b3d0db1 0x192c39784b5079e 0x117c16d84290d76 0xf842fe855f0ade)) (q (w 0x431d874b0eae 0xa1405180af015a 0x280c03e80850fbe 0x204144855f0bfa) (w 0xbc105412580f6 0x4943a5875708be 0x1f4042807b0512 0x4962af85fd1406)))))) (q (q (q (q (q (w 0x12d41e7859314c1 0x49424a863f0e5e 0x2042af802f0bfa 0x496017874d0162) (w 0xd6c4be83650511 0x26f43ae420b8abe 0x4941b283670416 0x496058807b005e)) (q (w 0xf3c0e585930389 0x1a32105c5f90abe 0xa162af837d12fa 0x1d6a144c48f15f9) (w 0x259c05d42ad824a 0x3ac1f1804905b6 0x1cf439687310142 0x13bc206878085ab))) (q (q (w 0x157c4ea84f2869b 0x1254034434d869a 0xd344df873705aa 0xa1415685e51406) (w 0x157c058808100f6 0x1d72034c02f0e9a 0x25f43c489190d1a 0x1a41ad836506ce)) (q (w 0x117c01785a10abe 0x1a609280b100f6 0x67a058c3ab1035 0xbea092c68b08d6) (w 0x16d42db85990982 0xab610f8a52850b 0xcba16ac5650dad 0x159c1dc82fb8626)))) (q (q (q (w 0xeae040872e869b 0xd0c3e685210345 0x18ac314882b0f72 0x12444c74343816e) (w 0xe7c0fd446b8972 0x9642128201044a 0x123402382dd11f6 0xf3c07b82848923)) (q (w 0x2041a145218ace 0x18ee0bd81308b27 0x18c06e839101c1 0x4f40f1405780ae) (w 0x1eb454240638276 0xc4c2a741e38392 0x1eb4208890e8723 0x2a443f684c10772))) (q (q (w 0x10462b9856703c6 0x78c3d684c11521 0xcec2088b450ae6 0x18fe2b984170bb6) (w 0x1cbc05080eb0b25 0x6cc2c9cb390e7e 0xf641dc84f30fda 0x159c19d89cb13e2)) (q (w 0x19c62b989bf082e 0x20424589b50c55 0x1cbc3a980a113d6 0x128c5a187570e7e) (w 0x76c4df89071522 0x14ac28f41db8ce2 0x76a1a1c343016e 0x147e1b285db0c7e))))) (q (q (q (q (w 0x272c275840504fd 0x147c2ed898503ba 0x9450489da8c7f 0x3bc2ad810f109a) (w 0x1cbc3a984850102 0x1c340b087550eae 0x1f5c25189bf09e6 0x15cc2b387ed0366)) (q (w 0x22cc2ca8ad509a2 0x10142b98b450fae 0x2d144ea81dd1396 0x18fc0b0c1dd0ae6) (w 0x147e1b285db0a3e 0x16c44f2898d065d 0x2041a1463f8ace 0x27aa338c1b3096a))) (q (q (w 0x128c39785d311be 0x19c42da85b3079e 0x284075855b021e 0x15d439f87530eaa) (w 0xcec3a085670a86 0x27ac45a89fa8d17 0x14dc43b468d8102 0x1b663dc87cc8daf)) (q (w 0x78405086290d1a 0x1b6636c86288d1b 0x27ea346c68d0e5d 0x18a441587b90dae) (w 0x8a402480bd0c56 0x1d04346873e8daf 0x26c2346c7530676 0x29b43a546dd893e)))) (q (q (q (w 0x82c36e87550e7e 0x82e2b3868b0d1a 0x114c0d98549146d 0x161c08d832b0b26) (w 0x126c1c283cf1362 0x1d0410588530972 0x27ea08dc5670676 0x82e04080ef1662)) (q (w 0x15a2c9c9930179 0x95c01c871d03da 0x2643318631017a 0x19c40cf81d512ca) (w 0x6cc0e481c3120e 0x1d6c1f084170676 0x1c7202bc0ef0102 0x754315894f04ae))) (q (q (w 0x16cc25184c1136a 0x150c397808100ae 0x15e240810f0ace 0x2043ad86d70e95) (w 0x1cbc2b386dd01de 0x183a02bc75300ae 0x12440cc81c382c6 0x1aec4fd86670266)) (q (w 0x18cc41583290d06 0x2f4439862b0c5e 0x1d2c1f0848d0092 0x3bc04089b30eb6) (w 0x1d4c27d810f0ab6 0x15c55b86dd0e5e 0x72c14240578ace 0x159c02b83cf01ee))))))) (q (q (q (q (q (q (w 0x145415c827e80af 0x152451b81eb0a3a 0xf2c2c3832b08a6 0x12e424d83850772) (w 0x46a142c56710a6 0x176c02bc28500ae 0x2f208dc51f06ca 0xf3c4fe42858746)) (q (w 0x15fc31f432b8ace 0x9621c2c5430a8e 0x20ac08a43a38c46 0x170c28f875a822b) (w 0x2a244c6411b8236 0x16d452989e303da 0x159c2a18547133e 0x7dc22744918782))) (q (q (w 0x15fe179827e8a3f 0x2a2421e85cb0cda 0xcba2e1c3c103da 0x28240cf46238a96) (w 0x444100844c8c7f 0x241c2dc4111891a 0x13ae0ee84ea8b73 0xf042b389e30559)) (q (w 0x1a2e0358090855b 0xab2346c11b0ea1 0x275c2da84bf0a96 0x12fe1e085670b86) (w 0x203c2e1c1ed0879 0x170c54c46d78b6a 0x152c156832f1476 0xf042b384bf0dae)))) (q (q (q (w 0x1a3425fc37d055b 0x152c52945c38bb6 0x1cde2a189c48dbf 0xf042b389730df1) (w 0x39c33846f986fa 0x132c3a5873f06ce 0x7b421b83d911a2 0x159c4e285430b6a)) (q (w 0x9fc1f983c106fa 0x7b426184370b96 0x27142a185b50b62 0x132e2b3837d0782) (w 0x159c2cb890d0699 0x16d422886de8ce3 0x1cf61e0856713ae 0x10f42e58a3b04fd))) (q (q (w 0x132c338873d03da 0x294a265c37d0782 0x159c50888b31472 0x1ed413f46718782) (w 0x170c08d84ca8e83 0x1cda08dc5db0d1a 0xf042b385b50e7a 0x12143b244cb86fa)) (q (w 0x1ab22e1c7950ece 0x150c2a389270922 0x12461be83c10ace 0x10f435682650dbd) (w 0x9961e0856711b6 0x43c0c280431429 0x1d5c36fc71d017e 0x1ec1e081050ea6))))) (q (q (q (q (w 0x1b7435c89b104ca 0x46c1be85670922 0x26c423d85db0d1a 0x1a342b385db0922) (w 0x151c0d542658236 0xf0408d826513a6 0x2b5208dc5db0d1a 0x14dc556426589ea)) (q (w 0x13d6017874c8923 0x72c290411b8236 0x23ac29781a88a43 0x159c31185b48353) (w 0x1a3601f89c28c47 0x138203fc03f00fd 0x204a270c5bd02d2 0xe7c48047378f5e))) (q (q (w 0x9da39ec429084e 0x1f7c39b476385a6 0x59c27147378f72 0x138e44888c90c9e) (w 0x1d96042807d0c2d 0x114a0f2c4d103c9 0x22823b3c293051e 0x5408c47818452)) (q (w 0x9c401682688f13 0x28c11883408f1f 0x1ebe1878aa68f2b 0x2c421fdc3fb1351) (w 0x2b0c20847b5830a 0x29b448f89cf168a 0x15cc2ca85bb0676 0x5840ed4411930a)))) (q (q (q (w 0x1d542fe83630822 0xd8c02b41618ea2 0x1d6c1f081a880af 0x46c02b83630eae) (w 0x1d543a881610bfa 0xe142c340578e96 0x17fc25f416186fa 0x159c0b041db80ae)) (q (w 0x76c25085fb0782 0x46c034405780ae 0x20e202bc05700d3 0x12340fe8aa30a6e) (w 0xddc5924161821e 0xc441b7835083b7 0xe1608189e083fb 0x1efa208c8550649))) (q (q (w 0x3bc1d684bf837a 0x13e146804e8bff 0xcfa146c28b0965 0xaa615482a70a66) (w 0x1eee252848b0a09 0x1f5e239888d08e1 0x155404589ed1211 0x203e2f4891c8fdb)) (q (w 0x165c1da855f147d 0x10da1dac3b5086e 0x2e2410c5b503da 0x7242db484d8132) (w 0xd42446c4c110ab 0x58c09b4237846e 0x58e087804904be 0x16dc46681c90f11)))))) (q (q (q (q (q (w 0xbb410784c30542 0x130c2db41c98c06 0x11540ab8acc8543 0x1bee37d89fa82af) (w 0x32606a806d0191 0x3561fa8375046d 0x265a0e4c3c50391 0x4ca11bc37507ea)) (q (w 0x15ec54b478995ba 0x228615a827e9123 0x1fa2459c3f5140d 0xfbc1da47e98a76) (w 0x9fc2bb80d4876b 0x22ee3018375076a 0x9ac137849d0441 0x299413f83f51562))) (q (q (w 0x25b445d83110012 0x9be3018375076a 0xa413581ed1531 0xdd430188db05da) (w 0x152c36b48bb847a 0x157c2bb849f06ae 0xdd430183c50392 0x150c48941c9847a)) (q (w 0x1fa440e85b08daf 0x72452c46d78dae 0xf1436b89ff0986 0x8f417683750c06) (w 0x72613780091176 0x724137c0030151 0x1b5e1e0874c8393 0x2c3a291c52314ad)))) (q (q (q (w 0x11c23f4c57b07ee 0x20762ba84430926 0x1afc366812b0895 0x134c38487110e26) (w 0x12942a9844110fa 0x1c260dd88428257 0x6a227ac4f50e9d 0x1162421c3e10bc2)) (q (w 0xd8c42148bb8926 0x232641a85029087 0x12bc556838909c5 0xa9c35f87b90d92) (w 0x2ec1d1862b0c52 0x11fc2208367068e 0x14cc46740bb8452 0x15844fc42a782c2))) (q (q (w 0x1c32257c49b0713 0xb52271c5730bca 0xfdc44842d58972 0x1ffe3ff84788e1b) (w 0x922448c3d91315 0xefc46c48cd856a 0x4ae240812a919f 0x2a6246cc1bd08dd)) (q (w 0xa9a46fc5fd0396 0x12ac3d542a78112 0x8cc23147ab83f2 0xe742c6423388ca) (w 0xa9e1b582a68b1b 0x10da475c0fd11c5 0xecc21b48f38522 0x91a483c3ef11f7))))) (q (q (q (q (w 0x93c224490d9676 0x1eae1d787aa8893 0x13da487c9af1035 0x5d623b847102ea) (w 0x2b3a23bc3731339 0x126409449138092 0x12742b088709233 0x259e1e78090923b)) (q (w 0xcba48cc5751231 0x18cc489497386fe 0xd24c5caad0d56 0xfbc01a498f87ea) (w 0x149429783449327 0x14962cd8390868b 0x3e2000c07d0001 0xfc4531499f8bde))) (q (q (w 0x17bc21b85cb087a 0x11b457a49af8702 0x1fb2236c82b0f7a 0x1be435c47ed837a) (w 0x26942c346b986fa 0x1f4c2a3854b052e 0x1be62b383330662 0xb4c215c3a90855)) (q (w 0x19415d805a8fa7 0x12ec22942bb81fe 0x100c52549a58936 0x6842988692937b) (w 0x1b1c36186210e0e 0x1a4e2ab84a513b6 0x11da4e0c31108ed 0x11de188801d0032)))) (q (q (q (w 0xd5c1c582bd1421 0x25fe2be831112fe 0x15f423882c306a1 0xafc1618352938b) (w 0x124305825e86a7 0x272e2208aa28c17 0x67a4e7c3bf166d 0x272a4e9c081037a)) (q (w 0x180c15649cb821e 0x276e1f78a4a855b 0xb9e17386050869 0x22ee2b084431175) (w 0x2842496c36d1259 0x12443449e18806 0x23724f5c0ef06da 0x1fe24f6c5310a6e))) (q (q (w 0x20724f8c379093e 0x5c6221879902e2 0x1e023ccc5f31109 0x1274523478186ce) (w 0x177c1f083d693fb 0x24be1b4892e87af 0x281e21487a31259 0x158453482111239)) (q (w 0xbea48ec5470a8a 0x2d0c5a242fb8ac6 0x36e06d843a942b 0x200a50ec6b70d89) (w 0x19bc327895d0b22 0x38c52f45918cee 0x193e001809081c7 0x255a137c00504dd)))))))))) (q (q (q (w 0x26340e2466f8d16 0xc441e7832f13c6 0x13e24aec5fd06e6 0x1faa289c5130316) (w 0x1c1436486c10892 0x11a2224c4410dfe 0x1a16243876b0d0a 0x1fae2b988f1019d)) (q (w 0x1b72478c0e9068d 0x158c50146dd8ac6 0x181c24d85869407 0x144e289851c943f) (w 0x8ca513c2db0a05 0x1b243ef85918b22 0x123c0c1850a9453 0x11cc01b890c8307))) (q (w 0x6ac2498443103a 0xdc441481d8aea 0x153a01bc47108e6 0x1ac0378355071e) (w 0x25fc03a854e80df 0x1bc1998335071a 0x110c2be85690622 0xeb))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055444193284),(6,25390246441303524251942918),(16,6937316980619277227876193929560071),(17,59485346408086460724119696395986944004),(18,93091568025192815424339974),(21,127008761372873),(23,16979255381),(24,1035941177416278159),(25,4990047236500344324700459673108615),(26,9076798002144061571207),(27,9076870068535266394289),(30,3468384250458259324935),(38,62871559003799854209179781),(39,9887945740058032709636),(40,66498779238544706290983045),(43,1139536064346128471),(48,72845455265533977341075596),(49,139650795937950),(51,5679292591859628386937137596006406),(52,16980435031),(55,4990076945549871644891738849583251),(58,571997517233665424539738333316),(59,1466523),(60,117661972979867),(63,1261056276323082245),(65,38388006967737496038244381),(73,14228357269),(75,1071984270166769830),(88,240188478467435059386320781341),(93,20937876512142583823452369075711426568),(95,126039962567322489737486356),(97,9224371956933029240979),(99,116010960257179),(100,4462669911486872350414054800662668),(102,703187724824897537175839735820),(103,1071984270166999137),(106,9076811512392852299977),(109,633893310382795284248010154135),(113,2576145823432486362704649690185736),(122,5111763974927156791759565879345288),(124,77380661308244735986753693),(136,13134604253569890197509),(138,1878056573306306565),(141,16979599447),(146,8458527442285836392603690794975268),(148,9076843046387410583686),(149,38388006990269789034553438),(151,15790989456573330849812),(152,1333122671084699686),(154,1661885440325894152),(156,4575076290594685100060),(162,940942028977764200924332826669),(164,111225898279995991730552877),(165,14563409992),(166,9445746397715736690721),(168,9003074085041039229105),(171,9003074085041039229069),(173,1153051809486839968),(174,131957302001805),(176,3726683704037028208660),(177,1333122671084904495),(181,2105456),(184,8781695141208258494566),(185,8560320698775009263749),(186,628947897750361596845895565510),(190,1535786853541388308),(192,1387177412491960356),(193,111225898279994890608255021),(198,77380661420849022000029855),(201,1261061227883446289),(207,169328817504276),(211,115759370103550851404333136),(212,316951037621258197953403347017),(213,1153056759906836681),(215,1148557009576755228),(216,9076897086833086128283),(223,9408947495606255083677),(225,4132331908230315040784),(226,1153060608667197597),(227,77077913376036608451936413),(228,76472860093842896006078610),(230,139103053660317),(234,12819202207),(237,1148552060969165015),(239,633902377990552182424838856854),(240,1261056280014086173),(241,1148557009711145149),(242,108207678867607536974618697),(253,3657463786806990387165294108933661555853164548),(254,9076811516241478590662),(257,106393626163490828216508448),(260,9335137996365948010660),(261,3726679200435051667478),(265,66498890031625530464845957),(281,59489565169092874325779411905010057288),(283,9445746393866841956512),(293,1035950524204638342),(296,140204712976573),(297,1153055660529426633),(299,1261061227883429905),(303,1333121019938127880),(304,125733008043305150890836048),(305,1139529467276009619),(306,77078245453459832895422638),(311,10604437637),(315,224306412503116),(321,940942028977764200924333088845),(322,3246897192743880261640),(324,12101573067495239655492),(326,13429734148748914237484),(336,9445872502353862172860),(339,186923755413577),(340,59489889687644719326815724927789424710),(341,1022577162761933733861903810598),(342,9335079445721628975304),(343,7564052382712339865754),(344,968384434159108228),(345,9076843046387410583699),(349,7637744766371566289032),(362,1139543212379906212),(368,106390195001530327400906769),(370,76775681952659249403863214),(371,8892344075504718643407),(372,123709689569425),(373,1607833447630536712),(376,61964864639088881522802824),(381,990912329042010308),(383,77380144799410672119316625),(384,1080987069898621072),(385,13208440776058035019846),(397,1148541610709139598),(398,140204712763580),(401,12544200349672429617172),(404,3481897),(405,1153060609606721693),(408,990910679573102740),(411,1261056280014094343),(412,9261364524272049627284),(414,77380661434362018697691324),(416,12617996333166656798742),(417,28413003779746913564409876),(418,12618126937555850543126),(419,28413003779752411122548744),(421,27808540860936797768810504),(422,1139531116745236676),(425,1076479072627450006),(428,1013428127551529110),(431,841834288957420180642357387284),(450,1013431976714764445),(451,3763397025106856566790),(452,1044961022799544452),(456,75566940623001157109457074),(457,1040455223679312073),(461,88517129199639),(465,257518127491198472072242315272),(469,1277973),(474,9445872500154771898583),(491,2576175539736011340464121482543136),(509,140202833862860),(511,31133160660864922755940356),(519,62870636653085369849487502),(520,841892318282227918028407275540),(521,42207978893598120644347820229742805142),(528,77380144848956864083656849),(533,871548477895258297637697855520),(540,2576101254568499240525154660532230),(548,63306876910825187903366614014541570121),(551,1603340847951945796),(555,1062977070777794724),(558,14093884498193834369086),(565,9335151512112766689469),(566,126035239624321692982804540),(567,576529479364288572),(570,1139534415213011077),(571,118211795525765),(572,1711437685778554909),(580,1026935627428962436),(584,103366958002694579468787734),(595,1148555360443572383),(599,1085493419445878916),(600,7748727258272121498166378772488214),(602,16980090908),(603,37480722248671019093557292),(607,21270183535851542438757256940415615005),(613,9445872502354197782716),(615,9445818464106941120593),(620,314465485176818752197870370822),(621,2596462902913983739668796325740591),(622,115457138711704185628008527),(624,520012271432464034987205484490647145136191),(625,9408979020254427988142),(629,1153061708514320543),(633,1148557009576845532),(634,16980295892),(643,77380587633871626173907101),(644,911162558709700142109169156143),(648,1148553161084838065),(649,633902075796053850299794325710),(655,1603389776487841893),(656,9445872508950461800605),(657,14020102025498287898675),(658,77078097897519443577839794),(668,130568490055422470280331314),(700,10805313566),(703,1085491219885859022),(704,217707194990636),(710,114852675792886373586575451),(711,14020102025498824900667),(712,2341921085540623737352234123745731930950922086205157376072),(713,257518127491198472072242298888),(727,316946805790553200696397922324),(731,1153060608667254972),(732,9445872510601608790190),(737,131956832010345),(738,13023977846617617973310),(740,77682892848727232232439986),(741,9445746396616225054880),(744,633902378359595187678180262094),(745,13134604257418516668452),(747,1153061708313116862),(748,140753059373269),(767,316950433490448332410413842461),(773,3726638659791262842902),(774,84931392655893696445202454),(775,4132331908230449299472),(776,218254266122244),(777,4722929481207282810909),(778,222652312633348),(779,224851335888900),(780,115759370031484460199510096),(781,126035239624321692378562580),(782,11400610314489818816548),(783,633899053481504813726790598864),(784,3547445),(785,77380587498748243787415740),(787,216057927548972),(790,1261090914697478164),(792,3514649),(793,3547417),(794,162734499504166),(795,3514653),(797,1333162803460874278),(798,732894659248731402396298706950),(799,196266852384788),(802,1661885440325877768),(803,238049972076580),(805,3547433),(806,213861052039244),(807,85771907383431),(808,1144046262788087982),(809,33853944789827131569438764),(810,222105241501740),(811,1148550408748392593),(814,9335137999664684073136),(815,124826313813717562738720862),(818,14056905430107817279508),(819,169328079380500),(821,1837538475210555468),(822,77380587593325485431103688),(823,4949472509238775234879742398357636),(824,633901773121827541580049457358),(825,217710886076465),(828,7261394823392441142168784675897348),(832,10805829660),(833,3481929),(834,292188005484501478459312750630),(836,1032478869355459468289835941907),(837,85772041625732),(838,224855966539785),(839,762606125262379552202530275332),(840,93091568025192816430972934),(841,38690238422649950498684964),(843,21270183535851542844576617163546460180),(844,114856697196610189892943964),(846,1071984270166769703),(848,114852675792889672457035868),(850,3449175),(852,3514711),(854,633901773896676373164203933900),(859,3514721),(860,9445872508401511735444),(863,3416421),(864,3449189),(865,3481957),(868,3383655),(870,3449191),(871,9335137994715539505340),(875,139103322218580),(876,10367493556174091345942),(877,1148538315999994054),(878,1153056760712044745),(879,633901772789421298951582949396),(883,3320765255821304053764),(884,3481969),(885,66497856896837421320347796),(887,38689795687284131366305812),(888,124826092412252981700476978),(889,631425893449098665299034153170),(890,89767464981835224367890480),(891,38689795678274732819775505),(892,77380587588822435559547028),(893,287234733948715503537690542100),(894,93394057986749173678776356),(896,14020102025499227594797),(897,5192923322689463487433474505342984),(900,1387177412491886637),(902,1148557009174143191),(903,9445872506201682968733),(909,1030001779834434152209779556359),(912,1080980468465827889),(913,14315051745353585434628),(916,8154420226473410658320),(923,8376952117345392167870998744997950),(926,8276094666767334069413646264696861),(928,77380587633863379769737373),(929,88517128732700),(945,15052980062794308763721),(946,27447697414),(947,9003056068993060839629),(949,1477242806694649926),(956,102762974726248130400378900),(960,12101532543345400291396),(964,732891939128514090055659225092),(967,8560262142083443753095),(969,2596457951153457568679633971986452),(970,12618036868861905264647),(972,77077913376038260135559344),(976,103366958043230825345597513),(977,2892057),(978,316941969976585270535435485192),(979,115457138711705835902058558),(980,9445872502353861918877),(981,63145226135999178799948865207364329545),(982,17114325164),(983,12618104422856315822099),(984,9408852908468805959840),(985,436896997308620808),(986,1333127619088252945),(987,9408812373322977894598),(988,3383639),(989,111225898334040836929265712),(990,3416445),(991,21270183535851542438757256940415844384),(992,21270183535851542844599138460688384032),(993,2596457951153199336783898911285280),(994,1153061708313116883),(995,1032480683002407281767987511332),(996,35666780058377317022613524),(997,292182262238213492791027351569),(998,12617996333166656643094),(999,959353042293014660),(1000,9002984003701568995476),(1001,871548477895258297637496496160),(1002,140204713017564),(1003,9076870068535266394286),(1004,102762974726247580644745236),(1005,9408839395470833500310),(1006,3136320334185749331972),(1007,3383679),(1008,3137917),(1009,21270183535851543029125133690326450256),(1010,1387172460931465245),(1011,17247993952),(1012,1148557008301646014),(1013,77380661366798129219223649),(1014,4612082381929344024605),(1015,2393611563733162676467502080507924),(1016,33854018585810625662386222),(1017,2596457949944125916191783693582358),(1018,3137889),(1019,115759370031484459931009056),(1020,1139543212446908631),(1021,1153056760108163285),(1022,1148541614803320991),(1023,1391682112235249693),(1024,9445881521099733917855),(1025,115457138711704186299146334),(1026,3416405),(1027,21270000932261458332952081026184249364),(1028,21270041497080665636292930020198367264),(1029,316950432235930103465864568852),(1030,14093884498193632993367),(1031,631425893449107672498691563726),(1032,73752592536779443454714057),(1033,103366958029716727928602697),(1034,3023207),(1035,9445872508951536042172),(1036,124524082223690521447628832),(1037,3320765255823988736044),(1038,633897239723808981262551138464),(1039,8523404687681584226503),(1040,633901773896676364917464072408),(1041,633901773675207330398156882065),(1042,9335025395928627650708),(1043,121510330744989),(1044,1099010815800647895),(1045,3416373),(1046,139104395829405),(1047,626467786025566783427774578820),(1048,77380587552798587014054061),(1049,287232617885750766227771768852),(1050,34156250045217882449068076),(1051,108203214782563847118676038),(1052,2109620692289638961272484285153300),(1053,21270000932260853722454807573319385108),(1054,74356907868128918866485383),(1055,3514709),(1056,26599504347346928662773780),(1057,4685981958111478079561),(1058,131956697178221),(1059,73752518749803148616515732),(1060,8560320698775009566884),(1061,77379554463061318557016224),(1062,1261090914697379848),(1063,4722929499899785789469),(1064,316950433490448329659352645652),(1065,139104396026076),(1066,1153060608667254957),(1067,2596462902913799249707862003007568),(1068,1139545962031415512),(1069,83023128215684),(1070,140752992379096),(1071,3137879),(1072,21270224100669843269094320548461822022),(1073,3449161),(1074,2892105),(1075,21269940102364714622300837407023693832),(1076,21269757543346214365297005674597974024),(1077,9445881522749001547998),(1078,309519165997544756919897989124),(1079,3800290512154428325892),(1080,623995533130310267332200071364),(1081,31435318153129906894176264),(1082,195719982784580),(1083,103367843486943064869191750),(1084,2793801),(1085,2105470),(1086,14093884498193834369118),(1087,76473634987712128990462130),(1088,1085491220154228896),(1090,77380661380308928101482672),(1091,38690238328066110912954388),(1092,140204578291884),(1093,12987084341976316436511),(1094,1153060609002799277),(1095,841837009926003066741935742996),(1096,9076770979996205047879),(1097,633901471333153050184327495884),(1098,2576175540341064627155384631164976),(1099,106390158108042179981795401),(1100,103064763441275221303656456),(1101,9076811514592278274246),(1102,13422952457),(1103,3514697),(1104,119860794851527),(1105,871548175221081539510446325777),(1106,19275996696640531701773550594036367368),(1107,106691540900119108827791428),(1108,2721006734310974264158116904353992429816946708),(1109,287229897655069168270947041300),(1110,9445881522749001416894),(1111,1062977070778040516),(1112,12685000861),(1113,77379554463065167384281233),(1114,2531609),(1115,1391660665516752904),(1116,12684927108),(1117,127008962543780),(1118,1607842244126343176),(1119,169330495340580),(1120,1603350194404778085),(1121,316941969902780275444041285640),(1122,99438428704291852191825940),(1123,900799097895395409),(1124,500916914047733688569050027725439638126636),(1125,9445881522749001547966),(1126,1035942826683719814),(1127,77379554463064067738771616),(1128,10603913239),(1129,38387490413869084560539692),(1130,21270041536699583187071434083579510832),(1131,886403456061535570322036416582),(1132,576529479364288541),(1133,77380587521266241387438240),(1134,37783433354948290812723229),(1135,139101979844765),(1136,77380144799411771631329440),(1137,77379554463065167451390111),(1138,77380144799408473029337248),(1139,77379554476576516559077533),(1140,12483698833),(1141,9445746394417134698655),(1142,8855473099851636269140),(1143,1153048512697016455),(1144,232759326963731751366163570696),(1145,77379554490087315038904480),(1146,812122821762932697843544236040),(1147,77380587521266241387331744),(1148,9408852906269715513494),(1149,77379554490088964776173728),(1150,108203214782563847118823462),(1151,2596462900193384024100279580958728),(1152,1837530776884428881),(1153,1148553161084879025),(1154,7727915007308935321098176466575461),(1155,77379554476576516559511712),(1156,12544348968460132958237),(1157,6936876266711220201467943093608452),(1159,487303957835889037671412652044490075652140),(1160,9261364533069014925476),(1161,1261056279880212502),(1162,77380661402821424854696095),(1163,3023129),(1164,1040455772227027078),(1165,10804756496),(1166,623996439824661465305504719049),(1167,12818825246),(1168,140204712845471),(1169,9445881522748867059900),(1170,9408812373322977894601),(1171,9335025395928628043977),(1172,9408924948467973095583),(1173,8560262142083443753031),(1174,1261061226876895254),(1175,106390195055573522459525152),(1176,114852675792886372512530491),(1177,1148557009576886460),(1178,9445881487010175377565),(1179,21269757543346214512906990909785669640),(1180,107602773289988398068310052),(1181,12101532535098593321030),(1182,114852675792889671651303469),(1183,812120101421584151194838286344),(1184,999917878962077719),(1185,972895723387936791),(1186,11879186448),(1187,1783494178157273166),(1188,108203214755541699262988295),(1189,1148553161084747948),(1190,126035128849273411609174061),(1191,9445818437715709124753),(1192,881448370657337264747552546852),(1193,1387172460260130821),(1194,140203236565199),(1195,604183655912936430039030988932),(1196,2576175539736011340464119670374431),(1197,77380661402831873436385439),(1198,76473561128672192397639837),(1199,120960709206164),(1200,1148550411701641429),(1201,70126147164368727669645445),(1202,16174760113),(1203,9335047913922670772356),(1204,8782570594626279288060496719183878),(1205,138544975421525),(1206,981902929958609095),(1207,74356907868128919269482655),(1208,70125667467947571359654023),(1209,9003002017000365564100),(1210,8560262142083443769477),(1211,574473094970082798742581878982),(1212,21270000932261458332952081026183856148),(1213,77380661420845722727334094),(1214,1139544862318452952),(1216,21270224100671354684636769964616515616),(1217,115457138711705835902189662),(1218,9445881522748665798861),(1219,1148552061573202136),(1220,1144046262788169902),(1221,31133086873893576458706966),(1222,1067478469435760772),(1223,74357239914028594649227399),(1224,1076486768202145926),(1225,74357239927539943622721671),(1226,12987084341976450539537),(1227,77379554490087314904653984),(1228,77379554463060768935116959),(1229,2576175539736601708340871393149008),(1230,972894631594852500),(1231,9408852908468805558429),(1232,8449581680390569533588),(1233,9445872513900143747292),(1234,9003096601389707141316),(1235,140203907670193),(1236,1148541615004565708),(1237,911162558709718157058575302673),(1238,4990042280206309504225034221305990),(1239,1148541614803198112),(1240,9445840985403613159625),(1241,35062095787614179885744147),(1242,1878060425221546004),(1243,129757876101316),(1244,115457138711705834291388478),(1245,9076770979996407218326),(1246,9076784491345179041942),(1247,140204712829085),(1248,118211795779732),(1249,224855966539780),(1250,574474002033400409435856822470),(1251,1031445275377049801),(1252,2576153250166027710283027342082068),(1253,3837386693623106912276),(1254,633901773675297423283573186764),(1255,77380144799408472895103136),(1256,73752924596188818204934345),(1257,169333179580445),(1258,139103053717710),(1259,9445872506202488479932),(1260,77380144848956865694474416),(1261,9076811514592278274198),(1262,1387172460931538964),(1263,77380144799411771564171424),(1264,69219231389185426411004063),(1265,9003002018649834406021),(1266,990910679573217413),(1267,106390194929469984315408413),(1268,1950107019310710804),(1269,316944085707459063382708633629),(1270,4612172455571360210973),(1271,9445881516150320652447),(1272,139104395911369),(1273,77380144799411771899830473),(1274,8117540287063193264261),(1275,9445881516150522241214),(1276,9003056068993060733060),(1277,169331569082388),(1278,8449581680390435315910),(1279,1139528917520589001),(1280,9445881514501254660255),(1281,140752992248009),(1282,9335065929974743187604),(1283,316941969976567251741631053846),(1284,2924853),(1285,9076770979996205965462),(1286,122060220833942),(1287,8117414155483744403489),(1288,1031444175731146949),(1289,1153055660529352905),(1290,9445881522749001474255),(1291,9002984002601856114836),(1292,1148536116775346326),(1293,140203303542985),(1294,2924897),(1295,1108019664926843096),(1296,1080994217999245484),(1297,8191327264457945768071),(1298,122060220833927),(1299,911162558709727166457323462729),(1300,309054983652800006856482024948788911322218569023455304),(1301,1067479019526856836),(1302,106390194929471084095537183),(1303,1130525566757953671),(1304,9003002018649833898131),(1305,138554573168781),(1306,8449581680389965119635),(1310,9076798003793396162695),(1312,127008962699465),(1313,132506722164949),(1314,62871706577752443885592712),(1317,9076798003793396162710),(1318,9003056068992054100100),(1319,72846340934460285912645768),(1320,139103322218702),(1322,9371954918370355814558),(1330,123709689569481),(1331,1153060608667312285),(1333,131957436235919),(1334,463924093772177439),(1337,1031442526463664276),(1339,604184865318429938479321612437),(1340,115460643597584540124455015),(1341,6247291677997516895842908644868112),(1342,10330573013988818427912),(1343,140203907670242),(1349,38690238350584109049806868),(1350,633902075796053850299794063534),(1353,5192923328738667914020240177209492),(1354,1333122671218819079),(1357,77379554481080115246923921),(1358,995412079304810661),(1360,1540287703248609299),(1364,9445746396616225063069),(1368,999917878961578119),(1371,2023526),(1372,886400735277397600362601693191),(1374,9445588753034396278929),(1376,14228357141),(1377,140202699489439),(1378,1783478785128718412),(1379,27203967239142594794635270),(1380,12618144951954360123423),(1381,1333122671084699656),(1382,9003074085041039229100),(1385,37783101318059662709833774),(1386,140204511707326),(1387,73753182904656193364787365),(1388,108312298430598),(1390,463898802118778884),(1391,38386973868998523199995908),(1392,1333122669205651492),(1396,9003096605238333579460),(1397,314474552969101674194794111049),(1398,2576175540341064627155384631164945),(1399,871548477969045276132096270416),(1402,169331569164338),(1403,11544076437),(1406,12101532535098593321028),(1407,8276094666767776863330659002417184),(1408,2535581004225219883821356227608620),(1411,108203214755541699262930991),(1412,954875284611965065),(1413,871548477452536443168008896585),(1414,1261056280013996039),(1424,123709890871453),(1425,140204511576223),(1427,41875631369449486008200261808541991044),(1429,8265145769249046364316),(1433,37782363340203724858834988),(1434,72846082621492610465308804),(1436,15436013655),(1439,15637282916),(1440,15637184584),(1441,140204712960191),(1442,9445881522749001294014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2337835,get4 s2337835 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2337835 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3636d8a3d0491 0xe3e1168227158d 0xae415a87c50f6d 0xdcc18883508573) (w 0xad41e9857d8aee 0x285215ac29104fa 0x25b413443d38af6 0x1f161b889ff0422)) (q (w 0x118a441c5eb07a5 0xc1429983510446 0x203e1fb880e921b 0x228a4bfc27914a9) (w 0x65455e48a381e2 0x138627085c0942b 0x17061f282cb0845 0xc8604387dd0641))) (q (q (w 0x145c28e85f509f1 0x145e2bd894a89f3 0x28323eec8150a05 0x28b240aca2510b6) (w 0x1c327485b87ce 0xcbc56c83968c9f 0x17462cd85d09297 0x26124b9c56312e5)) (q (w 0x20544af45e78bce 0x2616188837313ca 0xeb42ef8557097d 0x21400044bf8b16) (w 0xa9615282a88003 0xd4447c83190151 0x1cd2154c57b07ee 0x154c2c647358102)))) (q (q (q (w 0x2e00582068b1b 0x26e04d809f0c21 0x9fa103c31710fd 0x202a277c4ef0a4a) (w 0x114a045c6130116 0x193a292c5691422 0xc4c19a832f0776 0x149451588ba8c27)) (q (w 0x202e24984431422 0xa7e14f8299136d 0x29f243fc1051165 0x132442a48f98102) (w 0x1fc19b86108993 0x2ba454e82d480ff 0x124c0b842d58972 0xc86190832282e3))) (q (q (w 0x5a64dc81691305 0x25f206fc0c101bd 0x17d427548558abe 0x13e0a7804e89d7) (w 0x26c20a7c45f02e1 0x17ec26541718ac6 0x163e2ab858e8997 0x287a4bec3171325)) (q (w 0x15844d249838ac2 0x1ae62fd86b89327 0xae24d2c37f13f9 0x159423542b9880e) (w 0x16e630085b888d7 0x1c22290c6010a41 0x9044e247098aae 0x1e0624387809363))))) (q (q (q (q (w 0xad2489c36b1225 0x6f404542b5856e 0xa962b882a48117 0x272a48ec37f1239) (w 0x158c4ae49c58902 0x26ce03e89b292bb 0x17fa410c6031041 0x154c23645ff8aae)) (q (w 0x112623f844888db 0x16ba23fc5291219 0xdb450345af86da 0x114e0ad8452921b) (w 0x1e624e5c9ed0fd9 0xfa42704799934e 0xfa633586e104ee 0x1a8217fc60505fd))) (q (q (w 0x1f92270c58b0bba 0x267a335c557037a 0x28c2370c3c306fa 0x126c41447e5811a) (w 0xfc04380b89053 0xfe447988e2810f 0x23ce0e588f691c7 0x28bc1a882ed0491)) (q (w 0x152c2a18279086a 0x23ee1f988fa85db 0x10ea4cfc2b90875 0x22fa148c4370522) (w 0x18bc41583290f12 0x2b2a05ac0b50c56 0x258c4054789891a 0x25da4b1c4930886)))) (q (q (q (w 0x262a134c269052a 0x23143c04977860e 0x14d43234781860e 0x43c15381610d3e) (w 0x20e20b0c36b0112 0x12c2153c8410a6a 0xc593464788c2 0x110c0ba812904f2)) (q (w 0x20e6123812882eb 0x22aa085c10b12a1 0x13943f548ab8aba 0x10142ea47eb8bda) (w 0x43430b44058b36 0x22405087c8918b 0x22162fa888492a3 0xc94184830b158d))) (q (q (w 0x1243d2498b8646 0x1a3405e47a586da 0x2404215468d816e 0x2bfc1ef83db04ee) (w 0x1934391442b86ca 0x1c8e11f89708c9b 0x19c34686750015 0x1192005c337001a)) (q (w 0x7ea033c4d70242 0x185c1f482750506 0x9d6112893e83f7 0x9ec17a87b10829) (w 0xc141aa428384f2 0x158441443e98132 0x158424d8986882b 0x1e403b854e88cb)))))) (q (q (q (q (q (w 0xb2c112886880f3 0xf6c186880889af 0x1ec61d689e68ceb 0x169a292c4c70a49) (w 0xa1e1d48423050e 0x1fc20c1c4ad0305 0x205a256c287073a 0x10412d446b88d6)) (q (w 0x96e13e85d08083 0x1e62018c2c10061 0x2a160c2f9092e 0x2e226844b0516) (w 0x11364be898f04fd 0x98224bc36f120d 0xc943c9880509fa 0x75406f4261874a))) (q (q (w 0x200a06fc8e9031e 0x265c13f44fd91ae 0x17461e383b707f6 0x94c11d853f0251) (w 0xe04304849911de 0x100412d423b8aee 0x158424e858684a7 0x1e661d283248f27)) (q (w 0x234a3e7c08f0f9d 0x1fcc3e189810376 0xf842ab858b0f7e 0x1d3407589508f7f) (w 0x22454547f18e7e 0x247c1f187f08fe7 0x2ce445881f51252 0x1cbc3ad888509da)))) (q (q (q (w 0x128c26889cb101a 0x251417e851d0a36 0x18cc3ef82570e3a 0xc1c447869f0d2a) (w 0x181c3a780890aba 0x13d43ac47f1893e 0x1fc63a687f11013 0x26844248019095d)) (q (w 0x12be1bf849f0422 0x1b742a285470ea6 0xfc1ff48178c0e 0x1ebc1868133050e) (w 0xca435b870b0682 0x198c31087b90de2 0x22f21ffc65b0cc2 0x7dc3df88750166))) (q (q (w 0x1ec19983350732 0xf841ff89fb0302 0x1104240810f0ab6 0x29ea059c5df0b16) (w 0x18840c981370e12 0xd021ffc6330c96 0x191e35587190c8e 0x60401f807d10dd)) (q (w 0x18841ff89fb0e12 0x177c05981210c8e 0x82c397832b0eb2 0x1204087855b07c2) (w 0x251425184208167 0x1afc0c985d30e3a 0x1f3435586a30c66 0x43c2ad83e10166))))) (q (q (q (q (w 0x1c744a284208167 0x174c00584a301e2 0x1d62005c4410902 0xf8440685bd0236) (w 0x10c333860e87ff 0x137c0998131015e 0x1f7c43b83ff08c2 0x188400586bd0f72)) (q (w 0x43c2ad86330c96 0x14dc298809d0902 0xca431d44218332 0x18bc26884610a2a) (w 0x174c00583ff0946 0x1aac363871910ee 0x156c29885370842 0xffe04e8481021e))) (q (q (w 0x18ac326800d0229 0x21d4005830d0516 0x156c36385390ba6 0x1092006c441021e) (w 0x51c0c3827705b2 0x196409b830d0732 0x1bc435b83330c2e 0x2140568001015e)) (q (w 0x27ec35e86c500f6 0x192c310800b15ea 0x156c18f800d0c66 0x28c2208481021e) (w 0x18c4005400d813a 0x2e33086630d86 0x177c00687df02d1 0x1d6415186bd0b16)))) (q (q (q (w 0x7dc195827f10ea 0xcd450b872f0776 0x27ec03d80810666 0x2cc04e83ff0016) (w 0x150c1bf8563063e 0x43c2ad83e10a8e 0x1b742b5875b102e 0x1fc424f86071436)) (q (w 0x181c36e8ab70eae 0x2e3a787570fe2 0xb92006c6650b4d 0x79c28a851d02ee) (w 0x3c40218872815f 0x7d40bd8945022b 0x6cc00684a3015e 0xe942c585df110e))) (q (q (w 0x1d64044810f0902 0x15442dd874d0ea6 0x25140448114801b 0x5ec08784810e9a) (w 0xbbc13f40af8ea6 0x175420080af0a3a 0x249429e89830bb2 0x127c30385870a82)) (q (w 0x2d2057c3790aee 0x3c4021834b040a 0x12043a6871d0112 0x50c1cc8753021e) (w 0x9fc0398517072e 0xd43ed80990152 0x14742e782fd05de 0x2bc0f381dd0a2a))))))) (q (q (q (q (q (q (w 0x249429e89830bb2 0x127c30385870a82 0x1e6201ac3790aee 0x20fc04488bf0a6e) (w 0x1b143a687590c42 0x1ce08785d30d8e 0x1d6c01a84a30ea6 0x260c2ec89f1001a)) (q (w 0x161c29f802b0aa2 0x15dc24f860706f2 0x161c29f802b0eaa 0x15dc24f860706f2) (w 0xd62058b22801b 0x2e3ab800d0015 0x7540ec84bd1519 0x143c0a8400d83ce))) (q (q (w 0x2d6272814e8153 0x45633588b511f1 0x1dea005c00b0e95 0x1d3a0a1c5870aee) (w 0x1d2c24f874d0bb2 0x181c005836906ca 0x151c257400b8eae 0x144a0a7c9830a8a)) (q (w 0xb452741778536 0x5ee17c884b0496 0x127c0c3ca1b0eb5 0x5ec13441e78e96) (w 0xb040d5843d07ee 0x1d440a582f91102 0x1d6c24f86070ae6 0x2c3ab81e70e96)))) (q (q (q (w 0xcfc14a892a82f7 0x1a544cc87b904fe 0xd843f7832511a2 0x10f41cc856f060e) (w 0x8ec0bb827e83cf 0xbe424f8607046e 0x79a0bbc8810716 0x1d643a680890aae)) (q (w 0x79e21e88db077e 0x1d3436b89a51125 0x146c4a280e912a2 0x266416182bd0e7e) (w 0x1d3c2b781e704fe 0x10f41ec838b02ee 0x1d440a582f91102 0x127c0bd85bb0c0e))) (q (q (w 0x2722005c7570016 0x1d2a0bbc08906c2 0x2874213400b8016 0xd9408d83e10ba6) (w 0x43c3a8874f0eaa 0x1d6c40b89f10ab6 0x181c24f8a031436 0x16d425183990782)) (q (w 0x1b740f685430b66 0x27c430380e509ea 0x3ec38e417b8abe 0x22ac31988d104ae) (w 0xe9444783070d3e 0x3ee2ab80e50112 0xd6c36e81e78e9a 0x158424f86070b0e))))) (q (q (q (q (w 0x1d3c30381ab0ea2 0x181c2c383790eb2 0x1d3a0d5c561093e 0xfb43ad42378aee) (w 0x1f2445583b10e86 0x394044830706c2 0x79a134c74d0736 0x15ac11b826906ca)) (q (w 0x151c25787590ae6 0x1d2c0bd81ab0a8a 0xec439741ab8016 0x1d44455810303cf) (w 0xc1c1b080fb0736 0x1d643a7874d0112 0x2c3a5817b01ca 0x128c30e89d2846f))) (q (q (w 0x43c08189d90e5e 0x95c3d1892e84d3 0xbf43ad871d0bbe 0x128c28e80af0592) (w 0x9a43a8836900e6 0x1d343ac87550112 0x161c2a880e50ea6 0x7bc24f86070aee)) (q (w 0x14fc015837903d2 0x8dc2bb83790b0e 0x1d2c0bd849f0c0e 0x2342039c1ab0016) (w 0xf8405984bf0d02 0x1d3c134875106ca 0x158c07287530eaa 0x151c2a181ef06fe)))) (q (q (q (w 0x1b742b58a1b0eb6 0x127c30385d91406 0x6ac03987590aae 0x2e3a5800b02f6) (w 0x1d5a039c7ff13a5 0x30c15840af8016 0x10da059c59b0802 0xcc2061c1030786)) (q (w 0x5ee1cc85a50a3e 0x27ca0d5c19b0d11 0x22c437541ef87de 0x8de07b818b12ca) (w 0x74e313866903a5 0x26dc45d815915ed 0x9741234269865a 0x1f5c4578129057e))) (q (q (w 0x25409d8159000e 0x110c2ba80190232 0xacc04a428b8926 0x22ec53b801b04ba) (w 0x110c2b085750516 0x6e19d82690926 0x8741a580e5055d 0x1240ac88af03ee)) (q (w 0x25403681191172 0x1d4400c83a50126 0xde41bb874b14ee 0x9a43a6801b0e9e) (w 0x110c2b0807b06b6 0x17c427b40198926 0x85c266401b8c0e 0x110c2b088bb08aa)))))) (q (q (q (q (q (w 0x103a036c1190926 0x4ec4c484f7058a 0xe944b1874c8127 0x169c13c827b0536) (w 0x24c56684a3099a 0x1ef435b88a30e3a 0x17fc38887170e5e 0x1d6c2c583e1101a)) (q (w 0x17c40f881f30eae 0x176c2b083650c0e 0x13443ac855710ba 0x2562498443019e) (w 0x1d420acc52504fd 0x2174304874f012a 0xce1228032812b 0x2403a880b04fd))) (q (q (w 0x124c18880331362 0x5ca019c5750886 0x124c221803308ee 0x143406787508067) (w 0x1d624984430c0a 0x1f5c27b819d0b91 0x1d4266813b027a 0x115414b827f062e)) (q (w 0x1442e85611176 0x124c00181290482 0x5ce04a85750886 0x25442e82410035) (w 0x110c24980030252 0x191428242418aea 0x17c38e8185008e 0x1344120816f02f2)))) (q (q (q (w 0x5400881070bb6 0x1d2c3ab848f0946 0x133414980951482 0x45c566885d00ea) (w 0x5cc22184930ac2 0x11e3048750802b 0x110c00a805f819e 0x17a00ac85d0926)) (q (w 0x17e42e84930886 0x1944454813b0231 0x2241b483a50b16 0x17c43a8875b02ea) (w 0x15842ba84fb0c12 0x21742ed84930886 0xcc3a68a410eb2 0x5ac02f8015012a))) (q (q (w 0x5642e85fd10ba 0x541b980690e9d 0x4fc0ce82068067 0x4a440f865104fe) (w 0x110c41780050006 0x4ec566400589ea 0x1413c84c309ee 0xef459540058886)) (q (w 0x944456831d04fe 0x15d44aa8b4309e6 0x11aa02fc5fd0ac2 0x17f402f800505aa) (w 0x33c20b85610aea 0x5401984930886 0xdfc1bc84f4800b 0xdf41bb84f48067))))) (q (q (q (q (w 0x5401980050ea2 0xde01b851a800b 0x237413f83b70e5d 0xdc251829b09ce) (w 0xd6c221842f0c3e 0x31408180d280bf 0x50413f872f0382 0x128c25e84bb11ba)) (q (w 0x147400e8b3480eb 0x2a403a88af08aa 0xe041ad84e709d2 0x1d6c2c5805f0032) (w 0xc1c302844314fe 0xdf43a683770e9e 0x124c00a80050eb2 0xda03ac5750ac2))) (q (q (w 0x17c03a881d0866 0x181453f875b0b16 0x124c22185610aea 0x1d3c18380050eb2) (w 0x1d441be874d06ee 0x13345664037802a 0x4ec093824704f2 0x110c3eb847308e2)) (q (w 0x14ac38d896880bf 0xc9c420869f100a 0x22bc22a81f7020e 0x167a03ac3070ac2) (w 0x22c40e0839509e2 0x40c06880d900f2 0x128c51989cb0e5e 0x110c22f808900ea)))) (q (q (q (w 0x1d3c183855506b6 0x1d5c24780490e9a 0xddc01b805f0296 0x124c3a8837d0702) (w 0x5400c85750ac2 0x1c7202fc0050eb2 0x54c00988f500ca 0x133410e868303ee)) (q (w 0x28cc14d869b10e2 0x158404480750fb2 0x1243ac874d0aaa 0x10bc1cc8757091e) (w 0x110c22f805f0862 0xdc0a5874f06b6 0x1d441be838106ee 0xde2498005002a))) (q (q (w 0x17c43ef880d0eb5 0x2243a7888f0d2a 0x17e2aa835b06f2 0x196444859b02b1) (w 0x4f40ac819d0721 0x20e4003800300da 0x15842ba837f00ca 0x16ec05a8005002a)) (q (w 0xdc06784f112aa 0x342032c4930886 0x9fc0608a330536 0x7d420288e902a2) (w 0x222c38e873f123e 0x201431986b104ae 0x223c39781b30d3e 0x22407d808b0fe6)))))))) (q (q (q (q (q (q (q (w 0x1d3c032874d074a 0x124c22185610aea 0x178c4aa855706b6 0xdc2dd80b50eae) (w 0x1d6400a80190b06 0x6c406b4065800a 0x2b342ea829b0692 0x1b609e81d70b3a)) (q (w 0x7dc14a8a0f1075 0x1b40a084c7115e 0xd6c2b08575053e 0x124c22180cf09e2) (w 0x1d643c832280db 0x1b443881f70512 0x22c3f9872f0366 0x1d3416d83a50112))) (q (q (w 0x1941bc83730e96 0x110c2b085830032 0x155c00a835b0926 0x16ec05a87570bc6) (w 0x1960028759006e 0x3643a589951235 0x55c1bf832d02aa 0x1d344578455159a)) (q (w 0x16a41cc83a50946 0x1cbc2ab85610b56 0x1d2c2478a2680db 0xe942d2874d06fe) (w 0xdfc02f874c80f3 0x1b403c88970e96 0x177c00a86070eae 0x1c5437483e10b16)))) (q (q (q (w 0x1ef423c87170d6e 0x33c268880d0e22 0x1943ad84930886 0x17e01b80050eb2) (w 0x544566861f0125 0x39407884a30e3a 0x2bbc4c085a70592 0x15bc2c585df0aae)) (q (w 0x1cbc38b86b707c2 0x203438887bd08f2 0x502049c75b09a2 0x3640698053035a) (w 0x265438e891b142a 0x1e43ab80af09d2 0x1b40d980930732 0x162c2ef835b0ac2))) (q (q (w 0x1adc38a86e907c2 0x1ef423c872f0e2e 0x33c268880d0e22 0x1943ad84930886) (w 0x5402f8019006e 0x13da00cc0050eb2 0x9e4147801b0a3a 0x2b3400e813b043a)) (q (w 0x6e2b088af02a2 0x41c00d84a30d2d 0x1d341d280891152 0x643a7837906e6) (w 0x1943ad85df0b16 0x541ad85610aae 0xdc06780050eb2 0x223a002c4930886))))) (q (q (q (q (w 0x561b285570112 0xed200cc7df1019 0x18b200dc5fb06ee 0x2094397401d8c66) (w 0xba201bc07b0102 0x10f400489e50626 0xdf430483c30fca 0x7c013876b0ea2)) (q (w 0x1c7448d872f0c7a 0x97c3da89d30302 0x1b143258621113e 0x122c087844b0d8e) (w 0x1242a984a50ac6 0xa0c13f405f8ea6 0xbec2e584370622 0x1c740fb8105065e))) (q (q (w 0x1ed41cc844f0ffa 0x190c2d686c30eb6 0x26d433286610bba 0x6f4040866b08de) (w 0x154c25285630916 0x196304837d021e 0xa0c38e80e90f95 0x1cfc3a7827f11a2)) (q (w 0x172c07c83f707e2 0x1bd43da406d87b2 0x184c0044079830a 0xbd4028827f043e) (w 0x11bc0d980790e3a 0xb24036875b0bba 0x30c2e5843d0fca 0x19439781030786)))) (q (q (q (w 0x158c245837d0c12 0x1d4c087824d094a 0x26d403d817a80a3 0x19608786bf0f8e) (w 0x97c31e80270ed5 0x12424586430cfe 0x136c40d406d821e 0x1d6a03cc8ff07c2)) (q (w 0x1dc02a807909de 0x34c06c80cf0e9e 0xea403d858506e6 0x26d4032858d0732) (w 0x6ec03687bd0f8e 0x1c7448d81b3036e 0x213c37b846f0e5e 0x1443a885e306da))) (q (q (w 0x14b4299843f021e 0x12402f85350a4e 0x158c245857508be 0x143a98757094a) (w 0x27d43f2800880a3 0x1b0449c891880bf 0x1a8413f87050472 0x17c1cc83cd0776)) (q (w 0x154c25285630916 0x176c1bf80050ea6 0x1f44fd405f9406 0x1b1c30886210336) (w 0x7dc285844f0ce6 0x18f413682c9007e 0x7c11f804b0e46 0x1cbc32186e500be)))))) (q (q (q (q (q (w 0x6f40db80650e3a 0x117c087846f0dee 0x143a984a50916 0x280c2ed837f0932) (w 0x7e028874b0eae 0x280c00f858b10f5 0x280c02380510e96 0x280a00fc0510e96)) (q (w 0x11e00f87590bfa 0x2fc35d84ff0405 0x21cc3158633136a 0x1cbc1b680ef017a) (w 0xdc2fe895d0ea2 0x1d3c18882ad021e 0x11c3a580570092 0x143a987570916))) (q (q (w 0x1d3a01bc01f0eb2 0xdc1b9837f00ae 0x7e002801f0eb2 0x1d2a01bc2f50879) (w 0x14023c75302c2 0x1a82025c01f0e9a 0x12941d2858b0cca 0x17f42f887590eb6)) (q (w 0x8ec3a88089021e 0xac29f8a130bb6 0x122c3a7804b06f2 0x1d3400287530eae) (w 0x5f400a402b803e 0x122c01787590112 0x12e0178759094a 0x1ed41cc8a9b0e39)))) (q (q (q (w 0x190c30483250206 0x1d2c0a5817d0e5e 0x58404489cb136a 0x12942ac848b021e) (w 0xc1c02583610ea2 0x1d34015802f0eb2 0x1d5c0028753003e 0x1d6c591873e803f)) (q (w 0xae1ec83e107c6 0x492025c6fd0b59 0x11b2028c10f1056 0x16aa028c0510732) (w 0x20340b48275095a 0x1f7c34186b70e16 0x196c33086630c42 0x162c2b783630342))) (q (q (w 0x17e1e7895e80af 0x1b639881610e71 0xd5411183d910d1 0x22441d1407786ae) (w 0xdb403b8099121a 0x5843c840778092 0x24e45b89fa80f3 0x22434a82610031)) (q (w 0xc1c2ae835d002a 0x662c583e10bc6 0x2562f085e30f3d 0x6f44e983b10095) (w 0x584005404b8ab6 0x1d4c005c74d09f6 0x18143fd80050153 0x1d442ba801f092a))))) (q (q (q (q (w 0x2fe12680ae816b 0x1d34060c1610ea5 0x182a068c005018b 0x1ecc05082230d3a) (w 0x1fac024891f01d6 0x7c24a875b09ca 0x2d41b180050ea6 0x227c08881fa81a7)) (q (w 0x1afc3de81ab0fbe 0x97c32186410c92 0x8941158097023e 0x12342a9845f0446) (w 0x25e024856f0b16 0x6044ca810b0c1d 0x1afc357816315c2 0x1a8c3dc864b0c42))) (q (q (w 0x10fc04b88770d56 0x7c24a84fb019e 0x1d4c087848d0aa6 0xf842ef8363000a) (w 0xe1a04bc0b501a6 0x97c0c08021127a 0x1ef4352816315c2 0x1c44389864b0c42)) (q (w 0x43c24685530e32 0x134404b40218092 0x1d4c22f8021101a 0x2d42ef8363000a) (w 0x86069856f0b16 0x8404bca430e9d 0x86068801f092a 0x1b9a067c36309ad)))) (q (q (q (w 0x1f0c01e80cf010a 0x1241b6848d0126 0x58c3078ae0807b 0x73c4dc87190c96) (w 0x3ac38e873f129e 0x6dc303803d01e2 0xf8402b81b30376 0x34c187830d0bbe)) (q (w 0x2d400f84fb08be 0x14bc29b848d0aa6 0x143a9810f0042 0x7c24a80970092) (w 0x7c27d80af01a2 0x8403487588043 0x1d3c1b9800a807b 0x843ac8855007a))) (q (q (w 0x1600f80050ea6 0xcba005c82713c5 0x7e2b1831106e6 0x255a010c6b7025d) (w 0x23c004400b8016 0x15f201ec05f04c6 0x40401b405787b2 0x239c459827e806f)) (q (w 0x1d72034c101006e 0x109a047c36906da 0x179419e40978b8a 0x12404940b58b2a) (w 0x95c3d182e08127 0x10dc2e589a8819f 0x17444d74037806e 0xd4a068c3810bde))))))) (q (q (q (q (q (q (w 0x203c38682b901b6 0x2941aa40d387ee 0x17ec2c340d78632 0xb5c51440d98abe) (w 0x11f435087e30dfe 0x11042b684d3094a 0x1f742c840db8b16 0x137406d83a90832)) (q (w 0x11f4220856d10fa 0x36e26984a50b16 0x1dc42af802f0285 0x226a07cc0050f2e) (w 0xf3c4fa40fb8aee 0x4462bd825a8217 0xee42b3894b0665 0x214c15641198b2e))) (q (q (w 0xcba08fc37d0782 0xc4406a41259422 0x9ec4e641278aee 0x15cc1f8825a8253) (w 0x186443e412f800a 0x1f84270413d8bc2 0x36e2f1855301b6 0x7a0a0c3b90251)) (q (w 0x1ab20a1c9d51422 0x14bc4c0414b93a2 0x1edc15f886a82a3 0x29120aac57b080e) (w 0x233207fc0ff032a 0x14c207805b005a 0xfd4173405b8062 0x566205895a82af)))) (q (q (q (w 0x19d20b4c5570c35 0x10041c6416b873a 0xb6c453417384fa 0x5e629e891082eb) (w 0x1dc20bdc6011119 0x134c1194195800a 0x4240cf419d8882 0x11602288f88343)) (q (w 0x254a0d5c3d90709 0x162c42741ad810a 0x70648285a68363 0x2ac413583d30441) (w 0x34c1fb82a90006 0x203c15f82e304f2 0x1fa438685e906ea 0x73e50489d281a7))) (q (q (w 0x75e1b083071211 0x277c53283930221 0x492088c3f70876 0x7ee1b783110ad2) (w 0x1a4a101c3e10555 0x2492089c1bb0226 0x25ca103c31106e2 0x9fa10ec20d0622)) (q (w 0x278c34583591296 0xc441ba853b0a86 0x9fc1f78a4b043a 0xdd4003806b06b2) (w 0x27940484007843a 0x1e1888375000e 0x2342bb844d0011 0xc441ba800713ea))))) (q (q (q (q (w 0x9fa003c95f043a 0x1c1df83b3024e 0x49e18c81c8800f 0x267a0e4c02f0eb1) (w 0x2014208421d87ee 0x1d62110c55d1056 0x1a3a112c72f037a 0x424086853500ce)) (q (w 0x1422033c19f0346 0xeb40b4422b82fe 0xe7c0584233837a 0x6c62ef81b08163) (w 0x53a11cc8d10e9d 0x23451a414f86fe 0x1ee43ef84b0811b 0x9609080248477))) (q (q (w 0x1c2c23486210246 0x162c0b485ab0d96 0x6f42ab84d30bba 0x1a3419b87648247) (w 0x1b2441b833e82d3 0xf7c26a822f0f72 0xf84269823a847f 0x9062f989f68477)) (q (w 0x6a20a1c1550285 0xb34281415586ce 0x3ec4be82488353 0x228207dc57706ee) (w 0x152c1a8843505da 0x1413e80fa848b 0x91e583890e81f7 0x134c2978a7908fd)))) (q (q (q (w 0x76e24e81da8493 0x3e2027c625009d 0x128207cc47b090a 0x15dc2c381ed0542) (w 0xf1430180050abe 0x3e00787d084a3 0x163c26d82d71601 0x155c2c588570b4e)) (q (w 0x96e24285df0ada 0x434033886f1571 0x14ac29a81990336 0x19e24381a3033e) (w 0xa1212ec96b0e99 0x26aa12fc085007e 0x9860c28257122e 0x16fa0a8c15112f1))) (q (q (w 0x17e433641a7834e 0x27fc08c896c84c7 0x57a08cc23d0622 0x1eb40fa415f8322) (w 0x91c22e423d8bea 0x1b243ef858f0e02 0xe7437286e30f7a 0x11044cd85030752)) (q (w 0x17742c58557094a 0x120c269856d05b6 0x12ac1d4899a848f 0x1004203827e84d3) (w 0x126c2b987fa84d7 0x259c197426d8be6 0x1d3a13cc567133a 0x17bc097427b8236)))))) (q (q (q (q (q (w 0x9f62048a22825f 0x138a0ebc1d70391 0x15ec1294283800a 0x5600a81c884a7) (w 0x233a0c0c5570301 0x159c0a0428986f6 0x5ce2bd81728283 0x44207fc2f701fd)) (q (w 0x15840ed411186ea 0x20e04181c883b7 0x58a145c00512f5 0x15b40954163891a) (w 0x53e0a7891c8257 0x72213ac36304e9 0x15543cc40198032 0xf61b9803c8527))) (q (q (w 0x8aa0acc57b02b1 0x1c4037422b890a 0xa561b3897680df 0x5da14bc3690fe5) (w 0x3dc06f41778aba 0xde080803681bf 0x80a080c5e10475 0x15c411f42038bc2)) (q (w 0x8fe2aa87aa8477 0x10aa14dc56d09f9 0x150c122429f8bc6 0x67623e819c848b) (w 0xd7a028c06500a1 0x19618381c90aaa 0x70a091c4850245 0x4ce09b8133028a)))) (q (q (q (w 0x4de2cb81cb0a0d 0xc9429b85330df5 0x516087855d02fa 0x5f638b86d10535) (w 0x23944ef80fb04fd 0x70e1bb86050522 0x6a20abc37702ad 0x129402841a989aa)) (q (w 0x1f40cd81a480a3 0xa8641389f48537 0xa8436d83bb0165 0x17c43c940b3840e) (w 0x50e18881428543 0x1f42154c9ad1375 0x88c02b421b8436 0xaa618882a880af))) (q (q (w 0x3a016c02d1375 0xa4016400f8026 0x205403584128053 0x15dc18887d1003e) (w 0x59c098402d8ac6 0x2772035c17f0f76 0x231413b4131836e 0x59e56984ab0302)) (q (w 0x28c118860d1619 0x29344b942318ae2 0x9de2b1849d0422 0xaae1b283e10f29) (w 0x1dd20f1c57b03c5 0x8640bc407980f2 0x9fa08bc4c7022e 0x239413f4179939e))))) (q (q (q (q (w 0xdbc07e88e311f6 0x239424b817881fb 0x6b4485417986de 0x8664098537061a) (w 0xabe47d83fd04fd 0x10ec21b83b314c9 0xa2614483fb06f6 0x152c517899106a1)) (q (w 0xac62bd85d50bae 0x17cc120840504fd 0x77420582b08483 0xea42d288c88567) (w 0x94c3a042bd873a 0xafe2f585951106 0x1594129892304fd 0x1cb2160c5eb1106))) (q (q (w 0xafe4908745057e 0x876148821d04fd 0x24c2148c169053d 0x9d410c429f836e) (w 0x4641a842758092 0xc442bd89ff04d6 0xa8c13f411986e2 0xb1621f84628547)) (q (w 0x86a166c26f0cdd 0x4e40d2421b8ad2 0x1d9c13f41398346 0xdb40ba842885ab) (w 0x744dd417585b6 0x5d421482230d76 0x1ba00ec2db06da 0x271c037c27f088a)))) (q (q (q (w 0x2441548a0b13fe 0x5d6188868b0c9e 0xb5e087863f10e9 0x82216cc40913c1) (w 0x8264d1854915ae 0xdcc4af89e502e9 0x157c2bb80050622 0x126c25c820882eb)) (q (w 0xa9a104c5f90abe 0x120408789c50a6e 0x18140f780fa854f 0xa2a170c57f03df) (w 0xfdc21a82b9048a 0x1e0a145c5ef025e 0xb8e10482b982c2 0xa2e1bb80050515))) (q (q (w 0x282c4e3820d00dd 0x193c34580910552 0xdcc4af89e50ac6 0x15dc0028311003e) (w 0x126c2a4883080df 0x58426087830b62 0x17e44f8876105c6 0xb9c17042a98abe)) (q (w 0x17bc1fb828b086a 0x25743a6428b86ee 0xb863fc849b13e2 0xe64170806f0e65) (w 0x126c27d80af0182 0xe9c17142e18ff2 0x32c037817b0e9a 0x13ec1cc80af05c2))))))))) (q (q (q (q (q (q (q (q (w 0xb5c2d288a485c3 0x1d5459f836d0882 0x22742ab847b000a 0x88c3ac8751049a) (w 0x3fc4bf80a71376 0x181c12685d9043e 0x240148983015e 0x1bc3f281f700f6)) (q (w 0x7c4af89e50ac6 0x16ec2bb83990622 0xa6170874d09f6 0x2bc03c83a50571) (w 0xb84014831f1306 0x1972014c4fb0aee 0x9fc15b82c30b0a 0x16e40c5882d026e))) (q (q (w 0xe9c03640798abe 0x121c0778702814f 0x1dbc39980810092 0x82403c80a7032a) (w 0x17e41bc837306b6 0xe640bd84fb015e 0x1e4154876c80f3 0x1e601483730732)) (q (w 0x1e43a8837304b9 0x126c06240298052 0x8240604079815e 0x13ec057874d02f6) (w 0x29e1cc8029130a 0x29c060c25d0ea1 0xa61cc8029130a 0x215c38c841d13d1)))) (q (q (q (w 0x3943aa85e11006 0x18c0ad8099015e 0x1024505824d0ea2 0x114413f895d1442) (w 0x4dc251858908f6 0x71419588df0bb2 0x5d41ec807b0bfa 0x261400f837312be)) (q (w 0x15dc00283990622 0x18e2af80290b76 0x120c0be889f0ed5 0xf9c07585ae814f) (w 0xc4466805c81ff 0x1dc20d88568063 0x98446387270e3e 0x152c2c484a31046))) (q (q (w 0x3dc2da85b703b2 0x141cc81cb0f52 0x157c2c3847b0f26 0x1cbc2f085770bfa) (w 0x3fc39f405d8eae 0x1d5c2f08b4102b7 0x157c2bb858700ba 0xda41d384470bfa)) (q (w 0xd3c163405d8112 0x5bc180840901c2 0x7d4411827f02da 0x3dc2db81d90986) (w 0x3860e581370f52 0x17f42af83990e5e 0x17840ad416d86f2 0x1d5c044815b8e96))))) (q (q (q (q (w 0xe9c02e837902da 0x17601480630e9a 0x13240ea88230e39 0x128c4b7826104fe) (w 0x3dc2da85b70a96 0x11ec04483690396 0x15dc2fe855f0b0e 0x324549416d8bc2)) (q (w 0x98448d85b702ba 0x93405785e102da 0x15dc2c3847b0942 0x16d42cc83690252) (w 0x72c2db84a30abe 0x17f400280890e5e 0x3241bc80468193 0x11e1cc874d074e))) (q (q (w 0x3262b684d3034d 0xa4031805d008d 0x56c3ab40478ea2 0x1761cc89c705b2) (w 0x18e3ac812b0ea5 0x1402e87570eaa 0x1ec00f898507b2 0xa4023839912be)) (q (w 0x6ec0d040298ea2 0x11c01480c080bb 0x5d44df875a8053 0x3060d7875a808f) (w 0xe64023874d074e 0x12417540478abe 0x24c3a9412990ea 0x57c11e819701ca)))) (q (q (q (w 0x13b42e688b10a9e 0xa643ad85110a32 0xdb44c6821f0912 0x111408e85d90dba) (w 0x13ec4c18607015e 0x27942bb801f000a 0x26144af807b00de 0xc441b985630732)) (q (w 0x3ac04a801c823b 0x9ac3a4879d0ed2 0x271c10b82d90b86 0xf641b98577000a) (w 0x1ec00f81f7130a 0x834250401d92be 0x1d6c2f8826b0bb2 0x261400f811d003a))) (q (q (w 0x11c12e80050732 0x137200ec7510052 0x4ca014c2cb0fee 0x1afc3de83290302) (w 0x11e315862f1056 0x4761f783f503f5 0x2cca020c1ff0081 0x19c2d281a909b6)) (q (w 0x1b34374805d0262 0x1c6438987150c42 0x17742c585571006 0x2082033c4850ada) (w 0x41c1424133848a 0xa3c0d9854908b6 0x130c21e88f70b62 0x1284128836b0092)))))) (q (q (q (q (q (w 0x9fc2bb80d90e96 0x18242af813307ea 0x41e00d800506ee 0x236c5a081050dbd) (w 0x1d340738107049a 0x1d5c0378ac10e5e 0x9fc2bb80d908f6 0x4cc1fc873f07ea)) (q (w 0xddc304855f0036 0x40c4794107800a 0x4cc1fa827f020e 0xddc002855f0036) (w 0x79c3a6401b8c12 0xe6400d875900de 0x15b444a4107803a 0x6543b988ed0e42))) (q (q (w 0x19c3a541338eee 0x1d6c3ab80890eaa 0xa3c2e1801f0266 0xf6413f82c914ca) (w 0x1a42e5843d11ce 0x1d640838103070a 0xddc00286090036 0x7e00e83990516)) (q (w 0x1164251843f11a9 0x9c4111801108ae 0x362008c21512ea 0x13ec1bb857700f2) (w 0x40c037874c80cf 0x7bc13f82f3087a 0x7c302837702ae 0x1b203cc399003a)))) (q (q (q (w 0x19c3ac80790762 0x2bc081824d00de 0xbcc21e841509f6 0xe640ab81ef04fe) (w 0x7400f860506ee 0xc2c184838e803b 0x6dc0dd8580803f 0x20143bc89fa80cf)) (q (w 0x108a036c55d1056 0x1ac4489876b1286 0x1e616d862b0cfe 0x194a06cc57b1001) (w 0x169c3e9881b02c6 0xca435d805d0262 0x18bc319882b0f7a 0x2f41ee83e50c56))) (q (q (w 0x162c2ab80490f4a 0x11e0878046820f 0xb4c2b6823504a9 0xa3425987a704e6) (w 0x19c33d816303a2 0x27c04d87650daa 0x192c3ef8863125a 0x1abc35981bb0c66)) (q (w 0x162c4ac87c10d76 0x12404283e710b6 0x96204dc55701d6 0x160416e8611004e) (w 0x1e2431a894d0c1e 0xca4341818102c6 0x124315862f1056 0x102013c48d021e))))) (q (q (q (q (w 0x9fa020c1ff00ea 0x1d61ba835913b6 0x282c4de89d50249 0x17dc088409f8622) (w 0x13743fa85c08223 0xa7c11f881a824b 0x4ce2ae88050f7a 0x5420abc1b715a5)) (q (w 0x4d20a8c3e701d6 0x486115817f0242 0x22ba09ac0ef0e5d 0x14c53382bb1612) (w 0x37c0fa81d5098a 0x7341e8840900b2 0x17f40e580e10b0a 0x143c687470e4e))) (q (q (w 0x14e2af837706e6 0x140c0fc83dd096d 0x2bf42e084230292 0x178433f86b10dca) (w 0x4e4064405985b6 0x22fc0928109096e 0x7e429b852f0612 0x20ac4028323064a)) (q (w 0x14c269812100b2 0x15742e185a1026a 0x3fc002816105b6 0x3bc07285e1019e) (w 0x1d34044804901c6 0x1d52029c35b06e6 0xf740ab4059800a 0x4f44cd8887024a)))) (q (q (q (w 0x16409087590b16 0x170c044804900a6 0x17841b9874d0aba 0x1d2c1ad800505b6) (w 0x2014436832080a7 0x484372803b007e 0xf941ee881b0456 0x178409e82691336)) (q (w 0xc2c1168ade8077 0x1aec192893b084a 0x18bc31988050d06 0xd2c05e81f90c56) (w 0x252201fc0410092 0x1b24192898b0a66 0x18ac31482cb100a 0xd2c05e803f049e))) (q (q (w 0x1d5a01fc56d0092 0x2264191405380a6 0x37e1bb87508193 0x201436488370649) (w 0x2f4127862b0c52 0x14c06f40e18696 0xc9400f893a80a7 0x18ac31788050d06)) (q (w 0x1d6a00fc0490192 0x1d4a029c01d00a6 0x18ac11081b30582 0x3bc15f40df800a) (w 0x58406f80bd01d6 0x14024874d0112 0x38e070801e81bf 0x7a07fc3730e99))))))) (q (q (q (q (q (q (w 0x12405e875705b6 0x15242c28452824b 0x36420581dd03be 0x244a06cc5610be2) (w 0x1cfc00f80d90132 0xb6c06481f70ea6 0x3ac07281610092 0x2240028755024a)) (q (w 0x1d5c1ad80ff0aba 0x1d443a580050b86 0x14e00e837700a6 0x36639282470e55) (w 0x1aec3b580570845 0xdb431786330d06 0x29c3a3405785b6 0x27c11183d90e92))) (q (q (w 0x15dc00289bb141a 0x9f4004409f8abe 0x1cb44ea82d901ae 0x86c4ce805f12be) (w 0x27c04c80b900f6 0x1dc07580ef00ae 0xb6c024836d0aee 0x17843ad405f8622)) (q (w 0x142e1805f013f 0x244c1f4832480bf 0x157403c801f100a 0x29e16d836d0e9a) (w 0xc143a6855d100d 0x1dac04c822306ae 0x1acc31988630172 0x29c1ec84230d76)))) (q (q (q (w 0xdb416d80490eaa 0x22404f8577000a 0x142e1805f0e9a 0x37c2f2814280bf) (w 0xdb4002805f02e6 0x17c250885880bf 0x1d5c2af80050aee 0x1dac432842280bf)) (q (w 0x26ec506822307b2 0x29e16d836d0aee 0x289400480a50e7d 0x26740fb893707b2) (w 0x26405c807b0436 0x15c03b80eb014e 0x1241b68577012a 0x29a06fc31105b6))) (q (q (w 0x1241b68057109a 0x29e2f1875880af 0x3ac39f40ff80ae 0x294319892d024b) (w 0x90c00486870132 0x284457e87b71432 0x1ec10d899d03ee 0xc4406f817301fe)) (q (w 0xb6c1b680050b86 0x20d4113868481bf 0x14a4098813310de 0x694084830b0612) (w 0xdb440283250a6e 0x1d642ae80891056 0x3240fc80590242 0x1d3403c80890082))))) (q (q (q (q (w 0xdb400285c3012a 0x10616d805f0092 0xdb409280a71185 0x1d3203cc2db0092) (w 0xacc03c80a78112 0x17c00280410be2 0x1c9c2f880d88083 0xf642be80310e52)) (q (w 0x4c00b8003126e 0x26744af895703ee 0x1ec04080e501e2 0x161c2ed805700ee) (w 0xc442b180df0942 0x170c2bb82db0082 0x17c024836d000a 0x4e2f882b28007))) (q (q (w 0x4a001c0030ead 0x740014013800a 0x266a001c74b00a6 0x1384269856d0892) (w 0x47440a4031894a 0x1d4450284750782 0xefc13f40418622 0x48a02bc3f5023a)) (q (w 0x1cbc3aa856d0102 0xf0c11187570eb6 0x3ec02b898503fa 0x7402087590ea2) (w 0x1400180530aee 0x156c01887e68083 0x1e143c3878b0f06 0x12842c38609000a)))) (q (q (q (w 0x14c2bb801d0082 0x158c00285c30006 0xb7c00f88f88063 0xdac397887f0e3a) (w 0xf24528855d0112 0x17ec024801b0e9a 0xb240a680e08083 0x10402c405786d6)) (q (w 0x142e18757003a 0x14c00180310ea2 0x12407180bc8083 0xb24576405f86d6) (w 0x1a421e83d90e3a 0x25044894069886e 0x15c21d801f1142 0x1a459083c707ea))) (q (q (w 0xdac045872f0206 0x134c2b6874d0112 0x155c02485c30bba 0x1430487550eb6) (w 0x1043ac875701f6 0xc029801d0ea2 0x1d42018c74b0062 0x7a410e40038006)) (q (w 0x5cc1fb85ef0562 0x14c0188003000a 0xc606d87528007 0x1f144b682b70af9) (w 0x8444e3834d13aa 0x1061bc8311124e 0x25bc01e89d500dd 0xc441bc8577107a)))))) (q (q (q (q (q (w 0x1f3c15a878e807b 0x18243c94053904e 0x1d6202bc3790aee 0x9e2020c49d0082) (w 0x1af2016c311005a 0x271443a85310cbe 0x282c137802d03ee 0x17f41f3814104fe)) (q (w 0x15b420b85770e7e 0xde4493803d0622 0xc4412680af09a6 0xb602087530eb2) (w 0x15f40ce838b0545 0xc0c00082230cee 0x1af432586c9152a 0x285c0fb88750d8e))) (q (q (w 0xb403d89c112be 0x158c0208753021e 0x12141bc833b0622 0x62b6824d015e) (w 0x15dc3c985fd0eb1 0x2b74419402d86f2 0x12a410288fd0492 0x51415386cb0e22)) (q (w 0x12143a6836900da 0x15dc2ad84d30ada 0x29c1bc875300b2 0x2bc02c8001005a) (w 0x14a000c75b049a 0x844539849d06f2 0x1b2c011402d938e 0x6640cd8109021a)))) (q (q (q (w 0x6c403982330a6a 0x29cc03d802d0e5e 0xc42b685a1082e 0x164242833b09a6) (w 0x8e3ad824d015e 0x83c36682c513f1 0x21f413f82230e26 0x2941ec840306ae)) (q (w 0x20f44b7800901ae 0xb6269856d090a 0x24107827d04fd 0x153418b83190712) (w 0xec164804d005a 0x6dc0dd871d0e7e 0xa5c0678151044a 0x7c43a6808906d2))) (q (q (w 0x1e4c24e856103e6 0x12141bc824d0aee 0x134c2b685570b42 0x2bc02c833b0062) (w 0x1d6c0008023049a 0x612680af013e 0x1d406a88eb024d 0xed41e28a5114ca)) (q (w 0xde42bb87510036 0x6e00087e70eb2 0x15c42281c10ea5 0x15b426985570ea2) (w 0x162c12680af00b2 0x1d6c12680af0bba 0xc00e80010036 0x1c7401c82f08003))))) (q (q (q (q (w 0x7ac0f683d5053a 0x1f5412b80bd0396 0x1b4251862b1266 0x2241b480eb028a) (w 0xd43a9874d0e7e 0x94c2ca855f082e 0x17943c980f9000a 0x93405783790aee)) (q (w 0xa8200dc1190b42 0x9fa011c3790aee 0x89405988271022 0x1d642f1875308de) (w 0xde410383110ac6 0x512016c24d015e 0x12943a6808906d2 0xb43ac87530916))) (q (q (w 0x8c00d824d015e 0x8e0ed87508037 0x1408c80d30ea1 0x1e0038750805b) (w 0x40c332804b0e75 0x1e143b881110112 0x1ed44e9891a8063 0x1d4432586210222)) (q (w 0x43c01888c10d8e 0x1d643a984a50916 0x9340578005005a 0x400d80070046) (w 0x182a000c003003a 0x6e40cd809910de 0x24c5058201036a 0x20413f8129050a)))) (q (q (q (w 0x98c39783cb01de 0xc442bb895d02ea 0x1241b680050eaa 0x43c00084fb015e) (w 0x26ea001c3730ea6 0x2e40ea809900b6 0x1c744a28047142a 0x3ac07881b30e7e)) (q (w 0x13ec083885101ca 0x162c2ad804906da 0x43c039872f0bbe 0x3d40c9871c800f) (w 0x282c00780170132 0x27044af873f004e 0x26c03e800b12ae 0x1cbc003807b010a))) (q (q (w 0xc3ac80730bbe 0x1d6c3a9836d021e 0x7418883730ac6 0x13ec0578577000a) (w 0x126c23d84170c0e 0x18d2001c33b0002 0x51c3178add0652 0x21cc05e80930402)) (q (w 0x1240878129050a 0x126c00180a8800f 0x72c36740038002 0x6cc2ef88868017) (w 0x340058a150eb2 0x3c439f872f0e3a 0x22401f80eb01de 0x1d6c3a684870aba)))))))) (q (q (q (q (q (q (w 0x13ec05780050eaa 0x1764054808f0c0e 0x4303801d0006 0x10b41668a0c8007) (w 0x3f40bc810300de 0x158c1b983110c0e 0x5843b6400b8ea2 0x2c054400d8f06)) (q (w 0x10543a8400f8936 0x13ec05780c5002f 0xc00786070bb2 0x9bc50c40038002) (w 0x158c1888957108e 0x3e002837302e6 0x1d4c39f80eb000d 0x1ec002836d0eaa))) (q (q (w 0x260c009847b001e 0xc2bb837312c2 0x3e00084fb015e 0x13e2009c1e30d9d) (w 0x12f42a4859b05aa 0x13ac01a813b0322 0x126c2f6800502b2 0x240c267401b8ac2)) (q (w 0x17c05e84d1003e 0xa4a00fc4870092 0x7c3158529100a 0x1cfc04480eb017a) (w 0x1d543ac85570e9a 0x1424d80130036 0x12404785ed0aee 0x2bc06284fb015e)))) (q (q (q (w 0xc00e800f09f6 0x5c005400f8002 0x70c0f482b08017 0x17b4002837707ee) (w 0x4c005800c8027 0x13ec057800f002e 0x13ec05f80030002 0xfac43040018002)) (q (w 0x217c43e4003845e 0xd8418383ed1592 0x3629e83388017 0x14f4444811713f1) (w 0x190c372806a801f 0x8ec16888188027 0x1aec1438274802f 0x20ac3de87b90d06))) (q (q (w 0x18ac314862f0c66 0x19e200dc557090e 0x14d408681090d92 0x11408a82850c52) (w 0x204243804901da 0x94233401d837a 0x1a7c29a86cb0c42 0xec40eb87ed0442)) (q (w 0xc1c044855d037a 0x13c066401f8392 0x18dc02185d300fe 0xa1412f86c30c62) (w 0x274c0de86610cc6 0x43c07789b30102 0x782011c55b06ca 0xd94050820b0db2))))) (q (q (q (q (w 0x744347402587c6 0x234c2de85c70b46 0x1c5c043805d0262 0x1aac35486330c42) (w 0x5dc56483af0742 0x155c050858b07da 0x9e04483070462 0x20ac3dc84910345)) (q (w 0xb605c862b0c52 0xc6114848710d1 0x24a42758827046d 0xd941b6875e806b) (w 0x1442187548073 0x1d2c3ab80010e9e 0x219a01dc7510eb6 0x120c4f5403d8092))) (q (q (w 0x143aa802b0452 0x1d3c3ab82db0b2a 0x1cbc01d800104f6 0x8201dc7510e96) (w 0xe43d881bd075a 0x1cd43bf85e305b6 0xf2010c0010efa 0x120c114836301de)) (q (w 0x1d543ac85e3075a 0xec00280210eae 0x863a8874b0e5e 0x1d6a01cc0010e9d) (w 0x43412f403b87c2 0x2f4096819e807b 0x1abc31986210406 0xf44e1873d0d76)))) (q (q (q (w 0x12141b280810686 0x2dc0808628807f 0x128c26d404186ca 0x2c42da85b70b12) (w 0x59410140438732 0x109c04b86af03a6 0x6e402080a10086 0x5c01f81b3036a)) (q (w 0x20459c85fd090a 0x143aa84d306ca 0x249c0a540178abe 0x157c0b885430a8e) (w 0x1d6c00b8758807f 0x93405780390076 0x2543cd40178042 0x3bc00b403b8236))) (q (q (w 0x2aa00bc0390076 0x1be418a80dd0c9e 0x275449380c703da 0x2b0c09f8a6b016a) (w 0x2c8c14188cb168a 0x2d04012873f123e 0x1d34019859502e2 0x93400085f10eb2)) (q (w 0x15cc2dd80050392 0x5e01c8021002e 0x155c1b283d70eb5 0x1d32012c3ad037a) (w 0x236414b8b411436 0x2bc01285e3037a 0xe400b8021049a 0x1adc148401781de)))))) (q (w 0x1d4400b872e8043 0x554097875a802f 0x10dc2e583d90ce2 0x1d2c3aa84cb03da) (w 0x9ec3f38005055a 0x1d341be83c10002 0x105c3ac80390392 0x12c757002e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,215),(1,2596462902913799227181066699292751),(2,231),(3,31435871794171488485244948),(5,38388006967746292265689119),(6,1130524467246309524),(7,631425288691045456953738821806),(8,182603670875945701618444916818813400396006646942064688),(9,125733008169416386623086639),(10,186923486994517),(11,16107962524),(12,572019281593294933),(13,382498650602670685079956100258345381453897),(14,309520676933449336373683396625),(15,2393581855892155343016530322628614),(16,1062237183126424278423179026464),(17,4612149944720854540317),(18,131954818383996),(19,314474553264245067527511253023),(20,21270224100666820733184355090473492512),(21,137445463810135),(22,2353014556271264651300937297723400),(23,16979255381),(24,21269737260936610713658110773230305288),(26,631422265675335461708145860756),(27,77380661308244735986737297),(28,86),(30,48382538416133),(31,633901773527687437498562814153),(40,1032507282617155844120937037925),(44,102),(48,72845455265533977341075596),(49,9298185903691226996830),(50,12544200349122673844244),(51,217711691407406),(65,4685981949314579529757),(70,8449581680389965193363),(87,917576),(93,20937876512142583823452369075711426568),(96,1139544860908306460),(97,9445746397715736731805),(98,15302557769),(103,38689795628728539244822545),(104,1148541613527793821),(133,9335025395928023670917),(137,4722929494952386535469),(143,1139543211977121992),(144,38689795660259783413719048),(149,4686036006804967432286),(155,1153060609204117661),(158,2576175538829538359203331123642448),(160,9445872508401713111253),(167,9298271528166757146825),(170,38690312209626244867350601),(174,131957302001805),(179,6247291677090712035332671548833798),(180,1842126185128714272),(181,2596457949944125916191783693893664),(193,111225898334040834915770413),(195,127557644656766),(198,77380661420849022000029855),(213,1013430876934217823),(214,169332575715333),(223,9408947495606255083677),(227,77077913376036608451936413),(228,8322211925),(231,196271214460957),(233,283758665448914974),(242,108207678867607536974618697),(265,66498890031625530464845957),(268,465557455619293103732322817115191799021641),(274,16912711741),(277,13577380161131853250607),(280,3800425643785635135495),(283,8892321532763476041876),(284,14362591255),(285,1022572628441514911766288195663),(288,77078097884008093933093023),(293,1035950524204638342),(301,7707630123940714561252991049646124),(304,316946806196426611263090622481),(306,77078245453459832895422638),(310,1148550411500396757),(314,31243255239408093411350026338294186475320502747209),(315,1031445275242733700),(317,16980295809),(324,9445881507353623863456),(328,871594417076475716088713895968),(330,463918596079820822),(331,576529478290415676),(333,169332575600659),(335,14020102025498824769595),(338,886468435123296014099766976591),(341,12618144960201368461319),(342,9335079445721628975304),(343,633893310419688775145080750239),(349,7637744766371566289032),(350,4103511361872977782483050153147597868524585004),(372,123709689569425),(383,8892344074404938121361),(397,1148541610709139598),(416,12617996333166656798742),(418,12618126937555850543126),(419,28413003779752411122548744),(461,88517129199639),(465,257518127491198472072242315272),(469,1277973),(514,9445881518898898518175),(540,2576101254568499240525154660532230),(562,140203907653848),(567,576529479364288572),(595,1148555360443572383),(602,16980090908),(613,1139536614907355324),(620,314465485176818752197870370822),(629,140203907473567),(634,16980295892),(656,1139543211171373213),(657,14020102025498287898675),(700,10805313566),(704,217707194990636),(713,257518127491198472072242298888),(737,131956832010345),(755,1148557009375371469),(776,218254266122244),(778,222652312633348),(784,3547445),(785,77380587498748243787415740),(792,3514649),(793,3547417),(807,10470203527),(810,222105241501740),(811,1148550408748392593),(833,3481929),(840,93091568025192816430972934),(844,114856697196610189892943964),(850,3449175),(852,3514711),(859,3514721),(860,1139542662221308052),(865,3481957),(868,3383655),(880,1148541614333091997),(884,3481969),(887,38689795687284131366305812),(889,631425893449098665299034153170),(892,77380587588822435559547028),(896,14020102025499227594797),(903,9445872506201682968733),(923,8376952117345392167870998744997950),(945,15052980062794308763721),(949,1477242806694649926),(960,287233222201082117352451506196),(967,8560262142083443753095),(969,1153056759906762953),(970,12618036868861905264647),(976,103366958043230825345597513),(978,38689205319407380650524692),(983,12618104422856315822099),(988,3383639),(990,3416445),(1021,1153056760108163285),(1026,3416405),(1028,14363033724),(1033,103366958029716727928602697),(1043,121510330744989),(1057,4685981958111478079561),(1058,131956697178221),(1065,139104396026076),(1086,14093884498193834369118),(1092,140204578291884),(1093,12987084341976316436511),(1103,3514697),(1112,12685000861),(1120,1603350194404778085),(1128,10603913239),(1135,139101979844765),(1136,77380144799411771631329440),(1144,232759326963731751366163570696),(1149,77379554476576516424859807),(1162,77380661402821424854696095),(1167,12818825246),(1178,9445881487010175377565),(1181,12101532535098593321030),(1186,11879186448),(1187,1783494178157273166),(1225,1085493419445952708),(1228,77379554463060768935116959),(1253,4612172455571360464925),(1255,77380144799408472895103136),(1259,9445872506202488479932),(1271,9445881516150320652447),(1274,8117540287063193264261),(1280,9445881514501254660255),(1288,1031444175731146949),(1296,1080994217999245484),(1330,123709689569481),(1333,131957436235919),(1334,463924093772177439),(1354,1333122671218819079),(1360,1540287703248609299),(1364,9445746396616225063069),(1378,1783478785128718412),(1385,37783101318059662709833774),(1386,140204511707326),(1397,314474552969101674194794111049),(1413,871548477452536443168008896585),(1424,123709890871453),(1436,15436013655),(1439,15637282916),(1440,15637184584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2337835 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x10ec21e83bf055d 0x1d341be88fb05d2 0x28c11c871d003e 0x1824016801d0736) (w 0x1d541b380490452 0x105c00085c30e96 0x1401c8b390102 0x5c01281bd0aae)) (q (w 0x128c0c286ee803b 0x2d044eb871d09a6 0x1d6c0f681050eaa 0x1c437985fb000a) (w 0x193c12582130122 0x504532843d086a 0x1ae401f807b093a 0x14057874d0782))) (q (q (w 0xbc13d8381049a 0x1d642fd80010e9e 0x1fea012c01d002e 0x9345a08753029e) (w 0x43c0e788c0805b 0x168402c8609005a 0x21142b98792805f 0xd8404189cb0eb6)) (q (w 0xe043a68609060e 0x934057802f037a 0x9400b801d0072 0x210c06040178e5e) (w 0x32c1e7874b0ea2 0x1d3c00b87590ac6 0x1c7200ec0590002 0x1d44242836504c2)))) (q (q (q (w 0x57413f81530576 0x237c1338a2100f6 0x1be401f82770946 0x4dc085870f0c46) (w 0x9ec0e583cf0bfa 0xdfc2b180170002 0x1d3c00e80590eb2 0x1d3c0e4874d0002)) (q (w 0x9da00ec7570002 0x132c156402593ea 0xbe3ac837d096a 0x940a08a651551) (w 0x5c1e480cb005e 0x743ac837d0bf6 0x43a781c90e9a 0x6b40518610803b))) (q (q (w 0x2b4c2d38523068a 0xa4420d829f0b02 0xf6c1b285e30aae 0x2c2c1d48218804b) (w 0x1ad45508183004a 0x1ef43dc823b0dda 0x227c34186330c42 0x484343867f0cfa)) (q (w 0x8a416d80490ed6 0x170c1b285e30aae 0x963a58571000a 0x1a4411780ad0681) (w 0xe7420f822b02ce 0x16ac3d787950522 0x1ba435b87010b52 0x18cc31087bd0d4a))))) (q (q (q (q (w 0x1c4438987150e2e 0x155c2c5887d0e32 0xbe2b883650bc6 0xe400e802500b1) (w 0x18ac3588290804b 0x122c028403386ca 0x9345a081868077 0xcc01d83e1007f)) (q (w 0x82020c5e306fe 0xfa010c3650c62 0x8401d871710fa 0x1641bf85e30066) (w 0x6b430a40218082 0x2a5432a829b0a46 0x190c00986210e0e 0x44c36386c3036e))) (q (q (w 0x43c460846f00a2 0x4e2428557094a 0x178c1f0841b007e 0xe4010805906fe) (w 0x1e3c0044033803a 0x18c0088211011a 0xdfc12685631682 0xb2428084d3090a)) (q (w 0x1ef412d85a5027a 0x4ac01787110376 0xd942f185a110fa 0xaf2004c0590ae2) (w 0x4c0db86e5083e 0x178c23780510226 0xcc004803f090a 0x94010805906fe)))) (q (q (q (w 0x2600b801d0072 0x1d42008c5dd02a9 0x5a43b140098012 0xd942b8803102d6) (w 0x243ab40138092 0xf0c0d580108013 0x1c72010c05906fa 0xdc468873f11e2)) (q (w 0x30c1ec875b0dc2 0x841e1837d0c12 0x1641b380490452 0x5c000874f0e96) (w 0x1d6a010c009003a 0xa2401683d90256 0x168408186090186 0x8400e805906fa))) (q (q (w 0x263ab80170012 0x2454444840d04c9 0x17c449a8189031e 0x1d6c39f871d0ae6) (w 0x1ac4445891f000a 0xa5c40280cf0366 0x640448015074a 0x5c2f183650e9a)) (q (w 0x1d4401c8009003a 0x243a640158eae 0x661b087808013 0x162c00880030871) (w 0x2802001c361060e 0x1d6c48f831b14d6 0x442ee80028023 0x28411c86090032)))))) (q (q (q (q (q (w 0x414a8099013a 0x8c400e8557000a 0x2241b08015060e 0xe402c874b0012) (w 0x10dc1f98a648007 0x1cfc4cc8b21087a 0x1824068875b0016 0x5c02c83810206)) (q (w 0x540018009003a 0xa2001c7570072 0x214c3a9400987ca 0xc3d280070732) (w 0x121c000827b06ca 0x14841d5400b8072 0x29b439f800b0e9a 0xc0e4875900b2))) (q (q (w 0x4a005c03907c2 0x16411480090036 0x2ce4005858b0bbe 0xe41f08365000a) (w 0x1cbc290873e8013 0x2e07780eb09ea 0xb2420f86990a31 0x1a9c3de86831276)) (q (w 0x107c2d540118d46 0x1884341870b1276 0x4e2ab81a30cc2 0x184439b865b0359) (w 0x6dc0dd806703a6 0xd0429b80ad0026 0x4415587a11542 0x251426884df0c0e)))) (q (q (q (w 0x164243822915d6 0x1d642ab858b0bbe 0x2407580f10016 0xd9400184fb0002) (w 0x13ec057803907c2 0x47c27a40098006 0x93400180010ea2 0xdf42bc843a8017)) (q (w 0x1d341ec83ed0592 0xd9c14a83470746 0x1d4411484870092 0xabc470827e8023) (w 0x4e1be89cf11f6 0x1b2403282a5128d 0x18a430888050f72 0x2f42c981ff0c56))) (q (q (w 0x4c3a680890032 0x274051839b0472 0x1241b380010022 0x1d4411484870aae) (w 0x4600186070072 0x1cbc38e83c305fd 0x4c39f80e701d2 0x251a00ac0e506fa)) (q (w 0x1a0c032893b059e 0x204c35186a7100a 0x184431c80f309b2 0x8c404e81ff003e) (w 0x22414a8019004e 0x4400a874d060e 0x121c11487510c0e 0x2c3ac855700b2))))) (q (q (q (q (w 0xe459c800306ce 0x13ec0578009000a 0x179c40440098006 0x152400740118eb2) (w 0xf640158a1113de 0x2ec1a38b3f0ea6 0x8a4024836709f6 0x15cc202827f0022)) (q (w 0x1cfc275891f0c0e 0xe4004875b14da 0xf2007c0010006 0x2b140df8611044a) (w 0x1614006401787b2 0x8dc45881c7031a 0x1cbc07b8827006a 0x1d4c003802300f6))) (q (q (w 0x9fc008848706ce 0x247c3038573080a 0x1d6c536873f09d6 0x400180390012) (w 0x227c3548274800f 0xd9c36986d10c42 0x79456a400d890e 0x264a00dc549087e)) (q (w 0x6c003827f1422 0x2740518017001a 0xd9c0028b39001e 0x155c2d08281090e) (w 0x15cc202827f0022 0x1cfc275891f0c0e 0xe4004875b14da 0x22c2002c0010006)))) (q (q (q (w 0x195c02a82f700c2 0x3c4077871d0e5e 0x1194062400781ca 0x9fc00380050706) (w 0x181c2b984eb080a 0x29b43ad873f123e 0xc000841700b2 0x1612680090072)) (q (w 0x2ec1cd80130471 0x13ec13680150ea6 0x1e303875b0ea2 0x129c12085491325) (w 0x28411c81f7123e 0x31404482950032 0x1d6c2b980070e9a 0x1d642ab80590ea2))) (q (w 0xc00080050016 0x2bc02480090072 0x309f6 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h92 h96 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u12 := (R (R (R Z3924 u27 27) u76 76) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u20 := (R (R (R Z4018 u27 27) u84 84) u91 91)
  have u26 := (R (R (R Z4034 u27 27) u90 90) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2337835 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1728,Z2420,(R u96 Z3305 96)⟩,⟨(R u26 (R u12 Z471 12) 26),Z1905,(R u20 Z2651 20),Z3654⟩,⟨Z818,Z2062,Z2875,Z3874⟩,⟨(R u20 Z1194 20),(R u124 Z2266 124),(R u124 (R u92 Z3091 92) 124),Z4132⟩⟩,⟨⟨(R u1 Z90 1),(R Z1763 u97 97),Z2451,Z3339⟩,⟨(R u12 Z519 12),Z1957,(R Z2696 u84 84),Z3716⟩,⟨(R u20 Z943 20),Z2138,(R u57 Z2917 57),Z3907⟩,⟨(R (R u26 Z1310 26) u28 28),Z2335,Z3158,(R (R u26 Z1310 26) u28 28)⟩⟩,⟨⟨(R u12 Z156 12),Z1808,(R u57 Z2490 57),Z3508⟩,⟨Z647,(R u101 Z1997 101),Z2794,Z3778⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2192,(R u121 Z2933 121),Z3971⟩,⟨(R u96 Z1529 96),Z2367,Z3234,(R u96 Z1529 96)⟩⟩,⟨⟨Z403,Z1853,Z2613,Z3568⟩,⟨Z775,Z2031,(R Z2829 u53 53),Z3825⟩,⟨Z1129,(R u12 Z2227 12),(R u124 (R u121 Z2974 121) 124),Z4105⟩,⟨Z1599,Z2388,Z3272,Z1599⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1735 u33 33),Z2426,(R u124 (R u96 Z3309 96) 124)⟩,⟨(R u26 (R u12 Z475 12) 26),(R u37 Z1910 37),Z2659,Z3661⟩,⟨(R u26 (R u20 Z894 20) 26),(R u57 Z2070 57),Z2884,Z3878⟩,⟨(R u96 Z1216 96),(R u37 Z2287 37),Z3105,Z4139⟩⟩,⟨⟨(R u65 Z116 65),Z1773,Z2460,Z3432⟩,⟨(R (R Z559 u76 76) u91 91),(R u37 Z1961 37),Z2766,Z3722⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),Z2143,(R u57 Z2921 57),Z3916⟩,⟨(R u21 Z1449 21),Z2343,Z3180,(R u21 Z1449 21)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),(R Z1814 u97 97),Z2562,Z3514⟩,⟨(R Z670 u69 69),Z2011,Z2799,Z3784⟩,⟨(R u21 Z1080 21),Z2197,(R u121 Z2939 121),Z3980⟩,⟨(R u96 Z1541 96),Z2371,Z3239,(R u96 Z1541 96)⟩⟩,⟨⟨Z429,Z1865,Z2619,Z3608⟩,⟨(R u12 Z782 12),Z2046,Z2839,Z3829⟩,⟨(R u21 Z1144 21),(R u12 Z2236 12),(R u121 Z2980 121),Z4113⟩,⟨(R u96 (R u92 Z1638 92) 96),Z2394,Z3293,(R u96 (R u92 Z1638 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1752,Z2430,Z3321⟩,⟨(R (R Z506 u76 76) u90 90),(R u101 Z1933 101),Z2674,Z3670⟩,⟨(R u20 Z899 20),(R u121 Z2093 121),Z2892,Z3882⟩,⟨(R u96 Z1223 96),(R u101 Z2317 101),(R u57 Z3117 57),Z4146⟩⟩,⟨⟨(R u65 Z127 65),Z1785,Z2474,Z3437⟩,⟨(R u12 Z570 12),(R u37 Z1974 37),Z2771,Z3759⟩,⟨(R (R u20 Z1011 20) u28 28),Z2165,(R u57 Z2925 57),Z3949⟩,⟨(R u85 Z1493 85),Z2348,Z3205,(R u85 Z1493 85)⟩⟩,⟨⟨Z284,Z1822,Z2579,Z3521⟩,⟨Z719,Z2019,Z2806,Z3791⟩,⟨(R u85 Z1103 85),Z2217,Z2946,(R (R Z4056 u27 27) u91 91)⟩,⟨Z1573,Z2375,Z3258,Z1573⟩⟩,⟨⟨(R u65 Z441 65),Z1870,Z2641,Z3632⟩,⟨(R u12 Z795 12),Z2050,Z2850,Z3833⟩,⟨(R u85 Z1166 85),Z2251,(R u57 Z3013 57),Z4117⟩,⟨(R u96 (R u92 Z1650 92) 96),Z2411,(R u124 (R u96 Z3297 96) 124),(R u96 (R u92 Z1650 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1757,Z2437,Z3328⟩,⟨Z512,(R u101 Z1938 101),(R u124 Z2681 124),Z3710⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),(R u121 Z2106 121),Z2909,Z3886⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2329,(R u121 Z3138 121),Z4153⟩⟩,⟨⟨Z141,Z1797,Z2485,Z3471⟩,⟨(R (R u12 Z589 12) u28 28),(R u101 Z1987 101),Z2790,Z3763⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2169,(R u57 Z2929 57),Z3953⟩,⟨(R u26 Z1517 26),Z2361,Z3210,(R u26 Z1517 26)⟩⟩,⟨⟨Z335,Z1843,Z2591,Z3546⟩,⟨Z723,Z2026,Z2814,Z3817⟩,⟨(R u85 Z1109 85),Z2221,(R u57 Z2954 57),(R (R Z4063 u27 27) u91 91)⟩,⟨(R u96 Z1587 96),Z2382,Z3262,(R u96 Z1587 96)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1889 101),Z2645,Z3645⟩,⟨Z807,Z2054,(R Z2858 u117 117),Z3861⟩,⟨(R u85 Z1171 85),(R u124 Z2257 124),(R u121 Z3036 121),Z4125⟩,⟨Z1723,Z2415,(R u124 Z3301 124),Z1723⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1729,Z2421,(R u96 Z3306 96)⟩,⟨(R u12 Z472 12),(R u37 Z1906 37),Z2653,Z3656⟩,⟨(R u96 Z819 96),Z2063,Z2880,Z3875⟩,⟨(R u20 Z1195 20),(R Z2271 u76 76),(R u124 (R u92 Z3097 92) 124),Z4133⟩⟩,⟨⟨(R u1 Z92 1),Z1765,Z2456,Z3341⟩,⟨(R u12 Z521 12),Z1958,Z2753,Z3718⟩,⟨(R u20 Z946 20),Z2139,(R u57 Z2918 57),Z3908⟩,⟨(R (R u26 Z1311 26) u28 28),Z2340,Z3174,(R (R u26 Z1311 26) u28 28)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z1809,(R u121 Z2516 121),Z3509⟩,⟨Z651,(R u101 Z1998 101),Z2796,Z3780⟩,⟨Z1076,Z2193,(R u121 Z2935 121),Z3972⟩,⟨(R u96 Z1530 96),Z2368,Z3235,(R u96 Z1530 96)⟩⟩,⟨⟨Z404,Z1855,Z2615,Z3569⟩,⟨Z776,Z2042,(R Z2830 u53 53),Z3826⟩,⟨(R u21 Z1130 21),Z2228,(R u124 (R u121 Z2975 121) 124),Z4106⟩,⟨(R Z1605 u91 91),Z2389,Z3278,(R Z1605 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1737 u33 33),Z2427,Z3317⟩,⟨(R u26 Z478 26),(R u37 Z1911 37),(R u20 Z2660 20),Z3663⟩,⟨(R u20 Z896 20),(R u57 Z2074 57),Z2885,Z3879⟩,⟨(R u96 Z1217 96),(R u101 Z2304 101),(R u57 Z3106 57),Z4140⟩⟩,⟨⟨(R u65 Z117 65),Z1774,Z2461,Z3433⟩,⟨(R (R Z562 u76 76) u91 91),(R u37 Z1969 37),Z2767,Z3724⟩,⟨(R u20 Z990 20),Z2154,(R u57 Z2922 57),Z3917⟩,⟨(R u21 Z1455 21),Z2344,Z3181,(R u21 Z1455 21)⟩⟩,⟨⟨Z174,(R Z1817 u97 97),Z2563,Z3515⟩,⟨Z671,Z2016,(R Z2802 u117 117),Z3786⟩,⟨(R u21 Z1081 21),Z2198,(R u121 Z2940 121),(R (R Z4053 u27 27) u91 91)⟩,⟨(R u96 Z1542 96),Z2372,Z3242,(R u96 Z1542 96)⟩⟩,⟨⟨(R u65 Z434 65),Z1866,Z2630,Z3612⟩,⟨(R u12 Z784 12),Z2047,Z2840,Z3830⟩,⟨(R u85 Z1156 85),(R u12 Z2238 12),Z2999,Z4114⟩,⟨(R u96 (R u92 Z1643 92) 96),Z2399,(R u96 Z3294 96),(R u96 (R u92 Z1643 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1753,Z2432,Z3322⟩,⟨(R (R Z508 u76 76) u90 90),(R u101 Z1934 101),(R u124 Z2675 124),Z3680⟩,⟨(R u26 Z901 26),(R u121 Z2096 121),Z2906,Z3883⟩,⟨Z1224,(R u101 Z2320 101),(R u57 Z3118 57),Z4147⟩⟩,⟨⟨(R u65 Z128 65),(R Z1787 u33 33),Z2479,Z3439⟩,⟨(R u12 Z576 12),Z1983,(R Z2776 u53 53),Z3760⟩,⟨(R (R u20 Z1013 20) u28 28),Z2166,(R u57 Z2926 57),Z3950⟩,⟨Z1500,Z2356,Z3206,Z1500⟩⟩,⟨⟨Z287,Z1839,Z2588,Z3522⟩,⟨Z720,Z2022,Z2811,Z3792⟩,⟨(R u85 Z1106 85),Z2218,(R u57 Z2951 57),(R (R Z4057 u27 27) u91 91)⟩,⟨(R (R Z1574 u27 27) u32 32),Z2376,Z3259,(R (R Z1574 u27 27) u32 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1873 37),Z2642,Z3635⟩,⟨(R Z801 u32 32),Z2051,Z2851,Z3835⟩,⟨(R u85 Z1167 85),(R u124 Z2252 124),(R u124 (R u121 Z3026 121) 124),Z4120⟩,⟨(R u96 (R u92 Z1651 92) 96),Z2412,Z3298,(R u96 (R u92 Z1651 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1758,Z2439,Z3331⟩,⟨(R u12 Z513 12),(R u101 Z1939 101),(R u124 Z2684 124),Z3712⟩,⟨(R (R Z932 u81 81) u84 84),(R u121 Z2109 121),Z2910,Z3896⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2330,(R u121 Z3143 121),Z4163⟩⟩,⟨⟨(R u20 (R u12 Z149 12) 20),Z1799,Z2486,Z3500⟩,⟨(R (R u12 Z590 12) u28 28),(R u101 Z1988 101),Z2791,Z3764⟩,⟨(R u85 Z1060 85),Z2170,(R u121 Z2930 121),Z3954⟩,⟨(R u26 Z1518 26),Z2362,Z3211,(R u26 Z1518 26)⟩⟩,⟨⟨Z400,Z1844,Z2592,Z3563⟩,⟨Z756,Z2028,Z2815,Z3820⟩,⟨(R u85 Z1111 85),Z2223,(R u57 (R u26 Z2955 26) 57),(R (R Z4064 u27 27) u91 91)⟩,⟨(R u96 Z1588 96),Z2383,Z3264,(R u96 Z1588 96)⟩⟩,⟨⟨Z459,(R u101 Z1891 101),Z2647,Z3651⟩,⟨(R u96 Z811 96),Z2055,Z2859,Z3866⟩,⟨Z1182,Z2260,(R u121 Z3037 121),Z4126⟩,⟨Z1724,Z2416,(R u124 Z3302 124),Z1724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1732,Z2424,(R u124 Z3307 124)⟩,⟨(R u26 (R u12 Z473 12) 26),(R u37 Z1907 37),(R u20 Z2654 20),Z3658⟩,⟨(R u96 Z823 96),Z2064,Z2881,Z3876⟩,⟨(R u20 Z1201 20),Z2276,(R u124 (R u92 Z3098 92) 124),Z4134⟩⟩,⟨⟨(R u1 Z102 1),Z1770,Z2457,Z3375⟩,⟨Z551,(R u37 Z1959 37),Z2764,Z3719⟩,⟨(R (R Z962 u17 17) u27 27),Z2140,(R u57 Z2919 57),Z3910⟩,⟨(R (R u26 Z1312 26) u28 28),Z2341,Z3178,(R (R u26 Z1312 26) u28 28)⟩⟩,⟨⟨(R u12 Z159 12),Z1811,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3510⟩,⟨Z654,(R u101 Z2000 101),Z2797,Z3782⟩,⟨(R u21 Z1077 21),Z2194,(R u121 Z2936 121),Z3973⟩,⟨Z1536,Z2369,Z3236,Z1536⟩⟩,⟨⟨Z405,Z1856,Z2616,Z3570⟩,⟨Z777,Z2043,Z2837,Z3827⟩,⟨(R u21 Z1140 21),(R u12 Z2230 12),(R u121 Z2977 121),Z4107⟩,⟨(R u96 (R u92 Z1633 92) 96),Z2390,(R u124 Z3291 124),(R u96 (R u92 Z1633 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1749,Z2428,Z3318⟩,⟨Z492,(R u37 Z1915 37),(R u20 Z2663 20),Z3665⟩,⟨(R u26 (R u20 Z897 20) 26),(R u57 Z2076 57),Z2887,Z3880⟩,⟨Z1218,(R u101 Z2310 101),(R u57 Z3111 57),Z4141⟩⟩,⟨⟨(R u65 Z118 65),Z1775,Z2465,Z3434⟩,⟨(R u12 Z566 12),(R u37 Z1970 37),Z2768,Z3756⟩,⟨(R u20 Z992 20),Z2158,(R u57 Z2923 57),Z3940⟩,⟨(R u85 Z1487 85),Z2345,Z3183,(R u85 Z1487 85)⟩⟩,⟨⟨Z180,Z1818,Z2565,Z3517⟩,⟨Z697,Z2017,(R Z2803 u117 117),Z3787⟩,⟨(R u21 Z1085 21),Z2201,(R u121 Z2942 121),(R (R Z4054 u27 27) u91 91)⟩,⟨Z1546,Z2373,Z3251,Z1546⟩⟩,⟨⟨(R u65 Z437 65),Z1868,Z2636,Z3613⟩,⟨(R u12 Z788 12),Z2048,Z2841,Z3831⟩,⟨(R u85 Z1158 85),(R u12 Z2241 12),(R u57 Z3010 57),Z4115⟩,⟨(R u96 (R u92 Z1644 92) 96),Z2401,(R u124 Z3295 124),(R u96 (R u92 Z1644 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1754,Z2434,Z3325⟩,⟨(R (R Z509 u76 76) u90 90),(R u101 Z1936 101),(R u124 Z2678 124),Z3707⟩,⟨(R u26 Z903 26),(R u121 Z2100 121),Z2907,Z3884⟩,⟨(R u96 Z1228 96),(R u101 Z2322 101),(R u121 Z3132 121),Z4150⟩⟩,⟨⟨(R u65 Z129 65),(R Z1791 u33 33),Z2482,Z3441⟩,⟨(R (R u12 Z586 12) u28 28),(R u101 Z1985 101),(R Z2777 u53 53),Z3761⟩,⟨(R (R u20 Z1014 20) u28 28),Z2167,(R u57 Z2927 57),Z3951⟩,⟨(R u26 Z1506 26),Z2358,Z3207,(R u26 Z1506 26)⟩⟩,⟨⟨Z288,Z1840,Z2589,Z3524⟩,⟨Z721,Z2023,Z2812,Z3813⟩,⟨(R u85 Z1107 85),Z2219,(R u57 Z2952 57),(R (R Z4058 u27 27) u91 91)⟩,⟨(R u96 Z1582 96),Z2377,Z3260,(R u96 Z1582 96)⟩⟩,⟨⟨(R u65 Z446 65),(R u37 Z1875 37),Z2643,Z3641⟩,⟨Z805,Z2052,(R Z2855 u117 117),Z3841⟩,⟨(R u85 Z1168 85),Z2254,(R u124 (R u121 Z3027 121) 124),Z4122⟩,⟨(R u96 Z1656 96),Z2413,(R u96 Z3299 96),(R u96 Z1656 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1760 u97 97),Z2446,Z3333⟩,⟨(R u12 Z516 12),(R u101 Z1940 101),(R u124 Z2687 124),Z3713⟩,⟨(R (R (R Z933 u81 81) u84 84) u90 90),(R Z2112 u97 97),Z2911,(R (R Z3902 u27 27) u91 91)⟩,⟨(R (R (R Z1282 u81 81) u90 90) u91 91),Z2332,(R u121 Z3144 121),Z4164⟩⟩,⟨⟨(R u12 Z150 12),Z1800,Z2487,Z3501⟩,⟨(R (R u12 Z591 12) u28 28),(R u101 Z1995 101),Z2792,Z3775⟩,⟨(R u85 Z1062 85),Z2188,(R u121 Z2931 121),Z3957⟩,⟨(R u26 Z1519 26),Z2365,Z3232,(R u26 Z1519 26)⟩⟩,⟨⟨Z401,Z1846,Z2593,Z3564⟩,⟨Z771,Z2029,Z2823,Z3821⟩,⟨(R u85 Z1112 85),Z2224,(R u57 (R u26 Z2956 26) 57),Z4103⟩,⟨(R u96 Z1589 96),Z2385,Z3266,(R u96 Z1589 96)⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R u101 Z1895 101),Z2648,Z3652⟩,⟨(R u96 Z813 96),Z2056,Z2862,Z3868⟩,⟨(R u20 Z1188 20),(R u124 Z2261 124),(R u121 Z3039 121),Z4129⟩,⟨Z1726,Z2417,(R u124 (R u96 Z3303 96) 124),Z1726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1734 u33 33),Z2425,(R u124 (R u96 Z3308 96) 124)⟩,⟨(R u12 Z474 12),(R u37 Z1908 37),(R u20 Z2657 20),Z3660⟩,⟨Z883,(R u57 Z2067 57),Z2882,Z3877⟩,⟨(R Z1206 u32 32),(R u37 Z2278 37),(R u124 Z3099 124),Z4137⟩⟩,⟨⟨(R u1 Z104 1),Z1771,Z2458,Z3410⟩,⟨Z556,(R u37 Z1960 37),Z2765,Z3721⟩,⟨Z981,Z2141,(R u57 Z2920 57),Z3911⟩,⟨(R (R u26 Z1314 26) u28 28),Z2342,Z3179,(R (R u26 Z1314 26) u28 28)⟩⟩,⟨⟨(R u20 Z160 20),(R Z1813 u97 97),Z2541,Z3512⟩,⟨(R Z669 u69 69),Z2009,Z2798,Z3783⟩,⟨(R u21 Z1078 21),Z2195,(R u121 Z2937 121),Z3974⟩,⟨(R u96 Z1540 96),Z2370,Z3237,(R u96 Z1540 96)⟩⟩,⟨⟨(R u1 Z408 1),Z1860,Z2618,Z3602⟩,⟨(R u12 Z778 12),Z2045,Z2838,Z3828⟩,⟨(R u21 Z1142 21),(R u12 Z2232 12),(R u121 Z2978 121),Z4110⟩,⟨(R u96 (R u92 Z1637 92) 96),Z2392,Z3292,(R u96 (R u92 Z1637 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1750,Z2429,Z3319⟩,⟨Z503,(R u101 Z1932 101),(R u20 Z2666 20),Z3668⟩,⟨(R u26 (R u20 Z898 20) 26),(R u57 Z2080 57),Z2889,Z3881⟩,⟨(R u96 Z1222 96),(R u101 Z2316 101),(R u57 Z3112 57),Z4144⟩⟩,⟨⟨(R u65 Z126 65),Z1782,Z2472,Z3436⟩,⟨(R u12 Z567 12),(R u37 Z1971 37),Z2770,Z3758⟩,⟨(R (R u20 Z1010 20) u28 28),Z2164,(R u57 Z2924 57),(R (R Z3945 u27 27) u91 91)⟩,⟨(R u85 Z1490 85),Z2346,Z3198,(R u85 Z1490 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1819,Z2567,Z3519⟩,⟨Z698,Z2018,(R Z2804 u117 117),Z3789⟩,⟨(R u21 Z1086 21),Z2205,(R u121 Z2945 121),(R (R Z4055 u27 27) u91 91)⟩,⟨Z1553,Z2374,Z3257,Z1553⟩⟩,⟨⟨(R u65 Z440 65),Z1869,Z2639,Z3620⟩,⟨(R u12 Z790 12),Z2049,Z2849,Z3832⟩,⟨(R u85 Z1159 85),Z2250,(R u57 Z3011 57),Z4116⟩,⟨(R u96 (R u92 Z1649 92) 96),Z2409,(R u124 Z3296 124),(R u96 (R u92 Z1649 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1755,Z2435,Z3327⟩,⟨(R (R Z511 u76 76) u90 90),(R u101 Z1937 101),Z2679,Z3708⟩,⟨Z928,(R u121 Z2102 121),Z2908,Z3885⟩,⟨Z1235,Z2325,(R u121 Z3137 121),Z4152⟩⟩,⟨⟨(R u65 Z130 65),Z1796,Z2484,Z3456⟩,⟨(R (R u12 Z588 12) u28 28),(R u101 Z1986 101),(R Z2778 u53 53),Z3762⟩,⟨(R (R u20 Z1015 20) u28 28),Z2168,(R u57 Z2928 57),Z3952⟩,⟨(R u26 Z1507 26),Z2359,Z3208,(R u26 Z1507 26)⟩⟩,⟨⟨Z334,Z1842,Z2590,Z3545⟩,⟨Z722,Z2025,Z2813,Z3816⟩,⟨(R u85 Z1108 85),Z2220,(R u57 (R u26 Z2953 26) 57),(R (R Z4061 u27 27) u91 91)⟩,⟨(R u96 Z1583 96),Z2379,Z3261,(R u96 Z1583 96)⟩⟩,⟨⟨(R u65 Z449 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2644,Z3644⟩,⟨(R u96 Z806 96),Z2053,(R Z2856 u117 117),Z3854⟩,⟨(R u85 Z1170 85),(R u124 Z2255 124),(R u124 (R u121 Z3028 121) 124),Z4123⟩,⟨Z1712,Z2414,(R u96 Z3300 96),Z1712⟩⟩⟩,⟨⟨⟨Z88,(R Z1761 u97 97),Z2450,Z3337⟩,⟨(R u12 Z517 12),(R u101 Z1941 101),(R u124 Z2690 124),Z3715⟩,⟨Z936,Z2117,(R u57 Z2914 57),Z3906⟩,⟨(R (R u26 Z1309 26) u28 28),Z2333,(R Z3155 u117 117),Z4167⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),Z1801,Z2488,Z3505⟩,⟨(R Z642 u5 5),(R u101 Z1996 101),Z2793,Z3776⟩,⟨(R u85 Z1066 85),Z2191,(R u121 Z2932 121),(R (R Z3965 u27 27) u91 91)⟩,⟨(R Z1524 u32 32),Z2366,Z3233,(R Z1524 u32 32)⟩⟩,⟨⟨Z402,Z1849,Z2594,Z3566⟩,⟨Z774,Z2030,Z2824,Z3823⟩,⟨Z1128,Z2225,(R u124 (R u121 Z2973 121) 124),Z4104⟩,⟨Z1595,Z2387,Z3267,Z1595⟩⟩,⟨⟨(R u12 Z470 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2650,Z3653⟩,⟨(R u96 Z817 96),Z2057,Z2874,Z3873⟩,⟨(R u20 Z1189 20),(R u124 Z2263 124),(R u124 (R u92 Z3088 92) 124),Z4131⟩,⟨Z1727,Z2418,Z3304,Z1727⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
