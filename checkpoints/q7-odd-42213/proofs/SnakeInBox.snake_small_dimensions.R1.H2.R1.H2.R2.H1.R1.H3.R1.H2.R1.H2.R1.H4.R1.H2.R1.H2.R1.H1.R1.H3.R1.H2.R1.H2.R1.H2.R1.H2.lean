import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2569906 : Store4 := (node (node (node (node (node (lf 286725) (lf 4228276247) (lf 122610177917086) (lf 3228003)) (node (lf 96217938927759) (lf 56630687948871) (lf 110016824881924623630434348) (lf 10603446296)) (node (lf 10330573011789929414664) (lf 100949364644900102929432590) (lf 138004414546106) (lf 15302156388)) (node (lf 6912598055) (lf 122060220809366) (lf 3391797) (lf 13422690376))) (node (node (lf 2483101701) (lf 68723570810925) (lf 1876069) (lf 3342701)) (node (lf 10403094675) (lf 44535120453701) (lf 62129856946225) (lf 1015832)) (node (lf 121506572230805) (lf 62127843418185) (lf 3195139) (lf 14227767336)) (node (lf 10994736881380318609442) (lf 6376104027) (lf 3178821) (lf 15772336214))) (node (node (lf 4764803079) (lf 1614019) (lf 130857387704518) (lf 3449251)) (node (lf 46732801187861) (lf 876621) (lf 1007715) (lf 10470015004)) (node (lf 53328528793617) (lf 14430150867) (lf 3375385) (lf 15301640244)) (node (lf 15906218149) (lf 68725718605909) (lf 3244363) (lf 15301853284))) (node (node (lf 40133852209159) (lf 125907840344261) (lf 909419) (lf 3539327)) (node (lf 5838675991) (lf 14832771277) (lf 7852564533) (lf 1335336)) (node (lf 29140078370853) (lf 120960574963860) (lf 3309863) (lf 15302418532)) (node (lf 11215841098488869093392) (lf 53332690034775) (lf 3211609) (lf 11215841098488869093392)))) (node (node (node (lf 1204357) (lf 1396180759832051734) (lf 53332689952801) (lf 3391845)) (node (lf 113811198828687) (lf 98531217821735768159698950) (lf 69826572574823) (lf 426008)) (node (lf 10404369013426501156891) (lf 14027448463) (lf 14020088513050675347516) (lf 1925155)) (node (lf 95668720124038) (lf 53332287348821) (lf 3522869) (lf 14227865684))) (node (node (lf 4630814725) (lf 4228341791) (lf 107598678076771388835266596) (lf 3342703)) (node (lf 12013723795) (lf 99135164195684672269221896) (lf 111225344864161882050265136) (lf 10469310492)) (node (lf 120956816408716) (lf 62127843385361) (lf 3293443) (lf 15435874344)) (node (lf 1925293) (lf 104576584825608357357961242) (lf 3211591) (lf 15301640288))) (node (node (lf 10134560903) (lf 1613893) (lf 1071983720075411622) (lf 3391869)) (node (lf 117108525670533) (lf 1679555) (lf 811059) (lf 10603749406)) (node (lf 10625473221738958618640) (lf 14430134419) (lf 3490073) (lf 917556)) (node (lf 4228259887) (lf 53332555767837) (lf 3375445) (lf 15436054630))) (node (node (lf 40134925950981) (lf 125908377247941) (lf 1958123) (lf 9664004112)) (node (lf 118208171532435) (lf 13758931085) (lf 1040503) (lf 1597475)) (node (lf 55528088969221) (lf 52232775721031) (lf 3457321) (lf 1597552)) (node (lf 3557187603) (lf 53332690001951) (lf 3490139) (lf 3557187603)))) (node (node (node (lf 1335431) (lf 4094124083) (lf 12986944728738600452128) (lf 3359079)) (node (lf 114358941237388) (lf 127008023060679) (lf 69826572574767) (lf 14227767320)) (node (lf 120407194837147) (lf 16040845519) (lf 14020088509751603462204) (lf 1015843)) (node (lf 57727112241161) (lf 53332287348761) (lf 3473719) (lf 15772319828))) (node (node (lf 13221568645) (lf 8523341855) (lf 125909249589412) (lf 3457393)) (node (lf 29139004465171) (lf 114912455614661) (lf 1007733) (lf 116558702215196)) (node (lf 52231030431767) (lf 114912791199944) (lf 3449251) (lf 1015848)) (node (lf 1053944579064430754) (lf 16846151899) (lf 3375433) (lf 917600))) (node (node (lf 11208351879) (lf 46734143692805) (lf 62129454243913) (lf 3506557)) (node (lf 17044108140563) (lf 1794243) (lf 2056403) (lf 10603986974)) (node (lf 319523) (lf 102762974726248130400632900) (lf 3490077) (lf 13423370312)) (node (lf 7449600047) (lf 68725718556701) (lf 3490133) (lf 1015915))) (node (node (lf 40134926082057) (lf 8412670172895966150788) (lf 68727060930661) (lf 117657408552976)) (node (lf 117657878806662) (lf 5436465223) (lf 2056315) (lf 13423108168)) (node (lf 94569074278532) (lf 103366625961301253300994070) (lf 3195179) (lf 1597566)) (node (lf 102266595197074) (lf 69825364418639) (lf 3318163) (lf 102266595197074)))) (node (node (node (lf 873787397950718084) (lf 33539064504349) (lf 6913040483) (lf 3539303)) (node (lf 1543675923) (lf 127008023044231) (lf 110620845065368920025317422) (lf 15435874328)) (node (lf 33537051025429) (lf 53331750412361) (lf 14093884496544365527102) (lf 426024)) (node (lf 10920940888539839889416) (lf 48933972287513) (lf 3277117) (lf 14362083414))) (node (node (lf 13221666949) (lf 565315) (lf 108203214782563847118798886) (lf 3391859)) (node (lf 29138736029701) (lf 110514207752328) (lf 1007735) (lf 126454307012636)) (node (lf 122056462254222) (lf 5704933395) (lf 3358995) (lf 13422362676)) (node (lf 4094009381) (lf 9224371956933029675162) (lf 3490121) (lf 15301697636))) (node (node (lf 13356032135) (lf 97926090784102505085681668) (lf 62129454227497) (lf 3408255)) (node (lf 2080579607) (lf 7315529805) (lf 8389566565) (lf 10604118046)) (node (lf 1368227) (lf 102762974726248130400518164) (lf 3178789) (lf 14362894422)) (node (lf 130853629116558) (lf 121510330736797) (lf 3424599) (lf 1015920))) (node (node (lf 86321394720901) (lf 43435608825863) (lf 62129722466349) (lf 9664552976)) (node (lf 48930482233367) (lf 7449731143) (lf 8523833435) (lf 14362632278)) (node (lf 56628003282983) (lf 103367511432038389123694614) (lf 3326251) (lf 125357748158536)) (node (lf 11363716799950764785700) (lf 122610245099679) (lf 3473761) (lf 11363716799950764785700))))) (node (node (node (node (lf 155655) (lf 4228177943) (lf 122609909481630) (lf 3309923)) (node (lf 113810124972175) (lf 56630687883271) (lf 110016824868412175078228012) (lf 286744)) (node (lf 10330573015638421454856) (lf 14027448519) (lf 68727732019261) (lf 15435874339)) (node (lf 6912532487) (lf 118211594469526) (lf 3424565) (lf 13422788680))) (node (node (lf 4630585349) (lf 68723570810909) (lf 107598678076773038304280644) (lf 3162479)) (node (lf 12013707411) (lf 40136939708425) (lf 62129722499121) (lf 1032216)) (node (lf 121506572230797) (lf 62128917192781) (lf 3227907) (lf 14362001448)) (node (lf 1433773) (lf 6376087635) (lf 3227973) (lf 14362214486))) (node (node (lf 2617434119) (lf 1630403) (lf 130857387704486) (lf 3187075)) (node (lf 46732801122309) (lf 876635) (lf 1007699) (lf 10603487262)) (node (lf 53328528777241) (lf 14698586323) (lf 3408153) (lf 15435874356)) (node (lf 15906218125) (lf 68725718605853) (lf 3293515) (lf 15435915366))) (node (node (lf 40134925950983) (lf 125908377215173) (lf 876643) (lf 9663873040)) (node (lf 5838659603) (lf 15906513101) (lf 7852433461) (lf 426019)) (node (lf 55528357437477) (lf 117112082825364) (lf 3375401) (lf 15435874371)) (node (lf 11216124826914795126800) (lf 69825498701915) (lf 3227993) (lf 11216124826914795126800)))) (node (node (node (lf 1335429) (lf 1396180759026647062) (lf 12986944728738600517712) (lf 3424613)) (node (lf 79724123619464) (lf 118211393167559) (lf 62129856897103) (lf 548888)) (node (lf 10404369013426501148690) (lf 14966972615) (lf 14020088513050675216444) (lf 1925283)) (node (lf 26940786663461) (lf 48934106603593) (lf 3359031) (lf 125358553464916))) (node (node (lf 9463472261) (lf 8523341883) (lf 107598678076773038304034852) (lf 3375473)) (node (lf 1220629) (lf 99135754527523827993837576) (lf 13577312605488510795824) (lf 10469408796)) (node (lf 120956816359564) (lf 62128917192721) (lf 3326211) (lf 876584)) (node (lf 1433763) (lf 14967087323) (lf 3227975) (lf 15435874400))) (node (node (lf 11208302727) (lf 46734412161093) (lf 62129454243941) (lf 3416479)) (node (lf 85771907383428) (lf 1794253) (lf 679987) (lf 109961766567966)) (node (lf 10625756950164884652048) (lf 14698569875) (lf 3522841) (lf 1015860)) (node (lf 7449485359) (lf 68725987057741) (lf 3391829) (lf 15436071014))) (node (node (lf 22541666230281) (lf 125908377182341) (lf 1925347) (lf 9664102416)) (node (lf 118208171532423) (lf 15906611405) (lf 7986798679) (lf 1335363)) (node (lf 55528894341157) (lf 48934106488855) (lf 3506473) (lf 1015875)) (node (lf 483379) (lf 69825498701903) (lf 3178845) (lf 483379)))) (node (node (node (lf 1597575) (lf 8254890043) (lf 12986944728738332016672) (lf 3424615)) (node (lf 114358941237384) (lf 118210990497927) (lf 69826438291535) (lf 14362001432)) (node (lf 120407194820755) (lf 14966972559) (lf 14093884496544902529118) (lf 1335420)) (node (lf 26940786647049) (lf 48934106505241) (lf 3506487) (lf 14227996756))) (node (node (lf 11074117765) (lf 69823216607263) (lf 129757741613220) (lf 3482023)) (node (lf 46732801122323) (lf 110514274869385) (lf 958563) (lf 117658213859356)) (node (lf 122606218043535) (lf 1728595) (lf 3514795) (lf 1032232)) (node (lf 3288703013) (lf 14967070875) (lf 3408201) (lf 1015904))) (node (node (lf 13355835527) (lf 55530236715013) (lf 62129454243881) (lf 3539325)) (node (lf 1677910035) (lf 1053962173398220994) (lf 1859795) (lf 125354929586206)) (node (lf 417827) (lf 102762089264516544363790356) (lf 3211553) (lf 14227767363)) (node (lf 11745419407) (lf 68725718491165) (lf 3539285) (lf 1925244))) (node (node (lf 110510650499207) (lf 1630279) (lf 62129722662989) (lf 9664462864)) (node (lf 117658348609670) (lf 6376005711) (lf 8523849851) (lf 14227767331)) (node (lf 125355399856260) (lf 103367511432038939215151126) (lf 3244331) (lf 116561655005256)) (node (lf 33538661834773) (lf 69825364418591) (lf 3375457) (lf 33538661834773)))) (node (node (node (lf 1089541) (lf 68723570860085) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 1812111379) (lf 7896134315035445444742) (lf 110621361574202983892762670) (lf 876568)) (node (lf 85837127663781805736280084) (lf 62127843434569) (lf 14093884494345342271550) (lf 548904)) (node (lf 10920940892388331929608) (lf 53332287234073) (lf 3211583) (lf 125358687682646))) (node (node (lf 13221798021) (lf 581699) (lf 108203214755541699262988326) (lf 3506547)) (node (lf 46730922074117) (lf 114362699792520) (lf 974947) (lf 10469859356)) (node (lf 122056462221454) (lf 6107619411) (lf 3490067) (lf 14227767348)) (node (lf 7315234853) (lf 1810525) (lf 3539273) (lf 15772450916))) (node (node (lf 7305658333200028598407) (lf 97926681079912863791333380) (lf 57731139051561) (lf 3441023)) (node (lf 47830836387863) (lf 6241755205) (lf 8389566549) (lf 10604216350)) (node (lf 1466531) (lf 121510330785989) (lf 3227941) (lf 786499)) (node (lf 62125695688745) (lf 121510666338508) (lf 3473751) (lf 1032304))) (node (node (lf 95118293082253) (lf 56630687899719) (lf 68726792429645) (lf 9664692240)) (node (lf 18143619751945) (lf 5302181903) (lf 8523833403) (lf 786467)) (node (lf 2751782919) (lf 118211661586583) (lf 3178801) (lf 126457259802696)) (node (lf 11363716799950764785684) (lf 122609976598687) (lf 3490145) (lf 11363716799950764785684))))) (node (node (node (node (lf 9518817198302440767492) (lf 1396149972701069334) (lf 53332690051153) (lf 3342691)) (node (lf 96217938911367) (lf 98530627489893313900199942) (lf 130307833036972) (lf 1335320)) (node (lf 10330573015638421438472) (lf 14966989007) (lf 68726792364093) (lf 15436374118)) (node (lf 88859811084653856798556166) (lf 122060220711062) (lf 3473717) (lf 13422805064))) (node (node (lf 2483200005) (lf 11658617006051033448476) (lf 107598678076773038304280612) (lf 3211631)) (node (lf 14161191059) (lf 44535120437257) (lf 13577312605488510992464) (lf 86871887822876)) (node (lf 86321998758028) (lf 62128917192777) (lf 3252619) (lf 786472)) (node (lf 1417379) (lf 6376087579) (lf 3293509) (lf 14362312790))) (node (node (lf 4764917767) (lf 1728707) (lf 127008761233574) (lf 3219847)) (node (lf 83417800140907063963435012) (lf 12175328519692063703106) (lf 1007667) (lf 10603528222)) (node (lf 53328528777233) (lf 14295916691) (lf 3424537) (lf 876596)) (node (lf 1433647) (lf 53332555767885) (lf 3342667) (lf 15772467302))) (node (node (lf 22541666164741) (lf 117111478853765) (lf 1007723) (lf 85771570872336)) (node (lf 5838725143) (lf 14832738501) (lf 8523800679) (lf 1335348)) (node (lf 29139809902597) (lf 120960574849172) (lf 3408169) (lf 15436636262)) (node (lf 434227) (lf 53332690001999) (lf 3391835) (lf 434227)))) (node (node (node (lf 1597573) (lf 1396180759831953430) (lf 106389051217826615441096736) (lf 3457381)) (node (lf 936828446616682632) (lf 127007486189767) (lf 62129856897071) (lf 1597464)) (node (lf 87421711769747) (lf 16040714439) (lf 14020088513050138345532) (lf 917539)) (node (lf 22542605918217) (lf 48934106603545) (lf 3408183) (lf 126458065109076))) (node (node (lf 10000343173) (lf 4228243487) (lf 129757741859012) (lf 3408241)) (node (lf 29138736029715) (lf 99135754527527676485877768) (lf 13577312605488242360368) (lf 10469531676)) (node (lf 52231030448159) (lf 114912858284177) (lf 3350935) (lf 1925160)) (node (lf 1532079) (lf 16846135515) (lf 3293511) (lf 876640))) (node (node (lf 13355786375) (lf 55530505183301) (lf 57731273498697) (lf 3441021)) (node (lf 116558232961156) (lf 1695939) (lf 111830139851395718072385586) (lf 116558836432926)) (node (lf 1335331) (lf 1744981) (lf 3277083) (lf 1032244)) (node (lf 4228243495) (lf 68725987057693) (lf 3424597) (lf 917611))) (node (node (lf 40133852274697) (lf 7822338331541218279556) (lf 2056427) (lf 109960827043856)) (node (lf 86871553228934) (lf 15906480269) (lf 974951) (lf 1597603)) (node (lf 55528894275589) (lf 52232641470535) (lf 3522857) (lf 1597564)) (node (lf 417811) (lf 69825498701855) (lf 3244381) (lf 417811)))) (node (node (node (lf 1335443) (lf 8254873627) (lf 12986944727638820388896) (lf 3457383)) (node (lf 114358941221000) (lf 127007083520135) (lf 69826438291503) (lf 786456)) (node (lf 981886983952621714) (lf 16040714383) (lf 14093884496544902529086) (lf 1032227)) (node (lf 57727112224777) (lf 53332287332425) (lf 3522871) (lf 14228095060))) (node (node (lf 13221601413) (lf 11732696719070832476190) (lf 1892455) (lf 3506545)) (node (lf 29139004497941) (lf 114362699792580) (lf 958547) (lf 10469769244)) (node (lf 87421510402190) (lf 5839167571) (lf 3547567) (lf 548916)) (node (lf 4094042157) (lf 14698569883) (lf 3424585) (lf 1032288))) (node (node (lf 11208417415) (lf 55531042086981) (lf 57731273269289) (lf 3359103)) (node (lf 47830433718291) (lf 5436448837) (lf 1859763) (lf 126454441230366)) (node (lf 811043) (lf 102762974726248130400632852) (lf 3244321) (lf 14228676692)) (node (lf 16040452263) (lf 105180088500219139439820828) (lf 3359063) (lf 1032299))) (node (node (lf 110510650499205) (lf 47834058006599) (lf 68727060930637) (lf 125353990062096)) (node (lf 18143619768341) (lf 7449747535) (lf 8389615707) (lf 14228414548)) (node (lf 1368103) (lf 103367511405016791359471638) (lf 3260715) (lf 117661166649416)) (node (lf 33538661720085) (lf 105784551419033653416149022) (lf 3408225) (lf 33538661720085)))) (node (node (node (lf 872488965) (lf 68723570860061) (lf 15504023779) (lf 3244397)) (node (lf 82814444134824463330082835) (lf 8486430125394151096454) (lf 131407344681134) (lf 1925144)) (node (lf 85837127663781805736230924) (lf 62128917192783) (lf 3162371) (lf 1597480)) (node (lf 10920940892388331913224) (lf 12691792317210438565960) (lf 3277119) (lf 126458199326806))) (node (node (lf 1105927) (lf 680003) (lf 108203214782563847118569510) (lf 3539315)) (node (lf 46732801155093) (lf 114362699776136) (lf 974931) (lf 10469900316)) (node (lf 53328528793629) (lf 5839151123) (lf 3178773) (lf 14362001460)) (node (lf 7315365933) (lf 68725987057755) (lf 3162443) (lf 15301738596))) (node (node (lf 1122313) (lf 97926681115943859833552900) (lf 62129453998121) (lf 3473791)) (node (lf 1677910023) (lf 7315497029) (lf 8389566517) (lf 10604232734)) (node (lf 1859747) (lf 121510330671253) (lf 3211559) (lf 1597536)) (node (lf 62125695672361) (lf 121510666272924) (lf 3490135) (lf 1032316))) (node (node (lf 112710479126669) (lf 47833655336967) (lf 68726792429613) (lf 9664708624)) (node (lf 10330320810210796666888) (lf 7449862223) (lf 8255135803) (lf 1335392)) (node (lf 6912548903) (lf 122609976533143) (lf 3211569) (lf 13422649416)) (node (lf 11363716796102272647188) (lf 122610177982670) (lf 3514795) (lf 11363716796102272647188))))) (node (node (node (node (lf 1106053) (lf 1396180759832051750) (lf 53332690051105) (lf 3375461)) (node (lf 113810124955783) (lf 98531217785703672605851654) (lf 1957999) (lf 327704)) (node (lf 10404224882845128286226) (lf 16040730831) (lf 14020088513050675347548) (lf 876579)) (node (lf 127005338427527) (lf 999917328870719638) (lf 3506485) (lf 117661971955796))) (node (node (lf 4630683653) (lf 11658900734477227884572) (lf 107598678058756990325784612) (lf 3285391)) (node (lf 10403111059) (lf 99135754527527676485877828) (lf 13577312605488510992432) (lf 10469269532)) (node (lf 120956816408724) (lf 53331750363153) (lf 3260675) (lf 15301640232)) (node (lf 1532077) (lf 8255135771) (lf 3342661) (lf 14362329174))) (node (node (lf 4765048839) (lf 1859779) (lf 130857387475110) (lf 3375485)) (node (lf 117108525670547) (lf 1695949) (lf 811091) (lf 10603626526)) (node (lf 53328528744465) (lf 14698602707) (lf 3473689) (lf 1925172)) (node (lf 3288719399) (lf 68725987057749) (lf 3359055) (lf 15435956326))) (node (node (lf 40133852209157) (lf 125907571875973) (lf 1941739) (lf 86871082516496)) (node (lf 5838659591) (lf 15906480325) (lf 8523800663) (lf 548899)) (node (lf 55528894308389) (lf 1761367) (lf 3424553) (lf 917571)) (node (lf 3959857203) (lf 69825498701911) (lf 3440987) (lf 3959857203)))) (node (node (node (lf 1204359) (lf 4228358203) (lf 12986944728738600517664) (lf 3539301)) (node (lf 936828446616682632) (lf 113812943986823) (lf 69826572574799) (lf 13422362648)) (node (lf 102815008792731) (lf 13893165199) (lf 114852565098911132447113276) (lf 1335408)) (node (lf 57727112241189) (lf 53332287348809) (lf 3424567) (lf 14227955796))) (node (node (lf 11074084997) (lf 8523341871) (lf 129757741858980) (lf 3441009)) (node (lf 46730922074131) (lf 99135754527527676485861384) (lf 13577312604388730732592) (lf 109961632350236)) (node (lf 52231030431771) (lf 114912724066449) (lf 3416479) (lf 917544)) (node (lf 1925295) (lf 14832853147) (lf 3342663) (lf 1925216))) (node (node (lf 10134610055) (lf 55531042054213) (lf 57731273498665) (lf 3473789)) (node (lf 1237015) (lf 1794255) (lf 2056419) (lf 117658348077086)) (node (lf 303139) (lf 51132995510293) (lf 3293467) (lf 13422362691)) (node (lf 7449468967) (lf 68725718556749) (lf 3473749) (lf 1925232))) (node (node (lf 40134926016521) (lf 8412634141899923931268) (lf 1941613) (lf 116557896908816)) (node (lf 117658348609682) (lf 1695823) (lf 974935) (lf 13422362659)) (node (lf 88255274378863047984037892) (lf 103367511432038939215151174) (lf 3162411) (lf 1032259)) (node (lf 12550824083) (lf 69825364451415) (lf 3211615) (lf 12550824083)))) (node (node (node (lf 1597587) (lf 137451504287898) (lf 1859683) (lf 3506535)) (node (lf 1204243) (lf 127008023109831) (lf 69826438094895) (lf 15301640216)) (node (lf 1286173) (lf 1712209) (lf 14093884496544902398014) (lf 1335422)) (node (lf 10920940892388331929636) (lf 53332287332377) (lf 3178813) (lf 14228111444))) (node (node (lf 11074183301) (lf 1597507) (lf 108203214782563847118798918) (lf 3359091)) (node (lf 46731190542357) (lf 936859236700815496) (lf 958515) (lf 125354795368476)) (node (lf 122056462254230) (lf 6107603027) (lf 3383707) (lf 1597492)) (node (lf 7315267629) (lf 16846119067) (lf 3457353) (lf 126459138850916))) (node (node (lf 13355901063) (lf 55531042021381) (lf 62129454227529) (lf 3383707)) (node (lf 17044108140551) (lf 6241787981) (lf 137454121795762) (lf 10604077086)) (node (lf 1351843) (lf 102762974708232082422267924) (lf 3293473) (lf 14362001475)) (node (lf 16040452239) (lf 121510733455517) (lf 3408215) (lf 1925246))) (node (node (lf 109960357789828) (lf 56630151028807) (lf 68727060930605) (lf 126453501706256)) (node (lf 13745439023113) (lf 6375989319) (lf 8389615675) (lf 14362001443)) (node (lf 3154452519) (lf 103367511432038939215052822) (lf 3309867) (lf 13422559304)) (node (lf 11363464594523139899412) (lf 105785658228184424664121374) (lf 3440993) (lf 11363464594523139899412)))) (node (node (node (lf 1409359877) (lf 33538661785629) (lf 8634112179769926238370) (lf 3309933)) (node (lf 10134659219) (lf 1646665) (lf 62129856946257) (lf 917528)) (node (lf 86322065875085) (lf 53331750395977) (lf 3187075) (lf 13422362664)) (node (lf 483375) (lf 1794139) (lf 3547567) (lf 14362173526))) (node (node (lf 2617319431) (lf 811075) (lf 127008828350631) (lf 3252619)) (node (lf 29139004465157) (lf 647245) (lf 974899) (lf 10469998620)) (node (lf 53328528793625) (lf 6107586579) (lf 3227925) (lf 786484)) (node (lf 11611185293) (lf 53332555816989) (lf 3195211) (lf 15301836900))) (node (node (lf 22541666164743) (lf 117111747322053) (lf 893035) (lf 3506559)) (node (lf 47830433718279) (lf 14027432133) (lf 7852564565) (lf 327715)) (node (lf 1351717) (lf 120960574963908) (lf 3227943) (lf 15301640259)) (node (lf 62125695639569) (lf 1826911) (lf 3539287) (lf 62125695639569))) (node (node (lf 87420906365063) (lf 56629748359175) (lf 110016382146554406048989228) (lf 10469212184)) (node (lf 10330573015638421454868) (lf 7449731087) (lf 16846119099) (lf 15301640227)) (node (lf 56627600613383) (lf 122060220809414) (lf 3375413) (lf 15772221512)) (node (lf 11363716799950764670996) (lf 122610177982622) (lf 3539297) (lf 11363716799950764670996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7e13d838f06dd 0x15162a286410bed 0x1f8e07f87e1881e 0x1f961cb80bd078e) (w 0x8c43f3c4f30a2d 0xcd41b947e989d2 0x141c26183508fd7 0x12f426185168fdb)) (q (w 0x1fc632586088fdf 0x12f41b847f38c5a 0x14dc2ea837186ee 0xdc21bbc1030a82) (w 0x7ea3fac3e90722 0x79427187f7817a 0x1fee32b85d48ff3 0x1ffe1b887fd8b62))) (q (q (w 0x1504400c6570b15 0x79407f82091007 0x1fa2403c0bd100b 0x192c324480987da) (w 0x141c406c5f51017 0x81a408c40f101f 0x5bc0d0822f02ee 0x147c29285590ae6)) (q (w 0x13a4002851d0a46 0x3841c680fe8ab3 0x205624485149027 0x82240bc7fb0a81) (w 0x196c2c98517098a 0x17642ee85310a66 0x12fc26583729033 0xe406380189037)))) (q (q (q (w 0x82240ec35f06c2 0x195c32a481f83ca 0xd8a411c6471043 0x202c316482584ca) (w 0x20a62528507104f 0x1fd2415c0b503f5 0x106421b47f581b6 0x175432b85c8905b)) (q (w 0x20c632285be905f 0x1954419c6570be5 0x133241bc413106b 0x160a41cc5370c6e) (w 0x18cc2ed483b8c82 0x20042bf483d8c2a 0x210632585ca907f 0x98c15c48438bea))) (q (q (w 0x211e41985d4908b 0x42a424c5fd0bf5 0xe0a085c3a7042a 0x19042e642158522) (w 0x212e2618512874f 0x190c2cb484d86de 0x214612f8364909f 0x7da429c58b040d)) (q (w 0x18aa0fbc1ff096e 0x215630881ff8cae 0x170a2a8c5330aa1 0x68416285770be2) (w 0x2166051801890af 0xbee17d82ff1099 0xbfe1a984b506b1 0xd4e0d0852d0af1))))) (q (q (q (q (w 0xb4a2bcc4c9084d 0xaea426c3d707b2 0x160242dc2b905be 0x17f42c3485d8c96) (w 0x18cc2e7485f8ba2 0x109c1ab88618c1a 0x2196149838290c7 0x1742433c4710d2d)) (q (w 0xf1c35048698bfa 0x21b632b861090d7 0x13e428b486f8c0e 0x15de2bb81a090e3) (w 0xb4a0ffc1ff0ca9 0xdca32ac3ab05ca 0xf3408e48738fde 0xa5c1468774823b))) (q (q (w 0x6240d681f090eb 0x20ec326487782b2 0x88c28581fb1077 0x21e626e80b5079a) (w 0x1e12426c84d1039 0x21ee0f2887909e6 0x142a43ec6410c99 0x21ec3c1487f9076)) (q (w 0xd0442686af0e72 0x90c3bf829b0ee6 0x142a3bfc05902b2 0x1e94279887b879a) (w 0x160c298864d0f4e 0x1384391816703ee 0x220e11187a49103 0xd941a182eb05a5)))) (q (q (q (w 0x7040b8803706c6 0x1e6c131842d0862 0x1cf405a88831102 0x135a440c7a102b2) (w 0x3241b24883875a 0xb4c00c83d904be 0x22164268343068a 0x1e843c388810d66)) (q (w 0xe5c43a877f0522 0x1640ac82430736 0xf644284875887e 0x21d4148869290a3) (w 0xd8c32a83609103 0x6b41d885008cab 0xe543484887835e 0x19541c048898d1e))) (q (q (w 0x7ec06780ab0cab 0x14c42c585830416 0x142c323864d0a6e 0x13a433f83cd0446) (w 0x213426e84f303ca 0x1a7435086890d46 0x56412188890682 0x1a4c14b805902ea)) (q (w 0x1a5a43ac8751102 0x22062378471085e 0x222e2c0864b0ac9 0x21d41c883890d21) (w 0xc2c1d983fc911b 0x10c2447c13b026a 0x59c34b889184c6 0x13fc26b489382be)))))) (q (q (q (q (q (w 0xf3443f81f8912b 0x19fa44bc4dd0446 0x7942798897110a 0x1a2435186a11126) (w 0x1a3c449c28d0d0e 0xe3c1c8888d0d3a 0x1640ac824310ea 0x13cc3514875887e)) (q (w 0x225e1f386a2911b 0x1640ac82431125 0x2162449c69d087e 0xf741af83610072) (w 0x216608b815909ae 0x13bc2ea889706dd 0x191c446850a9133 0x13741e688990a6e))) (q (q (w 0x90c42c83330d42 0x1a8242cc05904e6 0x7940fd488d8446 0x2ac32685310b06) (w 0x13741e683610a16 0x134427886a107ba 0xd9c14d82cf10b2 0x223408b80590486)) (q (w 0xe404f801889a3 0xec41af83610702 0x195242cc341075a 0x195643b80a90146) (w 0xd04169885909ae 0x90c2688693052e 0x21d421f805902b2 0x134634488930d3a)))) (q (q (q (w 0x140232ac3410ca9 0x135c446c189035a 0xb2c14d83410caa 0x56412184d1058e) (w 0x224c34e843f00b2 0x22360ac888c89a3 0x49a44cc13b0d01 0x3c4064813b022a)) (q (w 0x45640e83450032 0x2204250815f032d 0x15ac32f85070a26 0x17ec32585330c92) (w 0x4541dd840b0bea 0xa5c185869307ce 0x13cc2748243059e 0xa6c1a0884c822b))) (q (q (w 0x17ee02c81590486 0x1374192845d0229 0x6b435186a10d3e 0x1640ba81590312) (w 0x1a243478875087e 0x134433f85fb061e 0x456343869d1126 0x196c268c6410bb1)) (q (w 0x16d2440c36f103b 0x226e2fb88938c82 0x227e209889d855a 0x163e32d86410b1d) (w 0x148a450c517040e 0x142b988a38c7e 0x219e2168866914b 0x1212453c42d0d2d))))) (q (q (q (q (w 0x22a621684310382 0x18bc2b3c6410acd 0x1702456c1971157 0x228e16280051146) (w 0xf2c407c80f0815 0x192428548af88ea 0x203428548b18a5e 0x22a245ac4151167)) (q (w 0x7940fc48b784d6 0x22ee31f85c09173 0x139c45ec3e706dd 0x93c23788a6917f) (w 0x191c1a885070492 0xdbc2ea85370b92 0xcd427383e709e6 0x16ca453c3c709b6))) (q (q (w 0xa9c460c5cb0c96 0x1a8445386a29187 0x21d421f82730d22 0x79410348a7822a) (w 0x14ae296852a918b 0x18241a884c70845 0x1402296c52f0b96 0xdec43b84d7076e)) (q (w 0x16409c813b014e 0x197c424840a86f7 0x182640483ed076f 0x1a8c304837b0d01) (w 0x21d421f81ad03a6 0x1a841e386930d3a 0x1a7c19281150d22 0x1640ac8189114e)))) (q (q (q (w 0x141c24f851290ef 0x17cc323865b0816 0x17542ec85370a62 0x13cc26d83c706de) (w 0x1a8c35084e707ce 0x11bc43348a7866a 0x17762fe85dc90cf 0x59c0cb48c78b26)) (q (w 0x1a4c453869e9193 0x1a4443b868f0522 0x21de1398875022a 0x219c35184f30a0d) (w 0x1a1c22e82a70492 0x192421f82730d42 0x14c42da85f50a5e 0x1a7c192840b0bee))) (q (q (w 0x219e43a887707be 0x1a3c14888a70d25 0x1a4443a827310ce 0x1a22433c69f022a) (w 0x21ac433487789c6 0x45608a869110ee 0x13a41f682311141 0x57c0fe486789e6)) (q (w 0x229e0ac818890ef 0x7940fe48cb80b2 0x233e1928414919b 0x103a468c33506a9) (w 0x3841b848d39166 0x235e463820a91ab 0x236607081e506e2 0x16e246dc4e707ce))))))) (q (q (q (q (q (q (w 0x237e2b588dd8bfa 0x4142a5c5350a95 0x238e195841291c3 0x1932472c24f06a1) (w 0x141c17f88e7874e 0x10bc218846f0492 0x130c1aa48e989b6 0x14cc32685d10a16)) (q (w 0x160e2c185870a62 0x23ae29285230009 0x160a429c53710a5 0x17341aa458389b6) (w 0x7ec32684cb0a62 0x23b626d85830a16 0x23be17f88c10551 0x57c0b388e90f35))) (q (q (w 0xd5441788bc91e3 0xd5245ec33509ce 0x16042e581fd0996 0x1f863f0810491e7) (w 0x40a47ac45b0555 0x1c447a48f780d6 0x1ce4127874091eb 0x23ee06780fe91f3)) (q (w 0x15b247ec2dd0a0d 0x14d42ca456d8a6a 0x1d2247fc2070b2b 0xab2480c74108e2) (w 0x1c4481c32508ba 0x233605e88cc920b 0x133229ac5350b11 0x23ba483c23d047e)))) (q (q (q (w 0x1de401488ef864a 0x14010816d0f7a 0x15cc2928523120e 0x34c22f814f0342) (w 0x141c466822f01ba 0x19342c382070416 0x14c4299858b0c6e 0x17242e685d10a6e)) (q (w 0x8840f284e909b6 0x2f427988ed0436 0x9443bc4523878e 0x22940d0452584ae) (w 0x14bc2d982a68b9b 0x1d243248457064a 0x1ce448088f90a0e 0xd622e8c3c709b6))) (q (q (w 0xf1c26d81750a46 0x148e27985d1017a 0x18de283883b1199 0x1e0438f847102ce) (w 0xf1c26d8523049e 0x9cc43a84f30ba2 0x17dc2054523822a 0x16d41bd853107be)) (q (w 0x219c15686d306f7 0x11740d681d300e2 0x62439381e5064a 0x1d043dd87790f7a) (w 0x5d40ac82730a46 0xa4443a843f00b2 0x18da291c115078e 0x5c401d842d08de))))) (q (q (q (q (w 0x136c0ac81890346 0x13cc05e88e902be 0xab41bd86c68ba3 0x1c40d681d30c12) (w 0x1c640c4832508ba 0x174439c87470e92 0x1640ac82730a46 0xa4408a8875087e)) (q (w 0x57c479437b878e 0x16cc124852f0862 0x2f43ed890311de 0x1e14399874d00e2) (w 0x23ca291c3c709b6 0x92421845d1817a 0x172c2e882ff02be 0x160c0fd4609817a))) (q (q (w 0x148a31bc4db0b07 0x21d421f827306f6 0xd62291c291022a 0x115c192824f1186) (w 0xdec3c287db0f82 0x45443a8273017a 0x148c1e384db0522 0x148e2b981a086b3)) (q (w 0xd522b9c4c9040d 0x12f4324c50711ce 0x141a452c4db0972 0x172432383550986) (w 0x130421148c389b6 0x23ce22d87bc91df 0x18c22e0c5c10589 0x241e2fc86318c66)))) (q (q (q (w 0x1d32484c89b054d 0xa9a1acc35906f6 0xee21bdc24f08ae 0x192c2a143b98222) (w 0x2436082890b8b02 0x7f2487c02f00ed 0x201a488c4e3017a 0x201e27480d90462)) (q (w 0x151c489c6330b6d 0x201e09f8806922b 0x172e29785cb05fd 0x1b6038806d0cd1) (w 0x832304c64b0c11 0x156248bc4e901b2 0x21042a1491982ca 0x147c28e80049237))) (q (q (w 0x147e40386da8a3b 0x246248bc231122d 0x3740dc891982ce 0x1fe4466822b01a6) (w 0x162c2c082070416 0x16c42d985370a5e 0x1c448184e303ca 0x5d413987310e96)) (q (w 0x1f44148878310ea 0x13a43ec876b0e22 0xd6608a83590fba 0xdd448ec7fb0afd) (w 0xcd427780e1119a 0x18cc2b4491f89c6 0x247a490c5470ad3 0xdd248fc87504e6)))))) (q (q (q (q (q (w 0x13bc0708813102e 0x18242eb4813866a 0x59c1ba84070f7e 0x13bc07088d91026) (w 0x5d4139891f0e62 0x1e9419a8875087e 0x1d2c05e84e306b2 0x235c1ba4609822a)) (q (w 0x13bc07081e51027 0x188a48fc335102f 0x127c24c8225109e 0x83c22f81d105ea) (w 0x141c3f38513037a 0x191c32d840b0a16 0x176429b85310be6 0x22f445f80b70baa))) (q (q (w 0x1d3427984e707ce 0x136c43a843504e6 0x2442298c335078e 0x14c22ecc14f02a6) (w 0x21d40ba8273123e 0x14bc2c6820a8a63 0x23c444785d1019e 0x5640c4872303a6)) (q (w 0x2f426d805902ea 0x1e9c27481e509e6 0x1e9c0f288670d9e 0xf1c43a843f02ea) (w 0x1cf408a83590a62 0x18241ac81150a62 0x14c619a88be86b3 0x81610684bf0409)))) (q (q (q (w 0x2462106c90b03f9 0x34c06e822b03ba 0x82c103819b0332 0x14dc299858b0ad6) (w 0x13a448185b10b72 0x14ce0f2807108ba 0x1c8c39e87750f4e 0x17463ab86f70f3e)) (q (w 0xd82304c1e50415 0x2362311c0ab0776 0x17cc207484f89de 0xdd4265820a917b) (w 0x23c6135843091b3 0x236248cc4cb06e9 0x1756277858b0baa 0x41246cc8db0f2d))) (q (q (w 0x9cc46c491f8172 0x1cec08a887502ea 0x14cc3cb48d986b2 0x1e3c3a986f304e6) (w 0x116c0cc49238ee6 0x248c3c9492582ce 0x1cec08a887502ea 0xd6446c87870522)) (q (w 0x14dc2c5820a91b3 0xd6446c87209247 0x1aec29986bc91b3 0x213435486a70d5a) (w 0x9cc1218189035e 0x62602c817502b2 0x1dac39885330fb1 0x62443c87d10e22))))) (q (q (q (q (w 0x6260ba827303ca 0x195426b88591119 0x6261a081888a67 0x13cc26b87d30ca9) (w 0xd043bf818909e2 0x1641218291052e 0xd6408a8875087e 0x236c3d2418991b2)) (q (w 0x90c442829a86b3 0x1e8432ac05902b2 0x213608681268eff 0x1e8c3bf828d0ba1) (w 0x79446d88790d66 0x6241ac84f311b2 0x9cc0ba8875022a 0xd6603d80908313))) (q (q (w 0x7ec2e8c4c50a15 0x195414885fa8eff 0x1841e588a28bf7 0x3fc08184150172) (w 0x105419287848cab 0x14bc3d385f50522 0x7ec2618581102e 0x9cc05a822310f2)) (q (w 0x1052297c4dd03ca 0x38419285d51066 0xa5c14687a70f0a 0x9cc29786c10bf6) (w 0x236408a887502ea 0x17cc32a452f8fae 0xcf42ea85370a82 0x1e1440b80e1064a)))) (q (q (q (w 0xbbc14b828d0f4e 0xf341de86c10bf6 0x21d40ba82730a5e 0x1c543ea88d9022a) (w 0x7f2297c7d70ede 0x9240af82a901f6 0x11c43e088a9085e 0x16c4323850708de)) (q (w 0x101c2ea85370afe 0x213c07083250986 0xa343d38785102e 0x1b042fd82c7052e) (w 0x1f6c26e852f0286 0x6240f287dd0fae 0x21d421f817504e6 0x104a0c4c8d9022a))) (q (q (w 0x40a297c371108e 0xf9c3994537922a 0x4ec36345818e46 0x176c1b887f5019e) (w 0xf9c48285b70c66 0x1ce438c874d0e92 0x21d413981890e7a 0xa5c187830b022a)) (q (w 0x23842ff45b7851a 0x6243a385328cab 0x90c0ac829b0682 0x16446c85b7087e) (w 0x103c1f3874c82b3 0x195c0a183cd0be6 0x3842fd85d50d56 0x62439e874b0e8e)))))))) (q (q (q (q (q (q (q (w 0x45443a827302ea 0x23640ac82910b6e 0x19442c3877e822b 0x195c2b1415989ba) (w 0x49a21fc58b0313 0x13bc40945338222 0x88c06085828b17 0x11c4283458389ba)) (q (w 0x17560f288668b6f 0x17ee23b82210a11 0x102a3bfc88709ad 0x20c42f74813908e) (w 0x7fc2534817858a 0x12440ed88318a26 0x216641f81fa9067 0x10c4433c2e7085d))) (q (q (w 0x2216124836490eb 0xd42443c1150f69 0x22ac0cd488d91ce 0x236e01782bc91b3) (w 0x160a470c34106c5 0x1324212458387a2 0x182c493c1fd122b 0x19342cf86410b12)) (q (w 0xd3c0fe45898ca6 0x141c212842b0992 0x1374323857f0c0e 0x167e238845902ce) (w 0x11740cd89210209 0x1c40cd492980e2 0x131c21b492b88ba 0x24be2448512925b)))) (q (q (q (w 0x12b2498c3d106a9 0x196a499c51303fe 0x107422249358c82 0x24e646082ae926f) (w 0xe0a43ec87d0c15 0x20bc1aa493b8692 0x17f430b482f8fd6 0x24f626f83568c2f)) (q (w 0x12722dcc6170b71 0x125442b4617861a 0x1904317493f8926 0x250e30984a71283) (w 0x10e24a2c62b0959 0xfcc3f449439286 0x25263f984a6928f 0x108a305c6410c15))) (q (q (w 0x24d4309486190c2 0x24ce2798932926b 0x184230ac6330c29 0x11c428441898312) (w 0x252e152842a8c23 0x16d2306c6330c19 0x9cc22245b59282 0x43c10b463382ea)) (q (w 0x207640e87ea9283 0x25363d1827b0f01 0x3941f9881d128d 0x134222481d89de) (w 0x253e19482ae928f 0x19f2295c52b0009 0x24a4a8c7db03be 0xf44285495380fe))))) (q (q (q (q (w 0x255e20c843892ab 0x129a4acc2950575 0x77c34f495b8912 0x77c3c946638cc6) (w 0x3c077495d8cde 0x190430940ef81e6 0x138c060893081e7 0x190619a882e8c27)) (q (w 0x168a417c27b06dd 0x22ee12d82c51176 0x1efa4afc47108ea 0x7c24b0c783049e) (w 0x11b4280415b82b6 0xa76121829c83e3 0xa6a20fc247083d 0x904138429b8486))) (q (q (w 0x9b6120826c84e3 0x1272137c24104dd 0x119c242446d88d2 0x5c60ab8170890b) (w 0x185a0b9c15702e5 0x117c241449d88d2 0x120622f84808907 0x61223fc45f08fd)) (q (w 0x8e412e418582a2 0x96e11c825a84bb 0xa22142c23b0509 0x8ec14342898476) (w 0x96611c8258850f 0x126224dc4610935 0x118c20d449988c2 0x5be0a7816e8837)))) (q (q (q (w 0x14c2280c4e31199 0x13ac3ef45318712 0x1f7e1cd89048c2f 0x2062466c4db1261) (w 0x13842c4481989d2 0xbee1f882fa8b13 0x1922450c4e91141 0x117c4af464989b6)) (q (w 0x24c6230893e920b 0x122acc14f0ab1 0x148400245298a52 0x1629380048a43) (w 0x272293c5390139 0x15bc0d0409d8a76 0x14ee2b881a08a73 0xb120d0c5750341))) (q (q (w 0x16fc162456f8b7a 0x15d62e182c48ae3 0xc02162c5c50589 0x17941d443018b8e) (w 0x16fe2f483a88b7b 0x106a1d4c5e70751 0x181420d45c38c02 0x106e301841a8b8b)) (q (w 0x13322e3c6390999 0x18ec26645e58c7a 0x149e32b8526899b 0x16f2180c6570601) (w 0x192c2e345bd8c96 0x15262fe85488b8f 0x16fa04ec5fd0139 0x190c29c45bf8bfa)))))) (q (q (q (q (q (w 0x15be321856e8a73 0x14ea290c6450a41 0x19142b8453b8c8a 0x14fe31f853e8ae3) (w 0x157a2adc63f0ab5 0x18fc2d1455f8c7e 0x16ae31f85aa8b47 0x170a2f1c63f0bc5)) (q (w 0x189c00245c38c7e 0x68631381a0800b 0x155a2a7c5f10a9d 0x17c42d245578be2) (w 0x16b62f885ac8b4b 0x15d2294c5f10a51 0xb3400c45758be2 0x9161228018859b))) (q (q (w 0x62120c2410031 0x8dc00c45e78dd2 0x90e1218018846f 0x62123c2470031) (w 0xb4400c42c98592 0x17a638e801885a3 0x622f8c7610031 0x1d5400c45fd8ea2)) (q (w 0x180e3b680188c03 0x62302c7710031 0x1d6400c46278ed2 0x18ee3b280188c73) (w 0x6231ec68d0031 0x1cdc00c463f8eba 0x5e00b82d28033 0xb4a321c6ed05a5)))) (q (q (q (w 0x4c169400d801a 0xb4e38586428027 0x179a20fc15d083d 0x1bac11b414d829a) (w 0x91e0ae8246846f 0x106a2e2c1550b89 0x5542e1441b82aa 0x179e37085e88b87)) (q (w 0x17f22f4c7010be1 0x1bd430045f18de2 0x180638986028bfb 0x189a301c7170c09) (w 0x1be431c46058e1e 0x18e6382863a8c4f 0x18fa31dc6850c79 0x1b9400c463d8dfa))) (q (q (w 0xbee27382fa8033 0x249a31fc2391209 0x59c215464382ce 0x59c2bc81f88c8b) (w 0x7a40f385cc8af3 0x21743f885788c97 0x24540fc457989c2 0x194c32685350c16)) (q (w 0x59c22c84710a12 0x1364308465789ba 0x19842ca82088c23 0x6dc16e88568d1b) (w 0x1ba6212842708be 0xdc419e827d11d5 0x12243a146eb86e6 0x22ac25746ed8e92))))) (q (q (q (q (w 0x1ac195819d0de3 0x183421246f983be 0x130438ec5850e17 0x138422c865703f2) (w 0x195c262847102ce 0x1cde1cd88ce8caf 0x141a3a8c5a104b1 0x1fc440584250982)) (q (w 0xcdc451475589b2 0xc9415747598672 0x41448d82fe8ebb 0x1d961e480b70ec3) (w 0x18da1c3c3df070d 0x173231bc8ed098a 0x23aa3b4c17902fe 0xf8c438476d81a6))) (q (q (w 0xc7419182c48ee3 0x228e0be895690e3 0x120e2ba861f0905 0x10ea467c1ed0411) (w 0xfb428d48ed82fa 0x5ec10549058462 0x3400986029237 0x1d404a49278fae)) (q (w 0x1cc4a9493f80f2 0x1064244843692a7 0x34196809492bf 0x22a4b1c07900ea) (w 0xc8c20a496580f6 0x55421286fe92cf 0x3743b64969829e 0x25ae03881028edb)))) (q (q (q (w 0x108a4b6c0d90411 0x1d7c3b5896f88e2 0x8924b8c239047e 0x6842ce42258b2e) (w 0x141a2cbc20f046a 0x3ac432459d88ca 0x25ce27b850a90cb 0x8e41a8421d843a)) (q (w 0x186c2404975847a 0x15ea4bbc45f0ade 0xdfa0f1c1e30a72 0x6dc240457b8522) (w 0x96429585a68903 0xe024bcc239004e 0x118c212497b8682 0x25fe0e4820692fb))) (q (q (w 0x6622cec45f0b39 0x10ea4c0c151029e 0x71c4ab4983808a 0x9543ac49858396) (w 0x25d64ba835505fe 0x108a021c0431305 0x1c40cc49838832 0x11942308512930f)) (q (w 0xd3e1a789789313 0x25f24c5c0710559 0x23bc284497d88be 0x263e18c82ac931b) (w 0x17a2012c0250331 0x264600680170026 0xe124c9c3410429 0x2656067827307be))))))) (q (q (q (q (q (q (w 0x265e1b182e507b9 0x90a091c1230121 0x187c23f4999802e 0x4c313461f8aea) (w 0x189e3d08017001a 0x10523d0c89b055d 0x5fc21d489d913a 0x146c25c85189337)) (q (w 0x228a28dc9350a33 0x244c157499d89da 0x1304287499f8a8e 0x5f40cc49a1884a) (w 0x228c17c843a9347 0x5f42768419089e 0x15ee1a0857a9147 0x144a4d2c22f0aed))) (q (q (w 0x163c40449a7890e 0x9ba48bc9171353 0x26ae1b0836305ca 0x234a4d6c2490555) (w 0x4a24d7c3ed09e6 0x165430c49b18776 0xfac1f185749367 0xfac1f185c0936b)) (q (w 0x214e4298562936f 0x1f5e3eb8017124d 0x1462493c34106c1 0x117447949b9890e) (w 0x2486490810291e7 0x104a4ddc3c7081d 0x26fe08289bd8a8a 0x14b23d0c7a10815)))) (q (q (q (w 0x14b626f83c708e2 0x26624e0c7f10845 0x23b2149c28b0526 0x4c30248ed89da) (w 0xdfa4ccc7cf002e 0xaea4e1c28b07f6 0x75445349c580e6 0xbfa4e3c4450882)) (q (w 0x11ac20f48439086 0xaec01882b4883f 0x272e13882b49393 0x9120f8c3ad03e1) (w 0x20d428949cd8692 0x13cc28949cf881e 0x274e03e812a93a3 0x6624eac0d90d9d))) (q (q (w 0xc1c23649d7887e 0x93423d842293b3 0x9cc1bf447b89b2 0x2776023828493b7) (w 0x14a43b681830415 0x1d3a4efc5770a46 0x278611d8239054e 0x278e049802b0121)) (q (w 0x110a4efc4ed13bd 0xdf414d4887910e 0x20a21bec0570616 0x20c24f2c48909e6) (w 0x20c6272848909e6 0xdca4a3c04b128d 0x211c1b949e78986 0x1342f34847881e))))) (q (q (q (q (w 0xe04185829c93d3 0x122c13b843693d7 0x27be244851893db 0x241e25689070829) (w 0x27c628e85a104b5 0x45622081150885 0x10ba472c4df11c9 0x107421649f3883a)) (q (w 0x1f9a4fbc46f13eb 0xe5c4dd49f989ce 0x27ee1a083829377 0x4524fec9350871) (w 0x123c28949ff883a 0x35406f852a9403 0x280e2e082c50dd6 0x123c13a82fb0601))) (q (q (w 0x10da17dc8210ff6 0x13944974301907a 0x106426c896e925f 0x20f641e843a92df) (w 0x1292502c2910569 0x122449781ff83fe 0x28261a0835e940f 0xab2505c4e70c81)) (q (w 0x1fec1ba4a0d8b62 0x10642258424941f 0xf8419d88469423 0xe8c1aa4847877a) (w 0x3841ba43a38742 0x285620e84d69427 0x285e1af803906c1 0x3fa3b2c1430ec9)))) (q (q (q (w 0x121c4ff4a19816a 0x287642f81fa9437 0x996064826506c9 0x5c250fc0c103f5) (w 0x98c1b14a218382 0x272e4e489ca9447 0x183a11bc0c9046d 0xc2c1c14a258a6a)) (q (w 0x7944b64a278702 0x265e4cb83609453 0x216a515c7df0e35 0x13644b84a2d8522) (w 0x17742664a2f8ebe 0x8ec07083789463 0x8c45144379847a 0x79426e84cc9453))) (q (q (w 0x13cc274823f047a 0x7f251ac7351467 0x15c1c04a378a6a 0x28ee1a08a3986fe) (w 0x28ce4348a330edd 0x28cc1ab83970eb5 0x136c11c823d017a 0xc141a380129467)) (q (w 0xaec42d8383070a 0xe0a42dc04b00aa 0x28fe2228a3d80aa 0x1fce21187f30949) (w 0x8ec3b38a2b0d15 0x28d651a876a9457 0xde43454a418bba 0x1d6c27783e71482)))))) (q (q (q (q (q (w 0xebc1b043798ede 0x4fc20743b5876a 0x290e1a283609483 0x1daa0e1c1c30909) (w 0x18c42554a2f945e 0x11443fe89e08957 0x1d3c192838f0c2e 0x237451547fd847a)) (q (w 0x1d3c3b7875b146a 0x1d7c22c89709457 0x288c063823692e3 0x2024364886512e2) (w 0x181c35686590682 0x20e443c85c70ea6 0x13cc0f284dd1466 0x1a2c38d873509d2))) (q (q (w 0x1d6c11f823d0ede 0x8de51583790eae 0xa444e3885b0889 0x27842dc843686f3) (w 0x8fc11d848908a2 0x20dc28c46ad8e9e 0x8de11b876a8d93 0x1d9a3b5c41d06f1)) (q (w 0x98c15a4237846e 0x25c614682ba90b7 0x28224f0c29d06fd 0xd1c1c04a2b84c6) (w 0x10c4510842c9467 0x2ac43b4a2189a6 0x28d6165840090ef 0x82a522c1bf02e1)))) (q (q (q (w 0x5c2fe4a479036 0x1e463c88013001a 0xe141c082991399 0xe41ae8270939b) (w 0x8ac11788569493 0xf1c27988109497 0xec0b84a4d89b6 0x27b622889ec949f)) (q (w 0x3400980170c75 0x206c104463b8d3a 0x1fec40080e109de 0x1f3c00689988d3b) (w 0x2946051815a9333 0x294e1ec83d71331 0x21ea325c64b03f5 0x142a43dc4f30446))) (q (q (w 0x246c0b74a558442 0x148c294855b01ce 0x6ec288416f8aee 0x202c42e822103f2) (w 0x295e22c84248ab7 0x10e252cc8df055d 0x11c42124a5b8312 0x297e244843894bb)) (q (w 0x1bfa425c84b06e5 0x1ac0824a61884e 0x299630a843894c7 0x5c0a64a678b22) (w 0x82a0a6c00d0026 0xd045114a6981c2 0x29b6269889094d7 0x10e2537c4b506e5))))) (q (q (q (q (w 0x22ac256451b8a36 0x29ce2c7851494e3 0x10e253ac2e704d9 0x9cc1c34a7790da) (w 0x82c3ef840b019e 0x200446e88490666 0x15942b1856b0b8e 0x54422e80711302)) (q (w 0xe1e192815502a6 0x1c0a2b5c3df125d 0x2606289892f1436 0x297e0aa815114bd) (w 0x29e627983e70a25 0x25a2468c3c711a1 0xa6a4b4c6ff08e2 0x13744b44a7b861a))) (q (q (w 0xf5c0a649698dc6 0x29820a6c70907b2 0x53c1b18a230492 0x5444c34a6182aa) (w 0x1bbc36f8987829e 0x16442b484dd14c2 0x54437180e10416 0x11743864a6182a6)) (q (w 0x11643864a7d8dbe 0x1bbc36f8a230dfe 0x7f40558a6114fa 0x54c2e383330d06) (w 0x1b8c26e8155029e 0x5563f8885d0de6 0x5560aa84f30e29 0x29860a9815114d1)))) (q (q (q (w 0x55634181550b1a 0x298252fca5f0e05 0x1b8c0a78501107e 0x259a0aac68302aa) (w 0x17643414967878a 0x55438845d98dc6 0x2216055888482ab 0x552530c5350c31)) (q (w 0x2ac1b1415589de 0xe6c52c4a698492 0x11741928071130e 0x9240a689c30dde) (w 0x2ac353836306c2 0x13cc0fe86c310f2 0x1bec38a84dd0baa 0x53c0a981510e22))) (q (q (w 0x55437b83410e1a 0x13a452f414d8dc6 0x98c15c87150522 0x174377871112d2) (w 0x53c0a88199130e 0x21b40aa86f70e1a 0x161430685690afe 0x1dac381414d829a)) (q (w 0x117422986ff0dde 0x1bdc384814d08b2 0x1a0c36f870d02aa 0x53e1e38636829b) (w 0xe1c12d85a3136d 0xe5c27482ff1302 0x11d437f8683017a 0x13cc1e3850708e2))))))))) (q (q (q (q (q (q (q (q (w 0x438a87110df6 0x55437b87070dce 0x53437984e30e1a 0x21a42bf88210dc6) (w 0x1b7c29a86530b0e 0x5342ec86f28003 0x1740cc40018002 0x546491857e829b)) (q (w 0x170a0a9c23f0835 0x8fc2e24155847e 0x70e17681c2847f 0x24121c3c2e51491) (w 0x112c4af441b89d2 0x17161cb87648b87 0x284a2eac4e10c89 0x139435645d989de))) (q (q (w 0x1a0e26e887a8c8b 0x190a241c45f0905 0x13644c6464389c2 0xbee1f882fa8d4f) (w 0x212a356c4ef148d 0xb3c20146c389ce 0x113c4ce43ff87fe 0x170e27285c28807)) (q (w 0xbea36fc4e714f1 0x27c49d42fb8636 0x146e272851a8dc7 0x83c04c80430b99) (w 0x65c0fe81f90392 0x15b429a88c50416 0x5f427681e50b2a 0x6d40fc41c98002)))) (q (q (q (w 0x15b429a81c9032e 0x65a0dac17d03ca 0x113c4c281d110a6 0x726201817d09da) (w 0x9c02180990a51 0x20040fe84270416 0x15942b1885d0fe2 0x106411b81e509c2)) (q (w 0x5f4227816709da 0x7c0fe40438002 0x8dc0f28535036a 0x13d419c85e4836b) (w 0x1284240852904b2 0x1ba401182a305ba 0x6d43078427084a 0x10c0cc81970082))) (q (q (w 0x15dc29c85a50c36 0x10ec451823709c2 0x1064276817d089e 0x11840b381e50392) (w 0x1792021c0010806 0x17920e4c4fd067e 0x168c27b82590eb2 0x416e85c112ee)) (q (w 0x147419b8750867f 0xcfc27e81c90bca 0xb7425081b70086 0x183c21384250546) (w 0x228c11b84e1036a 0x1040cb840308c2 0x5f4227843b0332 0x106000841909da))))) (q (q (q (q (w 0x83c291893102a9 0x27e428981bd03a2 0x16f432f859d0a0e 0x175c2ee880b0b8e) (w 0x7b4071809b0fd6 0xcd426d84e9046e 0x83c291409b8002 0x27e428981bd03a2)) (q (w 0x202c32f859d0a0e 0x39c1ba85d70bba 0x14f429f851d04fa 0x6d600084e9046e) (w 0x27e40de820f1349 0x202c32f859d0a0e 0x72600085d70bba 0x262428381bd0a45))) (q (q (w 0x171c41c86590c8e 0x13a4100820f045e 0x4642df433f8002 0x16740f982c5018a) (w 0x196432f880b0b8e 0x9ec11f833f0a2e 0x14ac0e4836f04ea 0x39c07088eb0a52)) (q (w 0x40da84e9046e 0xea408c8106818b 0x186c23f848f0aea 0x6f4107822f0a72) (w 0x167428389f90a26 0x724405865f0a9e 0x1fac2eb85dd09a2 0x13a411b809b018a)))) (q (q (q (w 0xe2c40e833509b6 0x41258251049e 0x14ac11f88388137 0x9f413d80e30402) (w 0x20841b7837313f2 0x427482370ff6 0x142c04d8354818b 0x94406286470b92)) (q (w 0xcd41c584db049e 0x8fc23884988137 0x6f426683530c52 0x9ec100820f045e) (w 0x2624283850b04ea 0xdbc1b989f90a26 0x21a43fd88210ca2 0x13a404d83510b92))) (q (q (w 0x419a838b09b6 0x3160b681fc8137 0x4660bf805f0331 0x1ab20dac00113e1) (w 0xdd20e4c8010ff6 0x9ec1c9833d01aa 0x289421341f389d6 0x2332100c4e103fa)) (q (w 0x1314265850b11ce 0x844103433f89b6 0x15cc21c4207841e 0xe2e13d84368423) (w 0x26421d4c0e10201 0x2644bc44818f76 0x26600081050206 0x11c439b87550be9)))))) (q (q (q (q (q (w 0x15c42f783f68943 0x934239842287ef 0xd42239c4c7096a 0x14ac0da82c50782) (w 0x7b410544cd8002 0xfa43d344fd81c6 0xf9c36e453d87da 0x1a9229ec53d0d9e)) (q (w 0x19920a2c667028a 0x4f60a2813d0282 0x50626184bd1401 0x120a0a2c7f10c85) (w 0x120e25284ad036e 0xa1a29fc837125d 0x79c3fb45738b5e 0x16f600087688b4b))) (q (q (w 0x1228ec0010a39 0x429040058002 0x173600087588a43 0x23aa295c0010a55) (w 0x429445e58002 0x15de00085768a53 0x148a1a9c00106a5 0x429c45238002)) (q (w 0x14ee000853a8a73 0x1baa0d0c0010341 0x44ba45ef8002 0x199600088568c37) (w 0xd3a0f1c00103c5 0x44bc434f8002 0x165e00085968d4b 0x277a373c0010ed9)))) (q (q (q (w 0x450146e98002 0x1bbe0008a4a8dd7 0x5ba325c0010c95 0x15840c240018002) (w 0x14a42bb416f8a52 0x1bde13f843a8de7 0x1bee3cd81670e45 0x18f237fc3250959)) (q (w 0x1ebc00b800d0026 0x1c1e29582c48e07 0xa9e18c8275054d 0x21b410584c90871) (w 0x29cc46247098b2a 0x6060c08495045e 0x1ac224ac16703f9 0x1faa386c0bd016a))) (q (q (w 0x17ac1ea4711871a 0xf842e047158ade 0x92c383475187ca 0x133c26a82168eb3) (w 0x13bc0708208842f 0x59c0ce44d583ca 0x110c02c84408ecb 0xa1a3b4c46b08d2)) (q (w 0x26a3b6c5c10b56 0x231204dc4f307ce 0x13cc40a47af82fa 0x10b4527842e8fef) (w 0x207605e8100902b 0x20de51d834113c1 0x1992425c84106a1 0x6f4021485388ee))))) (q (q (q (q (w 0x7943d781f90456 0x21b4400885d09ca 0x15943f884250ac6 0x215e227841902ce) (w 0x3840e4487b832e 0x15ce29585729147 0x11ac23381a91029 0x119e0aa85c68353)) (q (w 0x10922e3c0e306e5 0x21ea0dec1b9037a 0x113c0be816709c2 0x23362f289b690f7) (w 0x28f2475c0710339 0xd4c314405980b2 0x24c61dd812a920b 0x255a49dc48d0cc9))) (q (q (w 0x229a0c4c8c90312 0x10a3b4c4430ed2 0x10e0b38a1110de 0x11ac0d784690ed1) (w 0x88410d8042835f 0x10e26e84710cae 0x6bc3e281a90f76 0x1f4c3e787470e5a)) (q (w 0x1304436838a8353 0x1144209853f0be6 0xf9c24484e5064a 0x11a613987de835f) (w 0xe3c235c3e70815 0xe3c0d7472d864a 0x1a3640d868c835f 0x239c47247479032)))) (q (q (q (w 0x220449747698a0e 0x3cc1c547bb89ca 0x24bc3dd865b098e 0xe2e13d848909ca) (w 0x1f160b384e103f1 0x29723e7c0530539 0x1f4e26e841902ce 0x2352437c6e70a45)) (q (w 0x79c0fc488187ce 0xfac249851291ab 0x5a412b84268927 0x239e03882ae82d3) (w 0x257e291817b0bc9 0x25a627a83a10a0d 0x103c20983bd10e1 0x35406f852a92eb))) (q (q (w 0x13dc10d850892ef 0x2606248852292f3 0x15724c2c4f3125d 0x10e24c3c1850a76) (w 0x1224497898d8982 0x7340e884389323 0x2696192840a933b 0x4024efc0c30bc9)) (q (w 0x6724f0c05f01be 0x17c08049f180d6 0x8d62cd82349403 0x22ea2cdc4a50f99) (w 0x40417b80230546 0xb6c38883a306ea 0xa8e19a835506ae 0x68611381a10b31))))))) (q (q (q (q (q (q (w 0x111a0c5c18b12ad 0x84c41c42279372 0x9600f80248427 0x166623284631071) (w 0xbc617882f90949 0x156217cc4f90589 0x15660b381e502c2 0x1c460ee81db0a45)) (q (w 0x22ee1e783c10b81 0x141a46ac21b11a9 0xcc5224957898a 0x58410f81f68067) (w 0x280e0be843c9373 0x6c2071c0e3119d 0x6a445b41b18352 0x22a60d488a8916f))) (q (q (w 0x4a006c1a90019 0x6a400b40138352 0x233e0d48962802f 0xde2149c1a90525) (w 0x6a43b543798352 0x1dae0f588388353 0x12ba109c1eb0425 0x258e252849b03b6)) (q (w 0x623b5c4f70ed5 0x14e41124a13801a 0x199411483f6844b 0x5c30043f78dde) (w 0x5c0098a128a73 0x3400b85e69427 0x291620c8424947b 0x14e2523c4c503f1)))) (q (q (q (w 0x1cfa29cc00d0026 0x142a524c695017a 0x9f41ba4a4b948e 0x1d0405e869694b3) (w 0x29660738a5894bb 0x6c2215c4710855 0x4c51e4a5f821e 0x29ce24684ac947b)) (q (w 0x38c0c2c1cd0309 0x9443ac40e389fa 0x29e624885148eb3 0x110a0ddc1bb03f1) (w 0x197c4c84a7d893a 0x176e2ed85dd0c2a 0x24bc2898a1b0e85 0x20f641e85d89437))) (q (q (w 0x21042a485dd0545 0x2832151c58d0b26 0x16da506c2fb04ea 0xf1c04d48ef91de) (w 0x10bc01c8a748137 0x11d442940398862 0x2186430835090a7 0x40a53ac1cf0a29)) (q (w 0x9b4454499f933e 0x2186127886094ff 0x402540c0610201 0x2a162a48a8380ba) (w 0x1c1a543c487088d 0x16cc1bd4a8984fa 0x2a2e48580fe86f7 0x1992425c84b0cb1))))) (q (q (q (q (w 0x165a546c3cf0782 0x13541058a8f839a 0xc9440986169523 0x1b7c24f86488c2f) (w 0x102c1e3833509e6 0x172442088210bea 0x204e1e3833506aa 0x27de252824913ed)) (q (w 0x204a180c4c10601 0x27f4497481387ce 0x157e2af875093fb 0x1c1e14182810e0d) (w 0x11223a8c273150d 0x6e40d04a878536 0x18ac25241a1841e 0xdba549c2fb0373))) (q (q (w 0x122413d87bb0602 0x14ac11f430189ce 0x2a562a080fe847f 0x1024d3c9a70229) (w 0x15fc12b8a9790da 0x106442b81fd0402 0x2a660f284e302ce 0xdca2acc1650ab1)) (q (w 0x84c2ac48d791ae 0x8fc2e985c90b2a 0x14d40fd81fd02ca 0x253a109c1e50ba6) (w 0x15b454b423f80de 0x59c212860f0c0e 0x271a4a7c1e50832 0x51c47b4a7b94f6)))) (q (q (q (w 0x298e0a38a6291ef 0x190a3acc2390eb1 0x174c2e785350c1a 0x2a5e48581008c87) (w 0x2a6e073817b11ad 0x102a54ec0550889 0x20844c84a9f8bea 0x29f42224aa190da)) (q (w 0x298e2a58a6294fb 0x12dc2598a670415 0x29162278a4494cf 0x269a3a8c1750ea1) (w 0x2a62278c4cf09e2 0x25245084a99889e 0x1ebc2c789ee9293 0x2a9602f81029547))) (q (q (w 0x422417c4eb105d 0x18c48143a5874a 0xbec2478944954f 0x237c3ae49458636) (w 0x24ee245893a91bf 0x2a1a554c16103f1 0x216044808503ae 0x11ca044c2db069d)) (q (w 0x13bc27e434f88ae 0x13f611e85cc88e7 0x3122e6c4dd14a9 0x8e40da40c589c2) (w 0x169627185a4836b 0xa9a3fbc4e50fed 0x13b43d742a7871e 0x15ce11d85728f5f)))))) (q (q (q (q (q (w 0x5a2501c4ed1405 0xe44440416989be 0x17ee26e85fa9103 0x124a3e9c44b0fa5) (w 0x1364215449389ca 0x16de26c85b68857 0x8fa52ac4ef14b1 0x13742ad423f88ba)) (q (w 0xcfe1e8833e8ab7 0x1db20c0c4e90301 0x117c429476d8476 0x1c1e11d870690a7) (w 0x2a822edc4e50bb5 0x13b45334a5989ca 0x24ee230893a94cf 0x218a042c1d30109))) (q (q (w 0x113c0c441d389be 0x218e27289908313 0x38a1c5c4510715 0x113c4a740e38006) (w 0x185e1c78616929f 0x2832180c4510601 0x13bc46b49918636 0x28362778a9a91af)) (q (w 0x186a4a4c44b1291 0x59c020461b89be 0x128622b84a08083 0x1baa543c4e91545) (w 0x13bc00046eb8726 0x133627e84cc8003 0x215a109c4e90425 0x13bc071485789c2)))) (q (q (q (w 0x253e270894e81c7 0xea2266c4db0999 0x93c49e43a980e2 0x2a6e30a8a02927b) (w 0x146c33084c911fd 0x1f1a28dc48913de 0x1eba47fc45d08aa 0xda454d483f907e)) (q (w 0x21b42b4804086d3 0x123c244857293df 0x26ce4d9843a8ae7 0x7f2482c9050935) (w 0x13242c54a9b82ca 0x20f607084ef107a 0x2a861c683890d29 0x1642551c17d0f8d))) (q (q (w 0x341234aab8c62 0x7f2556c013002e 0x3560f480d51516 0x26b20a2c85d0289) (w 0x151407f49ad84e6 0x26fa558c413155f 0xd924dfc071064a 0x9ac4788ab3806e)) (q (w 0x2ad619d866491e3 0x2ade03c80c90255 0x111a55cc41d1121 0x87c2bb4abb8536) (w 0xd3c2e04abd8432 0x2afe1b985ef0676 0x1b0a560c1e703f5 0x1b0e44081c90ea2))))) (q (q (q (q (w 0x223a3a8c0c71099 0x1b0a029c05700a6 0xf9c07087fb1042 0x165433085168d87) (w 0x76452f8138909b 0x125252fc307060a 0x5c120449589c2 0x9ac13482d30026)) (q (w 0xab41268a889587 0x9f41bb4a89855e 0x168412e437780c2 0x1e408685fc958b) (w 0x2a92093c1270256 0x37c1bb4aa581be 0x59c0b0800086ef 0x22f61f388bc8003))) (q (q (w 0x23cc3c084590ef1 0x21ce273887291e7 0x2563c45d11cd 0xdca000c23703ca) (w 0x2b2e1f78ac98676 0x12bc25684791301 0xc862e087110642 0x57c0b38ab90d2d)) (q (w 0x12b619e85c688f3 0x171e11781771189 0x4a4c0c07f0119 0x246a566c2df060e) (w 0x22140fb491b81ce 0x2fc29445798af2 0x1f12058cabd0162 0x29bc0fd40bf83ca)))) (q (q (q (w 0x150c2a0885d0ff6 0x3840a180b501fe 0x1252442c4ef03ca 0x183c2b68535004a) (w 0x113c0b3894f148a 0x960be81e509c2 0x125245fc4cb117d 0x253e05a81431516)) (q (w 0xab2522c1c91529 0x131c4d945378a6e 0x20f4265858b0416 0x26ce12485d4907b) (w 0x20f2537c04b0575 0x2a2e0be883d81c2 0x2a560be827b1079 0x135255ec09f0195))) (q (q (w 0x8341d4485990b2 0x2a2e2758a8a841b 0x23fc3c084530ef5 0x1c7c228872891ff) (w 0x2a52567c8ff0e5e 0x2a5622a839309de 0x2b4635c81430d31 0x39440c868d10e5)) (q (w 0x8f41b740e58462 0x130c180423b8476 0x5f452c43018716 0x24fc4a985e68717) (w 0x1a4129875c8d1b 0x21ce032897680d3 0x126249fc9890fa9 0x1fbc24cc51303a2)))))))) (q (q (q (q (q (q (q (w 0xcb451e45138986 0xcb43eb4953865e 0xefc4384977865e 0x2afa1dfc413081e) (w 0x11842cd498984ea 0x38450c459b88be 0x2e4056852a9433 0xb8c16f842c94b3)) (q (w 0x13415a42df8662 0x77c4f8404d857a 0x26264c4837093e3 0x2afe1c783910d1d) (w 0x145a072c3f301c9 0x14b227dc4fb0456 0x166a296c457049e 0x74a2cdc7cd064a))) (q (q (w 0x116c12782010996 0x4c407f41d382ce 0x1fc44be412d825a 0x2b4e192853e8263) (w 0x257a56ac22311a5 0x29dc2bf495f82ee 0x7e40be84531276 0x10cc4fa815f0f96)) (q (w 0x117437f4a7783ca 0x2b5e16e847e8dff 0x2b662388459094d 0x2e44af86e70415) (w 0x110256dc1e5015a 0x143a465c4431196 0x3041e881fb1076 0x28a2287c22309ba)))) (q (q (q (w 0x28743094a2989d2 0x402309c4db0182 0x71c0ce4a1d819e 0x71e0b38071124a) (w 0xdfa56ec71d0929 0x12dc4ab4adf89a6 0x14342588510896f 0xfac24785188a1b)) (q (w 0x41401182fe8a23 0x21042ff854b0176 0xa0c41e45198bea 0x11020c1c4ef0306) (w 0x62c212483d883a 0x196432d87f101e6 0x10644c284891062 0x2aa20c5c47109b2))) (q (q (w 0x9141bf48318442 0xf9c18049578486 0x2aa626e81fc8603 0x2b8627b84f510a5) (w 0x1292180c38f0601 0x79442c4ae39276 0x74c263893c90b3 0xfd640b83f483a7)) (q (w 0xd5240bc0b313bd 0xeec2db493d8672 0x102c1ef837e93bf 0xf7c4ed4ae584e6) (w 0xa76181829c93b7 0x21d2573c44f0315 0x10bc242815d02ae 0x2ba613a837090eb))))) (q (q (q (q (w 0x5740ab81a510e9 0x696111865682af 0xc941e3852d153d 0x210e421840a90eb) (w 0x214a0e9c0bd03a5 0x11d43f64aeb845e 0x277421b47ed8496 0x12ec21249dd8872)) (q (w 0x1c2e260870a8977 0x21743f889150189 0x17a20b6c16d09c2 0x54389815708e2) (w 0x1612389c0110016 0x24560f2857f13de 0x1c1408a849d138d 0x2c00a85e7004a))) (q (q (w 0x640d5815d0022 0x540ab87130bd2 0x1762005c0110016 0xe640e94011923a) (w 0x5442f8500802b 0x2b4379401582ce 0x8c454341578172 0x2e00586fc8357)) (q (w 0x108a0e9c39510e9 0xf3c3f646f38542 0x1c4e4f686648e0b 0x1fb605780bb0a51) (w 0x11b242fc8530a0d 0x21d6222844103aa 0x91c0058243059a 0xe2e229838a923b)))) (q (q (q (w 0x165430a866110c5 0x33c1c148638b22 0x20724f6c1e50416 0xf7c431481d80e2) (w 0x114c0be89ed12ae 0x139412282430bce 0x2c00c891d0c72 0x1c2c2e746398c06)) (q (w 0x18ea2e7c3550c92 0x11640b385cf017a 0x22a41e385e908e2 0xcd427183890c02) (w 0x189c12082470bfa 0xb2416687030c72 0x2b72168c00b05a2 0x16242db84b70982))) (q (q (w 0x17a4238845902ce 0xb2412384dd1152 0xd7c1dd83630156 0xb440058241048a) (w 0x5ac52342458c02 0x91e27085fb0442 0x91600c82450bcd 0xdea168c4db0ed1)) (q (w 0xdd21bdc3250a5a 0x1daa296c4b90986 0x12c443045fd8676 0x141c313c4c30982) (w 0x148605685208c73 0x18ee4cc800d0489 0x1fe2385c0731301 0x461c683350022)))))) (q (q (q (q (q (w 0x1f123b4c28d1395 0x174642e880b0ba2 0x1f1642e880b1495 0x12b2309c2230c25) (w 0x352071c0e30abe 0x1f7206ac0ad02ce 0xf2c20a455f878e 0x5ca48ec31f10c3)) (q (w 0x98c53b498184c6 0x12e426084f50f82 0x11bc23a847108ee 0x874286850b0fb6) (w 0x88c0fb85350ca6 0x1374399876f016a 0x1be4467867c843b 0x108422c847102e6))) (q (q (w 0xae2467c73302be 0x16141478569029a 0x5f422981fd0c06 0x1f2c0558037018e) (w 0x22a4269841d1446 0x79446787c104c6 0x1f5c26e873302be 0xf6435187b50fb6)) (q (w 0x57c10e86c107ae 0x5363ee83bb0d46 0x38410ec17d0c11 0x18265728902851f) (w 0xf8449b8a890f81 0x2b405c827304ea 0xea4481840b02ea 0x150c2d985f50416)))) (q (q (q (w 0x1c43b787d50b1a 0x38427781e50736 0xc9422e8a950f96 0x257c4eb820a919f) (w 0x7f410d80ad0172 0x233c42e87c50ab6 0x1f7426e87db08ba 0x1dbc3ea84ef01c2)) (q (w 0x1a8c3c2807102be 0x662467c1e50e66 0xd8c4af824911be 0x86c05580ad0172) (w 0x21743e2855b03fa 0x13740f2839b00e2 0x17d430447c588ba 0x1c419287c50b66))) (q (q (w 0x1f543ee83410736 0x1e9c3ed83bb0ede 0xeec0a68785119e 0x1ed4351873302be) (w 0x1f7429a8aa8829b 0x2ac124875d0b76 0x57c1a0892706be 0x182622e839b00e2)) (q (w 0x4aa106c1e50419 0xd943608a4f037e 0x137410680ab016a 0x79430487a70fba) (w 0x1ed41cd814d02be 0x26020dfc6a30e66 0x2aca304c35f142e 0x98c510476f8076))))) (q (q (q (q (w 0x5ce3b781730c12 0x5cc3c281bf0fb5 0xc24045414d829a 0xfe4519408b812a) (w 0xf9418c852e837f 0x7e426286108a5f 0x183c30685350c9e 0x131626e84711422)) (q (w 0x180a0dfc0e9037d 0xd8a304c0e901d6 0xde1a0803b006e 0x5363cb814d0e99) (w 0xe0c1d5830b1585 0xdfa3b7c341139a 0xe123e2c4410622 0x268a467c30d0622))) (q (q (w 0x2a744e348df80e2 0x1c449089249207 0xf5c045800c9243 0xf5c006498187b2) (w 0x106410049a387b2 0x27c053812493af 0x27b610d895e814f 0x9724f7c2f70ed9)) (q (w 0x59c4eb42d585aa 0x10c620e843093af 0x2b0a4b5c39b12d5 0x1c444f4a1187f2) (w 0xd82519c1430736 0x221c41e4a4787ae 0xb3c1ee483d883a 0x216c3a04887858e)))) (q (q (q (w 0xa4c145800c9497 0xb1c18387688517 0x25aa149c44110ea 0xdc22a2c4130a8a) (w 0x3843fd88a30c66 0x1da640589de8c67 0x13cc3f488230b6d 0x18b426089c093bf)) (q (w 0x11c426c84a51052 0x26dc27c892e9383 0x13e62d485ab0ae2 0x114c2ed88630d59) (w 0x3a44ab45a982fa 0x1cda2edc9cd01d6 0x1c06546558caa 0x1654079821092af))) (q (q (w 0x10ec2dc88f48423 0x20b221dc41908aa 0x1934436860b0de6 0xd42379c4190c8e) (w 0x20841248a1b097a 0x17d42f989f51082 0x203c205874108de 0x13cc1e384db03a6)) (q (w 0x1d02416c3250e96 0x202c41085b71436 0x1cb4527c5f50be6 0x29de273874b09e6) (w 0x1f7c21ec5b90879 0x208449745b988aa 0x20b420587430be6 0xc943a584f3078e))))))) (q (q (q (q (q (q (w 0x1d2c2798a4e905b 0x136c1c48a0a949f 0x16dc5254a0b87ce 0x13cc527840b062e) (w 0x112c4c14a4b8e96 0xa442e187429307 0x22cc20545c384e6 0x23dc19589bc9167)) (q (w 0x1c2432349bd828e 0x7ac4af47098ca6 0xb4631382d083d7 0x24043b6845905e1) (w 0x292c49b83cb0e82 0xcec139891b02ea 0x220440d86ad0e76 0x13a43a287eb06e6))) (q (q (w 0x1d2c2d48743053e 0xbc61c880e107ce 0x105c1e681bd0449 0x136422c85b70c22) (w 0x286c2438741022a 0x197c115822f0dbe 0x13cc3a285dd1032 0x6f61f384e90e96)) (q (w 0xd843b680ab13c1 0x19841dd83cb0282 0xcec13985951496 0x2204178873b0666) (w 0x18ac0de87eb06e6 0x1b0c32385410c0e 0xa7c3a485a90e86 0x13a438c874b0e8a)))) (q (q (q (w 0xe44070874d07ce 0x9c37542f18d12 0xef447383a9037a 0x15042d886070796) (w 0xc9422e89910c8e 0x1cd43a486c314ee 0xf9c274874b0e8a 0x1c41c880e10e9a)) (q (w 0x1c643448a950e86 0x8920dec2f10e72 0x822112c22b045e 0x19842ca820503d6) (w 0x142c23e82250fce 0x13cc3a287350a0e 0x89428b41eb89d2 0x234c2f9847d1042))) (q (q (w 0x13a427989bb149a 0x95437742f189b6 0x132c08383510b7e 0x257c2bb820b0a9e) (w 0x1d22083c22f09d2 0x11643a4447d83ba 0x41c0b1847d033a 0x145c27d840b05ea)) (q (w 0x20841d3884913a2 0x193432885950ada 0x3d40f586530c8e 0x1cd4178813f01f6) (w 0x13a438c84f30e8a 0x2dc3a584db0e9a 0x2be34480bb015e 0x11dc11280f50409))))) (q (q (q (q (w 0x141c28589bb02fa 0x202c52785950e86 0x1ce433086590352 0x1d043a4882d1436) (w 0x1d1426d80b7015e 0x1a2438c874b09e6 0x6f439e874d09d2 0xc9422e87a0815f)) (q (w 0x29ac39c874900e2 0xde205bc8e10492 0x182c39c8423082e 0x203c3268743064a) (w 0x116423885b70316 0x1d2c26c871909e6 0x2dc3a0874901f7 0x2bc39d88e10492))) (q (q (w 0x13a434487190156 0x2be0de873d0e9a 0x4cc07489e30031 0x2de1c1837f01d6) (w 0x21b439c85c30569 0x191c1248317064a 0x11c42db80fb101e 0x1d2c27984d90e92)) (q (w 0x6f439e874d09d2 0x292c1aa873a81f7 0x10e413984b3098e 0x1bb40be84531406) (w 0x3cc39c81a90e86 0x196c19288411016 0x293c50d840b0cb2 0x2bc07d87410e92)))) (q (q (q (w 0x13a438c874b09e6 0x2be0de873d0e9a 0x3cc42d82731405 0x26140c5865b0e82) (w 0x1d2c3a486ed08a6 0x1b1a07dc74309d2 0x19ac3a089df016e 0x3ec19581a90522)) (q (w 0x1c643a6874b062e 0x1cec1a0839b0e72 0x1cf40578749072e 0x284a07dc689037a) (w 0xa441fc80b7065e 0x2de1a089c30af6 0x1c2423b82250a15 0x114c5038a670a36))) (q (q (w 0x2dc3a186ed02fa 0x50c0a386c70cd6 0x3ec20880f9027e 0x1cec39c8749149e) (w 0x1d1405783970736 0x1a2438c874b09e6 0x6f439e874d09d2 0x9cc21d8740815f)) (q (w 0x1ce41c18ac30736 0x21941fd80eb07f2 0x13a40be89170d8e 0x109a05bc2490682) (w 0x3f42648191031a 0x16542a587f112da 0x4fc40486610cb2 0x136436389170462)))))) (q (q (q (q (q (w 0xe0c3a080cf01d6 0x2dc3a18299126e 0x92400c80591476 0xd7c50b80ab018e) (w 0x1cec3558341124e 0x1d2c1dd83c7079a 0x16dc3a4401989d2 0x102415640b78e96)) (q (w 0x19342a5889312d6 0xe6c22d80b70ca6 0x9ac21840f980e2 0x1ce413980f90e82) (w 0x15ec01b837f019e 0xde1ef834112f6 0x20a40d1846f1029 0x11b4192845d01f3))) (q (q (w 0x1ce44e38487061a 0x6a420e89ff0e92 0xdc39d84db000e 0xfb436383df0bb6) (w 0x1cf400c80af0dca 0x13cc38c8689037a 0x23d207dc74b0e9a 0x9cc148873911f2)) (q (w 0xde439c40fd8e82 0xdfc19984d311ca 0x19341d3889301fa 0xe5c07d8741016e) (w 0xf7c2ed80370e76 0x2bc37283ed0d8e 0x1c640de873d0032 0x1a243a5874d09e6)))) (q (q (q (w 0x1984108865a806f 0x1cea05bc4e90a2a 0x299c26d80cf12f6 0x77425340fb8e96) (w 0xc8c32786ef0c62 0x214c07d89e50a0e 0x114c05b822b045e 0x1d0c0be87490dda)) (q (w 0xf7c1f183eb006e 0x6f439e8019015e 0x1d1439a87190d12 0x663a5874d09e6) (w 0x208401bc4f913b9 0x1d1c3f340af90da 0x77425740fb89ce 0x9d444040fd88ba))) (q (q (w 0xf9c07080fa820f 0x6600c873e8267 0x135a0c5c4b91161 0x27c05183810762) (w 0x1dbc05484d68147 0x28c1b08363075a 0x17920c8c41d0682 0x82a0cec06700c2)) (q (w 0x132c19c81bd92be 0x8161a0837e83d7 0x288c13184d31151 0xc0c10283da8423) (w 0x17d2112c2e1059e 0x9cc21b418b8316 0xad619984c706fe 0x238a178c2c71469))))) (q (q (q (q (w 0x126428b4303828e 0xfac18c840a875b 0x2ec27e83508763 0xf6e14c83828177) (w 0x90a211c8550949 0x81451d897b013e 0x10ee1f68a40886f 0x255a1dcc3d70771)) (q (w 0x10dc493447d801e 0x52224cc341142e 0x137456a406f80de 0x1a9a253c4f3079a) (w 0x9b227cc7f11016 0x148228bc03505d2 0xcbc385451b8172 0x9660118258865f))) (q (q (w 0x34606880d70bc9 0xd5c1aa82db0369 0x14861a5888286af 0x18122dfc34b1129) (w 0x2c38745c3848a 0x160c060833e8017 0xcfe561842c8183 0xd8c1af83d708f9)) (q (w 0xba44fa45838686 0x61410542e985da 0x2ec17f41858412 0x27e40e889d08177) (w 0xbb627784ac83a3 0x13ea256c4dd12f1 0xd0c1dc44fb89d2 0x1816277891a8773)))) (q (q (q (w 0x20c2072c4e701c9 0xa5c3e2462789ba 0xdee1ca837a8cd7 0x892344c3991039) (w 0x88c0604225860a 0x1060f280408183 0x14ba034c45b00d1 0x115446f452f84ea)) (q (w 0x1aae27687088d4f 0x17ba356c44f13ad 0x38452245ef8476 0x144e25e85128d8f) (w 0x1bca2e8c4d90ba1 0x12f415a444d889a 0x1b961cd89be856b 0x1b0a184c30914bd))) (q (q (w 0xe6c2a246c38722 0x18e626f86388a8b 0xa8a2e7c4db0b9d 0x8ec4c442a3871a) (w 0xc8622e83208477 0x1d2a0f5c23d03d5 0x82a11ec6a1017a 0x18ea376c1e50546)) (q (w 0xeb2379c111021a 0xbe431482c507de 0x13d41d0850a85f3 0x12bc0d984248743) (w 0x193c318864d0c16 0x7ea0d9c4c7096a 0x10a21d6c1e509ba 0x13cc2db442988e2)))))))))) (q (q (q (q (w 0x1c264bf8196896b 0x1c3e26e82231055 0x802197c07d065d 0x66448a8023003e) (w 0x7940be88571172 0x290a00fc1670832 0x7341fb4023818e 0x1354105837305ee)) (q (w 0x79440087fb0bb2 0x27ba1fbc0e109de 0xdcc1e783c102fa 0xd54302820b0bb2) (w 0x150442088010ff6 0x13bc1c683350a86 0x2f40f284db01c2 0x21a445d861a8e33))) (q (q (w 0x24dc2c385ab0ef2 0xbdc3bd8501050e 0x5d40be818d04e6 0x1fec10585d906e6) (w 0x13bc19a874f1002 0x40403289e103ca 0x3843be87830e32 0x11ca143c38d017a)) (q (w 0x12541ab818d0546 0xa1c2bf85c90a02 0x1c644f0810100ca 0x1d3c3be81e5017a) (w 0x384277838d066a 0xaaa143c78309b6 0x1d92151c2ad05aa 0x2e402042d588b6)))) (q (q (q (w 0x15a42c6885d092a 0x82c020c5910c2a 0x17661c9820c86af 0x62230dc45312b5) (w 0x1bb20c4c17d09da 0x138c27580e102fa 0xa6c02b888e8ddb 0x21624e830d010a)) (q (w 0x271c163800714fd 0x140214dc41d10ea 0x152c29a8101031a 0xc363f588d70bbe) (w 0xf9c350823d01c2 0x1cc43d98389066a 0x8f63a581e509de 0xcd407080bd0619))) (q (w 0x1f72186c1e509de 0x95c48a423d847a 0x3841f385a884af 0x1f2418087828b53) (w 0xcdc19c87588e33 0x1ac239ac2ff06aa 0x39cc6af1326 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509734987502575367690101888523583492),(2,1805979735667294212),(5,163),(6,119860593524869),(8,3210116313280722411545),(9,119860593524871),(10,3726625148993387438105),(11,119860593524883),(12,52),(15,314471832664642107693014097961),(17,120960574529683),(18,486445391383273513),(25,1351821),(27,19185017531999678667649133965369652763422021286116640177061954),(28,8449626715836416032917),(32,93997782959209305279373337),(33,4612194981816908029993),(38,114362699776135),(41,117661100138631),(44,118211594215559),(52,812122821652292774044606210053),(54,79169736351753),(55,713075527037368654650774061065),(66,72241841135667323954847903),(68,3431418694817707868166),(69,113809185407112),(76,46524764912514075745789031187625345030),(77,4686035998007800537161),(78,129660319644891343849947155),(81,8338914727846705537171),(83,86321797423244),(87,2531777676972748915800324392997263833619170441431098130498),(88,262463237855265752723526688774),(91,38387896273771601955635238),(93,462803294968578417144156475555498315423750),(95,1387164214594281513),(96,562998337637621789),(98,11363649242107861958661),(104,14647012049144898576388),(106,2353009604511107419697400464482323),(113,3813849398691981646711886323894220521117909011),(114,69824894656543),(119,14362591383),(121,3449191),(124,311736202340191758931241994054974814519376),(125,38388006882169653008252950),(126,111225344855139287552073769),(131,103367843486942514576433177),(133,1270082716897075218),(138,130857387704417),(140,89464348038143194538647559),(142,703187724824897537175839735820),(145,8154397715624180719758),(147,544757696220778658256601006164),(150,84628312650749450949697556),(152,15385107033861393260580),(153,38388006895680451890364441),(158,711654512695975969),(160,14093884491595489370191),(162,126034501659974902867107860),(166,11073994836),(167,37782510927670961842331668),(168,1391677159399276566),(169,222108194734179),(170,218259904036963),(171,2150098843603642681608405359173638),(172,15790975927630359339028),(173,12483715218),(180,107598235323386772274356229),(182,126034501659974902866935813),(183,252559716987521837668862312452),(184,11544076420),(185,120960574890149),(192,572024229797994543),(193,3837386686477556195335),(194,767611684758568441729719123974),(196,4058747622506614882345),(197,13023964331421091987516),(200,571997517233660919837176782980),(206,14647043593583743614985),(208,37480611401557445557133340),(210,4612194980714175078429),(212,127008962699465),(213,38387564200847576878358559),(215,38387564200849228427763744),(216,102266259734690),(217,943344466074829032560735682605),(218,30225949719762040749342724),(220,15200626083974951534672),(221,93091568245876895357747245),(222,421969743245000365807241836504646095618052),(223,120410952949907),(225,1941645),(227,732891939054826197901163962393),(228,15237433991633412866070),(232,115457101809206639326847023),(233,37783101282034715055530057),(241,33853833920188962826453008),(245,51509978423467702036720727716272455684),(248,16846135482),(249,12618036865012607426579),(251,1387141674136010772),(255,14130714927699797540944),(256,257522057164172478927826354196),(258,122060220833990),(259,1396180759765016614),(262,2352977417767338036072532194566164),(264,1031441426348056724),(265,31149669900843607730098510063439858647810636398598),(266,1040449725517078678),(267,15235244186),(270,11437512807084357656598),(274,121510464987343),(275,115460939060763134205345854),(282,14462814841979846115358),(283,67),(285,3969998171224803875597914686913573309043097604),(286,8322211925),(287,99136086568917154631327761),(288,887298196832829572),(289,896305396087570564),(290,80273342496881),(291,114859316620751259287593005),(299,93393320049419584153231401),(300,11953868503918762827785),(301,11953940561512800755716),(302,11953940565911115702276),(306,990909029500035205),(310,954875284611965060),(311,1026932878649892996),(312,1026937276964839556),(322,12027664488512367419398),(323,60449501097045838499487769),(324,12027736550504854511622),(325,8043748802220925706402),(327,93696104915653750425985049),(329,8523422707027895984326),(333,1040457422232682694),(334,1035942826683719814),(337,54504919585414888494128210767748595716),(339,99135754568063921825587268),(346,108207052178212438181470291),(354,15053020595190753755202),(356,923326993851793540),(358,932334193106534532),(360,2535568626940742411795582428004425),(361,119860593524899),(362,89464237222577361335427080),(367,1031448573509222600),(372,127008962617485),(374,1540282755513507859),(376,14966956190),(380,555404296027928509472026128070190513619010),(381,124826276857160326758129737),(383,12544200349672429617172),(384,4685981958111478079561),(385,106389641527148872540037137),(388,63174011801621296378536093),(390,28413003779760658869198873),(400,539068416266718458408634578121970246172713),(407,7564070381167729320071),(415,8707894651365021622478),(423,13134590742770001485897),(425,1842030525603495980),(427,2393579379406322423706128652378134),(428,936843840786145422),(436,1052282282689999326292541628457),(440,12617996333166656798742),(443,28413003779754060390014983),(444,127008761372873),(445,37783101282034714451451974),(446,122608969900183),(451,125359158239381),(453,15237582624166085640233),(464,14020088509750731038780),(465,102762974739760578751537172),(466,10404391531424638009371),(467,3449173),(468,84628054391834317617831956),(470,1387177408733814804),(472,106390158035981836896297033),(474,120410818699412),(475,14130642861308592717904),(476,9224371956382870790301),(479,67797767473017683897890856354648948765),(493,1040449725516660871),(506,2150173131189928875084353894891550),(507,4605248179172709740822697495731162210969681945),(511,14967029918),(513,1612349146651205673),(525,1720444884026662943),(527,15436906723),(529,13245271212161739063376),(532,881451091183207300280309284900),(533,107599010140684363212816420),(536,127008962543780),(539,8191322759755786788996),(541,106390158035981836895903769),(542,99438502590357785601949734),(543,2548009),(550,7727890247903465320234632484626505),(563,8458747765990530611045497553174578),(564,99139259521501017833545753),(565,106390158035981836896362576),(566,16040706222),(569,170430141087763),(572,69823325300972900019642392),(573,107599010100150317097787465),(574,10470203527),(575,13429734148748914294828),(576,1026940575633997924),(577,500916249433740747871160036878566971506754),(578,15906472108),(585,14093884496543895789647),(586,11363649242107862130708),(588,999920077985456290),(589,13503584176538181550126),(590,16040648878),(592,2535581005434293326926520235851801),(595,314474552489441284032781615133),(597,15680241429891399680048),(598,1711436585125765173),(602,14020097521898996146268),(603,1711436585126035507),(605,107598788793268476805160996),(610,37783101291044111051563044),(614,31058303734152935885262387139378409663627901583364),(616,3449175),(618,1396163717401845785),(632,115461677079123429209940062),(636,126035128867289459990233148),(637,210015244501051),(638,32039670540121858879045636),(640,1387155418031357977),(646,1711436585126035516),(647,37783433354946639397535773),(648,14093884491595690663998),(649,945896811412502722554310058062),(651,116561655931021),(652,106691098178264085825789957),(653,14499438108649850052614),(654,1751936540138848260),(655,391227440384182359172460224537),(656,1017935026518900883),(657,1783483730447679532),(658,1026930671908069381),(659,124824616366432827151122451),(660,1823994134176776196),(661,1842008532686258180),(662,12618126937555850543126),(663,29319698144468333557448726),(664,12618144956902162473030),(665,990912325216346260),(666,3547445),(667,2109588500407897883215809248149512),(668,119860593524860),(669,1769972931565568044),(670,117658348167263),(671,2576168111189302646921681460396064),(674,240188780329932554224498057238),(676,3514649),(677,3547417),(679,3318043),(680,3514653),(683,3318049),(684,51510160965148391581751650419803832326),(685,15385147558008279416877),(687,69275742871637),(691,3449129),(692,3481897),(693,14094316844858177626215),(694,3547433),(695,14352044320389790793794),(696,14499618272979467206722),(697,314470926228392185669124931588),(698,14942340130748496445506),(699,1819512527466643500),(700,69292256807204661012440982612533911588),(701,1040453574143418569),(704,117654254510120),(705,120410819035271),(708,115154169283443240294711316),(709,26599578134324323012624406),(711,3137847),(714,3547447),(715,38085074311364760144543774),(716,15237542093418975084594),(717,1657383493724545097),(718,1711436585663029340),(719,1020100375804530819952653279273),(721,3252549),(722,11363577188362718978073),(724,314470925933356879830936002585),(725,3252551),(726,3318087),(730,3023177),(731,14020088513050473963612),(732,19608405122490663825724948915696222233),(734,2150190453584585897409895756611588),(735,1017933924859789459),(736,14610298737421724516418),(737,9798992004),(738,3579051193653321211912),(739,11437553347727341248553),(741,15384998937023700566036),(742,14020088513049064284205),(743,20771378191898561837429411250211946516),(744,126035128835757662777286697),(746,107598382910851808959569961),(748,287228385944248190045396344852),(749,8523395679379462021252),(750,3514711),(753,3252569),(754,1787965337157812228),(755,80273342496808),(756,1026900988382969956),(759,8052963399303364421297108674592772),(760,900800198816596040),(765,14020088513050473570349),(766,1022576255735541137062792716347),(768,80273342496892),(769,80273342496894),(770,1396163716596441095),(772,968361341193584766),(773,3449189),(774,3481957),(776,14020088513050473963580),(777,37782178872765186451062813),(778,3481959),(779,279805582297442758076450619465),(781,111225861386506744732450857),(783,2271899778577775274351287710793772),(785,117112081981461),(787,11363757328498919055401),(792,3481969),(793,124830114288837714839789593),(795,37782326460230224746815508),(796,7707625167042290613445145379119177),(797,981897982155833478),(798,80273342496864),(799,309519165997544756919897989124),(800,2393611563733162676467502080507924),(801,103064911087296948547690516),(802,60450976962689569609351235),(804,309521886043754414385807376404),(805,419247152002633912475140212974032112369668),(810,2292152473388800928553180386721800),(811,4612194980714644938793),(817,79168125870104),(818,262470492037476332793191841836),(821,1040455773166649551),(833,14020097521897922011165),(836,84627943648308485461057558),(838,62871558927237010538242088),(846,15237433991633413062681),(850,25390246441303524251942918),(851,10920936402532599889945),(853,14056914437307206254614),(854,31133566403653505653219348),(865,15238051006223510855705),(867,28413003779734818936528916),(868,314470019017617729175188652064),(879,14093884498193632993367),(881,118210788761747),(882,279803768797938268057018507284),(883,1787965337627713540),(884,421967749342159459622477478531062644752388),(885,3813588059840100953665745196412329075820142596),(886,17614360279953616567925542525811761172),(887,314468809833471633322033012780),(888,10957874945921974403120),(889,7600977380114030616710),(891,886400735277397600362601693191),(892,279807093712985176152765308945),(893,1026938368556441637),(895,111225344864155832655675433),(897,119860593524832),(898,7708157486397560836224291328073801),(899,262474421489161483201370275844),(900,6288279873302423603151103064326180),(901,7674750845609181282439),(902,954848886466486293),(903,11363757328498918924313),(904,14610330271413866733609),(905,32702415033070910310111986987623380248706257633324),(906,2150173130585465956269840052797468),(908,69520613897495991347322967),(910,93393799696301145501483044),(918,106390158108042179981795401),(922,56494542842844045061542538519756570630),(923,106389641527147772021833753),(924,69823398885340540826091548),(936,990909026681462931),(938,126035128867289459990429732),(942,812122821762973238486863740936),(944,227807566732794247322431291400),(948,15385579921719079870565),(949,124826203092717423957786683),(952,14093884494344469831742),(959,1017936125426548911),(968,981901280825409620),(976,2109610787560546446077945300156424),(983,1396172513494868009),(989,2576168111189302633407583976308806),(999,1035941177416278159),(1001,107599010140683813456879657),(1003,119860593524862),(1007,99136086609449551411879961),(1008,240188780772721961039665725448),(1009,240188780772721961039665741844),(1010,309514329740841444447195701270),(1011,14093884498194169839678),(1012,1720444885033271327),(1013,103367511432038939215175702),(1014,14942245541958624911366),(1015,1720444882952806462),(1016,3416421),(1017,2353039321721917269672125079879748),(1018,12618009843414641926169),(1019,14093884498193834369086),(1020,1387155418501259289),(1021,3383639),(1022,60450460408816211336028227),(1023,12138380987250208456726),(1024,3383607),(1025,2547993),(1026,292180447927016240232135835668),(1027,38386973837478275959742489),(1028,1720444885033295903),(1029,3416445),(1030,3121505),(1031,2535603292888878138225496202870864),(1032,2535603292888878138225496202870816),(1033,2576175539736601658792478325252116),(1034,129757741858988),(1035,14647097636781151133702),(1036,1544804497485185046),(1039,1396180759832076310),(1040,3383679),(1041,3137917),(1042,959382182840926341),(1043,3121521),(1044,2535603292889062664220725840937040),(1047,103366958029716727928602697),(1049,2576168112700828905866535981408297),(1050,3137889),(1051,8486502191235465855176),(1052,124826092412252981700476978),(1053,3121461),(1054,130857387729022),(1055,1391668913867497513),(1056,3416405),(1057,240188780772721990180415242260),(1058,1031441426146705544),(1059,309520676712101926535528972310),(1060,3514721),(1061,115758927287105394028724292),(1062,11474446838078146068542),(1063,28413003779752412531965977),(1064,959379434061930644),(1065,309519165997544756919495245870),(1067,10957937993567776972841),(1068,35062058781549237331238932),(1069,1031441426616492230),(1070,3416373),(1071,517249969382001811665010535616634404945966),(1072,106390084249003342497947680),(1073,93998668456996079970009126),(1074,968389382095757447),(1075,1031448573240713380),(1076,3514709),(1077,53332555767832),(1078,3383655),(1079,262463237744553761984097738756),(1080,123314603042287727034376258),(1081,123615875086324775648419849),(1082,127008761299142),(1083,11363937525265001259058),(1084,37783433305389451108917273),(1085,4685936921012739637289),(1086,3121509),(1087,11400650854583918886972),(1088,12618144956902162350105),(1089,1017935026519163058),(1090,240188780625143520245403852825),(1091,14832754844),(1092,954873078675611672),(1093,2531625),(1094,115154464377298079441371204),(1095,963879732335788174),(1096,1031448573777617060),(1097,3449161),(1099,53332690001944),(1100,999881590178037784),(1101,2892105),(1102,2109610786955935926285395525107720),(1103,2109610787560398836092710112460808),(1104,4686022485557972975654),(1105,15237433991633412866073),(1106,37783322674486047780020244),(1107,11678310534),(1108,125909249654980),(1109,3023145),(1110,13614165527149926465572),(1111,2535603292889062605666233029886029),(1112,15385147574505182036028),(1113,2535603292888472296343975930495036),(1114,2535603292888472287334577115463712),(1115,1031448573777641605),(1118,124524045330201274516955168),(1119,103367843486943064869093427),(1120,2793801),(1121,124523971592764575579807764),(1122,1396180759832076326),(1123,2810167),(1124,89464348029142593159110694),(1125,130857387704494),(1126,2576128492272046993798198600974340),(1127,131406069620886),(1128,841837009926003066741935742996),(1130,11363757363134139375652),(1131,28413003779759009400406038),(1132,13614165527149926465544),(1133,936859236566343813),(1134,3514697),(1136,118211795779732),(1139,812120101089506725772176728089),(1140,4645231397704560358676136479858708),(1141,89464347903039054343864345),(1142,13208337187768711561257),(1143,63145550647122476797166260155119796292),(1144,1031448574247477381),(1145,125357748199465),(1147,84628386437713650757320721),(1149,10330856773201741160468),(1150,114852565098911131373248581),(1151,126457259827241),(1153,127008761233559),(1154,311994441502579288907440308268),(1155,2292184663456931934276724996833312),(1156,106691540900119108827791428),(1157,2531609),(1158,11400484171913575432200),(1159,109962236862598),(1160,11363577184513824161817),(1161,3481929),(1163,4686035998004511760409),(1164,103367511405016790554009622),(1166,106390084249003342296588320),(1167,84628054238689389224984581),(1168,2048741269480584687254327867416598),(1169,1860051520645808150),(1170,89464237222577360865640456),(1171,120960709206164),(1172,2292130184724220264900957787332628),(1173,89464679944432381115809817),(1174,108203214782563847118676038),(1175,14093884496544566927454),(1176,86321596039261),(1177,2576175540341064627155384631164976),(1178,3137895),(1179,127008962560166),(1180,103064763441275221303656456),(1181,279808000370424893023302664236),(1182,102762974726248130400124947),(1183,210014640627806),(1184,1126002723126501533),(1185,2393604140929220610521119093817382),(1186,314470925970209835031416348720),(1187,127008760733831),(1188,287236245327382478658266857508),(1189,7220825053633943386419414843031561),(1190,963880278937100359),(1191,2048763556934763688188181169250326),(1192,79173293318185),(1193,981899631221940264),(1194,114852565098911130903347229),(1196,1040445876621869191),(1198,954842291477291049),(1199,262463237744544753136515039236),(1200,1026930674525446213),(1201,61151911480016112704235382378603331625),(1202,779209056929824904),(1203,106389641527145573804253216),(1204,14020088509751603486811),(1205,84628386370159656816549910),(1207,107599010140684363347304516),(1208,1040445877025054856),(1209,14020088509750529458235),(1210,67797767502730360792979215978949263392),(1211,981899631221940350),(1213,122060220833942),(1214,13134604256868827963428),(1216,66801010553828527658041477),(1217,107598678099293235598630980),(1218,14093884498193834369118),(1219,262474118076930293647676858374),(1221,812120101089506725772310945817),(1222,108203399286036679835312166),(1223,812120101421584151194838286344),(1224,314470925970209835031416348680),(1226,118203875909655),(1227,981901830849265812),(1228,119860593524848),(1229,886400735277397600362400391175),(1230,108203214755541699262930991),(1231,2109588500407897874208609993408520),(1232,63145550647122476612680803369643114532),(1233,995412629462950021),(1234,106389641527148872808988745),(1235,945856013818613620405292507230),(1236,1400689311489990687),(1237,8412674679794329354372),(1238,99139259899807235830259720),(1239,2576175539736011340464119670374431),(1240,86321998692445),(1241,107601666449312979251273769),(1242,122408425186410819356295234),(1243,119688342092277903713206338),(1244,11363433064927097757716),(1246,279803768798005822050959278097),(1248,309519166034501308107826266180),(1249,968389382498754719),(1250,936859236700397703),(1251,127008761233542),(1252,114362699792517),(1253,8412670175095459225798),(1254,8523395679379461947524),(1255,2576168112700718175857000131002400),(1256,14093884498194169970782),(1257,990904628500660369),(1258,963857187447447575),(1260,16040730798),(1261,118211593625671),(1262,59489565169092874325779411905010057288),(1265,114358941237381),(1266,2576175539736601708340871393149008),(1267,103367696007569365969592342),(1268,896296599390552104),(1269,69521167673658758919274630),(1270,20771337532983820851159295846537904132),(1272,89464680084040120937947153),(1273,129757876101284),(1274,129757876101316),(1275,911193692829240380157581721669),(1277,118211795796118),(1278,21103969179245190470645644005760286758),(1279,130857387728993),(1280,84628054184642345204613127),(1281,13208364209916567142441),(1282,1040449725382860996),(1283,314473646385435442613838397520),(1284,120960709206212),(1285,314474552489432276285918461972),(1286,28413003779759009400430599),(1287,124825944703176459210506262),(1288,69219231389185426411004063),(1290,1126026915805282482),(1291,120960574963845),(1292,84628054391823321897607193),(1294,10330856773201271357448),(1295,93091568137790504300855325),(1296,125908242956420),(1297,1031441426750709908),(1298,2924853),(1299,118211594543254),(1300,1396185707030241305),(1301,1031445275377049801),(1302,1040449725181534344),(1303,1603406819253616707),(1304,103669890568996971143118898),(1305,2109610787560103656660682154418201),(1307,15975402814529660551188),(1308,122060220809351),(1309,122060220833927),(1310,119860593524776),(1311,8523413693781193048199),(1315,986405430476644500),(1316,6443147285),(1320,12483715221),(1321,995412629462950000),(1322,12617969311018801242119),(1323,881448370989410184924271812644),(1324,15089733919008555704326),(1325,89767096033440752204529702),(1326,125351037149205),(1328,2941237),(1329,130869799037973216689815569),(1330,128452722261108885795127334),(1331,4317033566388563001366),(1332,117112081784853),(1333,1031442526463664276),(1334,1031441426817818788),(1335,936859236700577927),(1336,10957874947021486030896),(1337,111225344837137533896097839),(1338,115457101795695838296924199),(1340,115457101795695841719599151),(1341,8818584123006265131142),(1342,127008761036966),(1343,8449626715836684763268),(1344,84628054328757533280468999),(1345,10330793722806488186900),(1346,15827923456771934568468),(1347,38387564200847577482436649),(1348,245448422574926069058715598029328151317532899547348996),(1349,31435871735624143372361753),(1350,2535563671855448907461402672087084),(1351,38085074311364760010285086),(1352,3456787027693437828589122985444101105589100566),(1353,21103786617750205598338230519790690377),(1354,463918595274252313),(1355,11400484168065083408392),(1356,38387195256953955630260244),(1357,93091567993669817861308421),(1359,15348127970173423124560),(1360,5973401685),(1361,126451353722919),(1362,84628054391816724827807751),(1363,812122821504678280811744927751),(1365,3023159),(1366,124809201172684),(1367,13023797650400015990804),(1368,240188780625111979652970364948),(1370,2150150844642001512495154605703212),(1371,990909026547146885),(1372,1040457422299799716),(1373,71939609626716073085943942),(1374,85772041625732),(1375,109957673066583),(1376,11363716799951167463444),(1377,1031444175731146949),(1378,14315123807345938309124),(1379,812122821172600858687819816985),(1380,103367511432040588549742614),(1381,103367843581520306378563606),(1382,1076480171736342663),(1383,15436677225),(1384,1035913683048079393),(1385,2576168111189302646921681460338720),(1387,13429734148748914237484),(1388,111225787599531549271654441),(1389,540419908648873741938555594438191997984789),(1390,19275996696640531701615911960748261396),(1391,124809469681862),(1392,37783470270965980770877486),(1393,500914421643819640010504582637496452988972),(1395,314474553264290111771061764137),(1396,103366625961301253099692054),(1397,2576175538829759688598220408610874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569906,get4 s2569906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131c23d816909f9 0x1c43f0416988b6 0x21cc082447b8736 0x21c4430473b81fe) (w 0x25d41f283e1058a 0x74239ec391058b 0xa544e241d187ce 0x1cec2d382588e7f)) (q (w 0x26655286a50132 0x96624681790871 0x8222d3c275131d 0x13bc40087fb1232) (w 0x24dc4d684308d4b 0x66c475817502be 0x159e03888930ace 0x1d061a084371355))) (q (q (w 0x5ce1af817314d9 0x18ba3a1c4c31161 0xb6428345678ace 0x3f216cc3cb0816) (w 0x168c12d462f88ee 0x1d1603382ae84b7 0x1f3a3a3c0dd1501 0xb4c1454749861e)) (q (w 0x1c22169c30f0e92 0xc3e0bb85950ada 0x1512384c2db11f9 0x8ea1f4c13f07d2) (w 0x1e523a5c7f10ff6 0x1b7c3e043c98792 0xfe4240474d890e 0xf5c299475987f6)))) (q (q (q (w 0x1edc2d487bc8a67 0xe4439388a70892 0x6b43cd87a90d2e 0x16a43934765842e) (w 0x124049476d8f7a 0x43e08781350eca 0x17341918ab511ad 0x102c00c87bd03ca)) (q (w 0x3ec32385f30456 0x1a5c27983911146 0x4d41dd80cf0f7e 0x12c2f4810d0ea2) (w 0x71404981d902ea 0x1ea43cd810f0362 0xc44182830b0f82 0x1d7c3dc83df0eb2))) (q (q (w 0x120404182ef00f2 0x1c0403d807d0a66 0x1541848092821f 0x434184c5e90092) (w 0x20c08781390276 0x1ec38085330902 0x7f2087c07900fa 0x14d41058101031a)) (q (w 0x198439385950a96 0x13a43df84dd0e9a 0x1f043d4839103ca 0x1f020c6c7590f36) (w 0x1edc3d483910eda 0x7640d882170892 0x1ec0558701031a 0x6434b805500ae))))) (q (q (q (q (w 0x1d643cd8135019e 0x31c2f4807f0272 0x1f4087811f00f2 0x38452e864080af) (w 0xf1c26d838909de 0x1d643cd83df0f7e 0x15c3c5807d0f52 0xc2424040578d2e)) (q (w 0x4e409d8111021a 0x1ec02b807900fa 0x7bc4a040578e02 0x12040d885e909fe) (w 0x15c041808100fe 0x1e403e807b0e02 0x13a424f89d080af 0x20842fa840b0f7a))) (q (q (w 0xd5432485c91082 0x24d4476407b89e6 0x9cc3db8453130a 0x1dc3de8383140a) (w 0x1f0403d84c70e4e 0x138c1ef809507fa 0x1a5c3df87a9072e 0x1fbc0a086ee80ef)) (q (w 0x1e2c170807680f7 0x2941c380830902 0xeac00c80ab018e 0x49409b81350776) (w 0x3c08680a70252 0x29741aa407780ae 0xc9420585f51082 0x138c1ef83c7072a)))) (q (q (q (w 0x17a43d4832f0ef2 0x127c54f407d80ee 0xf1c1aa86491082 0x1e6c36f838914ba) (w 0xf7c03e87590f52 0x1ef43e084f309c6 0x102c18b870a8103 0xf1c39683890ef2)) (q (w 0x1f43ac87a90f36 0x20432f88490f7a 0xf7c03b85e900ae 0x1cd203ec7bf0f82) (w 0x210441080ab0282 0x102c2fa85f30256 0xf1c1ca83df064a 0xf402b87b90f7a))) (q (q (w 0x1de43d487c109c6 0xcd43cd8759065e 0x1efc03b85e900fa 0x20417080908103) (w 0x1f419a879b0eb2 0x1dc2f4807f00ae 0x1e9411e879480af 0x125412b86ac80fb)) (q (w 0x1ac0f1408183ca 0x141c0e4864680d7 0x1f1c1dd846f02fa 0x98c55c81730866) (w 0x12540fe87bd02be 0x29e0f2872f09ba 0xe443618aa31145 0xa0c289410d87ce)))))) (q (q (q (q (q (w 0x2834427866105de 0x17944af85951332 0x2b6c314853310a2 0xd4c05580ad0172) (w 0x15fc31380a70a46 0x1e4c117822b021a 0x38418680fb0db2 0x1f341c883e701ca)) (q (w 0x1af4274872f0ece 0x29e27981e510f2 0x294c50b87510b85 0x4361a089c310ca) (w 0x17cc16c847f1185 0x248a087c3c70c8e 0x12540b2810f0dce 0x4343c980bd1222))) (q (q (w 0x8ac29183530c42 0x245c45086d9045e 0x13a426e87670f9a 0x189c27988790d7a) (w 0x55a087c72f03ca 0x1ef40b3849511aa 0x5ec0bb87c70352 0x13743b387cd02fa)) (q (w 0x44639781e50c4e 0x2104405870905fd 0x33c332820b0b1a 0x86c47484d30702) (w 0xf7c1f183eb0c6e 0x13743b387cd021e 0x57c1e3862709d2 0x2f424a87bd1222)))) (q (q (q (w 0x245c36c810d0f26 0x1cbc27988790d7a 0x1f1c0c0839703ca 0x2f424a87bd0352) (w 0x245c36c810d0f26 0x21e435e872f0222 0x29c3d184f303ca 0x274417a840a821f)) (q (w 0xcdc2bb8665136a 0x17341aa821b0e12 0xe5c1e3863705fe 0x1b640868793017a) (w 0x21243298a290b8e 0x14d4400882110d2 0x1e8c087857f0b0e 0x13a443c86bd014e))) (q (q (w 0x13cc3b387cd03ca 0x1cbc3ec84dd0fb6 0x4361e38354814f 0x43e06480c70b85) (w 0x1a7a088c0c91049 0x643c087b1014e 0x47e05e814e814f 0xdcc2cc812d151d)) (q (w 0x13541108a0b0416 0x7941d680e109de 0x152c2ca8335078e 0x17243fd85d30a6a) (w 0x4a627180bd11a2 0x1aa096c17d06ad 0x117c0db85c7040e 0x215c020801f0332))))) (q (q (q (q (w 0x59c227802510f6 0x7e0be81e509ca 0x1732012c5890a0d 0x28a2020c6271076) (w 0x506365806b9352 0x1c9439181290e41 0x794276812c829f 0x28a42c787e8825b)) (q (w 0x14144d9836482af 0xfe409d41b18776 0xcbc049832d0026 0x6de075807300fe) (w 0x4de09b83130269 0x19920ecc70d0031 0xf343584207895a 0x2b40444217878e))) (q (q (w 0x10bc134848484af 0x5c417ac41d0862 0x11b418a83588613 0x28fa185c1a313b2) (w 0x68c0b843138532 0xd66242881486af 0x14d426888bf03f1 0x137436f86610cb6)) (q (w 0xff646082fe870f 0x68c13682c708d9 0xee21688150076 0xc9422e89f70eb9) (w 0x9b620e8115090e 0x27d2216c5bf002d 0x23c445b826b05d6 0x212c36f42eb883a)))) (q (q (q (w 0x2adc3a882448893 0x11c422b82d0889f 0x5b42d9875c85a3 0x115c03382530172) (w 0xf7c199837e82db 0x152c47d425384e6 0x77c37889f08903 0x51405581b089ff)) (q (w 0x6c60b387f10eaa 0x912289c8330cc9 0xb42299c2650046 0xdec12982d1878e) (w 0x11a4102425383a6 0x203c32683df1126 0x11c41cd8325096a 0xf6a1bdc4f309b2))) (q (q (w 0x7fc36f446981d6 0x59c42e857883ff 0x15e41dd85d08af3 0x67429785c08af3) (w 0x3de1c780ad01ee 0xe0413983df113d 0x276c29b419d8706 0xe6c0ce80cf0a8a)) (q (w 0x130c2e7419d80e2 0x11c41e385bf804a 0x173622c8397017a 0xfa22e7c90d0929) (w 0x1142b940db81b6 0x139c29886df0fd6 0x2a4a1f4c38907ce 0xf2c1de8575091e))))))) (q (q (q (q (q (q (w 0x13cc419880f0aee 0x14c61c7832509ce 0x8522b9c4db1025 0x5435145d189a6) (w 0x17a639987c10f0a 0x5a2310c29f014d 0x244c30682af00c6 0x285a031c24f08b6)) (q (w 0x4a411e41699346 0x276415d42af8d46 0x24dc4e381d50096 0xabc3da404b883a) (w 0x1e9c35181d5871a 0x10842f442af8032 0x210449882fe8bd3 0x271c13982ab0b66))) (q (q (w 0x145c1738a7f000e 0x10c421780390492 0x1404387815f0d82 0xd3405e839900e2) (w 0x1f0420e81e50f0a 0x11743ed40398bd2 0xe63c286a30072 0x254433e83290951)) (q (w 0x10c40b8802f011e 0xba423782e705c6 0x68c0eb8359102a 0x1f6c14d849d08ba) (w 0x121c01c85850c62 0x17a43e0841d107a 0x1ccc3ee8785069a 0x116438e402f8032)))) (q (q (q (w 0x29c28087dd08e2 0x1f0426f801902ce 0xde420b86a30e66 0x6a4157802f053e) (w 0x10aa017c2af005e 0x29c30687dd08b2 0x7940b384950b0a 0xd8400c82490156)) (q (w 0x1f5a01cc34506be 0xf5c1ec897712e2 0x1be4111867d0d82 0x116432b87b502ce) (w 0x1a8c3ee801908e2 0x2ae43e0829f014e 0x1ccc0178797029a 0x1f043998039011f))) (q (q (w 0x1e5c14f814d1572 0x130410042ab805e 0xd8c05c8249004a 0x1b040cc80c712be) (w 0x88410d82230aca 0x11c422c86570eaa 0x59c05386a30fba 0x17400c81e509c2)) (q (w 0xd1401c83bb0556 0xa7c3ea8237012e 0x1e5c0a68ab90f82 0x180a01cc733005e) (w 0x80204bc07500e6 0xd0c20b83610156 0xcb44bb824910ea 0x14cc14a873f0572))))) (q (q (q (q (w 0x19f43608097011e 0x7940b386f90446 0x11c422c87b50cae 0x29c35187dd0032) (w 0x53455c87c1053e 0xe4399802f0f2e 0x7940b382008073 0x25e1f08ac8811f)) (q (w 0xa9c1a9862912c5 0x183c2d9862d061e 0x10ac0d882210436 0x13bc0b384710cae) (w 0xa9e0f2832508ba 0x11bc25285b5158d 0x20f421784870d46 0x1f7415387c1083a))) (q (q (w 0x1e5c0a687d5086a 0xc941c7845d005e 0x643da80390f0a 0xa9e39982490fb6) (w 0x59c24a8a250855 0x19ac0d1846c8557 0x53420e883d05ea 0xabe01787970682)) (q (w 0x9cc3608a330d45 0x182430183830046 0xabc13782f108d2 0x1ed4192873308ba) (w 0x126450b83df0fb6 0x1c5c15387a70682 0xe43c2802f0f2e 0x1fc440588ee84df)))) (q (q (q (w 0xea2153c47109b2 0x3c0ad42af8726 0x12740f88a15138e 0x10bc24281a3034e) (w 0x2520d3c41d107a 0x25444c088870662 0x11c4192862d095e 0x1f7439987b5054e)) (q (w 0x26ac22b8031006a 0x92401c87850f82 0x1e5c1ae835b0776 0x1f6c13782e5005e) (w 0x1e5c1ad814d034e 0x69e13782e5005e 0x138423882231341 0x1b7409f87e283e3))) (q (q (w 0xd041ed8469019e 0xe6c1ef83bb0156 0xe43c28a090f6a 0x1e5c0d388e10d46) (w 0x14d4387426f805e 0x50c20787dd0bfe 0x31c00c86c103ca 0x1ed41cd826f0c06)) (q (w 0x1e1438b874107be 0xeec0a684310072 0x69c47086a31412 0x562137c02f0f2e) (w 0x1f7420782231092 0xf7c3da839b0286 0x1cca0acc3bb12f6 0x1f040f2839b129e)))))) (q (q (q (q (q (w 0x564067814d0862 0x9bc00c80c90d82 0x282447080ab0d46 0x1e5c01c8785034e) (w 0x6f20acc7b5005e 0x86c106858d015a 0x59c0b681b10442 0x11c400c81e50cae)) (q (w 0x13643ed873308ae 0x1f5411b80e10fba 0x69c21887c10f2e 0xe3c277802f029a) (w 0x1e140ac87a70f6a 0x2a22017c6a30072 0x20043fd891301c6 0x267c2a08547049a))) (q (q (w 0x8dc29788470206 0x6e201cc0e109de 0xe4408a8633090e 0x18b43a5862a81c7) (w 0x69e57486ea82b3 0x158407f88030309 0x13bc11b857501ee 0xe44070852f03ca)) (q (w 0x9f41b841b980c2 0x13d445940e781ce 0x2b3415d41bd877a 0xfa2106c2b9088e) (w 0xe9c1768351004e 0x191c32687fb1042 0x81e2fd8206804f 0x208441c81b300f5)))) (q (q (q (w 0x45420b82070c8e 0x7fc2438491091e 0x115c40783bd0796 0x79411b838f064a) (w 0xf9c27984ef09ba 0x136c013407b88e2 0xe242b98335078e 0x1a5a013c09b07ce)) (q (w 0x6ce237847113e6 0x12a137c87d0969 0x12e20e88cb093a 0x130420b8821134d) (w 0x2ac24a82010afe 0x13a41af83610492 0x27b2100c16703ca 0x7e4172c2370442))) (q (q (w 0x94e1ca825285cf 0x193a174c6cb0d9a 0x270431c82fd00c6 0x11c412781d305a2) (w 0x18e192845d078e 0x115c23883e70a61 0xf1c01384b483a7 0x8840e9802e849f)) (q (w 0x1a6c11b86570436 0x1a1c00c86a109ba 0x22620e9c6950d3e 0x394188831500aa) (w 0x68c017846d14fa 0x27fc175830914f6 0xa7c0e98697083a 0x1a4434a838f06ce))))) (q (q (q (q (w 0x1a8404d802e83a7 0x18a04dc69503a6 0x26cc4704063872a 0x9432680ab0c16) (w 0x11c426c84f3096a 0x11a422741d382ce 0x20240e986810776 0x19642578663005e)) (q (w 0x88c0d8867f0c5a 0x1a441a080190cae 0x1a4c34d847100c6 0x117434a83250136) (w 0x812031c6870d3e 0x1a82168c29707f6 0x68c184406380c6 0xd04335846c85e3))) (q (q (w 0x6cc40a803b0346 0xbc279882908de 0xc9404d8693053e 0x121c20e868708ba) (w 0xeec031869713fe 0x6426e86950d3e 0x3e424e41b38d42 0x1a8414d84f3078e)) (q (w 0x138c34f8487083a 0xc9414f80190d22 0x1a544ff868708ba 0x1a7c0318697005e) (w 0x2b0c051824081f3 0x249c47883130cd6 0x3e420e83411412 0x1a1403186970366)))) (q (q (q (w 0xb92031c09b0d26 0x9204dc0b30186 0x6422c816708e2 0x1a3c34381a90d2e) (w 0xbc2798063014e 0x1a5435083c709b6 0x1a4c5508572804b 0x18c05386a1004a)) (q (w 0x1122012c02f0d2a 0x27fc4fa84870492 0x93c283869708de 0x29c5508335004e) (w 0x136c01784f300c6 0x9e34a86a1078e 0x7942cf809b1245 0xe0c00c8657019e))) (q (q (w 0xde4148869709a6 0x9401386930352 0x29c34786870d36 0xbc27984e900c6) (w 0xeec10040258d42 0x1a5c1ef845903a6 0x1a1c0d4857b0682 0xbc34a80a70d42)) (q (w 0x1a3c01286910032 0xeec137402780c6 0x134c20b8201084a 0x196436f8487022a) (w 0x116423886570362 0xc2204dc3e709ba 0x2ae417589f50382 0x1a4c04d869704c6)))))))) (q (q (q (q (q (q (q (w 0x1a4400c8479004e 0x29c350802f004a 0x1a5434380630d1e 0x9e1a18a46804b) (w 0x10c2031c0770b85 0x251c4ac407790ce 0x6a6238872681f3 0x2420d9c5d106f1)) (q (w 0x2752048c46d03ae 0x251c15c41c181c2 0x6cc3cc41d3852a 0x22f2100c0cf01c2) (w 0x92127c3910d86 0x15410642018402 0x4c31d420d8092 0x9be1ef82048027))) (q (q (w 0xe12009c0170025 0x115c39342f59206 0x233a17ec8f30e5e 0xbd218ac2971206) (w 0xe6c3b942f595be 0x107403b432d872e 0x95444685b680ef 0x110a12ac4df079e)) (q (w 0x23aa198c445010a 0x3f20b1c1dd02c6 0x3f622e81631156 0xf9413a87ff0b4d) (w 0x141c575851482c7 0x13a411b86510cbe 0x54392434589e6 0x247c48580c486a3)))) (q (q (q (w 0x125c36440c580ce 0x26dc2e085230632 0x164c2a4810086b7 0xdc603885ce86bb) (w 0x2482062c0b90189 0x82a1c2c0dd02f6 0x2174400849501ea 0x79449285650ac6)) (q (w 0x9342e0439580e2 0x14440348ac70bca 0x161441089130ee2 0x3d410184950afe) (w 0xc940f2823701a6 0x1252034c4e9072a 0x165451440f5952e 0xbf40ce42038cc2))) (q (q (w 0x1ef43bc83250e4e 0xe9e401868885fb 0x257c37383a98416 0xfa60f282370a46) (w 0xd463d483510eed 0xe9e06c83a71451 0x1dc17188db02e1 0x68c1ac881504c2)) (q (w 0x10b2025c41d0096 0x3c4e3417183de 0x1ad4055802683df 0x195c22c82230556) (w 0x7943d987250f52 0x31c01342e38032 0x28a444086ce804f 0x198432d859509a2))))) (q (q (q (q (w 0x4d426b853d09e2 0x9404f8a510142 0xd6601784e90032 0x93c3d281570d9d) (w 0xeac09c813d0a7a 0xd641b083b50776 0x12740eb8093004e 0x29c01782e3022a)) (q (w 0x9cc14882b10566 0x64124827103de 0x24025829f004a 0x9e00b834b02e2) (w 0xd7c1b18a510a41 0x167c362413d8696 0x55c41086cd0da6 0x13cc274853d13a2))) (q (q (w 0x4e4054877e83df 0x75c0f78113111e 0x9408a848708da 0x1f4017834b0032) (w 0xe34507859e8153 0x1c9410087a9066a 0x13cc05487890f32 0xbc139807d09d2)) (q (w 0x4f4053829306f2 0x6400b8171004e 0x9e025829f004a 0xe342cf825507ed) (w 0x195c1108237066a 0x1e241a181108153 0x195c11186b50152 0x1eb439287a909e6)))) (q (q (q (w 0x9400c87b30f32 0x285a089c39f0096 0x1f209ec3431106 0x56c447813d03de) (w 0x121c23681ad03ae 0x90c0788113022a 0x21d41bc802f052a 0x94053800b0026)) (q (w 0x9c025829f0032 0xc1c07c89c6804f 0x9e013828d0882 0x12540e6803f130d) (w 0x152c29a881f0202 0x88410d85df0b2a 0xe3400883750b16 0x13bc07080bd066a))) (q (q (w 0x1e643d687a90f12 0x95c215401183ca 0x5ec3f881450eaa 0x7941ba858b0bae) (w 0x116423880e109de 0x1b0c2cb403f82ce 0xc3c3fd86a50fea 0x131c212860f0c0e)) (q (w 0x59c32b8221007e 0x38427781e508b2 0x29c0a784710722 0xe44094878f0f16) (w 0xa4403e8011053e 0x9400c804b04e6 0x11642df4011886a 0x11642c484b4807f)))))) (q (q (q (q (q (w 0x53c37d8471005e 0x2f41e38397014e 0x643cc87870f36 0x295a078c07d004a) (w 0x1e2c303816708e2 0x3e626e81290d86 0x1e2405483ef0619 0x13cc07c87ad0f52)) (q (w 0x9400c80a7005e 0x53c01240a9853e 0x105c054807d0032 0xa7c02580f100fa) (w 0xe341c887888153 0xa7c01280f10152 0x55c36840a98096 0x1ecc38183f9005e))) (q (q (w 0x3c61ef8019004a 0xfe401781570d99 0x6401287950f22 0x2a0c15c40f987be) (w 0x210c2ff82490a96 0xba089c3970816 0xf1c29c83f90a3e 0x3e405e83970226)) (q (w 0xf7c18b830501e2 0x8541bf89cb019e 0x9400c80a90522 0x3c601384d30096) (w 0x165402c8661044d 0x28a4118809f0482 0x1b6c4938a09142e 0x941fc83ab005e)))) (q (q (q (w 0x1661bf83df0032 0x29c0b384590331 0x1742c887310ad2 0x111c15d8a2902ea) (w 0xc44182802f0db6 0x1efc02c85391386 0x85414f80250032 0x29a02cc29106fe)) (q (w 0x82c1b0858d0ed2 0x55c0ba86e30da6 0x111c07684e909e6 0x270c188820d005e) (w 0x9400c81e5059e 0xf7c10a80cf053e 0xaaa07cc29106fe 0x29c362811588b2))) (q (q (w 0x55c05582490da6 0xeac01789271412 0x16407c8aad07f2 0x794148837f07be) (w 0x57414f80250032 0x1cac4c3405989a6 0x82c1238495095a 0x165429a880b08e2)) (q (w 0x29c3308659031a 0x276427489d1038a 0xaec223802f090e 0x33c077804900aa) (w 0x16414f81e5086a 0xf7c14a803d0096 0x2ab41d583610156 0x9401380f109a6))))) (q (q (q (q (w 0x75c09a40558032 0x3e614a844708da 0xffc07c80510269 0x3c402c83b300aa) (w 0x1560138aad0096 0x3e63cd84290f45 0x199c36283911379 0x70429e81570d9e)) (q (w 0x75c02d813b00e6 0x16e14a844708da 0x1b1404dc1670135 0x4ec09ac6cf0da6) (w 0x16c0ba8051122e 0xa7c01780a705c6 0x160c124804b00b2 0x6455680f1004a))) (q (q (w 0x4e202dc055004e 0x13c1dc80cb076a 0x1c02a805b01de 0x3c402c84cf001e) (w 0x3e0138aad0096 0x1aa4359809b0d6d 0x9400c81e510f2 0x69435a404f89e6)) (q (w 0x13c3d4872500ab 0x164053802f0032 0xa7c025802701e2 0x16c1eb853280b7) (w 0xa7c556800f014e 0x1752007c02701e2 0x11c425a845910fa 0x3e202dc7a90e4a)))) (q (q (q (w 0x1934361860b0df6 0x1b4a04dc4dd0c8e 0xc0c21d867500c6 0x1b0c1c883e70be6) (w 0x16c04d84b50f36 0x105c0128019005e 0x14cc1dd804b00b2 0xb3406383630492)) (q (w 0x3c4007815d0222 0x55a02dc02709a6 0x26e3cc86d107e6 0x26c29e81570269) (w 0x3c402c8019004a 0x26e017804b004e 0xc441828a6f088d 0x83404d80870276))) (q (q (w 0x3c14682cf00b6 0x28409b809a80b7 0x265c50b80cb013e 0xb3c310805b110e) (w 0x3c401384d3001e 0x12545348426801f 0x59c22c857f0c0e 0x29c3ee87310d86)) (q (w 0x1ecc14f802503ca 0x1e943df801909c2 0x105c0788059001e 0x3e025802709a6) (w 0x28b42c380cf1509 0x2f41cb85010366 0x9400c879500fa 0xb8450240278f66))))))) (q (q (q (q (q (q (w 0x14ca02cc25f1412 0x1afc33d832f07b2 0x3944a789bd0db6 0x1e94070839107ce) (w 0x59c01387dd00b2 0x9400c81e50e62 0x1efc14f80a70f66 0x21d2013c00f0096)) (q (w 0x3c16380a90022 0x4600c802709ba 0xd7c29984d303a5 0x15402dc25f07b2) (w 0x1ea4013800f0032 0xa7c05387250096 0xde4008879880ab 0x16143068425082e))) (q (q (w 0x116402a87890a02 0x1c940b380a708e2 0x12c14f80250f52 0x15600c802709ba) (w 0x1e6c37d85cd0e45 0x12c01280110f0e 0xa7c053801909ba 0xba008c02700aa)) (q (w 0x12c008805b009e 0x15414f80a7001e 0x85c0894011804e 0xb8409581d90d62) (w 0x2724016802b062e 0x13cc07488790592 0x1241ef802f0802 0x28b417a8059019e)))) (q (q (q (w 0x2c00882910366 0xb1c012801903ca 0x154013800f0596 0x2e403280f4801f) (w 0x14d4173820a8023 0x9e26e81e50b2a 0x142a6810b10f1 0x36406980dd003a)) (q (w 0x41407f811d0236 0xf342c385490aa2 0x79411b870f0446 0x940a18019016a) (w 0x760388730800b 0x1e0c0128549020a 0x74012402b801e 0x258200ec00f0f06))) (q (q (w 0x742e282490862 0xac2c3850102be 0x50c19680050f2a 0x6401280b5001e) (w 0x11bc4fa8350803b 0xbfc26182490a1e 0x3c3c483d10c26 0x1c3c2c38869016a)) (q (w 0x640f2801d0f66 0xe643bb402b804a 0xac012801d001e 0x1bba00ec01d0f12) (w 0xeec504402b891e 0x59c15581f10492 0x194c2c2860d016a 0x640f2870f0a6a))))) (q (q (q (q (w 0x1ecc22b8725004a 0xcfa016c00f0eee 0xbac23785db07f2 0xb43d48509083a) (w 0x14d4329822309ba 0x1b4416884f30dfa 0x15fc400802f1452 0x640f287b30e1e)) (q (w 0x743cc87b1004a 0x1e941cd8004805b 0xb400780250eea 0x194c341802e8093) (w 0x640f2870f0a6a 0xdc4398404b804a 0x1cc422e819c809f 0xd040128143064a))) (q (q (w 0x1f64025800f0f06 0x7401680490096 0x289c16880ec803b 0xd04004800702d2) (w 0x1b6c09f804e8013 0x2ac063860108d2 0x640f287bf1356 0x9400787830736)) (q (w 0x11b2016c0090682 0x27fc335804985e2 0xd04004802d083a 0x11b41ab8076805b) (w 0xc5420e800f14fe 0x16ea025c9ff083a 0x278c3ef867b14c6 0x9cc3ec82df03ae)))) (q (q (q (w 0x1cc418a89c708da 0x9400787830736 0x12c00389ff083a 0x640128795017a) (w 0x1efc00a87308097 0x9400787830096 0x1afc01680190f2a 0x12e16f8090805b)) (q (w 0x64401183d9002d 0x170c06783da802f 0x26ac05580c701ea 0x1cbc004839b00e2) (w 0x79435e80a70f7a 0xd0400780250032 0x15603880f4809f 0x154362813f1561))) (q (q (w 0x12ea02cc39b064a 0x16342c282090c1a 0x59c22c8145092a 0xf6c06780590e3e) (w 0x1f7a02dc1e508d2 0x9cc22b81450b66 0x31c37186af0d52 0xf7c055805b0b86)) (q (w 0x3c01287411356 0x2c1a0801909ba 0x241202dc02d08e2 0x1f7c20584a505ee) (w 0x16cc2fa862d038e 0x3f43aa821b0aca 0xc9422b81670cae 0x1aec354837b0736)))))) (q (q (q (q (q (w 0x285c00483bb0d5e 0x6421a847100b6 0xb41a0800f004a 0x19d4234806280b7) (w 0x4fc0a380090da6 0x13c02d82fd0d6e 0x16e1a0800f004a 0x27fc17583150091)) (q (w 0x1643654049883a 0x33c2e184690da6 0x2ac1a089fb0dc6 0x11c40a285b280b3) (w 0x1adc35484570fbe 0x90c1be80c70e72 0x2ac1a682730532 0x1640ab802e80c7))) (q (q (w 0x1d044d583df00c6 0x3c012801903ca 0x124027800b0682 0x71c2cb4059805a) (w 0x3f40ce8565027e 0x11c432b837b0362 0x1adc354832508ae 0x241dd86af0d76)) (q (w 0x13c02d8059142e 0x9400c83410092 0x152024c02d001e 0x5ec1728069015a) (w 0x13a402cc395009f 0x1c8432b819d005e 0xc9422b82530f1e 0x94196801903ca)))) (q (q (q (w 0x59c01f405b801e 0x1dcc38f80bd078e 0xfe238832d09ba 0x9400c800f00b6) (w 0x248405682e480b7 0x79406c813f00aa 0xeec055812680c7 0x13fc33784a106e2)) (q (w 0x115c192847102ce 0xba401784e900b2 0x1ac4390865700c6 0x79401f82530f1e) (w 0x124196802d0032 0x6c0038025001e 0x6400a879280b3 0x16439780a7004a))) (q (q (w 0x12f40f540598092 0x1fe4313810d0436 0x150442e88411002 0x13740f286890a86) (w 0x8bc4504069817a 0xccc1c083df005e 0x24600c81e50986 0xb9404880410a45)) (q (w 0x794261811f0436 0x2461e380250032 0x2441aa8213005d 0x33c06980dd0dce) (w 0x1c9c05e83c700d2 0x1643bc878b0f72 0x137411b84350036 0x1241968019005a))))) (q (q (q (q (w 0x11ea00dc025001e 0xf7c02b8675028e 0x33c06c89cd0da6 0x2f4380800f0ef2) (w 0x15e1e38019004a 0x1a42a185250b95 0x2f41e380570d12 0x1e2c3dc86b70e4e)) (q (w 0xcb401680190ef2 0x29a02bc025001e 0x3c0128019007e 0x1e441dd89d2807f) (w 0x3341ef83fb101e 0xd241a385db09e6 0x16c33786cd005e 0x195c0b686f900c6))) (q (q (w 0xcb426e8471064a 0x1bd422d8167001e 0x6401f80150f1e 0x543588793004a) (w 0x15c01f8019004a 0x16601680490036 0x16439082530e5d 0xb400d8057007e)) (q (w 0xec217401b8092 0x12a01dc41d001e 0x3c14d81c3052e 0x129201fc03b083a) (w 0x1e4c4ae845d0ace 0xfc3378327004a 0x3c196803b08de 0xfe4ff8487004a)))) (q (q (q (w 0xfa025c06b005d 0x194a01fc01b0092 0x23a4283815f146e 0xbc01d84f308de) (w 0x3c19684dd03ca 0x9405e89ff083a 0xfc01dc3c70032 0xfe00d8049005a)) (q (w 0x6c024803b0059 0xfe01f80490e42 0xfc007803b0ee5 0x7401680490036) (w 0xb600787768037 0x64012800f06a1 0x145c37989b08077 0x3c218807711d2))) (q (q (w 0x6401280bd069a 0x254339403f883a 0x7f42c2856913e2 0xfc0af8033121e) (w 0x117416f83a70da2 0x1ec42798299052e 0x3c0f2802f0536 0x2f41a687b309ba)) (q (w 0x107401283990032 0xec01686b50e4a 0x19ac00b863c805b 0x1ad41a080090626) (w 0xb420e86fd0f12 0x1b44514802e802f 0x18f42bf84691002 0x1c9405580c7092a))))))))) (q (q (q (q (q (q (q (w 0x1ea41a080091356 0x640f287890d6a 0x5c016800f004a 0x1b3a004c01d0036) (w 0x1e643d280190096 0x24da00bc009004a 0x2004105817500a6 0x1c8c53d896b0a82)) (q (w 0x1dd4012801903ca 0x1e644ff841d001e 0x6e01784e90012 0x6c06783110275) (w 0x27fc00b8a7b00a2 0x1074004800f0f32 0x27fc53d818708da 0x1074004800f0f32))) (q (q (w 0x107400780170662 0xc2c18440178012 0x29ec00380850536 0x4fc0a386cf0ce2) (w 0x74359800f004a 0x243cc89ff083a 0xe543914017802e 0x1e6c017801909d2)) (q (w 0x940078775002e 0x13c32b401b8012 0x1e7c0f2801b0e46 0x1e6c3d2847102da) (w 0xe6c00c87a3002e 0x243ba80250f32 0xd6a00dc02f001e 0xef41e58577045e)))) (q (q (q (w 0x2b410d85290bca 0x195c07e83850942 0x8dc39186fb06e2 0x5b4192879f03ca) (w 0x761cd879b08e2 0x1374284883b0759 0x15040238922805b 0x37403081030a6e)) (q (w 0xbc00d801c8067 0x1e6401287a50032 0x243ba80170f46 0x72c2bb4009801e) (w 0x91c25684a5095e 0x164442e880b0c62 0xe200bc4710b1a 0x211c0f280c50372))) (q (q (w 0x6e1c980e109de 0x93439b82a70be9 0x6a00ec4570796 0x2400c84350e56) (w 0x9400e832508ae 0x257c1b685988037 0x35429b821b0a82 0x3f4490896b0a8a)) (q (w 0xc9400d80710cae 0x137407084ef046e 0xe4c062845708e2 0x9400c81e50012) (w 0x257c09885428037 0x35408182210436 0x1c40b386571242 0x115c26e80e1046e))))) (q (q (q (q (w 0x760f28393018a 0x163400b82a509f1 0x146c294855d030a 0x8dc08180ff00c2) (w 0x794062845708e2 0x130c27a83f68073 0x13e41238611049a 0x150c2a0885d1016)) (q (w 0x115c1c98471046e 0x3fc05680388077 0xe4c07084ef0076 0x7344c34039803a) (w 0x3fc2a088010416 0x79400180ad100a 0xd3c18d82068007 0x9f452a80330a5a))) (q (q (w 0x8ec0e6896902de 0x20043fd84d50416 0x150c2a087f11016 0x137407084ef046e) (w 0xe4c062845708e2 0x252a019c01d03ca 0x6142c680170fe2 0x7d428d85290aba)) (q (w 0xcc08180ff00c2 0xe4110821b0006 0x31400d801d0e56 0x8dc21a839308ae) (w 0x2407084ef03ca 0x11c400c84dd004a 0x15241e580988007 0x16342c985d50eaa)))) (q (q (q (w 0x257c013820b0c1e 0x8dc1c8801101aa 0x137407084ef03ca 0x88410d877702ce) (w 0x1c7c14384590cae 0x6423880030efa 0xe004800f004a 0x1c18481a314f9)) (q (w 0x241b3800f14f6 0x25943364017883a 0x82c2c9854911ee 0xc2400b817500a2) (w 0x1abc53d8007128e 0x1ddc1c8800513fe 0x640f282870ee6 0x2407084ef06ce))) (q (q (w 0x3c3bc841d004a 0x16007871f0006 0x3fc39b83cb01ed 0x164c2a488490206) (w 0x27fc00b81750416 0x4a4393872b0e42 0x640f28237108e 0xe4c00180e109de)) (q (w 0x6e0128009000a 0x7607f890b0759 0xe9200dc01b0e49 0x17bc19e8527025e) (w 0x153c2ec81650002 0x8dc291857715b6 0x5dc26a87fb0726 0x38427788010416)))))) (q (q (q (q (q (w 0x166c3d6402783ca 0xb142fe83d48067 0x14a429585ed02a6 0x142c23a80ad0bca) (w 0x1694256801d02ca 0x9c10d88d509ee 0x1c3c31386050066 0x202c40086310bfe)) (q (w 0x15042a3854b10ba 0x1c422e81030a86 0xc00283930036 0x13bc0f28237086a) (w 0x1374012800901c2 0x9d438a40038032 0x974151833b0eba 0x14740a985a10ed6))) (q (q (w 0x142c23a80ad0a52 0x169425683ad02ca 0x9c10d88d509ee 0x200448986270c0a) (w 0x15042a3885d1016 0x13bc0f282370a86 0x1174038839309ba 0x12bc16e825c800b)) (q (w 0x11744898631047e 0xf5200dc1df0652 0x193c256850b08ea 0x86c26e814b0036) (w 0x11d4414401b89ee 0x58c24d85c10796 0x1dac19d801b064a 0x18942f681530b42)))) (q (q (q (w 0x1794294851d0aa6 0x181411582290a36 0x79411b880109aa 0x1c41c984dd09de) (w 0x2b4070868908ba 0x67c00282af0172 0x15bc562401b89ee 0xce0b183bd0eba)) (q (w 0x14a41b981531461 0xf5413e833b0742 0x142c2d085eb0546 0x262c251819a8073) (w 0xe428e827d02f6 0x12b428584750066 0x6c32385630b62 0x79411b821b09ee))) (q (q (w 0x1c41c984dd09de 0x2b4070868908ba 0x6e00282af0172 0x168c2f2827d0545) (w 0x158c2d8819b0e22 0xe4c11b802712be 0x23aa019c45d00e2 0x7740b086271116)) (q (w 0x2a5c387403988ba 0x2b4019403b816a 0x6c15780b90d12 0xec01c84dd000a) (w 0x794070839300e2 0x38c2038828800b 0x13740048025064a 0x10743d680030032))))) (q (q (q (q (w 0x117c23284610f72 0x9421a845d000a 0x1600180190012 0xef433284d1020d) (w 0xb64115865b0bf6 0x1b7c32385f30816 0x1b0c1f38133045e 0xe4c26e823709e6)) (q (w 0x27fc243802f064a 0x2400c80050e56 0x1c940028727004a 0x1ec0174005800a) (w 0x1cac00280090032 0x88c016401b8e4a 0xf542ce402d816a 0x1834316864f0b36))) (q (q (w 0xb04161897d0fe2 0x2b42f2895f0bda 0x15401d821b02f6 0x195c1ca80390022) (w 0x6c038801502ce 0x8dc1c9800508ae 0x2407084ef03ca 0xc00c84dd004a)) (q (w 0x165c1f382ec800b 0x1354105817712be 0x79411b858d0bae 0x283200ac0e109de) (w 0x2b42038089098e 0x5143aa85d5084a 0x1ddc09f80150fe2 0x137407081e50022)))) (q (q (q (w 0x59c01280090efa 0x3c00c821b0442 0x541c88776802b 0xc23884590cae) (w 0x3c01280190012 0x25941844015800a 0x29ec003894700fe 0x27fc35786cb0cda)) (q (w 0x1ddc0a1813f028e 0x1dcc00a8779083a 0x3c0128019050e 0x14001800906ce) (w 0xe00780050e3e 0x1644489863104d9 0x1c400b81750416 0x384277801903ca))) (q (q (w 0x3c3c180250736 0x27fc004836700fa 0xc39880030f66 0x1c441078818800b) (w 0x181c16a80bf0476 0x5627785630afe 0x208404b84fb0641 0x5ec2f280150ff6)) (q (w 0xf9c2a28159072a 0x1f442778237005e 0x1c40b18011064a 0x1cc402a80ad08ae) (w 0x143df800901c2 0xc3c187b30736 0x9400c81e5001e 0x17ba002c7d90007))))))) (q (q (q (q (q (q (w 0x8dc2918adb118e 0x1f3405c80e109de 0x6400180a7055e 0x189c01280090722) (w 0x640f285410afe 0x8ac1f386c3000a 0x241c88133045e 0x612008c025000a)) (q (w 0x19c03085ef118e 0x2aea00ac0e109de 0xbe40ba848705de 0x9f432f884f0dbe) (w 0x17bc2f285dd007a 0x8dc21a83530a46 0x8ac07084ef06ce 0x191c16c8133045e))) (q (q (w 0x17cc1f384f30722 0x2e405684dd0d86 0x8840dd8508802f 0x54080401b89ba) (w 0xf9c0708435002e 0x14ec2ae85230a82 0x1b0c323857f0036 0x8ac11781e509e6)) (q (w 0x29c39583910266 0x3c01280190022 0x1600280030012 0x1c3c26e8627004d) (w 0xc3d8400983ca 0xfd2001c02f000a 0x3a41c0400585ee 0x19843fb400f8692)))) (q (q (q (w 0x4651482310b2a 0x20a43238323015d 0x1224238844b0b6e 0x56279841909ca) (w 0xf2c2028423006d 0x13944c28493002a 0x11c4279844b0832 0x9244c140158912)) (q (w 0x196418b87f1057a 0x13cc2258985140e 0x50c343401788e2 0x640f288788037) (w 0xedc4c240258d0e 0x193c43884aa804f 0xf1c3248507066e 0xcdc086402f89b6))) (q (q (w 0x9c32c88711082 0xbc23a89b5130a 0x15dc29d857d03c2 0x1224279818106a6) (w 0x1ca4395871b0e66 0x2f426d83c70006 0x1cbc08f821b0442 0x1c940a380190e4a)) (q (w 0x21244b3402f8d0e 0xfac1f18665068a 0x122427989cf0302 0x1ccc27684db078e) (w 0x6408f82210436 0x1cac38d802f0d0e 0x1cbc39280030e52 0xce1ec8a08805f))))) (q (q (q (q (w 0x1a1a01bc1230271 0x1aa201cc725028e 0x4fc343401b8036 0x3244f480928077) (w 0x1c9c108885b018e 0x196418b880b0b6e 0xc0436f80270e3e 0x1ca424487230b02)) (q (w 0x1ccc279872f0006 0xda01fc3d90776 0x20c01f822507f6 0xf5c01c8a3d0cd2) (w 0xbc390872507b2 0x1b1201bc7250036 0xde39280370076 0x1c9c01cc44b12dd))) (q (q (w 0x196442882110fe2 0x92418086df0e3e 0x122449383650e46 0xee39780030e52) (w 0x1cc2c080170e4d 0x1c8439281b704c6 0xc3948733005e 0x2b0c0d440178e5e)) (q (w 0xf7c1fd83f9140e 0xc9418087230932 0x1b8400b871f159e 0x13cc39780030e52) (w 0x51c334813f0d8a 0x8c06485e70d0e 0xdc01d801909ba 0xbc39087250e66)))) (q (q (q (w 0x1cc4a982b6802f 0xc043dd871f04e6 0xd7c39185810666 0x179c00b8a090b06) (w 0x51c334803b0192 0xc39480230d0e 0xbc390872f0e4a 0x6c01b873309e6)) (q (w 0x9435440178e4a 0x6e39984f30e4a 0x1a1c12289e300d9 0x2b3c0748325113a) (w 0x1b1413982d30e3e 0x8141a08a390516 0x16041f6822512f6 0xf5c4e78a3d07be))) (q (q (w 0x1c9437083bb07b2 0xc394848909ca 0x5c00d873309e6 0x96397802f0e42) (w 0xc5c195868d0cd1 0x16040d7853f0e3e 0x1cbc00187290e46 0x1c7a01bc7330e4a)) (q (w 0x126443283df15a6 0x1ca437080370682 0x3242f384f30006 0x8c39287330076) (w 0x1cbc00b801b004a 0x1b1200bc02f0e42 0x1a1c00c801700d6 0xe200bc7250e66)))))) (q (q (q (q (q (w 0x28ac50487270492 0x6200dc0030e52 0x12d2011c72500d6 0x9626c80151046) (w 0x1aa408880c70489 0x29ac00c81e510f2 0x1b1443284f30e5e 0x1c841a087330046)) (q (w 0x1c7c1c88723072e 0x8e39280170736 0x19641dd87f10035 0x1c9c26c8015004a) (w 0x1c8c39087330046 0xe6c1c883970e3e 0xc394872b0e36 0x1a1c00b872f0e4a))) (q (q (w 0x5e101841a802b 0x221200dcaaf0829 0x5439840238722 0xbe056809c802b) (w 0xde03380b90201 0x1a0a01cc3251211 0x1e3201dc9851046 0x79450f403f8006)) (q (w 0x12606e8a00808f 0x15dc15682790a51 0x143427b8ae10946 0x5840fb404b8a16) (w 0x6d42618708809f 0x1461aa82ff0672 0x1aca029c7f90031 0xf6400940558e1e)))) (q (q (q (w 0x2ac1b2405787ae 0x1663fc8787075a 0x1561ec80550f49 0x79410585c710dd) (w 0x186263843880b7 0x114c2448a5b0331 0x186030835480c7 0x1e9a033c22b0ab1)) (q (w 0x76c03286e90456 0x114c0cb819903ba 0x1d5c3cf86a7014e 0x34c46285850ad2) (w 0x7942bf88010416 0x1c8c0be84ed0032 0x1e9a034c0030f3a 0x34c06e806900ce))) (q (q (w 0x15fc40088c50416 0x640f287570f3e 0x1e74391817d09da 0x2e437440698006) (w 0x171c033822b03fa 0x5f427681e5118a 0x162033c0dd01a6 0x76c124804b0776)) (q (w 0x1a9c0cd875d03ea 0x164440585691226 0x5f43ab879f0b1a 0x114c0f2862709ba) (w 0x2e403880030f3a 0x1234538404b815a 0x114c38885231256 0x1b61ae820a80b3))))) (q (q (q (q (w 0x15241cd804b0201 0x13b40f2820b0b26 0x1c4001879d02fa 0x1e8c3d280690f32) (w 0x10e2039c7230032 0x15424488a9082e 0x1dd413181730f4e 0x82c2c8861500e6)) (q (w 0x5f4276801903ca 0x1e743d1845300d2 0x842039c7230006 0x15c02a81370242) (w 0x704067826302e6 0x1a438786b300e6 0x15600c81e50f4a 0x86c0b286e700b1))) (q (q (w 0x13740be83ad03fa 0x1de19281e50c4e 0x12c033c0670f4d 0x1e7c3cc839b00ee) (w 0x1374001879d0eae 0x1cc3d187230c4e 0x640f287a500d2 0x162025c0550eea)) (q (w 0x1c44494814b0652 0x36437380770aaa 0x794313870f02fa 0x14040b2821b017a) (w 0x13b40f283a90732 0x124028405582fa 0x164c420880b0a92 0x19c10540518b1a)))) (q (q (q (w 0x1e641cb83c700a2 0x2f4280816500aa 0x1e7c025878700a6 0x1e740be84ed0eae) (w 0x1c8c31384dd0006 0x640f287a500d2 0x23a2025c4210f46 0x14041cb83c702be)) (q (w 0x21dc5114051817a 0x2e454d40539122 0x624025879a80ab 0x1b9c3888523091a) (w 0x1e8c31387570f3e 0x1c8c02a80030f3a 0x1a43d284dd11aa 0x1e6a02cc01903ca))) (q (q (w 0x1e1c02c812d00e6 0x64001879d0a02 0x1bea02cc0690e46 0x12e00c80590096) (w 0x584462822b00b5 0x15a4353805982ca 0x16e2bf85851002 0x2632033c4f310f1)) (q (w 0x5ac26240698972 0x88c4aa40738442 0x12c349407789b6 0x2dc30a80688097) (w 0x1a60be87af0b22 0x59426482590c95 0x1ee0fb81fb02c2 0x3ec1db14e5)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509734987502575367690101888523583492),(1,231),(2,2150173131189928875083254047719454),(4,68627642574071256218776735125933989913),(5,163),(6,119860593524869),(7,122060220391571),(8,38388006967746289983545369),(9,14631420108),(10,40),(11,4685968444011107835929),(12,52),(13,240188176162202172338383011860),(14,309511608403224587785885368340),(15,314471832959790012871897063449),(17,29319919505386771369402393),(18,172884213875445638384442215364310881337410),(19,2576175538829538359203331123642448),(21,2576145827664243249198766473338924),(22,4612235516959112011801),(23,1062177338641738441851440119827),(25,968391031631937693),(27,84628054328772926644600837),(28,874019823727242252231819968580),(29,314474553079777631738687561757),(31,14227914836),(32,37783433282871452972195881),(33,4612194981816908029993),(35,11363716813695129919517),(36,10330573020586223763463),(37,1753174),(38,114362699776135),(39,11363464594522804396052),(40,6247549202771628238479119511625753),(41,6247549202774875261810036286332978),(42,93091567993669817861349381),(43,121510330744989),(44,51510160994871042077944828488549965849),(45,420610109402299834031972350344979785498649),(48,3992296194164459988364980993907795505073930260),(49,2576158207668988368353941480833032),(51,38388006895661207953580057),(52,38387453524891682654822441),(53,4686035998005518393369),(54,292180447484226824620203999240),(55,713075527037368654650774061065),(57,4612194981816908029997),(59,14020088513048594522141),(61,267915539338625677685291750230832213008933719877255174),(62,111225344837137533896089641),(64,3800484189479333339156),(69,113809185407112),(71,31435797993673398306545684),(75,103367511445551387431854102),(81,8338914727846705537171),(83,917576),(88,262463237855265752723526688774),(93,462803294968578417144156475555498315423750),(96,562998337637621789),(104,14647012049144898576388),(109,29319661219451688064376857),(115,12617996333166656823303),(121,3449191),(125,38388006882169653008252950),(135,117108525670534),(138,309519165702297758803371040788),(140,89464348038143194538647559),(143,37782510927670961842331673),(148,37782510927672063031681049),(150,3800484171886341857302),(160,495223772970062885818844225561),(166,11073994836),(168,1391677159399276566),(170,218259904036963),(177,257520847869503565512575205384),(183,252559716987521837668862312452),(192,572024229797994543),(193,3837386686477556195335),(197,13023964331421091987516),(206,4361238031037259339522879969820697),(208,37480611401557445557133340),(211,31240913386210107012432263249171464682584049631236),(213,38387564200847576878358559),(216,8458292204962398966890084463714345),(218,30225949719762040749342724),(222,309520072249205631669158674492),(223,120410952949907),(227,732891939054826197901163962393),(228,15237433991633412866070),(232,115457101809206639528173615),(234,567501387509178393),(241,33853833920188962826453008),(249,12618036865012607426579),(251,1387141674136010772),(255,2576175538829796663165456852115536),(258,122060220833990),(264,1031441426348056724),(267,954848891298914397),(270,11437512807084357656598),(274,121510464987343),(282,14462814841979846115358),(283,67),(286,8322211925),(300,886400735609443500039457857577),(301,14647165196274395291652),(302,11953940565911115702276),(306,990909029500035205),(311,118211795796063),(322,12027664488512367419398),(324,12027736550504854511622),(327,93696104915653750425985049),(334,1035942826683719814),(343,10330568534579856220180),(346,108207052178212438181470291),(358,932334193106534532),(364,7708187196958725059795520710180941),(370,309517048606306346713332465668),(374,1540282755513507859),(381,124826276857160326758129737),(383,12544200349672429617172),(384,4685981958111478079561),(406,954873078675611673),(425,1842030525603495980),(436,1052282282689999326292541628457),(443,28413003779754060390014983),(451,21104030006662124282079054351051431972),(453,15237582624166085640233),(465,102762974739760578751537172),(470,1387177408733814804),(472,106390158035981836896297033),(479,67797767473017683897890856354648948765),(484,954831297233788957),(500,1315888260561409457991978091976343994809597956),(510,12138371980050819481620),(513,1612349146651205673),(527,15436906723),(539,8191322759755786788996),(541,106390158035981836895903769),(542,99438502590357785601949734),(543,2548009),(550,7727890247903465320234632484626505),(563,8458747765990530611045497553174578),(565,106390158035981836896362576),(569,170430141087763),(573,240188780772654411993527296020),(574,10470203527),(575,13429734148748914294828),(576,15975560459756863954964),(577,500916249433740747871160036878566971506754),(585,14093884496543895789647),(586,11363649242107862130708),(588,999920077985456290),(595,314474552489441284032781615133),(598,1711436585125765173),(602,14020097521898996146268),(603,1711436585126035507),(614,31058303734152935885262387139378409663627901583364),(618,1396163717401845785),(638,32039670540121858879045636),(640,1387155418031357977),(646,1711436585126035516),(649,778599036777980492004645857114345326908008315409553260585),(652,106691098178264085825789957),(657,1783483730447679532),(660,1823994134176776196),(662,12618126937555850543126),(665,8117526769664288407665),(666,3547445),(669,1769972931565568044),(676,3514649),(677,3547417),(679,3318043),(683,3318049),(684,51510160965148391581751650419803832326),(685,15385147558008279416877),(687,69275742871637),(692,3481897),(693,14094316844858177626215),(694,3547433),(696,14499618272979467206722),(697,314474553079750605192651513876),(699,1819512527466643500),(700,1032506372676056076587421311017),(711,3137847),(714,3547447),(717,1657383493724545097),(718,1711436585663029340),(721,3252549),(724,314470925933356879830936002585),(725,3252551),(726,3318087),(732,19608405122490663825724948915696222233),(734,2150190453584585897409895756611588),(736,14610298737421724516418),(737,9798992004),(739,11437553347727341248553),(750,3514711),(753,3252569),(754,1787965337157812228),(760,900800198816596040),(765,14020088513050473570349),(770,1396163716596441095),(774,3481957),(778,3481959),(779,279805582297442758076450619465),(781,111225861386506744732450857),(783,2271899778577775274351287710793772),(784,1646704),(785,117112081981461),(787,11363757328498919055401),(791,111225787599515054718165033),(792,3481969),(795,37782326460230224746815508),(798,80273342496864),(799,309519165997544756919897989124),(801,103064911087296948547690516),(802,60450976962689569609351235),(804,309521886043754414385807376404),(810,2292152473388800928553180386721800),(811,4612194980714644938793),(818,262470492037476332793191841836),(833,14020097521897922011165),(836,84627943648308485461057558),(846,15237433991633413062681),(851,10920936402532599889945),(853,14056914437307206254614),(854,31133566403653505653219348),(867,28413003779734818936528916),(879,14093884498193632993367),(882,279803768797938268057018507284),(883,1787965337627713540),(884,421967749342159459622477478531062644752388),(885,3813588059840100953665745196412329075820142596),(886,17614360279953616567925542525811761172),(887,314468809833471633322033012780),(891,886400735277397600362601693191),(895,111225344864155832655675433),(897,119860593524832),(898,7708157486397560836224291328073801),(899,262474421489161483201370275844),(900,14020088513050675093573),(902,954848886466486293),(903,11363757328498918924313),(904,14610330271413866733609),(905,32702415033070910310111986987623380248706257633324),(906,2150173130585465956269840052797468),(908,69520613897495991347322967),(918,106390158108042179981795401),(922,56494542842844045061542538519756570630),(925,8296198800915111078599154133573652),(926,67797767502730360792979212129181892633),(929,15385147571205036466236),(930,812120101089506725772176596997),(931,10330573038178409807879),(932,126457260597391),(944,227807566732794247322431291400),(976,2109610787560546446077945300156424),(989,2576168111189302633407583976308806),(1001,107599010140683813456879657),(1007,99136086609449551411879961),(1010,309514329740841444447195701270),(1011,14093884498194169839678),(1014,14942245541958624911366),(1016,3416421),(1017,2353039321721917269672125079879748),(1019,14093884498193834369086),(1020,1387155418501259289),(1021,3383639),(1022,60450460408816211336028227),(1024,3383607),(1026,292180447927016240232135835668),(1027,38386973837478275959742489),(1029,3416445),(1030,3121505),(1032,2535603292888878138225496202870816),(1035,14647097636781151133702),(1039,1396180759832076310),(1040,3383679),(1043,3121521),(1044,2535603292889062664220725840937040),(1047,103366958029716727928602697),(1050,3137889),(1051,8486502191235465855176),(1052,124826092412252981700476978),(1053,3121461),(1055,1391668913867497513),(1056,3416405),(1058,1031441426146705544),(1060,3514721),(1062,11474446838078146068542),(1065,309519165997544756919495245870),(1067,10957937993567776972841),(1068,35062058781549237331238932),(1069,1031441426616492230),(1070,3416373),(1071,517249969382001811665010535616634404945966),(1073,93998668456996079970009126),(1074,968389382095757447),(1076,3514709),(1077,53332555767832),(1078,3383655),(1080,123314603042287727034376258),(1087,11400650854583918886972),(1092,954873078675611672),(1097,3449161),(1099,53332690001944),(1101,2892105),(1105,15237433991633412866073),(1106,37783322674486047780020244),(1110,13614165527149926465572),(1111,2535603292889062605666233029886029),(1114,2535603292888472287334577115463712),(1121,124523971592764575579807764),(1122,1396180759832076326),(1124,89464348029142593159110694),(1126,2576128492272046993798198600974340),(1131,28413003779759009400406038),(1132,13614165527149926465544),(1134,3514697),(1136,118211795779732),(1139,812120101089506725772176728089),(1151,126457259827241),(1155,2292184663456931934276724996833312),(1160,11363577184513824161817),(1161,3481929),(1166,106390084249003342296588320),(1169,1860051520645808150),(1171,120960709206164),(1173,89464679944432381115809817),(1174,108203214782563847118676038),(1175,14093884496544566927454),(1177,2576175540341064627155384631164976),(1178,3137895),(1180,103064763441275221303656456),(1181,279808000370424893023302664236),(1182,102762974726248130400124947),(1183,210014640627806),(1185,2393604140929220610521119093817382),(1186,314470925970209835031416348720),(1188,287236245327382478658266857508),(1190,963880278937100359),(1205,84628386370159656816549910),(1209,14020088509750529458235),(1213,122060220833942),(1218,14093884498193834369118),(1219,262474118076930293647676858374),(1221,812120101089506725772310945817),(1224,314470925970209835031416348680),(1226,118203875909655),(1229,886400735277397600362400391175),(1230,108203214755541699262930991),(1234,106389641527148872808988745),(1237,8412674679794329354372),(1239,2576175539736011340464119670374431),(1242,122408425186410819356295234),(1243,119688342092277903713206338),(1244,11363433064927097757716),(1249,968389382498754719),(1256,14093884498194169970782),(1262,59489565169092874325779411905010057288),(1266,2576175539736601708340871393149008),(1267,103367696007569365969592342),(1269,69521167673658758919274630),(1277,118211795796118),(1278,21103969179245190470645644005760286758),(1281,13208364209916567142441),(1284,120960709206212),(1288,69219231389185426411004063),(1291,120960574963845),(1292,84628054391823321897607193),(1294,10330856773201271357448),(1296,125908242956420),(1299,118211594543254),(1301,1031445275377049801),(1303,1603406819253616707),(1309,122060220833927),(1316,6443147285),(1324,15089733919008555704326),(1328,2941237),(1330,128452722261108885795127334),(1331,4317033566388563001366),(1333,1031442526463664276),(1338,115457101795695838296924199),(1340,115457101795695841719599151),(1347,38387564200847577482436649),(1349,31435871735624143372361753),(1350,2535563671855448907461402672087084),(1352,3456787027693437828589122985444101105589100566),(1354,463918595274252313),(1356,38387195256953955630260244),(1360,5973401685),(1362,84628054391816724827807751),(1363,812122821504678280811744927751),(1365,3023159),(1374,85772041625732),(1375,109957673066583),(1376,11363716799951167463444),(1381,103367843581520306378563606),(1384,1035913683048079393),(1387,13429734148748914237484),(1388,111225787599531549271654441),(1390,19275996696640531701615911960748261396),(1393,500914421643819640010504582637496452988972),(1395,314474553264290111771061764137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x88c05a80e10039 0x2a9452c401d8286 0x24b41b7407f8e76 0x122c14087fb10da) (w 0xd4c1df408387ca 0x2264ce8712810b 0x1224261856b0569 0x24e00186988123)) (q (w 0x5204cc0590a01 0x29d4462409b952a 0x8bc27488011042 0x27e311850a813b) (w 0x59403d85bd0ded 0x12fc26481e703d2 0x1ee22a81fb03ee 0x28610b83c90d7d))) (q (q (w 0x114c4c289351405 0x13cc03b40a98912 0x202c04f83ac80ef 0x143204fc4dd10ba) (w 0x1c0a057c223079a 0x3205bc3fb07f2 0x22c04a83af05c2 0x3603c812b024a)) (q (w 0x12b42fd80890fed 0x18ac405886d1042 0x12941e583bd0c5a 0x1374238841913ca) (w 0x1224272832509e6 0xf2c4f2407988a2 0x213440f408988ea 0xc74142408b89d2)))) (q (q (q (w 0x2fe1968888812b 0x171a062c003106d 0xe4c1bb40c789d2 0x35622d81c6819b) (w 0x742071c4e515cd 0x114c12c40e589ce 0x3be1cb880681db 0x58a023c4e3008d)) (q (w 0x114c03e40f1871e 0x28e05280a280fb 0x187a052c3910b51 0xe3409440f588be) (w 0x3e61cb811e81ef 0x1c12041c4eb0105 0x139403140fd89b6 0x60b2800080c7))) (q (q (w 0x7f207fc1b10af1 0x8605c81010042 0x40e3f6893d0a51 0xd5426584c715b9) (w 0x41e0b384e30c86 0x7f207fc47101fd 0x10da085c0ad03d2 0x27ac4fd40c98192)) (q (w 0xc04087aa821b 0xe2c0028a028103 0x12243d6875b10da 0xbcc431400588a6) (w 0x2a342828059094a 0x18ac2fd87f91222 0xf0400286470afe 0x13943d6875b079e))))) (q (q (q (q (w 0x60400881e502fa 0x1224034822b09e6 0x105c532400588a6 0x57c02c842f0b22) (w 0x15fc283891108de 0x13cc27184e50c8e 0xa12088c1e502fa 0x82c50180dd05ee)) (q (w 0x444400886d0716 0x1402085230b56 0x79403481810456 0x1ea43d984f302fa) (w 0x1eb43ad84530102 0xe6405384891542 0x1ed400187ab09ca 0x20600c8015017a))) (q (q (w 0xf7c1c182730151 0x3ae1a08a3b01d6 0x1c42088c26b11c1 0x59c32b89490436) (w 0x14ea089c4dd08e2 0x60403480410456 0x1ea451583bb03ca 0x17842f184530226)) (q (w 0x1eac1ce80150912 0xa7c3c487ad0006 0x1ec43da84f306ce 0x44e00c80810f66) (w 0x82c2c8836910c5 0x139c0f280e102fa 0x29c22987b50912 0x5400187ab053e)))) (q (q (q (w 0x44e00c81130f32 0x1ed40b388570d4d 0x1ea43bb80030f56 0x208404888388237) (w 0x9ba048c4e510da 0x46c00a411d84e6 0x3a400886d08237 0x3241b1826b0b86)) (q (w 0x25ec16382cf07ba 0x1bf40628a3b0932 0xe4c3cc83410f6a 0x1ec43bb80030f56) (w 0x2dc1348032818b 0x4438786d10d6a 0xce00187ab03ca 0x24bc05bc6610a6a))) (q (q (w 0x1ed427980c507be 0xe4c3cc811b0f62 0x1ecc3bb80030f56 0x44c04087890032) (w 0xd0408640818d2a 0x32618b885a818b 0x76c56c81cf1191 0x44e29d8234821b)) (q (w 0xd7a08dc21b1581 0x11a08fc2631442 0x15437540478446 0x48e41784cb0676) (w 0xef41e5850515c5 0x1b6c09f86a0824b 0x39c176816e824f 0x9fc55340e7845a)))))) (q (q (q (q (q (w 0x24ac06982e48253 0x1b9c388412b8d12 0x4ae11b86890256 0x20e2006c0750019) (w 0x1c1a03ac1ed0672 0x1fc39e412f85b2 0x4c60f2862680ff 0x1ea099c21b12e5)) (q (w 0x46c192862f024a 0x12440ed86fe80f7 0x7ec0d081fc824b 0x4de3228762826b) (w 0xc941cd80390825 0x17fc24089fa8073 0xe6c01c841304e6 0x28ac3e04039864a))) (q (q (w 0x1f2c228844b0f0a 0x4c20f80a28277 0x4f61fd8a108147 0x289c515825f0145) (w 0x11f455e80cb018a 0xd045048927142e 0x139402d40a38006 0x163c249405b82fa)) (q (w 0x46c0fe866500b2 0x5f40f284e509ba 0x32e09884f30302 0x5161f6813f0dc9) (w 0x2363a4829d0119 0x186a077c0ef0da9 0x1bbc0ee8161115a 0x1224229817d00d2)))) (q (q (q (w 0x1f6403586d88297 0xef402d80ca829f 0x51409386d70796 0x1e0a065c2370dca) (w 0x32c36a41278282 0x4f40a78127028a 0x32e1ef83bb1456 0x7a0a0c8630439)) (q (w 0x1f643e387bd09ba 0x1efc07586d2803f 0x12240f280170d5a 0x1edc0f28114802f) (w 0x32c00f80170f92 0x282412484990006 0x28c493810f0156 0x1a3a00bc00b0776))) (q (q (w 0x14d4079863100f6 0x198432d865d1456 0x137407189850d2e 0x1a6c350869f08a6) (w 0xc00b868b0d32 0x249c055849907be 0x1ea200bc00b0776 0x1ec40718985016e)) (q (w 0x5c34a87ab0f66 0xeec24c83df0006 0x1e4a00bc0150016 0x1e3203dc7d9078e) (w 0x52a051c7c9078e 0xf1c1e588530f1e 0x114c034822f0456 0x2f409a40b78912))))) (q (q (q (q (w 0x32e3ca87d109c6 0x4c402a878f0dd1 0x34c06584dd078e 0xe2c431857f043a) (w 0x79427280a1022e 0x1a4117822b02fa 0x120a071c48908a6 0x2f42c286311532)) (q (w 0x2dc3ca80cb078a 0x38c1f1840507d6 0x8dc0f28069045e 0x114c24480a1022e) (w 0x1a42050c0030146 0x28400a40a390d6 0x13a03dc07b0146 0xd9c002404f8442))) (q (q (w 0x1ec400a80030f56 0x1ec34a87890f66 0x10640474005802e 0xe200bc7cb0f82) (w 0x1b743ed8785027e 0xc515813d11fe 0x2824124849907be 0xe600589270156)) (q (w 0xe43ed813b002d 0x282449382490156 0x1e5a00bc0030776 0x1a8c00a80170abe) (w 0x1600287b5000a 0x1f9a00bc02904b9 0x20842fd89d10056 0x13cc2fa85f31016)))) (q (q (q (w 0x2e40fe402b89d2 0x1d1200bc25d002e 0x443c9407b84a2 0x6aa01fc797007e) (w 0x248c461408f87da 0x21fc1d640a1914a 0x146437340a389ba 0x15dc4da87e5081e)) (q (w 0x88429140b78a46 0x38e37380cb8436 0x1a243ef89950815 0xc942a185b30bea) (w 0x41e238810681e7 0x6d418e80d70035 0x15428387090c7e 0x132c2618339066e))) (q (q (w 0x2104405835505fe 0x4fc05e84e310ba 0x199406a80f48037 0x13c08d8507123a) (w 0x217440585690bfe 0xfac2a185470a96 0x1c423d810507c6 0x66a027c4f309ba)) (q (w 0x202c2b4813303c6 0x60422a858d0b22 0x13a426e817d043a 0x3d627981e50082) (w 0xc7c27282890551 0x2b5c23f87e7057e 0x32c2d780d50466 0x35c0688a590c3a))))))) (q (q (q (q (q (q (w 0x15b4410889312d6 0x17cc2fb82210a96 0x13cc4d788110bfe 0x1c405c83ed0876) (w 0x1ea068c4dd027e 0x40a03dc25107fa 0x21a42bb82ff04a2 0x2f42bf8587013a)) (q (w 0xd5419c83e881ab 0x2174420809d00aa 0x79405e85430a82 0x10fc09540d789d2) (w 0x35428080550ab2 0x35c344874701a6 0x88410d84dd03ca 0x34e27980bd0c6e))) (q (q (w 0x1c24065802904b5 0x27428082ff096a 0x150442e88411016 0x18dc27984dd0a86) (w 0x2c1664029817a 0x31c55581248017 0x35e530849481ab 0x45624988350761)) (q (w 0xcac49980891369 0x114c272848903be 0x4cc07e8664824b 0x3f627188411016) (w 0x60410d8221016d 0x236205bc4f30146 0x4ae03e81db02f2 0x14d4449801711cd)))) (q (q (q (w 0x4cc0f386530c9a 0x26dc2d1812b10a6 0x2244f2811507c6 0x13742798079004e) (w 0x1dcc03883250f2a 0x1e343a9878f0f26 0x5e00188ff0d22 0x79402d813500d1)) (q (w 0x1f0c06987c88263 0x1f4409840d38006 0x122432a814309c6 0xc9405e80d30256) (w 0x1bc483413180e2 0x86c33281db0256 0x15c42a983250c6e 0x122434d81370182))) (q (q (w 0xf8c27981150112 0xfb427189e508ee 0x1be34c8325004e 0x9fc094817f0879) (w 0x2244db806f102e 0x18fc05d406f804e 0x18b402f80651082 0xf8c332807d0256)) (q (w 0x9c04489e507d6 0x1df43a780b68177 0x199205bc77b017a 0x9fc46640c181da) (w 0xd544c5840d0672 0x152c42089130bfe 0x41412585430a8e 0x3b603d80710ec2))))) (q (q (q (q (w 0xd5439a84c71335 0x150418c884110da 0x41407682a10a86 0x3b627280710ec2) (w 0x262082c93905fd 0x14d42ca84e502fa 0x19f433c80788133 0x47420540798cea)) (q (w 0x152c48985ff0fbe 0x456192839b0a8e 0x102a00bc0170f2d 0x9cc1ef87df1136) (w 0xc941cd89fb12f6 0x1b54272821c823b 0x28ec2e180e90dba 0x1e842dd83df0b2a))) (q (q (w 0x4441b1824911ce 0x47406781010156 0xc08a819d027e 0xd0419280710736) (w 0x45450e811c8253 0x4a208ac0710736 0x1f2a08ec00311fe 0x16e2069c00301a6)) (q (w 0x3f42de893b04ee 0x12f4405859d0236 0x7f40b08339066e 0xe6c42083550996) (w 0x3f627180bd10ba 0x4ac07e81310fb9 0x41411c824b01a6 0x5c07980bd00f6)))) (q (q (q (w 0x1c41cd800311fe 0x1e433b4017864a 0x814517808d0cf6 0x1e842d983df0fe2) (w 0xc401a800711ce 0x51c1b189ab0492 0x47408a819d0156 0x23fc19280170682)) (q (w 0x1e038839b0006 0x60407a805501c5 0x1c40f2805b075a 0x5e0a384f309ba) (w 0xc3e3839b009e 0x2a018c7cd0ece 0x4f402b8a3b001e 0xd8c49386bd0db2))) (q (q (w 0x2ac05a80d10222 0x1d9c1cd83670062 0x1f643ed83410f9a 0xc00f87da8017) (w 0x5c076400b8016 0x2c3c980bd0fb6 0x1d9c3e687d909ba 0x23fc1cd80070f8e)) (q (w 0x33c0a040078006 0x3ac2bb80c5136a 0x35403486810456 0x1a6c345817d011e) (w 0x1a6404484e50912 0x11dc19284dd0006 0x1a6447f86a313ca 0x137434f83250006)))))) (q (q (q (q (q (w 0x1ba005c0070d42 0x1a6c345848909ca 0x1a8c27183250d32 0x2fc34886a10006) (w 0x23fc003869f0016 0x1e0018005002a 0x43c07481110be1 0x19c07586af018a)) (q (w 0xc3bd81e5024e 0x1a3c3c287830f02 0x261404c86608017 0x2ec19180b70812) (w 0x1dcc07c821b0442 0x943bc800b017e 0x1df43a783670f0a 0x1a3c00188ff0ef6))) (q (q (w 0x543c184dd0f02 0x2792003c005000e 0x12d424484e5089a 0x43c088400b88e2) (w 0x28ec35a800f0c7a 0x44019870f0da2 0x1eb43ad81e500b6 0x1ed43d880030f56)) (q (w 0x5e00a80070f66 0x1ea4270800b0f65 0xc3d587b10f6a 0x23fc0038005002e) (w 0x1c34a8003002a 0x174c30c80608017 0x138c272809902fa 0x1e242448a49002f)))) (q (q (q (w 0x1eb43d587b10f6a 0xc47f80810eb6 0x2c00a8007000a 0x1c3bb80070d2a) (w 0x1dc41d8046800f 0x7e04886468017 0x13cc2258419096a 0x1a5c03586d2804b)) (q (w 0x9626e81e5004a 0xc6387883b015d 0x5a019c0d70805 0x7940194035872e) (w 0xfac20b89dc8067 0x164443180530c2a 0x79414f821d14ce 0x114c0be848909d2))) (q (q (w 0x1542598062808f 0x11c373816500ca 0x26e42bb85230b5a 0x8ac0be823703ca) (w 0x114c2448069045e 0xf7c067897a808f 0x13a4400838b043a 0x11c08786be809f)) (q (w 0xd9c01987bf14d6 0xd0443284890fa2 0x13c2bf808f0db6 0x1afa019c0030f92) (w 0x2ac05a892700ae 0x1b6c1a089c30066 0xce00187c9011e 0xcc3ca80bd0069))))) (q (q (q (q (w 0x1f243e8848908a6 0xa7c05380030fba 0x1c00286a1046e 0x14ca019c7b3002a) (w 0x1b544e1886500ae 0x1f2c033806b0d72 0x218a01ac34103ca 0x15dc23a8059136a)) (q (w 0x8ac2ce850703fa 0x1040c086470afe 0x1224279804f00d2 0x5f426e823703ca) (w 0x132023c4ed08a6 0x1b0402b810f044a 0x98c219846f0062 0x1f040a6803914d6))) (q (q (w 0xd3401a8043008e 0x1722018c1e50006 0x8dc08185e500ea 0x194c19b885e8073) (w 0x1542bf85351072 0x32c2bb81550072 0x137411b848f0922 0x794279804109d2)) (q (w 0xc8c27e40398436 0x11e4148649063a 0x9842e181bf0025 0x11c237843304ce) (w 0x57c26989c310ca 0x794280805500a2 0x26d2009c39709ba 0x27442bb82ff0e12)))) (q (q (q (w 0x208404e88690ca6 0x8dc2bf85870a6a 0x11e27984e909ba 0x32c330822f14f1) (w 0x40402c86e70b2a 0x1540098195031e 0x108401c80470a02 0x3bc27484dd046e)) (q (w 0x86c0f284f30082 0xa7c014804901f2 0xa61cb80030f86 0xa43db8459020d) (w 0xc3e5878d072e 0xfac1f1885e8053 0x16437388630d56 0x8dc0f281fd00aa))) (q (q (w 0x8ac276817d09ba 0x32c229848900d2 0xe627981810146 0x280c24980dd0509) (w 0x20044368821043a 0x32c2d580390afe 0x60424484ed08a6 0x167201cc4f30146)) (q (w 0x13cc01c8463003e 0x114c26e81e506ce 0x21241d1840a803f 0x164c24f88531082) (w 0x79410e80a10b1a 0x13b40be84dd046e 0x15201cc48d0916 0x3643738113107e)))))))) (q (q (q (q (q (q (q (w 0x79424680cb0072 0x86c1cb84dd046e 0x40a01cc0f90442 0x1b42c6805f1082) (w 0x32c2bb86e7043a 0x5f426e823703ca 0x11e110821b09da 0x17c00d80130db9)) (q (w 0x284036858d0a06 0x114c0be81e5043a 0x7c3e087d509da 0x3e41cb8043053e) (w 0x130428189428037 0x36406e86dd0026 0x15402381db0036 0x114c0be84dd03ca))) (q (q (w 0x7c3e087d509da 0x3e41cb8043053e 0x21b443480608027 0xe4009857f0b0e) (w 0x7c3ea8797072e 0xa40be845309da 0x137414f80a70062 0x944e180568027)) (q (w 0xd402187c10d6e 0xc1a08a6b124e 0x3400785c28037 0x218c337803d07be) (w 0x15dc37481250a52 0x1a402081810456 0x13cc0be84530d9a 0x1e5c3c6803f0912)))) (q (q (q (w 0x2d400d870d0f1e 0x2ac05680bd0172 0x29c00180050026 0x540f28007053e) (w 0x3601984dd046e 0x191c08786830cfd 0x1a5c535804f01d6 0x1a6404786810086)) (q (w 0x21c4044400f8006 0x252009c3e3136a 0x17cc10e8411008a 0x4c1c580a910c6) (w 0x3c348800b0292 0xd4c2ab85ad024a 0x1040c0822b0aee 0x23c24484f300d2))) (q (q (w 0x1a8c0be845309da 0xd9c006869b0d32 0xa7c0538003000a 0x8dc00a81e5000e) (w 0x1ad2005c03309ba 0x29ac075870f021e 0x13c3d486d10afe 0x1eac3da80430022)) (q (w 0x1eaa006c1e50006 0x20400b400f8006 0x122405e82370f5a 0x3c3c487b508a6) (w 0x1a5414f80a7001a 0x5400280330016 0xbec3774005800e 0xb442c857f08ee))))) (q (q (q (q (w 0x2d41e183d30e1e 0x88c0f284f309ba 0xef41e58512800f 0x1eea005c4f307ce) (w 0x1fca006c28107e2 0x32a007c2db05ae 0x2b2c11785d708ce 0x13740f280e10116)) (q (w 0x4619d83ef09e6 0x4e07081e51521 0x15242ee8021034d 0x5e2c6859310ba) (w 0x4fc06680db130d 0x82c26a8013045a 0x137419283cb002e 0x88410d80e103ca))) (q (q (w 0xdc00480e68037 0x1fec34e88a30026 0x17cc2ca854b0a6a 0x88410d80e10bfe) (w 0x7e10d893a8027 0x862b2862d0219 0x2692012c0f70479 0xa61e68683101a)) (q (w 0x202c3fd89e70a15 0xb64d285f50be6 0xc62fd88270c5d 0x26444a28193070d) (w 0xc4377848f04ea 0x3ec01681bd0796 0xc9426e83e709e6 0x62c205403388ba)))) (q (q (q (w 0x17d2016c325005a 0xc9420586170e86 0x2e282800a806b 0xde072858f018d) (w 0x137411183cd1169 0x7e405881fc8073 0xfe0708092807b 0x1ae436083010d5d)) (q (w 0xa43ba40418d7a 0xa63d187a70d66 0x1f2c3ed80350f09 0x10411183cd094e) (w 0x137400180050052 0x1dd419280388053 0x1e9427987a30d66 0x1c643ec40358f4e))) (q (q (w 0xd400183e70052 0x743ee4029800a 0xd402080290d46 0x1a4a014c003000a) (w 0xe655f87750736 0xd2014c0050052 0xe435986930286 0xe618086a2806b)) (q (w 0x50c568869f0d1e 0x1401a80410052 0x1c05140298006 0x1ecc2798223016a) (w 0x2043d687990d6a 0x1ec43bb87b50eb6 0x1e00280290d2a 0x52014c0050095)))))) (q (q (q (q (q (w 0x150401ac801043a 0xe440708a190083 0x1a8c00187cb09de 0x24fc042404587ce) (w 0x152c0e688210bfe 0x87c36388050a82 0x8c0708a190432 0x13bc11b8391016a)) (q (w 0x11e00187c88047 0xa402280230d41 0x8e003829f014e 0xf425884b313f9) (w 0x8ac30284730002 0x2a1c431857f045e 0x12240f2817d0716 0x1a8c1f3868708a6))) (q (q (w 0x50c04980a70d36 0x8dc003829f0046 0x72000c02909de 0xf9c01d401d8722) (w 0x29c00e80930d46 0xa40008007053e 0x1ae405286c08003 0x1fa00ec0150006)) (q (w 0x7435e40239092 0x400286b30cfe 0x1eac27580408003 0x1ea200ec0e10006) (w 0x2a2c0968273108a 0x8f43c4801508a6 0x38404080030f56 0x1c3c01a857e8077)))) (q (q (q (w 0x74080805d0076 0x2d404081e501c2 0x1ad400187ab09d6 0x434a87b10f32) (w 0x1dea000c005000e 0x20042a4821d055e 0x3841d6857f0b0e 0xeb40708150800f)) (q (w 0x1bb200ec1e502fa 0x1f7201ac0150086 0x5402387b3014a 0xee35080050096) (w 0x1f1c053809b0d3d 0x1402580030076 0xf6132811e8077 0x10600183e70f95))) (q (q (w 0x1f0c3b1803f0065 0xce1c884e70006 0x17fc2f985350011 0xcc10d800b0e5a) (w 0x139c27989910062 0xc3e187630722 0x1792004c071064a 0x2b400b85c10c0a)) (q (w 0xb400383cb0172 0x1d8c1c884dd037a 0x7943bd83250f86 0x26941de801a800f) (w 0x13bc07880070026 0xe440208009007e 0x1c43e1876311fe 0x1e001803b0ef6))))) (q (q (q (q (w 0x14b402a80df0bc9 0x148c4298507096e 0x137403f84070266 0x2611b83e10722) (w 0x1ff44d283cb0245 0x7cc2cd862f0012 0x1fec04186350bf2 0x244c2a585351016)) (q (w 0x16ec2d985b111ba 0xc9403887df0256 0x23fc1c884dd04f6 0x1e12004c4eb0006) (w 0x4ba005c00907ce 0x191c2f984c30676 0x72446b80b9015a 0x794070817d003a))) (q (q (w 0x1df4275839109ba 0xc47f83911516 0x302009c00b0012 0x131c19d861505b2) (w 0x164432385f30986 0x5f410e88a311ae 0x137414081e501c2 0x1d3c3be84eb0722)) (q (w 0x88410d800b0012 0x23fc1c88a8b0026 0xa401d80070006 0xc3e54007802a) (w 0x2ac27980a28013 0xeec1ec82110f96 0xc32b87b7007a 0x123c28281fe8017)))) (q (q (q (w 0x22bc01586ef08d6 0x13cc11084dd10e2 0x25c07f85d68027 0x139c1c880130022) (w 0xdc1a984f30116 0x11aa009c2210436 0x21c41dd88af0056 0x11643db8011007a)) (q (w 0xfc01b83530026 0x88400484e709e6 0xe4426e800b0436 0x10400187c30ec6) (w 0xe442a480228013 0x46275828e8017 0x8dc004800b0b26 0x14a4084802e8017))) (q (q (w 0x4cc03e85770a9e 0x202c2ad863100aa 0x16342c8859310ba 0x2a2c0c1801106da) (w 0x114c26e81e501c2 0x12dc02a85288027 0x193c08c85770216 0x86c2b280210a6a)) (q (w 0x3fc039860f0c1a 0x11c40b387d30cae 0x4a00bc45309ba 0x45c1f08409080e) (w 0x2c09f80090722 0x2e000803b0052 0x10e42fd82d9003d 0x191c2f98615013e))))))) (q (q (q (q (w 0x130c19984c70676 0x235c451858d0b22 0x794070817d0022 0x114c275839109ba) (w 0xa400380090016 0x2e000803b002a 0x8dc00580a50fa9 0x5401480070012)) (q (w 0x1dda003c0010076 0x2600187ab152a 0x43c09080870271 0xf402b83d90422) (w 0x5c00787148017 0x2c3d4841908e2 0xfbc1f883f30da2 0xd3426e81170912))) (q (q (w 0x1eac22987ad0eb6 0x1ed41ef80090006 0x19842ca80108013 0x2400187ab130a) (w 0x1400387990f6a 0x1e00a803b0002 0x1f1c1c888ff1515 0xc3e3894d0006)) (q (w 0x1ec431080050f46 0x1a1c003c015000e 0xc01c86988013 0x2e34a86930d1e) (w 0x322007c005000e 0xeec054802704e6 0x10c34b803d0d46 0x2400788970126)))) (q (q (q (w 0x1c00286950d26 0x872000c0010076 0x1a8c054886306d6 0x24c22984eb02fa) (w 0xec34988970002 0x2400280070d2a 0x1e32000c0070d3e 0x1e00187ab004a)) (q (w 0x1dca004c1d50f2d 0x1c54a8777004a 0x2c00a80010052 0x2940044007800a) (w 0x5401280030f1a 0xd2004c0290002 0x1d6c3d687891492 0xc01480090f56))) (q (q (w 0x1332001c0010076 0xa0c420880b096a 0x9c3dd86590646 0x3436f80b30186) (w 0x13cc244857307ce 0x1a8c1e38389066a 0x4348869b0126 0xec34580050d26)) (q (w 0x1c14f80030d2a 0x1e8c012869e8007 0x43d88793000a 0x190006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h92 h96 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u92 Z1639 92) 96) 128)
  have u94 := (R u128 (R u96 (R u92 Z1645 92) 96) 128)
  have u88 := (R u128 (R u96 (R u92 Z1650 92) 96) 128)
  have u80 := (R u128 (R u96 (R u92 Z1651 92) 96) 128)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569906 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u27 Z1353 27),(R (R Z2432 u112 112) u127 127),Z3769⟩,⟨Z334,Z1782,Z2777,(R Z3919 u76 76)⟩,⟨(R Z589 u28 28),Z1983,(R (R Z3155 u126 126) u127 127),Z4002⟩,⟨(R u27 Z954 27),(R (R Z2219 u108 108) u123 123),Z3564,(R Z4110 u120 120)⟩⟩,⟨⟨(R u1 Z38 1),Z1518,Z2541,Z3817⟩,⟨(R u65 Z437 65),Z1819,Z2863,(R (R Z3938 u76 76) u126 126)⟩,⟨Z704,Z2023,Z3319,(R Z4023 u84 84)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2278 37),Z3632,Z4128⟩⟩,⟨⟨(R u1 Z92 1),(R u101 (R u65 Z1692 65) 101),(R (R Z2641 u116 116) u123 123),Z3861⟩,⟨Z478,(R u37 Z1876 37),(R u57 Z2923 57),(R Z3960 u127 127)⟩,⟨Z786,(R u121 Z2093 121),Z3432,(R Z4042 u90 90)⟩,⟨(R u85 Z1109 85),Z2335,Z3665,(R Z4147 u127 127)⟩⟩,⟨⟨Z150,Z1750,(R u37 (R u21 Z2716 21) 37),Z3886⟩,⟨(R u27 Z522 27),(R u101 Z1933 101),(R u57 Z2955 57),(R Z3982 u84 84)⟩,⟨Z894,(R (R Z2166 u108 108) u122 122),Z3505,Z4088⟩,⟨(R Z1203 u32 32),Z2383,Z3726,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u27 Z1364 27) u28 28),Z2444,Z3776⟩,⟨Z346,Z1791,Z2811,(R (R Z3923 u76 76) u90 90)⟩,⟨(R Z642 u5 5),(R u101 Z1988 101),(R Z3180 u64 64),Z4006⟩,⟨(R (R Z983 u84 84) u91 91),Z2224,Z3570,(R Z4115 u112 112)⟩⟩,⟨⟨(R u1 Z45 1),(R u27 Z1565 27),Z2566,Z3825⟩,⟨(R u65 Z446 65),Z1840,Z2882,(R Z3943 u84 84)⟩,⟨(R (R Z721 u80 80) u94 94),Z2030,Z3325,(R Z4027 u84 84)⟩,⟨(R u85 Z1064 85),Z2299,Z3644,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z116 65),Z1712,(R Z2646 u123 123),Z3874⟩,⟨Z503,(R u101 Z1890 101),(R u57 Z2927 57),Z3967⟩,⟨(R Z798 u32 32),(R u121 Z2106 121),Z3437,(R (R Z4046 u90 90) u120 120)⟩,⟨(R u21 Z1131 21),Z2342,Z3707,(R Z4152 u126 126)⟩⟩,⟨⟨Z157,Z1755,(R u101 (R u85 Z2742 85) 101),(R Z3900 u84 84)⟩,⟨Z551,(R u101 Z1938 101),(R u57 (R u27 Z3012 27) 57),Z3990⟩,⟨Z899,Z2175,Z3512,(R Z4096 u120 120)⟩,⟨(R u57 Z1245 57),Z2389,Z3739,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1452 21),(R Z2459 u64 64),Z3784⟩,⟨(R (R Z403 u80 80) u88 88),Z1799,Z2815,(R Z3929 u76 76)⟩,⟨Z648,(R u101 Z1998 101),(R Z3184 u64 64),(R Z4013 u126 126)⟩,⟨Z999,Z2230,Z3577,Z4119⟩⟩,⟨⟨(R u65 Z65 65),(R u27 Z1572 27),(R (R Z2591 u116 116) u122 122),Z3829⟩,⟨Z465,Z1845,(R u57 Z2915 57),Z3950⟩,⟨Z743,(R (R Z2058 u112 112) u120 120),Z3333,(R (R Z4032 u84 84) u126 126)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2316 101),Z3652,(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),Z1727,Z2653,Z3878⟩,⟨Z513,(R u101 Z1898 101),(R u121 Z2940 121),(R Z3972 u112 112)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2138,Z3456,Z4080⟩,⟨(R u21 Z1144 21),Z2348,Z3713,(R Z4158 u126 126)⟩⟩,⟨⟨Z161,Z1763,Z2764,Z3908⟩,⟨(R (R Z562 u76 76) u91 91),(R u37 Z1959 37),Z3105,Z3994⟩,⟨(R (R Z930 u84 84) u90 90),Z2192,Z3519,(R Z4102 u127 127)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2399,Z3756,(R (R Z1282 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1506,(R u57 Z2490 57),Z3792⟩,⟨(R u1 Z408 1),Z1811,Z2829,(R Z3933 u76 76)⟩,⟨Z677,Z2016,(R Z3235 u64 64),(R (R Z4017 u84 84) u90 90)⟩,⟨(R Z1013 u28 28),Z2238,Z3602,(R Z4124 u112 112)⟩⟩,⟨⟨(R u65 Z70 65),(R u37 (R u1 Z1666 1) 37),Z2616,Z3835⟩,⟨Z473,(R (R Z1868 u108 108) u116 116),(R u57 Z2919 57),Z3954⟩,⟨(R (R Z774 u80 80) u95 95),(R u57 Z2074 57),Z3401,(R Z4038 u90 90)⟩,⟨(R u21 Z1081 21),Z2325,Z3658,Z4142⟩⟩,⟨⟨(R u65 Z130 65),Z1734,Z2660,Z3882⟩,⟨(R u27 Z518 27),(R u37 Z1908 37),(R u57 Z2951 57),(R Z3977 u120 120)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2143,Z3488,Z4084⟩,⟨(R (R Z1180 u88 88) u95 95),Z2373,Z3719,(R (R Z4163 u120 120) u126 126)⟩⟩,⟨⟨Z284,Z1772,Z2769,Z3912⟩,⟨Z572,(R u37 Z1970 37),(R u57 Z3117 57),Z3998⟩,⟨Z943,Z2196,Z3525,Z4106⟩,⟨(R Z1310 u28 28),Z2421,Z3761,(R Z1310 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u27 Z1358 27),(R (R Z2433 u112 112) u127 127),Z3773⟩,⟨Z335,Z1785,Z2778,(R Z3920 u76 76)⟩,⟨(R Z590 u28 28),(R u101 Z1985 101),Z3167,Z4003⟩,⟨(R u27 Z956 27),(R (R Z2220 u108 108) u123 123),Z3566,(R Z4112 u126 126)⟩⟩,⟨⟨(R u1 Z39 1),Z1519,Z2562,Z3818⟩,⟨(R u65 Z440 65),Z1822,Z2875,(R (R Z3939 u76 76) u127 127)⟩,⟨Z706,Z2025,Z3321,(R Z4024 u84 84)⟩,⟨(R u85 Z1060 85),(R u37 Z2287 37),Z3635,(R Z4129 u120 120)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 (R u65 Z1698 65) 101),(R (R Z2642 u116 116) u123 123),Z3866⟩,⟨Z479,(R u37 Z1885 37),(R u57 Z2924 57),Z3961⟩,⟨Z790,(R u121 Z2096 121),Z3433,(R Z4043 u90 90)⟩,⟨(R u85 Z1112 85),Z2339,Z3668,Z4148⟩⟩,⟨⟨Z151,Z1752,(R u37 (R u21 Z2719 21) 37),(R Z3895 u76 76)⟩,⟨(R u27 Z528 27),(R u101 Z1934 101),(R u57 Z2956 57),(R Z3983 u90 90)⟩,⟨Z896,(R (R Z2167 u108 108) u122 122),Z3508,Z4089⟩,⟨(R Z1206 u32 32),Z2385,Z3727,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R u27 Z1365 27) u28 28),(R Z2456 u64 64),Z3778⟩,⟨(R (R Z400 u80 80) u88 88),Z1796,Z2812,(R Z3926 u76 76)⟩,⟨(R Z644 u5 5),(R u101 Z1995 101),(R Z3181 u64 64),Z4008⟩,⟨Z990,Z2225,Z3572,Z4116⟩⟩,⟨⟨(R u65 Z62 65),(R u27 Z1566 27),Z2567,Z3826⟩,⟨Z459,Z1842,(R Z2883 u64 64),(R Z3944 u90 90)⟩,⟨(R (R Z723 u80 80) u94 94),Z2031,Z3327,(R Z4028 u84 84)⟩,⟨(R u85 Z1065 85),(R u101 Z2304 101),Z3645,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),Z1723,Z2648,Z3875⟩,⟨(R (R Z506 u76 76) u90 90),(R u101 Z1891 101),(R u57 Z2928 57),Z3969⟩,⟨(R Z801 u32 32),(R u121 Z2109 121),Z3439,(R (R Z4048 u90 90) u126 126)⟩,⟨(R u21 Z1133 21),Z2343,Z3708,(R Z4153 u127 127)⟩⟩,⟨⟨Z158,Z1758,(R u101 (R u85 Z2745 85) 101),(R Z3901 u90 90)⟩,⟨Z556,(R u101 Z1939 101),(R u57 Z3013 57),Z3991⟩,⟨Z901,Z2179,Z3514,(R Z4099 u126 126)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2390,Z3742,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1456 21),(R Z2460 u64 64),Z3787⟩,⟨(R (R Z404 u80 80) u88 88),Z1800,Z2823,(R Z3930 u76 76)⟩,⟨Z657,(R u101 Z1999 101),(R Z3232 u64 64),(R Z4014 u126 126)⟩,⟨Z1001,Z2232,Z3578,(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z67 65),Z1573,(R (R Z2593 u116 116) u122 122),Z3830⟩,⟨Z469,Z1848,(R u57 Z2916 57),Z3951⟩,⟨Z768,Z2064,Z3337,(R (R Z4033 u84 84) u127 127)⟩,⟨(R u21 Z1077 21),(R u101 Z2317 101),Z3653,(R (R Z4139 u112 112) u126 126)⟩⟩,⟨⟨(R u65 Z127 65),Z1728,Z2654,Z3879⟩,⟨(R u27 Z515 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z3973⟩,⟨(R u21 (R u1 Z847 1) 21),Z2139,Z3470,Z4081⟩,⟨(R u85 Z1167 85),Z2349,Z3715,(R Z4159 u126 126)⟩⟩,⟨⟨Z174,Z1765,Z2765,(R Z3909 u112 112)⟩,⟨(R (R Z563 u76 76) u91 91),(R u37 Z1960 37),(R u57 Z3106 57),Z3995⟩,⟨(R (R Z933 u84 84) u90 90),Z2193,Z3521,Z4103⟩,⟨Z1294,Z2401,Z3758,Z1294⟩⟩⟩,⟨⟨⟨Z35,Z1507,Z2511,Z3810⟩,⟨(R u1 Z411 1),Z1813,Z2832,(R Z3934 u76 76)⟩,⟨Z694,Z2017,(R Z3236 u64 64),(R Z4020 u84 84)⟩,⟨(R Z1014 u28 28),Z2241,Z3608,Z4125⟩⟩,⟨⟨(R u65 Z71 65),(R u37 (R u1 Z1672 1) 37),Z2618,Z3840⟩,⟨Z474,(R (R Z1869 u108 108) u116 116),(R u57 Z2920 57),Z3955⟩,⟨(R (R Z775 u80 80) u95 95),(R u57 Z2076 57),Z3408,(R Z4039 u90 90)⟩,⟨(R u21 Z1083 21),Z2329,Z3660,Z4143⟩⟩,⟨⟨Z139,Z1735,Z2663,Z3883⟩,⟨Z519,(R u37 Z1910 37),(R u57 Z2952 57),(R Z3979 u126 126)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2148,Z3491,(R Z4085 u112 112)⟩,⟨Z1189,(R (R Z2376 u112 112) u126 126),Z3721,(R (R Z4164 u120 120) u127 127)⟩⟩,⟨⟨Z287,Z1773,Z2770,(R Z3916 u126 126)⟩,⟨Z576,(R u37 Z1971 37),(R u57 Z3118 57),(R Z3999 u112 112)⟩,⟨(R u27 Z944 27),Z2211,Z3545,Z4107⟩,⟨(R Z1311 u28 28),Z2426,Z3762,(R Z1311 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u27 Z1362 27) u28 28),Z2437,Z3774⟩,⟨Z343,Z1787,(R (R Z2803 u120 120) u126 126),(R Z3921 u76 76)⟩,⟨(R Z591 u28 28),(R u101 Z1986 101),Z3178,Z4004⟩,⟨Z959,(R (R Z2221 u108 108) u123 123),Z3568,(R Z4113 u127 127)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1521 u32 32),Z2563,Z3820⟩,⟨(R u65 Z441 65),Z1831,(R Z2880 u64 64),Z3940⟩,⟨(R (R Z718 u80 80) u94 94),Z2028,Z3322,(R (R Z4025 u84 84) u112 112)⟩,⟨(R u85 Z1061 85),(R u37 Z2291 37),Z3639,(R Z4131 u126 126)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 (R u65 Z1703 65) 101),(R (R Z2644 u116 116) u123 123),Z3868⟩,⟨Z480,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),(R Z3963 u84 84)⟩,⟨Z792,(R u121 Z2100 121),Z3434,(R Z4044 u90 90)⟩,⟨Z1129,Z2340,Z3670,Z4149⟩⟩,⟨⟨Z155,Z1753,(R u37 (R u21 Z2720 21) 37),Z3896⟩,⟨(R u27 Z531 27),(R u101 Z1936 101),(R u57 Z3010 57),(R Z3984 u90 90)⟩,⟨Z897,(R (R Z2169 u108 108) u122 122),Z3509,Z4090⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2387,Z3735,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u27 Z1366 27) u28 28),Z2457,Z3780⟩,⟨(R Z401 u80 80),Z1797,Z2813,(R Z3927 u76 76)⟩,⟨Z645,(R u101 Z1996 101),(R Z3182 u64 64),(R Z4009 u120 120)⟩,⟨Z992,Z2227,Z3574,Z4117⟩⟩,⟨⟨(R u65 Z63 65),(R u27 Z1570 27),(R (R Z2588 u116 116) u122 122),Z3827⟩,⟨Z462,Z1843,(R Z2884 u64 64),Z3947⟩,⟨Z734,Z2044,Z3328,(R Z4029 u84 84)⟩,⟨(R u85 Z1066 85),(R u101 Z2310 101),Z3649,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1724,Z2650,Z3876⟩,⟨(R (R Z509 u76 76) u90 90),(R u101 Z1894 101),(R u57 Z2929 57),Z3970⟩,⟨Z830,Z2117,Z3446,(R (R Z4049 u90 90) u127 127)⟩,⟨(R u21 Z1140 21),Z2345,Z3710,(R Z4154 u120 120)⟩⟩,⟨⟨Z159,Z1760,(R u101 (R u85 Z2746 85) 101),Z3906⟩,⟨(R (R Z559 u76 76) u91 91),(R u101 Z1941 101),(R u57 (R u27 Z3014 27) 57),Z3992⟩,⟨Z903,Z2181,Z3515,(R Z4100 u126 126)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2392,Z3745,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1467 21),(R Z2461 u64 64),Z3789⟩,⟨(R (R Z405 u80 80) u88 88),Z1801,Z2824,(R (R Z3931 u76 76) u112 112)⟩,⟨(R Z670 u69 69),(R u101 Z2000 101),(R Z3233 u64 64),(R Z4015 u127 127)⟩,⟨Z1005,Z2234,Z3579,(R Z4122 u126 126)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1577 u32 32),Z2594,Z3831⟩,⟨Z471,(R (R Z1865 u108 108) u116 116),(R u57 Z2917 57),(R Z3952 u112 112)⟩,⟨(R (R Z771 u80 80) u95 95),(R u57 Z2067 57),Z3339,(R Z4036 u90 90)⟩,⟨(R u21 Z1078 21),(R u101 Z2320 101),Z3654,(R (R Z4140 u112 112) u127 127)⟩⟩,⟨⟨(R u65 Z128 65),Z1729,Z2657,Z3880⟩,⟨Z516,(R u37 Z1906 37),(R u121 Z2943 121),Z3974⟩,⟨(R u21 (R u1 Z849 1) 21),Z2140,Z3471,Z4082⟩,⟨(R u85 Z1168 85),Z2351,Z3716,(R Z4160 u127 127)⟩⟩,⟨⟨Z180,Z1770,Z2767,Z3910⟩,⟨Z566,(R u37 Z1961 37),(R u57 Z3111 57),Z3996⟩,⟨Z936,Z2194,Z3522,Z4104⟩,⟨Z1305,Z2404,Z3759,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1510,(R u121 Z2516 121),Z3813⟩,⟨Z429,Z1814,(R (R Z2856 u120 120) u127 127),(R Z3935 u76 76)⟩,⟨Z697,Z2019,Z3317,(R Z4021 u84 84)⟩,⟨(R Z1015 u28 28),(R Z2244 u60 60),Z3610,Z4126⟩⟩,⟨⟨Z88,(R u37 (R u1 Z1677 1) 37),Z2619,Z3841⟩,⟨Z475,(R (R Z1870 u108 108) u116 116),(R u57 Z2921 57),(R Z3957 u120 120)⟩,⟨Z781,(R u57 Z2080 57),Z3412,(R Z4040 u90 90)⟩,⟨(R u21 Z1085 21),Z2332,Z3661,(R Z4144 u120 120)⟩⟩,⟨⟨Z141,Z1737,Z2666,Z3884⟩,⟨(R u27 Z520 27),(R u37 Z1911 37),(R u57 Z2953 57),(R Z3980 u127 127)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2161,Z3500,(R Z4086 u112 112)⟩,⟨Z1195,(R (R Z2379 u112 112) u126 126),Z3722,(R (R Z4167 u126 126) u127 127)⟩⟩,⟨⟨Z288,Z1774,Z2771,(R Z3917 u127 127)⟩,⟨(R Z586 u28 28),(R u37 Z1972 37),(R u57 Z3124 57),(R Z4000 u112 112)⟩,⟨(R u27 Z945 27),Z2214,Z3546,Z4108⟩,⟨(R Z1312 u28 28),(R (R Z2429 u112 112) u127 127),Z3763,(R Z1312 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u27 Z1363 27) u28 28),Z2439,Z3775⟩,⟨Z344,Z1788,Z2806,(R (R Z3922 u76 76) u84 84)⟩,⟨(R Z639 u5 5),(R u101 Z1987 101),(R Z3179 u64 64),Z4005⟩,⟨Z981,(R Z2222 u123 123),Z3569,Z4114⟩⟩,⟨⟨(R u1 Z44 1),(R Z1524 u32 32),Z2565,Z3823⟩,⟨(R u65 Z443 65),Z1839,(R Z2881 u64 64),Z3941⟩,⟨(R (R Z720 u80 80) u94 94),Z2029,Z3323,(R Z4026 u84 84)⟩,⟨(R u85 Z1062 85),(R u37 Z2296 37),Z3641,(R Z4132 u127 127)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 (R u65 Z1704 65) 101),(R (R Z2645 u116 116) u123 123),Z3873⟩,⟨Z492,(R u101 Z1889 101),(R u57 Z2926 57),(R Z3964 u90 90)⟩,⟨Z795,(R u121 Z2102 121),Z3436,(R Z4045 u90 90)⟩,⟨(R u21 Z1130 21),Z2341,Z3680,(R Z4150 u120 120)⟩⟩,⟨⟨Z156,Z1754,(R u101 (R u85 Z2736 85) 101),Z3897⟩,⟨(R u27 Z532 27),(R u101 Z1937 101),(R u57 Z3011 57),Z3989⟩,⟨Z898,Z2170,Z3510,(R Z4095 u120 120)⟩,⟨(R u57 Z1242 57),Z2388,Z3737,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1449 21),(R Z2458 u64 64),Z3783⟩,⟨(R Z402 u88 88),Z1798,Z2814,(R Z3928 u76 76)⟩,⟨Z647,(R u101 Z1997 101),Z3183,(R Z4010 u120 120)⟩,⟨Z993,Z2228,Z3575,Z4118⟩⟩,⟨⟨(R u65 Z64 65),(R u27 Z1571 27),(R (R Z2589 u116 116) u122 122),Z3828⟩,⟨Z463,Z1844,(R Z2885 u64 64),Z3949⟩,⟨Z740,Z2050,Z3331,(R (R Z4030 u84 84) u120 120)⟩,⟨(R u85 Z1068 85),(R u101 Z2311 101),Z3651,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),Z1726,Z2651,Z3877⟩,⟨Z512,(R u101 Z1895 101),(R u121 Z2939 121),Z3971⟩,⟨(R u21 (R u1 Z836 1) 21),Z2135,Z3447,Z4079⟩,⟨(R u21 Z1142 21),Z2346,Z3712,(R Z4155 u120 120)⟩⟩,⟨⟨Z160,Z1761,Z2753,Z3907⟩,⟨(R (R Z561 u76 76) u91 91),Z1958,(R u57 (R u27 Z3015 27) 57),Z3993⟩,⟨Z906,Z2191,Z3517,(R Z4101 u127 127)⟩,⟨(R u121 Z1280 121),Z2394,Z3752,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1496 u94 94) u95 95),Z2488,Z3791⟩,⟨Z406,Z1808,Z2826,(R Z3932 u76 76)⟩,⟨Z671,Z2011,(R Z3234 u64 64),(R Z4016 u127 127)⟩,⟨(R Z1011 u28 28),Z2236,Z3598,(R Z4123 u127 127)⟩⟩,⟨⟨(R u65 Z69 65),Z1659,Z2615,Z3833⟩,⟨Z472,(R Z1866 u108 108),(R u57 Z2918 57),Z3953⟩,⟨(R (R Z773 u80 80) u95 95),(R u57 Z2070 57),Z3341,(R Z4037 u90 90)⟩,⟨(R u21 Z1080 21),(R u101 Z2322 101),Z3656,Z4141⟩⟩,⟨⟨(R u65 Z129 65),Z1732,Z2659,Z3881⟩,⟨Z517,(R u37 Z1907 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3975⟩,⟨(R u85 (R u65 Z862 65) 85),Z2141,Z3473,Z4083⟩,⟨(R u85 Z1171 85),Z2362,Z3718,(R Z4161 u127 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z1771,Z2768,Z3911⟩,⟨Z567,(R u37 Z1969 37),(R u57 Z3112 57),Z3997⟩,⟨(R u27 Z941 27),Z2195,Z3524,(R Z4105 u112 112)⟩,⟨(R Z1309 u28 28),Z2406,Z3760,(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1517,Z2537,Z3816⟩,⟨(R u65 Z434 65),Z1818,Z2862,(R (R Z3936 u76 76) u120 120)⟩,⟨Z702,Z2022,Z3318,(R Z4022 u84 84)⟩,⟨(R u21 Z1050 21),Z2276,Z3620,Z4127⟩⟩,⟨⟨(R u1 Z91 1),(R u37 (R u1 Z1678 1) 37),Z2636,Z3854⟩,⟨Z476,(R u37 Z1873 37),(R u57 Z2922 57),(R Z3959 u126 126)⟩,⟨Z784,(R u57 Z2083 57),Z3415,(R (R Z4041 u90 90) u112 112)⟩,⟨(R u85 Z1108 85),Z2333,Z3663,(R Z4146 u126 126)⟩⟩,⟨⟨Z149,Z1749,(R u37 (R u21 Z2710 21) 37),Z3885⟩,⟨Z521,(R u101 Z1932 101),(R u57 Z2954 57),(R Z3981 u84 84)⟩,⟨Z883,(R (R Z2164 u108 108) u122 122),Z3501,Z4087⟩,⟨Z1201,Z2382,Z3724,Z1201⟩⟩,⟨⟨Z331,Z1775,Z2776,(R Z3918 u76 76)⟩,⟨(R Z588 u28 28),(R u37 Z1974 37),(R u121 Z3150 121),Z4001⟩,⟨Z946,(R (R Z2217 u108 108) u123 123),Z3563,Z4109⟩,⟨(R Z1314 u28 28),(R (R Z2431 u112 112) u127 127),Z3764,(R Z1314 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
