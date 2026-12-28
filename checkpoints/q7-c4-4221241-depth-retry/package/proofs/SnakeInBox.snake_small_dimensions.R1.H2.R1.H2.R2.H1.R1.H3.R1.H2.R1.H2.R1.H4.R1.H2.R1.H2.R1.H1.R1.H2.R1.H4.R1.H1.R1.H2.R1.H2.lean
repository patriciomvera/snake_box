import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2752312 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12819226791) (lf 108203214782563297027211302) (lf 3482023)) (node (lf 96217938927759) (lf 9076626847213796245654) (lf 141303419117745) (lf 96217938927759)) (node (lf 119307280507029) (lf 860289795624386718) (lf 9445881521099734106334) (lf 119307280507029)) (node (lf 56628540203047) (lf 16040730831) (lf 3424567) (lf 56628540203047))) (node (node (lf 13221798021) (lf 97318524493969) (lf 7584161865) (lf 3539325)) (node (lf 1220629) (lf 12416639157) (lf 2007219) (lf 1220629)) (node (lf 12684845197) (lf 565253) (lf 3227907) (lf 12684845197)) (node (lf 1384489) (lf 114912724066449) (lf 3375433) (lf 1384489))) (node (node (lf 13356032135) (lf 12148170899) (lf 925805) (lf 1376296)) (node (lf 17044108140563) (lf 1548349) (lf 7986798647) (lf 17044108140563)) (node (lf 8191210140077751713934) (lf 48933166964805) (lf 3408153) (lf 8191210140077751713934)) (node (lf 8560118009301034123400) (lf 5973286937) (lf 3490133) (lf 8560118009301034123400))) (node (node (lf 110511187370119) (lf 9002857885867424645268) (lf 132507192058031) (lf 110511187370119)) (node (lf 87421443301511) (lf 8523341879) (lf 1153056760108089528) (lf 87421443301511)) (node (lf 2751766533) (lf 8560262142083443753096) (lf 3522857) (lf 2751766533)) (node (lf 12685025453) (lf 7047241765) (lf 3506533) (lf 12685025453)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 9076870068535266394278) (lf 3391859)) (node (lf 6493974569610265067656) (lf 3825655861) (lf 9445818464106941382832) (lf 6493974569610265067656)) (node (lf 119307817394313) (lf 4228325425) (lf 9445881518900173848766) (lf 119307817394313)) (node (lf 10847144912193109417990) (lf 14966972559) (lf 3391803) (lf 10847144912193109417990))) (node (node (lf 4764803079) (lf 132503030833321) (lf 13282160193960348811304) (lf 3441023)) (node (lf 1677893637) (lf 101716973658265) (lf 2023603) (lf 1677893637)) (node (lf 103364831690900) (lf 5302198343) (lf 3350935) (lf 103364831690900)) (node (lf 89462576903014139050622984) (lf 565269) (lf 3490121) (lf 89462576903014139050622984))) (node (node (lf 40134925950983) (lf 31339638579237) (lf 15906472108) (lf 1490998)) (node (lf 30238650343447) (lf 4094074925) (lf 2023607) (lf 30238650343447)) (node (lf 2214846481) (lf 99135754527527676485877828) (lf 3522841) (lf 2214846481)) (node (lf 1433773) (lf 1826911) (lf 3424599) (lf 1433773))) (node (node (lf 92919001325701) (lf 93694038668630720082395158) (lf 140203773452463) (lf 92919001325701)) (node (lf 100615985488007) (lf 34638576148511) (lf 1007675) (lf 100615985488007)) (node (lf 99517413531813) (lf 14631420108) (lf 3309867) (lf 99517413531813)) (node (lf 12684992653) (lf 7315431461) (lf 3424615) (lf 12684992653)))) (node (node (node (lf 2483200005) (lf 3288703017) (lf 9076870067985174806694) (lf 3187075)) (node (lf 7674638256168252850312) (lf 3825655833) (lf 1007715) (lf 7674638256168252850312)) (node (lf 7969822190145161576584) (lf 11806492702015303909408) (lf 1056895) (lf 7969822190145161576584)) (node (lf 100616656707719) (lf 62127843434569) (lf 3408193) (lf 100616656707719))) (node (node (lf 9597689991) (lf 1466419) (lf 15638257865) (lf 1179664)) (node (lf 10268876947) (lf 833265998702641304) (lf 1859763) (lf 10268876947)) (node (lf 105014166282391) (lf 6912860231) (lf 3547567) (lf 105014166282391)) (node (lf 89464347826477860678582280) (lf 6375923735) (lf 3260747) (lf 89464347826477860678582280))) (node (node (lf 22541666230281) (lf 11363446580124630417428) (lf 62129856897071) (lf 131954818023496)) (node (lf 2080563219) (lf 12685107381) (lf 17248985305) (lf 2080563219)) (node (lf 10805829777) (lf 99135754527527676485861384) (lf 3211559) (lf 10805829777)) (node (lf 1417261) (lf 1576329145188204574) (lf 3211615) (lf 1417261))) (node (node (lf 110511187435657) (lf 93696104730989123407757334) (lf 1974385) (lf 110511187435657)) (node (lf 18143619768329) (lf 96114251522628260181950494) (lf 1007725) (lf 18143619768329)) (node (lf 94569275629700) (lf 15906480269) (lf 3375413) (lf 94569275629700)) (node (lf 4228259887) (lf 1603340847549022244) (lf 3211625) (lf 4228259887)))) (node (node (node (lf 13221568645) (lf 7583703081) (lf 7047274537) (lf 3416479)) (node (lf 10109040946669330530323) (lf 31339638497305) (lf 2023669) (lf 10109040946669330530323)) (node (lf 10671579283) (lf 1613893) (lf 17249059056) (lf 10671579283)) (node (lf 127005875298439) (lf 1513271052884099088) (lf 3522881) (lf 127005875298439))) (node (node (lf 10134610055) (lf 3959873587) (lf 16175145129) (lf 109961766567966)) (node (lf 12147957909) (lf 12819341499) (lf 8523800679) (lf 12147957909)) (node (lf 8191075032088930599054) (lf 127007083520135) (lf 3391763) (lf 8191075032088930599054)) (node (lf 128104447385737) (lf 1540295949652901910) (lf 3375445) (lf 128104447385737))) (node (node (lf 84122371432583) (lf 6936804533563976614036) (lf 69826438291535) (lf 2080894)) (node (lf 3691175943) (lf 4228341791) (lf 1153056760913527000) (lf 3691175943)) (node (lf 29140078370853) (lf 7969930299079227113608) (lf 3408169) (lf 29140078370853)) (node (lf 7315234853) (lf 1859683) (lf 3375461) (lf 7315234853))) (node (node (lf 9731940485) (lf 105015642742935) (lf 111225898279995991730552880) (lf 9731940485)) (node (lf 84628054252200188107210772) (lf 105015642808479) (lf 115457138711704186634747998) (lf 84628054252200188107210772)) (node (lf 56628003282983) (lf 6375989319) (lf 3506485) (lf 56628003282983)) (node (lf 7449600047) (lf 108203214782563847118798918) (lf 3375473) (lf 7449600047))))) (node (node (node (node (lf 1106053) (lf 11745419407) (lf 128108608413863) (lf 3506545)) (node (lf 113810124972175) (lf 9076653869361651826838) (lf 9445818464107210014928) (lf 113810124972175)) (node (lf 119307817394327) (lf 1144019321196232862) (lf 9445881521099734106302) (lf 119307817394327)) (node (lf 56628540137479) (lf 14966972615) (lf 3473719) (lf 56628540137479))) (node (node (lf 1105927) (lf 132503030849705) (lf 7584161833) (lf 3359103)) (node (lf 29138736029715) (lf 101717107875993) (lf 2056439) (lf 29138736029715)) (node (lf 10805747853) (lf 112713432342661) (lf 3252619) (lf 10805747853)) (node (lf 26940786663461) (lf 132505178546321) (lf 3408201) (lf 26940786663461))) (node (node (lf 1122313) (lf 12550856883) (lf 7584194605) (lf 131952670539816)) (node (lf 30238247673875) (lf 4094124085) (lf 974903) (lf 30238247673875)) (node (lf 1318945) (lf 48933703852103) (lf 3424537) (lf 1318945)) (node (lf 8560118009301034107016) (lf 5973286937) (lf 3539285) (lf 8560118009301034107016))) (node (node (lf 110512261111943) (lf 1499191) (lf 140203907735759) (lf 110512261111943)) (node (lf 100615985504407) (lf 4228243487) (lf 1153055660596461752) (lf 100615985504407)) (node (lf 29140078338053) (lf 2703438) (lf 3195179) (lf 29140078338053)) (node (lf 15906250925) (lf 7315677221) (lf 3539301) (lf 15906250925)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 8781695141208057757862) (lf 3539315)) (node (lf 7674566190327676371080) (lf 31339772813353) (lf 1007735) (lf 7674566190327676371080)) (node (lf 6789122479188201341064) (lf 8657559585) (lf 9408965512754617893054) (lf 6789122479188201341064)) (node (lf 100617059377319) (lf 16040714383) (lf 3277119) (lf 100617059377319))) (node (node (lf 2617434119) (lf 132503030833297) (lf 16175145191) (lf 3473791)) (node (lf 3556974613) (lf 12416622761) (lf 2056419) (lf 3556974613)) (node (lf 103364831690892) (lf 56630151028807) (lf 3416479) (lf 103364831690892)) (node (lf 89464347826477860678582308) (lf 186922882859028) (lf 3162443) (lf 89464347826477860678582308))) (node (node (lf 13745036271621) (lf 29140480991253) (lf 1957999) (lf 126456051843126)) (node (lf 2080579607) (lf 499765) (lf 17114783975) (lf 2080579607)) (node (lf 2214797329) (lf 99135164195684672269221896) (lf 3195163) (lf 2214797329)) (node (lf 1532077) (lf 8523604047) (lf 3473751) (lf 1532077))) (node (node (lf 110511187370117) (lf 93696104730989123407855654) (lf 1080995317645164718) (lf 110511187370117)) (node (lf 711652314142883974) (lf 69823216705591) (lf 8523833403) (lf 711652314142883974)) (node (lf 95119098552453) (lf 14027432133) (lf 3326251) (lf 95119098552453)) (node (lf 15906218125) (lf 1603340847951921220) (lf 3457383) (lf 15906218125)))) (node (node (node (lf 4630683653) (lf 3288702993) (lf 1908841) (lf 3219847)) (node (lf 7674638256168252833928) (lf 31339772715033) (lf 1007667) (lf 7674638256168252833928)) (node (lf 7969822190145161560200) (lf 11806492702015303843872) (lf 8658083953) (lf 7969822190145161560200)) (node (lf 127005875314855) (lf 62127843434513) (lf 3440961) (lf 127005875314855))) (node (node (lf 10134560903) (lf 3691421747) (lf 15638257833) (lf 100065759117336)) (node (lf 99516071190675) (lf 1531963) (lf 9224480056518695862450) (lf 99516071190675)) (node (lf 122606352326807) (lf 6912794631) (lf 3383707) (lf 122606352326807)) (node (lf 89464347826477860678565896) (lf 1540295950055702598) (lf 3293515) (lf 89464347826477860678565896))) (node (node (lf 40134926016521) (lf 11363464594523139899412) (lf 69826572574799) (lf 139651399532616)) (node (lf 3691175955) (lf 12685058221) (lf 17248985273) (lf 3691175955)) (node (lf 88521357598865) (lf 119311039013063) (lf 3309863) (lf 88521357598865)) (node (lf 3288703013) (lf 140202699612319) (lf 3318163) (lf 3288703013))) (node (node (lf 110512261177481) (lf 93696104730988573316399126) (lf 62129856946257) (lf 110512261177481)) (node (lf 31337759301641) (lf 105015911309471) (lf 892989) (lf 31337759301641)) (node (lf 98967590576260) (lf 5436465223) (lf 3391797) (lf 98967590576260)) (node (lf 7449485359) (lf 1603340847951675428) (lf 3211631) (lf 7449485359)))) (node (node (node (lf 11074117765) (lf 62125695639569) (lf 62129454243913) (lf 3441021)) (node (lf 10134659219) (lf 3825541145) (lf 2056437) (lf 10134659219)) (node (lf 12550660251) (lf 598085) (lf 3162371) (lf 12550660251)) (node (lf 819750800968704134) (lf 132505178595529) (lf 3547567) (lf 819750800968704134))) (node (node (lf 11208351879) (lf 3691405331) (lf 132506789159081) (lf 1294366)) (node (lf 99516071190661) (lf 12685107355) (lf 1040503) (lf 99516071190661)) (node (lf 8191210140627843104918) (lf 113263121064070) (lf 3178773) (lf 8191210140627843104918)) (node (lf 6789194545579406164104) (lf 1777753) (lf 3391829) (lf 6789194545579406164104))) (node (node (lf 92918464454791) (lf 9002857885867424759972) (lf 69826438291503) (lf 131956831289446)) (node (lf 84022336846697872777953286) (lf 8523341883) (lf 1153056760913526968) (lf 84022336846697872777953286)) (node (lf 3020234789) (lf 8560226109437932765320) (lf 3424553) (lf 3020234789)) (node (lf 7315365933) (lf 843875) (lf 3391845) (lf 7315365933))) (node (node (lf 11611021453) (lf 7010591510958326464662) (lf 111225898279994892218925104) (lf 11611021453)) (node (lf 84628054252196339615170568) (lf 140200551833775) (lf 115457138711704186634747966) (lf 84628054252196339615170568)) (node (lf 30239321546759) (lf 7449731143) (lf 3522869) (lf 30239321546759)) (node (lf 11879702695) (lf 108203214782563847118798886) (lf 3408241) (lf 11879702695))))) (node (node (node (node (lf 1204357) (lf 16040452263) (lf 131407143297191) (lf 3539313)) (node (lf 927837190414786694) (lf 9076653868811560468630) (lf 9445818464107210014896) (lf 927837190414786694)) (node (lf 119307280507017) (lf 4228358193) (lf 9445881521099733975230) (lf 119307280507017)) (node (lf 10846928735012546469894) (lf 16040714439) (lf 3506487) (lf 10846928735012546469894))) (node (node (lf 1543577607) (lf 132503030849681) (lf 7047028777) (lf 3383707)) (node (lf 1677893651) (lf 12416639145) (lf 2023651) (lf 1677893651)) (node (lf 846764701211852940) (lf 13691822212) (lf 3293443) (lf 846764701211852940)) (node (lf 22542605918217) (lf 729157) (lf 3424585) (lf 22542605918217))) (node (node (lf 22541666164743) (lf 12282388627) (lf 892973) (lf 100067638165556)) (node (lf 1677910035) (lf 499771) (lf 2089207) (lf 1677910035)) (node (lf 18144022437905) (lf 44535120453641) (lf 3473689) (lf 18144022437905)) (node (lf 483375) (lf 14564270233) (lf 3359063) (lf 483375))) (node (node (lf 84122371432581) (lf 34638307680295) (lf 140203907735727) (lf 84122371432581)) (node (lf 100615582834823) (lf 8523341871) (lf 2056315) (lf 100615582834823)) (node (lf 3557138469) (lf 1695949) (lf 3244331) (lf 3557138469)) (node (lf 12684992677) (lf 7315726405) (lf 3359079) (lf 12684992677)))) (node (node (node (lf 2483101701) (lf 3288719401) (lf 9076843046387410583718) (lf 3252619)) (node (lf 7674638247921714299016) (lf 31339772813337) (lf 974947) (lf 7674638247921714299016)) (node (lf 7969822190145161576596) (lf 11806195463340117327904) (lf 2105473) (lf 7969822190145161576596)) (node (lf 96218610196615) (lf 8781650092566125265038) (lf 3350935) (lf 96218610196615))) (node (node (lf 4764917767) (lf 132503030800529) (lf 132506789404873) (lf 3506559)) (node (lf 3556941829) (lf 12416622745) (lf 2056371) (lf 3556941829)) (node (lf 103364831641740) (lf 6912811079) (lf 3449251) (lf 103364831641740)) (node (lf 89464347790445215167578120) (lf 6376071239) (lf 3195211) (lf 89464347790445215167578120))) (node (node (lf 22541666164741) (lf 11363464596172608782372) (lf 69826572574823) (lf 139650191573046)) (node (lf 1677910023) (lf 499757) (lf 17114783927) (lf 1677910023)) (node (lf 1297054836638023696) (lf 99135754527523827993837576) (lf 3277083) (lf 1297054836638023696)) (node (lf 1532079) (lf 6375989279) (lf 3490135) (lf 1532079))) (node (node (lf 110512261111941) (lf 93696104730989123407855638) (lf 1144046262788145326) (lf 110512261111941)) (node (lf 1253401) (lf 69823216672815) (lf 17114816731) (lf 1253401)) (node (lf 99517145063557) (lf 15906513101) (lf 3457325) (lf 99517145063557)) (node (lf 1433647) (lf 1603340847951921188) (lf 3506535) (lf 1433647)))) (node (node (node (lf 10000343173) (lf 7583703085) (lf 7584161895) (lf 3375485)) (node (lf 1204243) (lf 3825639465) (lf 811059) (lf 1204243)) (node (lf 155033153003538) (lf 11806492702015035408416) (lf 1056881) (lf 155033153003538)) (node (lf 127004935774343) (lf 62127843385361) (lf 3473729) (lf 127004935774343))) (node (node (lf 11208302727) (lf 3959857203) (lf 128108608430249) (lf 1245208)) (node (lf 12147925139) (lf 4228358203) (lf 2007221) (lf 12147925139)) (node (lf 122606218043535) (lf 12027736546106405347334) (lf 3227913) (lf 122606218043535)) (node (lf 92919941079177) (lf 1540282755513368598) (lf 3342667) (lf 92919941079177))) (node (node (lf 40134926082057) (lf 11363464596172608667668) (lf 69826572574767) (lf 1884262)) (node (lf 2080563207) (lf 1564735) (lf 17248887001) (lf 2080563207)) (node (lf 10805780625) (lf 119310502125705) (lf 3326247) (lf 10805780625)) (node (lf 4094042157) (lf 140202699514015) (lf 3342687) (lf 4094042157))) (node (node (lf 110512261243017) (lf 105015777091751) (lf 111225898279995991999184976) (lf 110512261243017)) (node (lf 18143619751945) (lf 140200551866551) (lf 1711438235333132348) (lf 18143619751945)) (node (lf 1368103) (lf 6376005711) (lf 3424565) (lf 1368103)) (node (lf 4228243495) (lf 1892455) (lf 3285391) (lf 4228243495)))) (node (node (node (lf 11074183301) (lf 7583703057) (lf 62129454243881) (lf 3473789)) (node (lf 14161207443) (lf 101717107974313) (lf 2007267) (lf 14161207443)) (node (lf 14698143899) (lf 4899512325) (lf 3187075) (lf 14698143899)) (node (lf 1035923583082487942) (lf 114912858284177) (lf 3227975) (lf 1035923583082487942))) (node (node (lf 11208417415) (lf 12282405043) (lf 15638012073) (lf 126454441230366)) (node (lf 12147925125) (lf 16845873339) (lf 8523800631) (lf 12147925125)) (node (lf 8191210140627843104910) (lf 126457663250566) (lf 3211543) (lf 8191210140627843104910)) (node (lf 8560118009301034123428) (lf 729161) (lf 3424597) (lf 8560118009301034123428))) (node (node (lf 110510650499207) (lf 9002857885867424759956) (lf 13503521126143398363182) (lf 139653412798566)) (node (lf 87421443301523) (lf 4228309039) (lf 1153056760913395896) (lf 87421443301523)) (node (lf 29139809902597) (lf 8560262138234951729288) (lf 3457321) (lf 29139809902597)) (node (lf 90673421238059478307602444) (lf 1884387) (lf 3424613) (lf 90673421238059478307602444))) (node (node (lf 13758505101) (lf 9076653869361651925158) (lf 141303419363537) (lf 13758505101)) (node (lf 84628054252200188107210760) (lf 140200551833759) (lf 115457138711704186634616894) (lf 84628054252200188107210760)) (node (lf 56628540153895) (lf 7449862223) (lf 3359031) (lf 56628540153895)) (node (lf 12819243183) (lf 108203214755541699262988326) (lf 3441009) (lf 12819243183))))) (node (node (node (node (lf 9798992004) (lf 12819226767) (lf 9076870068535266394310) (lf 3359091)) (node (lf 927837191354310790) (lf 1515577) (lf 8892402629997261095088) (lf 927837191354310790)) (node (lf 119307817394325) (lf 4228358177) (lf 9445881521099197104318) (lf 119307817394325)) (node (lf 10847144907794660253702) (lf 13893165199) (lf 3522871) (lf 10847144907794660253702))) (node (node (lf 2617319431) (lf 97318390276241) (lf 62129453998121) (lf 3408255)) (node (lf 3556941843) (lf 12416639129) (lf 2023635) (lf 3556941843)) (node (lf 87971266199692) (lf 1630279) (lf 3326211) (lf 87971266199692)) (node (lf 57727112241161) (lf 729109) (lf 3457353) (lf 57727112241161))) (node (node (lf 40133852209159) (lf 1482805) (lf 132507057627309) (lf 1474612)) (node (lf 17044108140551) (lf 4094124085) (lf 2023655) (lf 17044108140551)) (node (lf 2214846489) (lf 48933703852041) (lf 3490073) (lf 2214846489)) (node (lf 163831125229612) (lf 14564262040) (lf 3408215) (lf 163831125229612))) (node (node (lf 110510650499205) (lf 30239992635415) (lf 140203773452495) (lf 110510650499205)) (node (lf 100615985488019) (lf 8523341855) (lf 1040507) (lf 100615985488019)) (node (lf 3557072901) (lf 1794253) (lf 3260715) (lf 3557072901)) (node (lf 11611185293) (lf 7315726373) (lf 3408231) (lf 11611185293)))) (node (node (node (lf 4630585349) (lf 7583703087) (lf 9076870068535266164902) (lf 3449251)) (node (lf 7674638256168252850316) (lf 3825655849) (lf 974899) (lf 7674638256168252850316)) (node (lf 7969822186296669536392) (lf 11806492702015303909424) (lf 8658083953) (lf 7969822186296669536392)) (node (lf 127005338443943) (lf 1712209) (lf 3375425) (lf 127005338443943))) (node (node (lf 4765048839) (lf 1080961229026328720) (lf 132506789404841) (lf 3539327)) (node (lf 10182836929063844724740) (lf 12416524441) (lf 1859795) (lf 10182836929063844724740)) (node (lf 1302559) (lf 4899528711) (lf 3514795) (lf 1302559)) (node (lf 89464347826474012186542088) (lf 5973270551) (lf 3244363) (lf 89464347826474012186542088))) (node (node (lf 40134925950981) (lf 11363464596172608782356) (lf 62129856897103) (lf 1638472)) (node (lf 3691192343) (lf 4094074925) (lf 16577781943) (lf 3691192343)) (node (lf 10805829785) (lf 99135754527527676485877768) (lf 3293473) (lf 10805829785)) (node (lf 12483674284) (lf 8523603999) (lf 3539287) (lf 12483674284))) (node (node (lf 92919001391241) (lf 93696104703966975552176150) (lf 1144045712428351662) (lf 92919001391241)) (node (lf 31337759301653) (lf 69823216672799) (lf 17114816699) (lf 31337759301653)) (node (lf 99517413499013) (lf 13758931085) (lf 3211569) (lf 99517413499013)) (node (lf 3288719399) (lf 1603338648525766692) (lf 3539303) (lf 3288719399)))) (node (node (node (lf 11074084997) (lf 3288670225) (lf 7047274569) (lf 3391869)) (node (lf 1543675923) (lf 3825639449) (lf 1666398940256026674) (lf 1543675923)) (node (lf 155035032076315) (lf 11806492700915523780640) (lf 17249067249) (lf 155035032076315)) (node (lf 127005875364007) (lf 1513254010252492816) (lf 3506497) (lf 127005875364007))) (node (node (lf 13355786375) (lf 3557187603) (lf 16175145161) (lf 126454038577176)) (node (lf 10268876933) (lf 94905178124558541550665754) (lf 2023543) (lf 10268876933)) (node (lf 7010483411371519295630) (lf 127007486189767) (lf 3178765) (lf 7010483411371519295630)) (node (lf 101716705222823) (lf 1540295950055702550) (lf 3178833) (lf 101716705222823))) (node (node (lf 79791760605864921497911300) (lf 103915996881045) (lf 62129856700463) (lf 1966192)) (node (lf 3691241495) (lf 4228341815) (lf 17248755897) (lf 3691241495)) (node (lf 1351717) (lf 8560262142083443769540) (lf 3375401) (lf 1351717)) (node (lf 7315267629) (lf 122610177917086) (lf 3514795) (lf 7315267629))) (node (node (lf 147335631970308) (lf 101717107859607) (lf 111225898279995991999184944) (lf 147335631970308)) (node (lf 84626873552489231146975240) (lf 140200551866527) (lf 2089087) (lf 84626873552489231146975240)) (node (lf 30239724216359) (lf 7449747535) (lf 3473717) (lf 30239724216359)) (node (lf 7449468967) (lf 61029808136231) (lf 3342703) (lf 7449468967)))) (node (node (node (lf 13221666949) (lf 91882494582086001678942224) (lf 57731273269289) (lf 3506557)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 2007251) (lf 7748434236364146507923)) (node (lf 10805797013) (lf 4899512325) (lf 3195139) (lf 10805797013)) (node (lf 1035927981531652230) (lf 132505178579145) (lf 3342663) (lf 1035927981531652230))) (node (node (lf 13355901063) (lf 12550840499) (lf 1080992019110232232) (lf 100066832859176)) (node (lf 1237015) (lf 9224227824150620029082) (lf 974951) (lf 1237015)) (node (lf 8191210140627843072142) (lf 1646665) (lf 3375385) (lf 8191210140627843072142)) (node (lf 8560118005452542083208) (lf 729113) (lf 3473749) (lf 8560118005452542083208))) (node (node (lf 92919001325703) (lf 9002839869819446395028) (lf 140203907735783) (lf 139654083887216)) (node (lf 100615582834835) (lf 4228309023) (lf 1108019664322756792) (lf 100615582834835)) (node (lf 3557105701) (lf 8560262142083443769480) (lf 3506473) (lf 3557105701)) (node (lf 11879686309) (lf 7315726435) (lf 3457381) (lf 11879686309))) (node (node (lf 87420906365063) (lf 9076653869361651925142) (lf 141303419363505) (lf 87420906365063)) (node (lf 84628054252200188107194376) (lf 140200551768223) (lf 141304358887615) (lf 84628054252200188107194376)) (node (lf 56627600613383) (lf 14027448519) (lf 3408183) (lf 56627600613383)) (node (lf 16040468655) (lf 108203214782563847118569510) (lf 3457393) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ee13d84a90505 0x96612c84a104c1 0x5be05e816f05a6 0x962130c23d04fd) (w 0x13f2141c0bd02da 0x12f4177866189ce 0x18403580068cc7 0x176e30c85da8ccb)) (q (w 0x2ac12746678bf6 0x1712335c2330cd3 0x19be2d0866d8c4a 0x185a338c6250af9) (w 0x12c420446738c32 0xefc07c46758952 0x113427d4677819e 0x14fa33dc5130cf3))) (q (q (w 0x124c136467d8cda 0x18a42c2867f89fa 0x17242e6852d0a5e 0x14be24783b68a5b) (w 0x1a0606b823304d9 0x1a0e05980bb000d 0x1854342c6250c45 0xef406b83b88d0f)) (q (w 0x19cc2fd46898986 0x1a361ed83f88d17 0x18d4347c3c50c9d 0x171431285b88d23) (w 0x1a5630c85908d27 0x138e271849909c1 0xeaa34bc6130b59 0x181c24b46938d26)))) (q (q (q (w 0x183c2ba46078a66 0x17ac30085ca8d33 0x1a7633885708d37 0x138a34fc2fd04f5) (w 0xbf413f46a1887a 0x18642dd46a3899a 0x1a9634a85728b77 0x13f22dec60f0b79)) (q (w 0x18942c746a785c2 0x152e309854a8d53 0x163a06dc53d01b5 0x53c09b453d8ce2) (w 0x164c34c82548d57 0x4e2186c30d0d5b 0x15f41354139829e 0x1ac631285f88d5f))) (q (q (w 0xd8c2b485d30b65 0x64414046b3838e 0x1ade26484dc8d6b 0x137a35cc24104b9) (w 0x14a42b546bb887a 0x133413f456b838e 0x1afe24a83ee8d7b 0xd7a360c4a10501)) (q (w 0x73a1b5c35d06d6 0x18642b946c383be 0x100625c84008d8b 0x1704363c5d70af1) (w 0x1b2e1d582510d93 0x16fa366c2330512 0xeac367c5df0c02 0x133c20746d187de))))) (q (q (q (q (w 0xbd40e746d38326 0x1aa635486228dab 0x175c2e046d7862a 0x1b6615584da8b83) (w 0x179236dc14f0c75 0x1b7e2ec86dd8c4a 0x71a370c4cd0501 0xabc32045698ad2)) (q (w 0x188e35886228dc7 0x6540e046b189f6 0x37c00346e5886a 0x14f418846e781ca) (w 0x1a6634c861a8dd3 0x121a375c60f0c35 0xb8413546ed8892 0x1bc62c783108ddf))) (q (q (w 0x1bce05b80b1000d 0x156234ac6950c2d 0x9340d585730c32 0x1bd60af82190846) (w 0x199437bc0b70225 0x199237cc0df0dce 0x1be4088810d0162 0xd8c34b85f28ccb)) (q (w 0x183c2e445f388ba 0xecc34bc6290b93 0x1bee30785a48df3 0x1606314860f0b01) (w 0x159437ec60d0a41 0x183c2ad46ff8002 0x437e85ae8ab7 0x8cc12646fd86c6)))) (q (q (q (w 0x185e30b84f48e03 0x97a381c49107d9 0x8cc1354705847a 0xfba384c2890e0f) (w 0x14a4293470b82be 0x14a6120809e8a4f 0x97417981e5039d 0x1c3611e826104be)) (q (w 0x1732387c0b5000d 0x1c4e2c287118bae 0x1c35cc0b50d71 0x57c0d547158506) (w 0x73a38cc4230e2f 0x130c1d9471b8486 0x1c7e35283108e3b 0x12141bf844706d1))) (q (q (w 0x78c24144478912 0x130c34041e38912 0x120c0f184488d03 0x7ec0db819a8907) (w 0x13be27781ce8e43 0x9ba391c69509e9 0x8cc1da87258e26 0x110c27a4727819e)) (q (w 0x14ae29586168e53 0x157c2d4c5d70b51 0x152629885488c2f 0x191614b82910c89) (w 0x236cc4b50db1 0x1aba290c5230a42 0xdb422445238a66 0x4ea299c4850912)))))) (q (q (q (q (q (w 0x8f412d46af8236 0x158629885608e57 0x73a2c3c5310b0d 0x14c42bd472d831e) (w 0x1bfe37f81c68e5f 0x71a382c2a10e09 0x12441f545658aca 0x16be2d783628e63)) (q (w 0x1cce16982d1039d 0x142a2ffc6010bfd 0x10841a447358792 0x18642a047378636) (w 0x176c2d147398ae6 0x1c6610c87188e77 0x166423d85310c09 0x1cf600e825c8a63))) (q (q (w 0x9420f2c1e504b9 0x18042d3473f8156 0x1caa3a0c5450b4f 0x164c18a47438542) (w 0x1d1e15082608e8b 0x23a4c5bb0a81 0x1c5228dc51d0a36 0x74387451d8556)) (q (w 0xa84399874304ba 0x19b42b8401d847a 0x1c56300855c8e1f 0x19f41dc474b8a8a) (w 0x1d3626180cf0cee 0x8cc392c7250771 0x1cfa3a7c4c3019e 0x65c00e473f8e5e)))) (q (q (q (w 0xa4414d863e803b 0x150e30785428c7f 0x1d4e07c87518b26 0xb7c1384755862a) (w 0x123c13447578986 0x130c393426984e2 0x130c2e283b884e3 0x142c37685188e4f)) (q (w 0x12d426d825d095a 0x1d663a880fc8ddb 0x14723adc0cf0e4d 0x147625a818f0e66) (w 0x1d7625084d304fd 0x1d7e0af8425035d 0x1b1e2a386c7049d 0x16823a0c74101f9))) (q (q (w 0x19404547618c4a 0x1d9631285568ec7 0x44a392c4c30e49 0x53c08647678286) (w 0xb7c38447698de6 0x1c7e38f824c8ed7 0x137a3b6c3c50675 0xb3c27a476f878a)) (q (w 0x17241d947718886 0x199615386648ee7 0x1a101c2030111 0x42c08c877580d2) (w 0xabc03a81128eef 0xf143324779878a 0x19943bc819a8ccb 0xc5a332c0410de6))))) (q (q (q (q (w 0x1c4c1dc477b842e 0x1dfe26182730efb 0x18723bbc6f30eed 0x124c2ae84f50c02) (w 0x110416586f50e32 0x1bc60a186f08abb 0x1bd615684b509bd 0x1c6609c814f0eed)) (q (w 0x7625a80410039 0x188e27c862308ed 0x126c1c1876d09b1 0xcea3b6c5030a12) (w 0xf1428087778706 0x1e0626d84e10936 0x1e0415382af0335 0x10432c876d0402))) (q (q (w 0xea418386768edb 0x108c22083eb09ea 0xc1e2c282690a2a 0x175c30a853f0bb2) (w 0x1c942e68625092a 0x33c38e86570e4e 0x18d432086490912 0x136419d83bb06a6)) (q (w 0x126c27283c90706 0x66c10085030a12 0x1c84143832702ea 0x110427a47818082) (w 0x1c9c31286150f07 0x191c06782cb0a2a 0xeec19386350c92 0x13bc223865709b2)))) (q (q (q (w 0x111e24d84e509da 0x9a234ec69d049d 0x1c9e18a853d8a7a 0x192432383bf04e1) (w 0x111c28083c90c6a 0x1c84143832702ea 0x1e040c786d90082 0x111e2638403080a)) (q (w 0x191c32b85150ab9 0xcec1a981e30c82 0x126c277838309b2 0x9d415085030a12) (w 0xa1c2238193032e 0x100c02084c702ea 0x86432b4447880a 0xb2c0a381e3061a))) (q (q (w 0x18ec0e7829902be 0x64c17e82f50c82 0x9c2186c20105aa 0x2ac1868649051a) (w 0xcfc1a986910c8e 0x14041e483830676 0x126c25a83bb0a06 0x5d422384db09c2)) (q (w 0x100c0208327098e 0xa8426d4271880a 0x9c432c430d896a 0x101420184c70eda) (w 0x111e30b834c84e3 0xa24270c51d0c8d 0x147602081930c92 0xa3c323801d0c91))))))) (q (q (q (q (q (q (w 0x147628e8641052a 0x742aec55d0c8d 0x195c28e850d02ea 0x7613886590a2e) (w 0x157632b81750ab9 0x188430bc5610355 0x139412f84f502ae 0x1bb428582c1095a)) (q (w 0xd941c1837f0882 0xf14347833b084e 0x12d434186f5055a 0x7240fd82010aba) (w 0x131c0ba801d0336 0x143420284030082 0x195c10c81a10a3a 0x157613886590a2e))) (q (q (w 0xc5a341c0ab0c8d 0x175c18346ed8ea6 0xee424984950b9a 0x185429f85d90e4a) (w 0x130c067875b0c4a 0x19242ae8635064e 0x145c32b851d003a 0xefc138865902ea)) (q (w 0x9ba00ec55d0c6a 0xb2c11980ab0d3a 0x64c324851d02ea 0x33c270801d0c82) (w 0x64c32484c30082 0x137a183c01d0c82 0xc1c31a86910dc6 0x7420184c7067e)))) (q (q (q (w 0x35c38c863a860f 0x5d41198725017e 0x137c1dd84e10abb 0x100c19384c70dc6) (w 0x19040c986490a3a 0xcec1c38383003a 0x191a270c041060e 0x1c6632486350e9e)) (q (w 0x1c6415583c709bd 0x193c27086350782 0xc9c2638175060e 0x19040c9851d0806) (w 0x18942ec4307803a 0x193c37886648807 0x1c942be83bd0c4a 0x5d416f80d70ed6))) (q (q (w 0x13862618233064e 0x284332c14f0ef1 0x1da2378c571049e 0x18942be826f017e) (w 0x15f611981750de2 0xef41c183870ab9 0x18ec2be864f0676 0x10419384c309c2)) (q (w 0x19240c7851d0a1a 0x134c00e86410326 0x12d432382cb09a2 0x9ba1c3c271060e) (w 0x186c27a848b019e 0x15d430c860f0afe 0xe1c31a866b0ae6 0x191c22082cb0466))))) (q (q (q (q (w 0x64c3248307096a 0x195c28e801d0c82 0x9c428686590a2e 0xb9c27e401d82ea) (w 0x38c13f4271879e 0x12541f64307854e 0x15ec2ee8251070f 0x188430d859b0c1e)) (q (w 0x12241b6848489a7 0x12161df874c86db 0x242270c6b108ed 0x113427c451d8102) (w 0x15ce30786288abb 0x15d60e481cb0605 0x16002800301d5 0x73a2bdc07b0259))) (q (q (w 0x1bac2ee457d88d2 0x1d0a312c3f309ea 0xee2358c23d0e7a 0xa02375c3ff0d36) (w 0x962378c03f0082 0xe14236471982ae 0x1cf639d834c8e43 0x1d3622c845b0d65)) (q (w 0x17f23a7c66f0699 0x17a423b85fd8c1e 0xf3c331475387f6 0xfb433384768cc7) (w 0x175c2f683fc8eb7 0xee43bf85cd092a 0x183c2ee45cd897e 0x17b636783ea8bbb)))) (q (q (q (w 0x17aa2b9c5730bd1 0x1d942f245eb8c02 0x7ec072819c8d9f 0x18923b2c27d04fe) (w 0x177a312c31b0882 0x17f42d245df8c02 0xe541a8847b0b4b 0x65c13e45fd80a6)) (q (w 0x1dae19383fc8ed3 0xeda15fc11b057d 0x28438c476d8d2e 0x100e20185c48e33) (w 0xcb418d83b907de 0x7f436145c587b6 0xf3c3b686628d87 0x10323bfc4c301ae))) (q (q (w 0x12c412f4781806e 0x149c0004785893a 0x1e1e0cc82808a4f 0x4fa3c4c32d0b99) (w 0xae4181478b8102 0x1b5617d86d48607 0xa023c6c20504f9 0x1e3e11e82610402)) (q (w 0x1da23c8c3db07f5 0x1e3c1814793899e 0x79412f430384c2 0x1e56225850a83cb) (w 0xc4c2ccc59b0b31 0xe5423d459b8c5e 0x1e6636a82608f2f 0x1e6e19683db07f9)))))) (q (q (q (q (q (w 0x1db61e7876d04e1 0x1e7625d84e70a22 0x9743c7870d0605 0x13343cc4303847a) (w 0x1e6625f879a8e1b 0x2221c6c0830719 0xd323cdc0350076 0x1e6418d85e50ec2)) (q (w 0x1d8601e827c8bcb 0x17a23cfc3bd076d 0xcb41d945e98c1e 0x18a41e787728c1f) (w 0x139c2cd82708ee7 0x18922cdc4bb05ce 0x13ea3d0c4e70a1e 0x139c13847a389ce))) (q (q (w 0x9c417386d684e3 0x8f407186a28daf 0x73c17b85048f4b 0x128c28447a789de) (w 0x79c0b844a38a0e 0x12d43a141e78036 0x142626487468a0f 0xc32382c4b50e09)) (q (w 0xa7c3d2430d8992 0x19ae146866a8e87 0x1ac2372c0630dc9 0x132418346b18542) (w 0x1d1e264875c860f 0x19ea3aec4170f31 0x12f4353467b8972 0x1bbe25e86ee8d4f)))) (q (q (q (w 0x9c23abc0d70ead 0x12f429642718976 0x1e6621087a08a5b 0x17f2375c4bf0dd5) (w 0x1084312421b8436 0x189625d86d68bfb 0x22e2c4bf0b89 0x147c00045258a4a)) (q (w 0x26629c80988003 0x71a28fc563038d 0x15b40ee41c78ace 0xade2c482b683bb) (w 0xd8a29cc5ab06c5 0x16c41b145638b5a 0x15b62d983628acf 0x125a1b1c5b506c5))) (q (q (w 0x182c24b45898c12 0x26630c8098892f 0x162215bc619056d 0x18040ee45898c32) (w 0x151e2eb854683bb 0x229cc6110a71 0x184c28f40018c26 0x158e30985628a3f)) (q (w 0x167229ac60d0a69 0x17d40e3459d8c1a 0x159e2fa8566838f 0x14922a7c5d30a9d) (w 0x174c2b645258ba6 0x15562c685548adb 0x9c22c6c4b50d61 0x109c10d42718a22))))) (q (q (q (q (w 0x16ae28886248437 0x9322d6c4170b89 0x1bfa2d8c15f0d7e 0x5c22d9c237046a) (w 0x16d612f81e5002e 0x16c636285db0b61 0x1cbc2ee83870499 0x110427a86210c36)) (q (w 0x9b21c3c15f0846 0x10322e2c2df01ae 0x9b22e9c193099e 0x7f411745d78b0e) (w 0x6fc0ef8172845f 0x17d60ca84350dca 0x1e5a300c6d50d79 0x1aca304c21d0882))) (q (q (w 0x18361f6860b83ae 0x1a308c3cd0ad9 0x1a7434046138322 0x186616f82890466) (w 0xfb2296c52d076d 0x93424885770bbe 0x11040af8423070e 0x4b21c3c3870926)) (q (w 0xeaa096c25903ce 0x5fc37f46258b76 0x5f43c8417982f2 0xafe11f82be8d63) (w 0x1af622583c90a01 0x9b235fc219062d 0x30e06186d78476 0x30605280c101f1)))) (q (q (q (w 0xd423cbc49304d5 0x24a1a8c0550636 0xfe23d0c07900ce 0x2223d2c3db089a) (w 0x3f23d4c07f00f6 0x13ea063c045018e 0xfca3d5c1f103e6 0x14e42db47ad8026)) (q (w 0x16de24a83fc8a73 0xff23d7c1f104d5 0x7bc3c847b1805a 0x2a407f47b383e6) (w 0xdf41fc47b5809a 0x1ec601587b08f6f 0x1eb23dcc3db07d5 0xb6c18847ad82c2))) (q (q (w 0x13c41f186068f77 0x1cc639884f48f7b 0xc423dfc021000d 0x6ba3e0c2c505b2) (w 0x1340d947c38022 0xb8c18a47c582c2 0x1f2627584fa8f8f 0x1eea22ec5f708b9)) (q (w 0x8442b445f7858a 0x65c20447bb841a 0x162c178419788c2 0x150c2c9831085e3) (w 0x1f2e3a880fe8b17 0x19fe33886850cfd 0x6c23e6c4c10d61 0xc7c1a647cf8d9e)))))))) (q (q (q (q (q (q (q (w 0x1ac41bd83fc8fa3 0x5f426083db0832 0x1f4e230840e8d63 0x14823eac7cb0629) (w 0x31e06380c10f6a 0x17ba3dac4ab0811 0x1c8c18847d78b0e 0x148e29185568e47)) (q (w 0xff23ecc4bd09f5 0xf6c260817d0f9e 0x1d2c07e47cf8832 0xe1428547db8362) (w 0x1f7e256825e8fbb 0x9b23f0c5db07d5 0x19fa3f1c58f0ce2 0xc8c1b0467f897a))) (q (q (w 0x1a5418b47e58742 0x1f9e02e835e8d2b 0xdae1b5832506b9 0x66a33fc2e10cfd) (w 0x1fa62068407040a 0x1f923a2c5430e89 0x641ab47e580ce 0xc941ab47eb86be)) (q (w 0x1fbe27384f88fdb 0x13bc0e782f70a05 0xf1a3f8c22b044a 0x20404747f381da) (w 0xbfc281408f844a 0xbe43b4446588ca 0x1fc63f884888ed3 0x1fd6262851709b1)))) (q (q (q (w 0x1eda1c0c38108d9 0x60413547f78656 0x9ba3fcc4c105ba 0xdcc1fc47fb8306) (w 0x82c0e047fd86ee 0x9f23ffc04302ea 0x7420448018316 0x200e26284f7080e)) (q (w 0x1dda402c2cb09e9 0x2e412e4777807e 0x20262c48626900f 0x113428784e70c45) (w 0x11ac28146238972 0x143c27384e088d7 0x2ec08944e18882 0x17fc23a480b80d6))) (q (q (w 0x1454304480d8b96 0x1e1e26787868c13 0x1e02407c4410e61 0x1cbc1294781806a) (w 0xd4087481182ae 0xb2c40748138502 0x814202819c901f 0x19408942058082)) (q (w 0x54c0708110880b 0xcc089481580b2 0x7940b84817821a 0x1ec049417184be) (w 0x206e26384da9033 0x2076263842b09b5 0x22240fc2f9060d 0x66c410c08103f6))))) (q (q (q (q (w 0x198625d86609047 0xeda3c6c2090f19 0x1d842844825897e 0x6723b0c23d0992) (w 0xf1c271403d807a 0x157625c855c904f 0x1b42414c69b07f9 0xf6c20b882b8636)) (q (w 0x20be33683b8905b 0x13ea418c1fb0339 0x17b41d548338ae6 0xd3407983b88bdb) (w 0x16e42df866d0b4e 0x55c2d640f38756 0x3cc05080ef0e0a 0x3be19684bf0636))) (q (q (w 0x3ce1ed841507d9 0xe1a41ac0cf0771 0x1a437b43878596 0x20de364824e8def) (w 0x20e6265845f0a01 0x118e23183d50945 0x1aea3f6c7eb0fd9 0x185c2f146bb855e)) (q (w 0x20ee156825c8c2f 0x93a3fac4370fe9 0x136241ec6070ae2 0xc4241fc431098e) (w 0x85c18a48418fc6 0x20ee25a883a9087 0x1a9e27385110d4d 0x1366263842b09b1)))) (q (q (q (w 0x11d2422c2cb0cd5 0x200a423c3eb0cce 0x139c2ae48498956 0x1aee1e286ba9097) (w 0x21361198289049d 0x213e192839b06c1 0x93a428c2330b11 0x51c18848538466)) (q (w 0xeaa42bc2df10ab 0x16242bf4837906e 0x1ca6166872890b3 0x9b242dc5150d7d) (w 0x10cc26f485d85c2 0x55c362824c90bf 0x218e03a85b490c3 0x6fa3f0c7e10b8d))) (q (q (w 0x64c0df4865832a 0x394030811090cf 0x204e072881290d3 0xd82435c24b0b11) (w 0x64c140486d80ea 0x6400f810e90df 0x21c628a83868033 0x442439c0750221)) (q (w 0x218c08748758286 0x21de14e825c90c7 0x1ccc15fc2f7057d 0x89443cc1cf09de) (w 0x7fc236487b8456 0x63c11181c083ff 0x21fe267827c90fb 0x1d7419681a50699)))))) (q (q (q (q (q (w 0x117c265840e834b 0xbac17686b29103 0xff40fb818485db 0xe741c6418587f2) (w 0x29c0568526871b 0x130c297826c9107 0x22163368671019e 0x93a443c2b9039d)) (q (w 0x2ec0f245b38b66 0x1614388879e9113 0x1e7e261868101ae 0x3e2445c58f061d) (w 0x85c3ea458b8b16 0x2323eac29b00a2 0xfba046c0910246 0x127c04f41238636))) (q (q (w 0x5b400a81be813f 0x127e28b84da802b 0x63c3e9488d8872 0x10241c2833a8fa7) (w 0x224624e8408911f 0x137a449c45f1005 0x200a44ac4c9054a 0x10ac22f84db093a)) (q (w 0x10ac44948978a2e 0x1d8615087609127 0x1da244bc4cb112d 0x10bc43e4769899e) (w 0x10be21787d290fb 0x17123d2c4150f49 0x108430445c58986 0x17de28885f68c13)))) (q (q (q (w 0x215a3e9c4c31069 0x145439448358522 0x16b61de85ac8e53 0xd422fac0030be9) (w 0x14442cd4351884a 0x215e25f882e8b37 0x203a3eac14b0fa9 0x105c077480f8a2a)) (q (w 0x102c252840e81df 0x103e20c87cc8817 0x17d2252c4b90f49 0xf0c1a845f580c6) (w 0x3be1e180ee86a3 0x1e961ae801f06d5 0xeaa385c3db0e15 0x1af41d947cd90d6))) (q (q (w 0x126c24c832d07f2 0x1bfa35ec5e70b8e 0x7c415a80970f62 0x9bc0d58251049a) (w 0x161c2b0872f0e0e 0xad60be84c10466 0xad40d581d50499 0x5f411985610e5e)) (q (w 0x7e429181aa83ab 0x5f426084190f66 0x25c29241f9881e 0xfbc13780130f62) (w 0x1b142ed867104a2 0xf6c11985590aae 0x5f420c815f0982 0x75400582508027))))) (q (q (q (q (w 0x18320eac2330e5e 0x6bc0d581d50bc6 0x106435885690026 0x8cc0fc83db02fa) (w 0x13a424b401382be 0x178c1f681d70026 0x10640d781ab03aa 0x7561ed84c102fa)) (q (w 0x7e626482a509b5 0x1ada128c6c904a9 0x10e40fc42b58542 0x3e433e83b68a47) (w 0xf6c19683f88c1b 0x1ac606780fa87f3 0x201a259c4cd0965 0x6440df42a98552))) (q (q (w 0xcc437e46b780be 0x20941d980c50dff 0x158c2e883d0900f 0x12fc19683b88ba3) (w 0x34c11d826e9133 0x146c29d80ae9137 0x101605d8404815f 0x142a29dc4690815)) (q (w 0x1c0c3c1489d88d2 0x38406e80068e07 0x132c2be8410913f 0x34c06c80ae8afb) (w 0x8f443b48a1819e 0x8cc3f1830e90ef 0x221a3f1c2e1097a 0x49c094820703d2)))) (q (q (q (w 0xcd209cc13b0272 0xf2c35941e98b3e 0x18842cc830e840f 0x19a611a8668910f) (w 0x32c451c14701f9 0x21561738854914b 0x229e2928553030d 0xa02454c2950c81)) (q (w 0x1bc08848ab8cea 0x131432648ad82aa 0x20aa26dc1f909b6 0x131c32e464d87b6) (w 0x33c30648af898a 0x144c32b48b18986 0xb5c3dd48b38cb2 0x6f245ac311062e))) (q (q (w 0x102a45bc1c1002e 0x1cf41f548b98e5a 0x22ee14f878e8e7b 0x36a45ec3bf076d) (w 0x32c30640db8002 0xa7439548bf828e 0x18040c5871a9183 0x1b54285471b84f6)) (q (w 0x21be267886e9187 0x130c14680cf04d9 0x5d420848c58466 0xde01b833a8823) (w 0x16762d7859d0669 0x231e088809b0225 0x9a2464c17d0e0d 0x19e2465c17d0192))))))) (q (q (q (q (q (q (w 0x1134270467989ce 0xe5e29c8396919b 0x4a467c54901f5 0x232412682eb03b6) (w 0x19c436284b90466 0x176c1f685570dba 0x10641ed815f0ab2 0x9f401e827e8027)) (q (w 0x76e30b83ec807b 0x140a009c0130355 0x149c0f446178996 0x234606983b683d3) (w 0x9f2469c03f0679 0x1a9418748d5847a 0x233620a88cc8d4b 0x116446bc88306c5))) (q (q (w 0x1c2427d824f0306 0x164433886850d8a 0xa24119830f0b1e 0xb2c27384b905c2) (w 0x236e250827c91b3 0x10640be815f0025 0x8d411b81788027 0x237618d870a82f3)) (q (w 0x161c36e85b704d5 0x237e02a81b28b6f 0x222a470c4510d65 0x2312445c6710432) (w 0x85435948e38dd2 0x139c165878291cb 0xb8433c86270ce6 0x23a60ab81c291cf)))) (q (q (q (w 0x19ea475c5250aa5 0x18ac3c18477060a 0x1b742f586730bf2 0x113422085150bce) (w 0x1cec1a445f989ce 0x1d44452462b87d6 0x33c296473b862a 0x15723a8c4bb05c2)) (q (w 0x9322aec4b90df2 0x12e447348ed82be 0x221e443878291cf 0x12e433c86a9061d) (w 0x23c618d862491df 0x8440d948f38156 0x14e41cc48f582b6 0x58419083ee8733))) (q (q (w 0x23de1e583628a73 0x23e62b2817b0a41 0x149a47dc219061d 0x13d247ec0c5019a) (w 0xc3a163c4e9058e 0x1f4a47fc2cd042a 0xbc29349018052 0xb9416d85689207)) (q (w 0xfee24883fa920b 0x932483c0d90a41 0x1cbc18787070346 0x14820d1c5990b0e) (w 0x33407d4707815a 0xbc0d84909808a 0x11e219ac3350052 0xee223cc37d06ea))))) (q (q (q (q (w 0x23f4293890b8666 0x201c19887b6921b 0xecc1bd87ee8f6f 0x52c02b490f8796) (w 0x14843db85ae9223 0x13d23dbc6dd0cda 0x7bc0c44913888a 0x6ba0c4c1af0366)) (q (w 0x13a427a41ef805e 0x133c266865c922b 0x59412a49178502 0xa448849198592) (w 0x244e16689129223 0x1a48dc29f0e19 0x7940cc891d8166 0x8f448d89171112))) (q (q (w 0x245e32a8659053e 0x2452370c29f0dc1 0xca437e491b858a 0x664206491f863a) (w 0x1f0e00587c29243 0x248e00580110365 0x2202492c23d0dc1 0xdec23a442d885a)) (q (w 0xb8c2b2437386e6 0xcbc48f447585b2 0xee406a8882923f 0x249e053891f06c6) (w 0x6ba0f7c02903dd 0x7bc1dc802b004a 0xcbc024834c83df 0x1b5e06986d69253)))) (q (q (q (w 0x36a495c2390c0d 0x13a449540db812e 0x24b610c847a9257 0x15a2497c3790ba1) (w 0xba42e8493185ba 0xd22174c2ed0d66 0x1412499c37906ea 0x38c17e86a3095a)) (q (w 0x1fdc2e84935899a 0x11943d347f78922 0x1e9e1ed83ec88cb 0x61249bc2ff039d) (w 0x240c1dc49398f62 0xb7c06b87570dae 0x18d2481c5d106c6 0xcbc1dc46838d06))) (q (q (w 0x240e1e689029277 0x227249ec3db07dd 0x24ea44ec4cb05fe 0x10ec0e0493f81b2) (w 0x11041f94941845a 0x1b860c886e09287 0xc6c190802900ad 0x3e41dc80fb028a)) (q (w 0x16bc2e885350196 0x8a40e741458756 0x35449d49458446 0xbe417981ce9277) (w 0x6161ed8184928f 0x6124a4c0ad01b5 0x1c6a4a5c0010aa2 0x5a4460471b8daa)))))) (q (q (q (q (q (w 0x64c1ea846a9183 0x1a8c34f8935095a 0xfb2235c4cd05fa 0x46409c493582ae) (w 0x2d405e80068273 0x1b8611e86e0929b 0x253e1e983d506d1 0x254616481650499)) (q (w 0x21ba4a9c0330375 0x8f44374955848a 0x21bc25885d292af 0x64c43f4959886a) (w 0x25164a281c092b7 0x257602f80e10215 0x61a09cc0dd0271 0xc7437e41f783ee))) (q (q (w 0x2586074800692bf 0x2a4293496381ce 0xc6c1d54965814a 0x25a622a84fa92cf) (w 0x25ae05086db0215 0x21bc1aa82431289 0x251621d819312b2 0x73a0ecc1d90499)) (q (w 0xc3a357c9470d5e 0x235c1d547ab8f56 0xcb43a783b292b3 0x25be1b981e892db) (w 0x20024b8c1d10e99 0x9740f28733128e 0x200611e84c9096a 0x25ce44c869b0eb9)))) (q (q (q (w 0x223e219888f0819 0x28432388010c75 0x1f8444c4975879e 0xbec32c47e187b6) (w 0x974399818b04fa 0x25de11e84c9096a 0x25d605089750c8e 0x62c13e82d50cc1)) (q (w 0x12d412e84c90e66 0x1c4431680a1047a 0x12d418180bf076e 0x13dc4ba80a10992) (w 0x25da316c6470976 0x18b631686470142 0x23024bac0cb0f39 0xbe617c89470e66))) (q (q (w 0x1e3a3cac3c90f29 0x1c14399816d0dce 0x132411e80b90552 0x1e7431d48c1896a) (w 0x3aa400c80112f3 0x9f417c81fd12a6 0x132411e87330316 0x95e05a8257096a)) (q (w 0x2fc3ce89610c75 0x2fc40080b5017a 0x6444a6830285f3 0x8f427b82f90502) (w 0x146217cc4b50992 0xd6c26d81c10902 0x1b443298319087a 0x1462329c3db0c9a))))) (q (q (q (q (w 0x136c0e0840b08fe 0x1b54329865d0866 0x1d840c886f10066 0x55c0b4896101d6) (w 0x8f413182570a0e 0x2f405a84b50992 0x95c309828084af 0xbe44bb80b5017a)) (q (w 0x132411e862d1182 0xbe62b983fe84af 0x22da12bc2570c8d 0x7022b9c4390446) (w 0x73c1148945006e 0x137c1048721070a 0x9ec21986750ba6 0x132414082430962))) (q (q (w 0x18b63b982708c27 0x193a329c3c510e5 0x132425a84df087a 0x95c32383bd0776) (w 0x1dce219881a84af 0x1e0a12bc2a504ad 0x24fc4b248018d16 0x16ec47b87110756)) (q (w 0x250240dc57f0b0a 0x28436848c180e6 0x250612d825d02ae 0xafa4a2c4610811) (w 0x1ed215fc1cf09de 0x132c21a889d08d2 0x1f4c1bc83d08f6b 0x1ed21e8c5d90cda)))) (q (q (q (w 0x20343e947b5831e 0x17441bc837506fa 0x19b4481888486eb 0x162c2c780a90ce2) (w 0xb7c14880cf106a 0x1ffc3ab480d828e 0x14fc2c38315114a 0xedc44285cf0b1e)) (q (w 0x51c16f8291019e 0x20d611181c28fff 0x972414c8290fa5 0x90405a8119013e) (w 0x22963fb871c813f 0x240e06b83cf0a59 0x219202dc05b0f51 0x95c32447a9886a))) (q (q (w 0x20d621c883490cb 0x10cc33688990ca9 0x14643c186d90c2a 0x42c05f88350cae) (w 0x18ec4ae800700d2 0x96439982c10db6 0x12d412f82410952 0x139c27b864f0172)) (q (w 0xf244b648358efe 0x12bc4a286550272 0x1ccc02181b5094e 0x46404f810b0a52) (w 0x18ec4ae800701ba 0xc6c0b680b90db6 0xb040dc85fd0cae 0x1c06e809f0216))))))))) (q (q (q (q (q (q (q (q (w 0x130c36d863b12ba 0x55c3bf84e70172 0x219441a864f02da 0x10cc2348802813f) (w 0x181c34488a48373 0xfac2ec866d0dba 0x6e432a83db065a 0x196444686570882)) (q (w 0x1e14253c31b0986 0x8c425482590e66 0x193c05c84b504be 0xf6c0dc8654895f) (w 0x12c411f8607039e 0x17f4160825d0462 0x12d4262888d0cae 0x1bc11081c08a53))) (q (q (w 0xf743188433031e 0x195c39984a70c12 0x12d432c84c5111a 0x8fc25381ce906b) (w 0x124c41a825d0962 0x17642ed85fb0a52 0x131444686571286 0x12d405c84c30cb2)) (q (w 0x55c0b4864f0636 0x27e432809f095e 0x9643c281b90e65 0x2e43998258894f) (w 0xc961928360895f 0x10419e8365109d 0x5b4111836b0382 0xaa412f85190e66)))) (q (q (q (w 0xc92154c0750172 0xc961b5836506fe 0x131426382a909c5 0x1aec1e282a98952) (w 0x27e25a809f087a 0x2ba294c5990c09 0x17842d4834d0016 0x16b41f780d301b2)) (q (w 0xc6c1ed832d0c9a 0x213e1de864e906b 0x213c21e82a90d75 0x27e04f83bb096a) (w 0x195c22087e10ca9 0x193c18d8635019e 0x137c21c84330c92 0x27c25a8257078e))) (q (q (w 0x1f8619687d28553 0x19b432486350caa 0x131c18d83ab0b72 0x12a412f80a10c9e) (w 0x27c25a82570552 0x18de41a86368553 0xd8a41ac96506c5 0x1f4c1d589650652)) (q (w 0x178433685c1127e 0x16b432d89430bb2 0x130c18d8637019e 0x175e24a85d690cb) (w 0x1f4a0f4c02f03d1 0x1c4407c80fb1222 0x229614880cf0a8e 0x24fc19780470e9d))))) (q (q (q (q (w 0x97439981ed114e 0x206c134826d0462 0x173a40dc0cf0986 0x1edc2ec48cf919e) (w 0xfbc06680970152 0x192c1ed85ad0c9a 0x1d4204bc31b0c66 0x2a414882e11036)) (q (w 0x9ca319c0a1014a 0xbb42aa84fb03ee 0xfcc194844506c6 0x1a142ef893f0fa6) (w 0x16fc24a85870cda 0xeac36885c30b72 0x16b445784e70c66 0x12d404b8637019e))) (q (q (w 0xc6c26384b702ae 0x10cc4328648812f 0x68404b84df0872 0xaa40ab84b504ae) (w 0x25e327809f078e 0x17320fbc4c710bd 0x1f22139c3330306 0xaa627582391012)) (q (w 0x22f448685d507a1 0x3cc40685d90cda 0x97c12e81570582 0x33c05080a50152) (w 0x18c3d442ed8882 0x12de04f863487a3 0x13ae43e8355085d 0x96411f8169039d)))) (q (q (q (w 0x7da2aac73304ba 0x20d2275c4c709d6 0x33c29683cb04e6 0x13ac28c45cd8976) (w 0x15542e686550ee6 0x173627b84b50142 0x1b9419c847f0815 0xa0c05a8007032a)) (q (w 0x1dcc27587330aaa 0x1472275c43d096a 0x52c31880730746 0x81a2eac2230286) (w 0x162c319c2c5059a 0x30a2eac1ed0baa 0xa4429388a50b0a 0x16e411887bc8c6f))) (q (q (w 0xeac36885ed1282 0xd8c29a86370642 0x175439986378b5e 0x13ac32a83db04e6) (w 0x18ec19f84b50342 0xb8429683cb1206 0x13ae25d80cf0522 0xaa43d982150ad1)) (q (w 0x17e422688cd0ada 0x14643b9865507b6 0xf2c2e684eb0cae 0x12d414882e10a5a) (w 0x192406784bb09ee 0x13ae25b809704ae 0xdd41f584031179 0x110406784c30752)))))) (q (q (q (q (q (w 0x17361ed84c3101a 0x15a400380230a49 0xb0416282cd0506 0x130c17682410b9a) (w 0x15540f680a9014a 0x19b43e942ed8142 0x22e41f683270bb2 0x6e4234815707b2)) (q (w 0x7341768655094e 0x110405085550392 0x1964262888d0cae 0x88447441b9896a) (w 0x176c31880f300e6 0x22f445885c70296 0xbb614880cf0986 0xb04399880d06ea))) (q (q (w 0x18da1f6c4410986 0x130c1ba82df079a 0x89c02d43758882 0x50c0a582bf0c62) (w 0x1ffc45882ed0c76 0x8c1ba82910986 0xfb414186b9000e 0x196419f81a107b6)) (q (w 0x884318405b8882 0xd5445881c10296 0x63c3da88b90792 0x1ccc16882d308d2) (w 0x203431d42bf8522 0x130c32c82c1057e 0xf64225875a857f 0x82c206840b02ae)))) (q (q (q (w 0x65437283390f52 0xa0c35c800700c6 0x6e402d8655057e 0x223426f86570882) (w 0x12d43248659098a 0x25c25b84eb087a 0xefc31a405b84ae 0x191c04f805b00c7)) (q (w 0x223c001817280b7 0x12640df81c103be 0xddc23b4097893a 0xf3437e409f88f6) (w 0x6e63a280fc832b 0x1f4a02dc2ab00b5 0x16c32342578e9e 0xafe28a865680b7))) (q (q (w 0xb4636c84c50cb1 0x14441688439057d 0x1a8202dc05b0a1a 0x16c32342d1878a) (w 0x171c2dd87cc80b7 0xc6c1de88990b5a 0x92c1f742ed87b6 0x16ec2ed85890756)) (q (w 0x55c441864c8497 0x1ff40ba81bf06c6 0xd243ae87b10086 0x92c2d185e7069a) (w 0x16c1ed82ed065a 0x1b321bac31b077a 0xd8c290888302ce 0x1a5c38e43ed8b5e))))) (q (q (q (q (w 0x10361e583290d4e 0x8dc1e5890d06c5 0x16e40b387bd117a 0xeac36885ed0b8e) (w 0x2ac1ed84e70496 0x9541f48804894f 0x173c2e3872f0ce6 0xa42ce44b78596)) (q (w 0x3ec45e83b90796 0x1a9a275c5410b8e 0xfb41e583290df2 0xc6c1de80d301b2) (w 0x175617287aa8b9b 0x95448c81670b66 0x164431385c30e5e 0x1bf231bc3ab0c4a))) (q (q (w 0xeac1b9832f014e 0x19b42de85ff0772 0x59c30a861b0c3a 0x110418d85fd0f06) (w 0xdcc19786fc8b7b 0x176c33685fb0772 0xfac05380ad0bb2 0xc6c2de84910bda)) (q (w 0xdcc0a245bd8882 0x151c2e083b9076e 0x15dc2bc866d0bfe 0x25ba2fec24f0ae2) (w 0xf6c01780a7015a 0x17fc137824f0772 0x161c397866d0c0e 0x1e0c31086150c3a)))) (q (q (q (w 0xba2326c2330882 0xee41db82dd06e6 0x19b42fd826d12a2 0x17642ed85870e5e) (w 0x8cc22083eb0bc6 0xb2c2de864d0922 0x1a5e1b985d08c9b 0x19b42ff83b9076e)) (q (w 0x186412785710aee 0x1104165864d0752 0x16a439b464d8466 0xfb42f083910652) (w 0x1b36220831b07d6 0xee41db81470d2d 0x152433685ff01f2 0x1a5e31086150c3a))) (q (q (w 0x1a5c40284930bf9 0x16c05582cb0342 0xd8c22b84768bfb 0x5942d988fd041e) (w 0x134c39785ff02ce 0x115e06686210c3a 0x1504066804701f5 0xa5c18d88f30c6e)) (q (w 0x189425384ea808f 0x18dc2e3890a894f 0xa5c05584bb0c4a 0xd841bf833c89a7) (w 0x13ae18c837f86ba 0x21ba2d9c1930c25 0xdfa2d9c5b30942 0xfac0ab83190d6e))))))) (q (q (q (q (q (q (w 0x18de1ed807501e6 0x11cc4ac80270dd5 0xea41a4834d0722 0x19cc2dd832d100a) (w 0x22642e585a70b8e 0xee449783b688e7 0x1b960c9888e8d2f 0xedc137837903d1)) (q (w 0x25e432c41e98772 0x15fc43081c28dd7 0x1a43f1826d0416 0x130c144823305c2) (w 0x3743248659000e 0x145c37580e301c2 0x16c165850d0872 0x1e523a2c0bf055e))) (q (q (w 0xc4c1db847705aa 0x176c2cc866d0bf6 0x19523a7c5e30bb2 0x13fc43f46378c6e) (w 0x1d3c31b81931006 0x50c0aa8631043a 0x1de424d849d0942 0x193c348843d0d76)) (q (w 0x3b415782cb0b7a 0x16c2868441098a 0x219c2ee89348e9f 0x1e0c32a861b0866) (w 0x1d3c245848d097e 0x195c0348441016e 0x16c165850d000e 0x2fc07280df055e)))) (q (q (q (w 0xa2432640b78e8a 0x193632486570986 0x1d1428c84f7016e 0x2de02d850d017e) (w 0x19723a2c6db0221 0x1d3e25d84bf0b66 0x43c25086b50de5 0x193c34880750d76)) (q (w 0x3b415783750d6b 0x16cc27386550992 0x10e4157874f0cb2 0x9341f184f48e9f) (w 0x1d6e36286730b12 0x70403a85cd0c9d 0x1bbc136820b02ea 0x1d6c2c8857f061e))) (q (q (w 0xa2411984e705c2 0xb2c32486590986 0x146421c874f0ddf 0x2dc157850d00b6) (w 0x18c41ca862a8e9f 0x195445683db065a 0x1e56157843309aa 0x21bc13d84ff0ce9)) (q (w 0x17044ac47a98326 0x18ac01285e10722 0xf6c196873d07d6 0xc6c3ca87a90caa) (w 0x195c22082af00b6 0x3b435a40258a2e 0x12fc32a46b5855e 0x943ca85bd0f52))))) (q (q (q (q (w 0x195c22086b50636 0xabc02d82cb0a1a 0x1cda012c517098a 0x1d6c1c883290b46) (w 0x1b3418d849107da 0x8cc14484c30596 0x193c348887287db 0x36406b86db07da)) (q (w 0x192432b864d01a6 0x941f6c0ed00b6 0x2dc3a784f70a2e 0x3e2012c50d055e) (w 0x55c0a582550e72 0x12041d181c30c62 0x12dc1dc832706b6 0x193c253806d0632))) (q (q (w 0x10e42738963008e 0xb2c28c86590dd6 0xa94286805b052e 0x11042fe40b7817e) (w 0x2dc27b85170cae 0x2fc02d82970a1a 0x18843c18656816f 0x93c32c872f0a2e)) (q (w 0x1434247848b0976 0x1d344198790894f 0x5d416a894703a2 0x8c411a828104fe) (w 0x195431d83db107a 0x19642d984e712ea 0xa9426482970596 0x201c1d8894a83a3)))) (q (q (q (w 0x15c4190866d0dba 0x64c12785ed0caa 0x1e0c34f84930922 0x33406584570c76) (w 0x195c22085fd018a 0x2dc0e884f70a2e 0x14340d08263054a 0x16c1658297094e)) (q (w 0x5161bc8144816f 0x231445e87d305c2 0x19c433685470b82 0x33c33585710af2) (w 0xa5c25380b70c92 0x91c0d086830c6a 0x96012805b0596 0x1ea205bc6f1000d))) (q (q (w 0xec41fe44578866 0xd3401383fc8763 0x11cc2d385eb0922 0xcb449d80d50b96) (w 0xecc337834888e7 0x149c1b183cd0722 0x29c19683a908e6 0x7ec0cf4473815a)) (q (w 0x11fc27f846c83f7 0x22dc43f83850f1a 0x12460c985d30812 0x50c1f782490621) (w 0x1bdc2cc85db0b12 0x9c43178627074a 0x18d41dd84e705ce 0x2382253c2cb077e)))))) (q (q (q (q (q (w 0x5d43c883fd06f6 0x94c0ab8165037e 0x18743c189150926 0x17642ef872f0dba) (w 0x11041d386370bc6 0x129c32c85170cae 0x124432a84bf07b6 0x143407186e70c76)) (q (w 0x1d402d82cb055e 0x2254250849d0992 0x193c21e83bf0c6a 0x132435a83bb077a) (w 0xdee1df8635077a 0x50c16f86e90b89 0xabc33281130c76 0xfc3a2449180ea))) (q (q (w 0x2843d286f30c32 0x192414482330922 0xb2c21e807506f6 0xef431a864f055e) (w 0x16c01283bb077e 0x1d6c2bf40258a1a 0x144425d82cb04da 0xb84119828909ce)) (q (w 0x124625d85cc86f7 0xbb4253c4f107d5 0x171c2ed83db0636 0x24ec4ac42ed9132) (w 0xf342dd8711124e 0x1a043cf857f0b0a 0xa24165861905be 0x1c6c0e4846a8b9b)))) (q (q (q (w 0x84c103446b8546 0x1bb430682db05ca 0x132437242138b16 0x18663e583108bfb) (w 0x22f21bdc0cf06f5 0x151c2e087d3028a 0x5162b885790cda 0x243231bc14701f1)) (q (w 0xd8c1278321046e 0xf3436286250cda 0x11ca326c5410a7e 0xf6c35e44738a2a) (w 0x177c30f880f0cb6 0xeac2df85bb0b82 0x130c325465b8636 0x1c4c2e2464b897e))) (q (q (w 0x139c023466f8d12 0x22cc16580ab0cbe 0x17b424a8836808f 0x25a32fc4410636) (w 0xa940c985fd0f02 0x10cc3b9849d0992 0x33c2618144812f 0x12ec22683f8828b)) (q (w 0x25e15280968d03 0x196427383750ca9 0x12ec25f865c86eb 0x129c125437586ea) (w 0x12fc1ed86bd0bb6 0xc6c04b83750caa 0x16c1528247067e 0xdd601285230872))))) (q (q (q (q (w 0x5d4412869b0f21 0x9f405f83c90896 0xbf435185050a06 0x129e25f84a10936) (w 0x10e427183750d21 0x1a021bac025054a 0x196432a86570bf2 0x110423985ec8a07)) (q (w 0xf6c18d86570c76 0x16c17680bf08d6 0x18d42818655097e 0x16c12380970c9e) (w 0x1a821bac375004a 0x941ba833f0d22 0x196c0234375854a 0x20dc26e8439091e))) (q (q (w 0x197c04b83c7104e 0xa94123833f0636 0x2ac07680250992 0x11e02d82970596) (w 0x12dc48688f70a5d 0x2fc4b184d30012 0x20f431d823703a2 0x1964273851112ea)) (q (w 0x16c14b82cb0156 0x3e204bc3db097e 0x51c0e8c8bf0c9a 0x25c253863b0196) (w 0x2ac26482a5097e 0x10f40fc82970596 0x94023805b0c9e 0x258c0b58946812f)))) (q (q (q (w 0xa942d980bf0dd6 0x11ac17a86c288d7 0x9f41aa88670382 0x25c32a81930ba6) (w 0x1a840fc849d0942 0x94023864f087a 0x11e1ba84c9054a 0x168412586dd0fed)) (q (w 0x10c1a6896d0b46 0x2fc248883712d6 0xa2411985cd07b6 0xabc18d82ed065a) (w 0x18d432786490caa 0x25e325805b0596 0x18d4125c2af05a1 0x25e012809705a3))) (q (q (w 0xbb632c85110ddd 0x14542de80bf07d9 0xbb427b88970cae 0x193c32482af0986) (w 0x10cc02d82cb0c6a 0x25e012809705a2 0x19241bd81450cd5 0xb2c04b80ab0c8a)) (q (w 0x11c02d82470342 0x174c1aa81c0808f 0xccc37f40978326 0x94350864e828b) (w 0x9602383bd0776 0x941df82af0c69 0x14c41874025808e 0x20e0418090808f)))))))) (q (q (q (q (q (q (q (w 0xb46119828910b9 0x73a176c2d71261 0xa142588243128a 0x16ca142c4cf128e) (w 0x32c31b42f5854a 0x5ec197872486eb 0xfb614c864086f7 0x1022235c8cf076d)) (q (w 0x17ac0ea447388d2 0x8cc0af85830e2a 0x73c3968472891f 0xd4c21644738996) (w 0x1472216c1e304ea 0x133c4554491844a 0xb8424788c8894f 0x12de20c87a6891f))) (q (q (w 0x13f427c82db0e99 0xbde17b893685b7 0x132e15380e30221 0x7be2ac85c703dd) (w 0x1aca269c04501f9 0x12fc3074503846a 0x73c12183068a47 0x199c49645b3928e)) (q (w 0x1736442853e8b7b 0x23822f6c67d1179 0x564126460f889e 0x18de352825482b3) (w 0x255a1bdc0d906f5 0xa8c35b4645853a 0x196e20c870a8c9b 0x1b5a32ec4c31135)))) (q (q (q (w 0x143c425465f8986 0xb4625e82d08ccf 0x65a329c2af0ca5 0x12fc1fc4197899e) (w 0x19f625c88cc87f3 0x19e22fcc4150bf1 0x133446146798972 0x1a2621288dc8d03)) (q (w 0x232235ac2931195 0xa2c00946b78982 0x1af628a88fe8027 0x2522366c4c3127d) (w 0xa9422b46d78156 0x1b9614487e288af 0x25a374c3c311e5 0x3641394097886a))) (q (q (w 0x10d61df860c84e7 0x2362306c28d11c5 0xa443a846eb8a22 0x1bc614788b48ddf) (w 0xaa237bc51111dd 0x105c0d242a985d6 0x7560af81d4834b 0xb6a175c4bf1219)) (q (w 0x105c1fc42db8972 0x19e6287867887f3 0x1ada37fc29510e1 0x2c409c46b78516) (w 0x4e628886ee8163 0xaa2377c51111cd 0xa2c0ea42a9897a 0x7a626181e883ab))))) (q (q (q (q (w 0x138a358c0550d61 0xa9c26f470b878a 0x1bcc08647138992 0x18ec36d80e310d2) (w 0x1b7438a81d48e37 0x9a41d783fc83ab 0x1cb625f857f0bce 0x1bca1fec14507f9)) (q (w 0x53c332865301c2 0x251c3c586ae8ca7 0x170c2db85b88ccb 0xf54233838c8b6f) (w 0x20a424a8724871b 0x6e2357c0cf0986 0x9a20dcc0510296 0x107c3c447258b02))) (q (q (w 0x32c3b6473782fa 0xc94469836a8e7b 0x854107856a8e9f 0x1d6e05c85548ea3) (w 0x118443e80371171 0x90c2394037839a 0x64c36a887f0962 0xa9422b8612839b)) (q (w 0xfc2e944738326 0xbc22fec4330bfa 0x7f40e741c7838e 0x9540e9831683fb) (w 0x51c30641d38592 0x33426942c985be 0x10cc23981f8819b 0xd941b383d685e3)))) (q (q (q (w 0xa8c06f895486cf 0x8be2ba822e87af 0x117203fc07f0115 0x1a94476445d8ad6) (w 0x19b4297824e88e7 0x3e42a0853f0d8a 0x7240e5830089a7 0x1d74367875e8397)) (q (w 0x14be3a0834e8603 0xfba2b5c17d0eb9 0xc7e2128161063e 0x1aba1f7c0cb09a5) (w 0xcb435744d382fa 0x1a74462457582fa 0x134e14984d28c1b 0x173616f85cd06e9))) (q (q (w 0x15d620f83c10ae9 0xc52309c3c90769 0x35c296469d841a 0xb9434e42ef85de) (w 0x4de15d81368a5b 0x42a112c225039d 0xcc4346405980b2 0xb42ce42bb889e)) (q (w 0x102a016c3b3076e 0x34c483468d8332 0x20e1ce80828d3b 0xfce006800f07e5) (w 0xb42352c92301b5 0x1a743fd46cf819e 0xb5c17685650a4a 0xd640ba876a8e83)))))) (q (q (q (q (q (w 0x1d7e475893886b3 0xe6e1cd839f06d1 0x23523b5c66d0fc1 0x1db60c9829d099e) (w 0x16f620c85bd01e5 0xbba3b9c0e30c75 0xb0c12642ef879e 0x229c2a881670a3e)) (q (w 0x9b406c8951030e 0x161c39787090cbe 0x136a0c3c2890466 0x10cc15284570d82) (w 0x109441544578326 0x12d415a44db82be 0x1b060bb88f8856b 0x1cee16f81470e75))) (q (q (w 0x1e06220842308ed 0x1aac1c480310109 0x66a018c1050276 0x21620484070082) (w 0x4ee1de85c112cd 0x5760ae831d0d95 0x236a1c4c6c912cd 0x176c3dc44078932)) (q (w 0x1b2618d87b88d57 0x1e2607e800b01f1 0xcce0c183330d5d 0x150c06187890a4d) (w 0x149e2c785930ce2 0xef436484030a45 0x56616781588807 0x145417084e7110d)))) (q (q (q (w 0x3ae04d80ea8a47 0x219a3bdc14b0ef5 0x251a3c5c2a50866 0x18323c6c8b70452) (w 0x19343ba460d8466 0xf5c1518193037e 0xbd427b84568547 0x10dc38542f5899e)) (q (w 0xc3a326c51708af 0x1f5c2b5470b8a2a 0xb2c38546b78d6e 0x1ff419583488e17) (w 0x1c1e05387068657 0x15da3bac0ab12cd 0x756119857103aa 0x1dd2387c70f0fa5))) (q (q (w 0x1a2c3c047758786 0x11da345c2190f06 0x105422684e71002 0x52c18b44778882) (w 0xb341764795843a 0x8cc16588408f3f 0x29405485248f4f 0x1eae03d81248f53)) (q (w 0x259a259c23d0965 0x1ac61de86b10e92 0x9bc136817705d1 0x130c2d7869d076e) (w 0xca4499871c85d3 0x5840ad849505d2 0x169c2ef894307d6 0x16e42df85870cda))))) (q (q (q (q (w 0xba618d83bd0b86 0x1b823a4c1490b55 0x17403f46e181ca 0xefc387866a80ff) (w 0xefc05583ee8e1f 0x10c419b87ec87df 0x5f41ed81da8f63 0x1c7e165871e8f67)) (q (w 0x1daa385c2190e15 0x124c3c1476b8782 0x1cbc30e824d0f6f 0x110407985e30bbe) (w 0xce402e835a8f7b 0x1f2e1bc859c8f93 0xedc1dc84790669 0x2c60a780b0866b))) (q (q (w 0x1cbc30e87b704a5 0x110407985e30bbe 0x122c307875281e7 0xf6c2208783058e) (w 0x754476414f882a 0x52442141d58466 0x12e4419840e84a7 0x182429482528c1f)) (q (w 0xb3435945298a2a 0x13842918453058a 0x108c25e82e10432 0x187610b874888a7) (w 0x183a252c5f90949 0x161c0be84bd0f2e 0x224a207c40f0bde 0x24b2307c4d9093a)))) (q (q (q (w 0x10543dc45a58b4a 0x8e436047498882 0x1ee617087d88f2f 0x21b23e6c1df0399) (w 0x1aac2fd47d78876 0x1aae20b86090882 0x1f662ed86730e61 0x2412236c20908d9)) (q (w 0x1fbc27d83cb0ada 0x139c25d85710d0a 0x1f8e35483108fc3 0x78615c81e103f9) (w 0xa7421980150e09 0x1fa00ac16d0326 0xe0c3ee407f8742 0xce449041fd8676))) (q (q (w 0x1d6442d42b9899e 0x1f7607287868eb3 0x8f40f286010605 0x1d6614d87588fdf) (w 0x1fde31881490c75 0x13d202cc0e100b1 0x75e166830f03ae 0x9a2128c2510755)) (q (w 0x1df606783bf0efa 0x2342307c5170c1d 0xa4c2ba47fb8986 0xaee25f82ba8aeb) (w 0x1dea177c4bb05dd 0x143c23b477b8536 0xbd613182f488ef 0x19922dbc4c10b6d))))))) (q (q (q (q (q (q (w 0xa442e6466582a2 0x1836146860c8b9b 0x7521b2c3650f61 0xa4c35847b18516) (w 0x1ac625d873c8527 0x6e2247c4c1091d 0x72401b41b9842e 0x11ce14a8472806f)) (q (w 0x95a39dc2910e75 0x10643d942578782 0x576056815c8e7b 0x114a0c3c4c3030d) (w 0x12fc3a04453851e 0xba621382e88e83 0x10bc24e829d0aa9 0x1e0a267c4cf0ba6))) (q (q (w 0x1952287c4e70a1e 0x1aa442a465b8cb6 0x93a354c51104e2 0x6aa3d9c233051a) (w 0x15d432747af8f5e 0x1fe03e807e8aeb 0x130c3e987cb076d 0xaac0fb47cb819e)) (q (w 0x19cc0eb86b283ef 0x1f4c2e785c70b32 0x5dc0be817b0b3a 0x4e428882690796) (w 0x1ff606783bf05c2 0x17442d78147018d 0x1bc43cf83148fff 0x33433b87a90f76)))) (q (q (q (w 0x3362a48599077e 0x13602680a901f5 0x124c13281d70d81 0x16ba054c23b0472) (w 0x9962c28547018e 0xb8413680a904d1 0x137615684dc8153 0x259a2a4c6931131)) (q (w 0xc9419e4677877a 0xd462d283508d27 0x1696028814b0fb5 0x136c2e184950e7d) (w 0xf0c055815f0eea 0x170e1df837489b7 0x125636584950da1 0xc1a0fec1fd0af9))) (q (q (w 0x10b436a457d848a 0xcec3f4442d88be 0x1bc63fc87408d97 0x1cfe3f883670905) (w 0x16d40f388230a75 0x131c218876e83cf 0x13b41e985048e83 0x132e1e284ca8edf)) (q (w 0xf423bac2a109bd 0x155443c894d02d2 0x155624d87de87a3 0xfb60d083ed09b5) (w 0x7ae0f583710891 0x1f9a1b8c0cb0eb1 0x31c23a44498672 0x1d6625d890e88eb))))) (q (q (q (q (w 0x5841ec8411035d 0x210218fc425063e 0x1df2208c2c50472 0x33c07e80270052) (w 0xbc1dc40278986 0x14fc338866d04d2 0x9e06784c3004e 0x8923cfc4c3105d)) (q (w 0x1ea42b442258456 0x22540c988908fb7 0x1a5448947df8866 0x1f4234ac2cd0422) (w 0xc9c18f47d1809e 0x159218fc7d1009e 0x4640934565841a 0x11740f680848fa3))) (q (q (w 0x7160e285f2810b 0x5dc2c385610f5d 0x4f4090808e88bb 0x73a090c08102a2) (w 0x8ec3cb47af857a 0xb6487802c8f2f 0x12223f3c91d02e1 0xcc13d446f88de)) (q (w 0xb0c3344489806a 0xbc62fe82f08587 0x2012334c4931009 0x1f343c546998d32) (w 0x25c1c2835503fe 0x10cc26385d30812 0x146204bc193054a 0x12c44ad81f909fe)))) (q (q (q (w 0xa942198895012e 0x77c0e6851883ff 0x1b4c1aa878b0382 0x10cc44a81f903fe) (w 0x11b20e6c193054a 0x25c1c286a109fe 0x127420385d30812 0xa9421984c7039a)) (q (w 0x17f443740978326 0x736152849d0942 0x7fe13e84b105e1 0x64c15284c709fe) (w 0x7fa178c43303f2 0x7fe0c982a5098e 0x25c0e683c71129 0x6c3b143858866))) (q (q (w 0x3940e08007045e 0xf5c0718103020a 0x12c443783850546 0x1c841c0838b0ba6) (w 0xa94178820908da 0x7fc21988950326 0x7e200dc097039a 0x10cc04b81cd0a32)) (q (w 0x1c1eb83c68207 0x25c21981cd112a 0x140b582a2820b 0x40c34082fd020a) (w 0x129c3bb803f0956 0x7fc00d86d30812 0xa940c98097039a 0x14ea002c433098e)))))) (q (q (q (q (q (w 0x14324401b831e 0x25e2118350800b 0x17042ef861f0e61 0x55c38241038b7e) (w 0x176c47889430142 0x40c4b341058636 0x1104210831b0786 0x5ae334824e8207)) (q (w 0x1e620e6c14706e1 0x1c1412e81570582 0x7e611e82a1096a 0x1ae400380e90f0d) (w 0x12d43b487330b1a 0x1e4a104c23d0542 0x19cc381422f85f6 0x142a178c4410bb6))) (q (q (w 0x112c1a383450c26 0x17ec0d68781125a 0x5d417885590b8e 0x13bc382827d02ae) (w 0x222405d82c10daa 0x245c3f380bf0b1a 0x108c26383f50fba 0x8bc27b8441096a)) (q (w 0x14543208219047a 0x237c0828558835b 0x41614d82190846 0x4140ab87330e55) (w 0x12d40d686350782 0x416320823d045e 0x2843aa82d50ec1 0x9740658147000e)))) (q (q (q (w 0x1ccc35c863b0b1a 0x18d41dd829b0412 0x193c218874109be 0x8bc10c8515020a) (w 0x8f425a8641098e 0x1f9c05d81f8820b 0x193c3f986350fba 0x146415a830d0862)) (q (w 0x41432c823d096a 0x6b637f8646820b 0x195c3248641020a 0xa840d64105800a) (w 0x192432b8641020a 0x1ab43bd4005800a 0x4160d088a90156 0x145c32c861d0e35))) (q (q (w 0x41431a82a71152 0x115c0fcc1a10596 0x41431a8691054e 0x193c1d186310596) (w 0x18ec0a185aa8413 0x6400f80e30226 0x54c2cd863a845f 0x8bc00388c70286)) (q (w 0x54c265422f80e2 0x554048415380e2 0x8bc1058153010e 0x65c318807106c2) (w 0x12740fc86590572 0x115c3a0860f06ca 0x10ac31a8691054e 0x57c104864f1152))))) (q (q (q (q (w 0x68400282cb0c92 0x121c1028284810f 0x24c4b181eb00f6 0x16ba048c1510f42) (w 0xa14290801d0eb2 0x10ac0038963012a 0xf2425d802c812b 0xfd41428665003a)) (q (w 0x145c232401d8856 0x4d41dc84bb0cb2 0x4ac15e801d017e 0x46c04a80790116) (w 0xc9c048822b044a 0x1f2432484c706b6 0x54432780050856 0x7740fa81c6803b))) (q (q (w 0x1eec27386370352 0x1dc1f282c7100a 0x146c2a985370312 0x10c07d80c50a4a) (w 0x170c484863b003a 0x1a1438a85470c42 0x1cbc18c83210cda 0x18c42b885770af2)) (q (w 0xefc082825504a2 0xfd416580870156 0x57c10481a11152 0xd8a00ec0050c92) (w 0x196444184bb121e 0x171c31388971252 0x9442d882a70b46 0xfb418d82cb0c6a)))) (q (q (q (w 0x684454815f077a 0x1924002801d084a 0x32c0a3852e803b 0x109402a8327071e) (w 0x193c44081e30c76 0x10b413a86d505fa 0x12ac15386170c6a 0x224c22f88970776)) (q (w 0x10ac28886590c1e 0x68400e88a90a1a 0x84a00ec649000a 0x18c34182970296) (w 0x144416582470c6a 0x11f43eb402d8976 0x92c34787bf0fbe 0x18c401682a307ae))) (q (q (w 0x131c32788c10bea 0x19640c982470856 0xbd405f82a5112e 0x743208649000a) (w 0x2fc0718978805b 0x18ec3c6896280ef 0x1dc31a82970d52 0x127444a81ff0776)) (w 0xbd4016833f0bfa 0x19640c9842b0596 0x7432082a5112e 0xec0050c92)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(2,16108019766),(9,4685936895723972198441),(10,1040432131384615045),(12,7969880750134456926341),(13,9408884439712303276201),(14,15502590005),(18,1384552),(19,26598655680018799678136327),(24,4401753353801517753997984768589961),(27,596757225156414554534074245289),(30,609136019573626447386241253544),(35,2596428236361126722891753747578928),(38,84628054252205135909535749),(44,55616491376532992417734791),(45,11342250036),(49,1245273),(63,7564070381717619351687),(65,62569327548896197049720968),(66,22473241778461680056819911971923418382492984885292),(70,7674638250120938897544),(71,72845455265533977341075596),(75,38689795678261537069670425),(76,15384809751750262292499),(79,111225898279994892218916912),(84,517282373127521789269068900950411174920196),(87,1918569481602930360324),(88,122056462246035),(91,74356280539203979342659716),(96,84628054252200188509888531),(97,93696104730989123407650835),(99,983009019246844143406284005401),(102,1072094761787441530564994400281),(109,16321605477540953281576964),(117,711652314142908550),(119,6752323539139998195737),(121,38689795655732542474321940),(129,4722875429763739230228),(144,596754201993243226928542113937),(145,1603338648525807652),(150,6936804533563305492628),(155,57430950143215849929097358),(156,572008835628589081),(157,28790300692),(162,56629613707268),(167,7707632596193646522087905939521574),(172,11363446580124630491177),(174,26599061508387322984734725),(181,940927521867852239988295376916),(183,101167217877125),(184,73751264213560905136504964),(188,31131795439656287464644612),(194,7261830582517546880682897036345350),(195,130869983388328061934354472),(202,427859008238436356),(209,71947061712460428870148114678645407785),(210,886464203845966312508213239845),(214,12080521257),(220,316939248712737361476802756625),(226,504464188006580283),(227,38083487868852574695555102),(229,105015575683230),(230,34155401301308766777712648),(232,160630392782129300399554667772895555665940),(233,792374717153372415970748137492),(234,3800299525951826862121),(235,114859759356124772384047149),(236,93091309770781282659614765),(237,267426484172766186153988898852),(240,12819341489),(241,9445818464106941382829),(242,9002839869819446468756),(243,104913169854143094721560232239301966115211044481496405427163897990),(244,465557787601704162290087131786296040767492),(247,1030001779834434135164597862407),(251,1099005317168406697),(253,1035927981732978822),(254,347129557624270270461819475171292065611910),(257,53199193175658590463164552),(259,572009383371063340),(269,316946806196354540473571155985),(296,26598877058962633867427860),(297,96718788214907169595973649),(299,31434764849904481139367944),(300,846777897163456660),(304,9076653869361651949718),(306,770025303681482352449057710105),(308,11437260579666835849238),(312,25636626463),(313,3837386686475878719495),(317,855785096552431766),(321,846777897163497605),(329,328793012119478292),(340,4722938500502037946423),(346,140751985369269),(347,126035017979635242799349786),(349,1612350795985772623),(351,1966209),(353,1387141124581662745),(356,4722636729087414231065),(360,1396185707164639254),(365,115457138711704185627983916),(372,103065095572736691191341097),(373,123625283092461392255664132),(374,222105577119788),(375,4722938488404591435807),(376,15385161080355456253988),(379,140200551743647),(380,115759001155155279460483110),(384,31132533331942181785878536),(385,628947897897719350262158770324),(387,855784546461016217),(390,140753059111093),(399,3969979144990277096591085411624391003697651717),(402,8560262141533687447684),(405,59489605733910268203474826212166672452),(409,31435871735607099935367175),(410,2256089380718688135078785721247357197245874885661204750358),(428,487320242805908981106987997876333402972258),(433,3342414),(435,14966956190),(437,8560262138234951237764),(438,9445818464106941358256),(441,111225898279994892218916935),(442,10330573028832963665940),(445,26599061508388422496362503),(447,70126184012810432111771782),(451,576522878468923433),(452,169880452669460),(454,77077544328550300773507217),(459,44535456006160),(460,61578087612432),(461,132505782591689),(472,886400735277397600364078088215),(488,5172618633493229726305014846398623),(503,28411970622463349090410521),(505,1603340847951192069),(508,196819964190793),(509,108203399286036679835312166),(510,886400735277397600360252719108),(512,108203546823956623799140390),(513,486445941273641033),(514,65288783476248604302254213),(517,1071984270166769830),(518,572005536489873463),(519,316951037510577715916812247081),(520,316948315656397990242845720598),(535,9076883578782177681577),(538,35666779918736591046230036),(547,89766579425510451889864712),(548,70126220906302428157190279),(553,572019278774386729),(555,1153054009248383129),(558,8782575543664582236356120462827556),(561,9445881516149314142367),(565,292182262274989860959184650248),(567,5192925804921125558684031422693550),(569,38687913894178391631200297),(570,5679292585512029838081203317760025),(571,572019281995726896),(572,111225898279992692591681584),(577,9445818464106941382860),(578,2582796402137187426324),(580,855785096552194183),(583,4685936896273862271017),(584,72845455265533977341075592),(586,31435318243212895967281172),(587,1945622117152997426),(591,9408947497256798191800),(593,1153061708313116862),(594,69826572509254),(599,828761848916770969),(601,77078245471472032650027189),(603,1603340847884345380),(615,596757225156378516391005069460),(617,31435871735614796516892697),(620,1153055661200564440),(621,328793562680729625),(622,9445840985402539155609),(624,38387748713333109763326000),(625,140753059381432),(629,70126184012810428085223493),(641,351309911415963692),(643,103366375415972),(644,104465887043734),(647,208915733028924),(654,62870636662092569238446216),(655,216057927548972),(656,218254266122244),(657,4685981934469226356784),(658,222652312633348),(659,556755289949528425393708947049405487431686),(660,34154847908002001754251281),(661,1878071421545840700),(662,96718788507641145777791008),(664,97021019899522999416127536),(665,9445818464106941120684),(666,3252489),(668,1603338648525545477),(670,11843088949288445984790),(673,3449113),(675,3514649),(676,3800425636088114233364),(677,3219739),(679,3318049),(682,1130504673687797908),(685,3449129),(686,316951037953344632224653967430),(688,3547433),(689,3219534),(690,1783457341564616745),(691,3285070),(692,222105241501740),(693,1612345296346865705),(694,3317838),(697,8892159402078050238597),(698,900776554014253081),(701,846771848440086673),(702,855784545185898643),(704,3137847),(707,3547447),(708,1878068122742439986),(709,2596366325454892106728400761307156),(710,103366375415941),(716,3547457),(718,459410047777693702),(722,2109588493153420497723258063470609),(723,3481929),(724,3514697),(726,56629748072470),(727,3244110),(728,126034353923870186818412585),(729,824254400864444569),(730,73751264213560905136504969),(731,844306542664283893086447656998),(733,3416405),(734,38689795678274181923151908),(738,1396146674501828639),(740,3449175),(742,3468384232863254650900),(744,69275608530974),(746,7748672788910392995490670999699503),(747,130870573850775455344812054),(749,3416421),(750,3449189),(751,3481957),(754,31435871735616446790942728),(756,3449191),(757,3481959),(758,1265576372785586198),(761,504464188006580270),(762,8523301086746065051783),(763,1441221703706804256),(764,197370860937319),(767,3481969),(768,9408668240540568223894),(771,1860053724232958002),(772,202317723410449),(773,490935244229582894),(774,2287666511357753368596),(775,140203907670232),(776,27179868191),(779,9445881521099197178046),(780,2596366325454892106728400761290760),(785,38387564223371075929227312),(786,229254080528404),(789,267426484172910318936398544964),(790,572022029768245279),(793,69825364205614),(799,100066832883737),(802,1040432131384615062),(805,15436529783),(806,1148550409621012633),(809,110512261292185),(813,1603407915744927785),(814,1396146674501730323),(815,1396149973103861779),(816,1720445434923302974),(817,1720445434922983455),(819,1720444884228038750),(821,1387141674270367769),(822,3383639),(823,2693539917525527445535),(824,3383607),(825,3416445),(826,1071984270166614182),(827,22817611796),(828,1720444884228038718),(829,14093884496544566927422),(830,572019281995743280),(831,124826313813702165414731798),(833,12080840725),(834,3383679),(835,3137917),(836,1603338097092108329),(837,4722915984153973850153),(838,8781695141206178586759),(840,14563213336),(841,574473699432943061508901879940),(842,4722915952813530226720),(843,12618140464847473852438),(844,1391682661789827125),(845,2941271),(846,218256749289476),(847,9408668240539762811030),(849,9408668240540568117398),(850,402911603534284994484342253012511168307206),(851,210015244501047),(852,571990141783236633),(853,508963387641200657),(855,257522661258156413617080418329),(856,4722938507098436395033),(857,42884846174252),(858,93695551328666361425813529),(859,3800358076045517561897),(860,1098981675520925843),(861,1108019662241996953),(862,1441214007326736429),(863,96718788444592950621839392),(864,17531453724441157293981700),(865,105015844151461),(866,3416373),(867,10367340416192292995092),(868,1603340847951962185),(869,4990047236500344279656215182901382),(870,1540279455971729415),(871,1396185707164639257),(872,3837364168478144364564),(873,8781695141206178586793),(874,140200551833772),(875,1992487067235100303366),(876,1153056760107802793),(877,10805780510),(878,3383655),(879,2941285),(880,9408663735840825090183),(881,12416393256),(882,38690311970909073585864726),(883,100615582834820),(884,229253073772569),(885,572013781216305200),(886,2596366324850281586939699478577172),(887,572019281995685941),(888,6287802011822758561752412338667524),(889,10268876934),(890,1108013066178961561),(891,38387564200829985162199088),(892,1724943534777892934),(893,3449161),(894,42882161491972),(895,7583735849),(896,11363464596172743024676),(898,100617461989524),(899,218256615055366),(900,11437512784544503603238),(901,11806425148020624891945),(902,9408668240540769550486),(903,315284962956189721),(904,3514711),(905,1099005866924236953),(906,3481897),(907,89464347826480609927438374),(908,846777897162416149),(909,7969898764534979698718),(910,1540282755513368631),(911,38687913876163993121620000),(913,38690127719644967364657184),(914,14130485214428430385174),(915,316931390473544437752188370966),(916,208915397484589),(918,8437739917780722073228839328604198),(919,3547445),(921,12685058222),(922,9408965512754617630815),(923,31133086810830535479599126),(924,2531609),(925,38688873102349476336705544),(926,32644797411105990808772644),(927,5192928282312693481398186760863889),(928,1099005316161798297),(929,1148518522441425049),(930,7969822186296669437982),(931,1157559807160803478),(932,195720653889604),(933,2433305),(934,572018182484082732),(935,70126184012810429091872900),(936,224857711657009),(937,21270041536699583187071434083579330598),(938,2596366325454744496747014065930260),(939,1396146674501730335),(940,14094852773763925868623),(941,9002839869819178000537),(942,196819494182950),(943,3991994021096221501340136647628229336797069316),(944,104465887043719),(946,4990042272347147856988088550359193),(947,7969822186296535220257),(948,8523224525002509770911),(949,1860043275852242969),(950,1040435979809628329),(951,9445881518898898518175),(952,14020102023849355681837),(953,100615582834718),(954,9076897090132023632053),(956,905316444572688532),(958,35665894502055846904905753),(959,576530577197817887),(960,13577380161132322750505),(961,1711438235333173308),(962,1022418282630906004),(963,8523224525002509566087),(964,84628054252200188107210757),(967,9076626847213997645974),(968,13208400242012188368934),(969,8523251547150365376687),(970,96718788444592950621708305),(971,2029371555881054167044),(973,6494006103054195196039),(974,69824894197782),(975,1860035029313708054),(976,7674750854956036792453),(977,14093889002893308969022),(978,8560262138234951344264),(979,316948315656384478894073577494),(980,222652782518278),(981,6936754982421592703121),(982,13134568226418313043973),(983,138001394286764),(984,463903750659416105),(985,11363464595622852763668),(986,77077544396104293640642719),(987,1711438234728759347),(988,14093889002893577404471),(990,38689795655732542675787812),(991,108312969494662),(992,11806492700365767835679),(993,89464347826474012186419205),(994,89464347826477860678475781),(995,96718788187881174187900959),(997,103366921109198184504303622),(999,31132422651478839509983240),(1000,720663361487003788),(1001,1540279455770402841),(1002,38688873133870825034907665),(1004,15385161077606677250108),(1005,2140029502324100734982),(1008,1391682662125387820),(1009,14130782455302707413024),(1010,8560262140434175893637),(1011,604170356437490934878584225924),(1013,8560262142083443769477),(1014,8560262142083645120710),(1015,74357940746170613403664532),(1018,1148552061573071049),(1019,10604380193),(1021,1540282755513245715),(1022,6287861450776890408645844684578841),(1023,693284506668408548419248136217),(1026,1711438235333132341),(1029,65289410679069454651039877),(1032,15975623494759893843988),(1033,609131788111892360949530787975),(1034,7969822189595405721735),(1035,7969822190145161560199),(1036,7674638263316085088392),(1038,1153055661200564408),(1039,824256600089026713),(1040,52896666541324006669254792),(1042,1540287703718494230),(1043,1153049061378949272),(1046,463919145030025236),(1048,1035925232349929606),(1050,42882631376902),(1052,9445881521099398504670),(1053,846776247694598292),(1054,302093036513143503850637246484),(1055,1153055660529352905),(1056,2596440601857249229557540770283542),(1058,169328482099225),(1059,316946806270231605805400588356),(1060,1148555909662572775),(1062,1387141674270367764),(1063,1638489),(1064,15385134061506068406325),(1065,11363464596172743024660),(1067,1860043276858998806),(1068,1400686562241167410),(1069,11806425146921113165856),(1073,4949442794143290520425526237249684),(1077,126035018231857712250265621),(1082,7969822186296669437985),(1083,9002857885317668872340),(1084,1148517422460141727),(1085,9408924944619749499025),(1088,9408924972660920205478),(1089,224853684822022),(1090,124825059259447175511728153),(1092,73751264213560905472090245),(1093,93998705350461134758936617),(1097,140203907670242),(1099,140203907670200),(1100,1540287703315718166),(1102,9408965504507206557855),(1103,87421443301508),(1104,247726568351375364),(1105,84628054252199638351396872),(1117,9076622342514455814294),(1118,1540295950055186454),(1122,1396149973036736537),(1131,42884510425094),(1138,508949642739064878),(1142,11363464596172608782377),(1144,229254080569364),(1146,10920940896786646900744),(1149,96718788444594050402025513),(1150,224851805790212),(1152,12617969293422789468167),(1154,222109872152620),(1159,115465033922674082729099343),(1161,208915800211501),(1164,1387139475112828948),(1165,208915800096827),(1167,40136939708434),(1169,89464347826477860678443013),(1170,9408663735840623763606),(1172,99135754527523827859398663),(1173,1860051523867205687),(1174,111225898279994892218925097),(1180,59488916131983744046680402108340305943),(1182,1603338648861311012),(1185,1603343596730744868),(1187,105015642783903),(1190,12147925126),(1191,140202699489439),(1192,1387139475112869933),(1198,55616823422433217687486599),(1199,351320907739971590),(1201,100615985488004),(1202,224851805773830),(1203,186922882899988),(1204,945824880326280696912056664111),(1205,6789090952340601815061),(1208,779192561973387322),(1209,463919145030041622),(1210,69824894197785),(1212,86869942140950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752312,get4 s2752312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4c43b809b016d 0x1db411e847f03c2 0x17241da402d8c8a 0x9c41e783270c52) (w 0xcc003809b099e 0x2fc31d802d0382 0x64c00a864512c6 0x131c25a84df0776)) (q (w 0xc3415088970cb2 0x23431840158856 0xe420587d508fa 0x18d417381990066) (w 0x40431d8007016e 0x5c44b180a10136 0x137c1dd850d047a 0x225c32c84c7096a))) (q (q (w 0x1904215830d0542 0x192400e8647002a 0x1da44bc402d800a 0x2fc016858d0e66) (w 0x12d426f83bb047a 0x10ac44b8659098e 0x192400e86470542 0x1e1c4a6402d800a)) (q (w 0xa8425a84c70fde 0x2dc3464033847a 0x8f40b8809b000e 0x7843c987328073) (w 0xb423f80390b1a 0x8f418680150066 0x7432384b50542 0x1421584c70c92)))) (q (q (q (w 0x117c2558616800b 0x14442ea40159126 0x7bc48788d6803b 0x12542d885c70c4e) (w 0x57c18d8425077a 0x6dc1b6402d8976 0x57c24a40338816 0x1dd201cc31b084a)) (q (w 0x240407d4077896a 0x15e433685470f96 0x33c055866b0ae2 0x20d2043c2cb0512) (w 0x95c1c8808b865e 0x1562208055012e 0x15a2046c2190f01 0x1cbc22e892b02b2))) (q (q (w 0x8cc09185e30bb2 0x40a048c15f084a 0x25605585150596 0x142a04bc4b503ed) (w 0x131c23383d51092 0x2de3da83d08137 0x1492081c2d70821 0x254417680d90022)) (q (w 0x9bc32e824d049e 0x8cc2c3872f0e12 0x61a008c4c30512 0x125c2c88627003a) (w 0xa24261823310a2 0x7617084e70596 0xf841ef86990e01 0xa2428884e7003a))))) (q (q (q (q (w 0x6841fa80250596 0xabc44b8659000a 0x2c4003401d8cae 0xdc21785730706) (w 0x2e43ad895d031e 0x1aec15784330db6 0x1dfc31d84c7096a 0x7432380970776)) (q (w 0xabc44b86590a22 0x7600286350cae 0x35c16f81431081 0x194c379863b0ef2) (w 0x17d411982890596 0x193c34880970c8e 0x130c31a82af0842 0x740128515000a))) (q (q (w 0x161c33681e8803b 0x2ba012c6210c2a 0x19dc36684f30f5a 0x16ec2ed85c90cbe) (w 0x18bc31386290b0e 0x13943454037884a 0x145425185050896 0x138422a84528163)) (q (w 0x108c10c84bd05c2 0x9b43cb826881b3 0x141708658820b 0x4ae25a84dc8237) (w 0x183c09581ad0cad 0x195a09ac641098e 0x56632081538dfe 0x171c49188a1076d)))) (q (q (q (w 0x2c43ec83c90ab2 0x259c05c812d0582 0xc6c22082e90db6 0x109c0ac8647055a) (w 0x5432b82190a2a 0x4d41dd86910986 0x190414782d5098e 0x18d408d800505be)) (q (w 0x79c3c240b1803a 0x1b2c19d87330962 0x18c405c8059025a 0xc6c220821b0db6) (w 0x98c263863b0c82 0x145c32b850d000a 0x191a02cc63b0136 0x135c268805902b2))) (q (q (w 0xeec1e2869109aa 0x145c00282df05aa 0x7431a811b0162 0x1904147838680b3) (w 0x145c32b850d000a 0x1c12087e68137 0x12c411f81fc826b 0x16d40ba816f095a)) (q (w 0x205c08981b1026a 0x182430280b90ac2 0x190432b821900a6 0x205409a41598c9e) (w 0x5643188171880a 0x1d0420986db02b3 0x191c25a82ad0dea 0x2c428b80590136)))))) (q (q (q (q (q (w 0x190414782df0c76 0x1426382d50236 0x1a02cc635003a 0x2e40b786b9102e) (w 0x18c41ca80470582 0x8640ac82f702e2 0x191c28a84230882 0x193c32086570dfe)) (q (w 0x4d405c8816808f 0x18ec2948631080a 0x1414784c7008e 0x191c25a87410c9e) (w 0x190430786570dfe 0x14a40aa8630808f 0x1d0432780470db6 0xa3c37f8647096a))) (q (q (w 0x19043078657000a 0x19043078152808f 0x11e02382ad0c8e 0x1411988ed0c81) (w 0x224c1ec80908137 0x197c292870b0cae 0x15c436286710b22 0x8cc0ae837b0136)) (q (w 0x142618641051e 0x110418d87d88123 0x145447d85910137 0xab444b8657084e) (w 0x190414780910c8e 0x13c3604091800a 0x156c32f826b0366 0x130c2c785930ce2)))) (q (q (q (w 0x534279821a8163 0x1b042b4831d0a9e 0x197c2e2826b02ee 0xb1416684c3051e) (w 0x18440a6411b8a2a 0x1b042b487fb0a9e 0x6ac027805302ee 0x161438a87110366)) (q (w 0x2c418a811b0b06 0x145416682c5084e 0x55c118828f0432 0x225c12c883b0cae) (w 0xb2c32382ad0172 0xeec34880910582 0x190402c8635008e 0x114a023c005003a))) (q (q (w 0xeec348803712d2 0x131c16586470256 0x190414780590c6a 0x139c00284bd003a) (w 0x11c428c86590a22 0xa3c10c8523008e 0x1964002801d0c82 0xc7c0574053808e)) (q (w 0x1bec32f89670d9a 0x15842dd85db0b92 0x18bc31386290b0e 0x118420685f30f72) (w 0x2e4096873303da 0xb432386db055a 0xeec348877f084a 0x16431a84c707ea))))) (q (q (q (q (w 0x1400e8641051e 0x11c32c851109ce 0x68a016c0530cae 0x11ca048c233051e) (w 0x13ec1be85f3041a 0x8cc048862f0d4e 0xfd401686f50c8e 0x190402c8635098e)) (q (w 0x139c00284bd003a 0x10ac02386590a22 0x212016c0530cae 0x1ee2042c3f50896) (w 0x10342588085006e 0x2e41dd86911076 0xb3416286470dea 0x10ac01682c10596))) (q (q (w 0x139c28880530cae 0x16431a8263098e 0x1400e8641051e 0xe3200ec0470cb2) (w 0x20ec323402d866e 0x78c17b8366806f 0xbfc09e40478906 0x1ccc3d540538102)) (q (w 0x464029805990f2 0x227402c4085816a 0x21e202cc4ed023a 0x246029812500f6) (w 0x1fe3f2807f000d 0xb4042805906d2 0x1f42016c6590862 0x146441f405980fa)))) (q (q (q (w 0x1fb2058c647096a 0x134054411b8862 0x163c30a853f0b0e 0x130c3e9879f0b9e) (w 0x49a054c3bf019e 0xdbc0a88119016a 0x1fac1ab811b000e 0xe8c22480a9064e)) (q (w 0x1dfc0dc863b0c62 0x2c432082e1077e 0x20fc28680970cb2 0x12d421884df050e) (w 0x7432380cf098e 0x253402c40b1800a 0x1cec31d87ed02a2 0xd7c22480070086))) (q (q (w 0x20fc28680050fd6 0x195c10c801d077e 0x25c32084b50862 0x253402e836a80b3) (w 0x253c0a8802d017a 0xcd208dc4f70862 0x19b42ad85ff0b3e 0x163c2c985950a4e)) (q (w 0x1c9c18a8027034e 0x33c26181470e76 0xe8408d41258432 0x18ec318805980b2) (w 0x183c00e81470296 0x4bc27b85d08237 0x49616f8124824f 0x41202cc60f00b1))))))) (q (q (q (q (q (q (w 0x14fc2c386bd009a 0x1f4c3cf85cf0b1e 0x6e43188059064e 0x25c32084c30a1a) (w 0x33c1df860f0cae 0x10c426f8287000a 0x12d441f801d098e 0x1f43e8807e80b3)) (q (w 0xce44a6802d129e 0x50c0a5811b0c62 0x13dc28685cf019a 0x7414380970c82) (w 0x137c41f805905ae 0x1426384b50862 0x1f4c1bc8126805b 0x49431d802d076e))) (q (q (w 0x183c3208657077e 0xfd426180cf0162 0xcfc04b801d000a 0x137c143883f0a1a) (w 0x191c26384b50862 0xc6c28a8054805b 0x1d2c3e240558526 0x11e43ff404d809a)) (q (w 0x151c30280d9117a 0x155c2af85610cda 0xefc10c80cf0986 0x9448d40598a2a) (w 0x1f2a012c7970d82 0x29407d853f0cda 0x23d40d8817b004a 0x9606783bf009a)))) (q (q (q (w 0x168c1c883730691 0x15400e407f8bf6 0x25c3208427000a 0xb432786570c8e) (w 0x2a4206808a80ab 0x193c32083c10526 0x7401682630c7e 0x145c32c850d012e)) (q (w 0x191c25a805509b2 0x324451402d800a 0x22e2c087b880ab 0x3342e786050669) (w 0x259407a859f0206 0x86406784c30522 0x45c04c4097808a 0x14842a685c70476))) (q (q (w 0x33c2d785670f96 0x23449683771236 0x171c2e586730bfe 0x9402280970f96) (w 0x8640928059009a 0x33c14884410846 0x18c41d1873e804b 0x12ac16a85010372)) (q (w 0x145c449845f002a 0x33c2188291098e 0x1ff2026c005003a 0x1ee4154862f0b0e) (w 0x66a02cc4e70522 0x1674103802303da 0x19cc2c781c503ae 0x5d4134857f0ce2))))) (q (q (q (q (w 0x98c1fa844b0816 0xc9c1e582e109ce 0x1642eb862e811b 0x4e4054808d0f72) (w 0x13432c84e705c2 0xfd432080250cae 0x10c419f802d0776 0x1414880cf0986)) (q (w 0x158c2f84025803a 0x14641e584710852 0x1672026c4f70272 0x161c3cf8269005e) (w 0x16606786210c2a 0x51c01385270629 0x1acc2e88363041e 0xa4402c89131236))) (q (q (w 0x9e22080cf0986 0x9c1e680b70c75 0xcfc32383f50792 0xf4431d40278cae) (w 0x28419c85cd0036 0x1ae4141825d000e 0x1e0c13682c10462 0x22142e786150b0e)) (q (w 0x130c3238027076e 0x9e32b8291019e 0xde401480550ba1 0x1c441db87d30f96) (w 0x124c13685850a8e 0xcfc14883f5004e 0x18c2013c0cf0986 0x8842cc82c10f2a)))) (q (q (q (w 0x25340e085cf04ba 0xce41aa83c90e3a 0x1ed42348675064e 0x18ec1e8818f0036) (w 0x225c32b802705be 0xaac36c804d0cb2 0x10c401281a100b6 0xfd41e38291067e)) (q (w 0x740768005098e 0xb41dd8647096a 0x250c16087188037 0xc6c2ed809b11e2) (w 0x5432c40258842 0x9e00282d505c2 0x102c1e38353008d 0x173c2c3826902ea))) (q (q (w 0x12ac41c83c9076e 0x1964449845f002a 0xeec07680270a22 0x33c261842b0a1a) (w 0xa1c0168005003a 0x143432384b5103a 0x6e00d82bf0036 0x21a014c4db0c85)) (q (w 0x7400283f5077e 0x11e19f802d8036 0x136273808b05a1 0xa3407c87390f65) (w 0x7404a801a80ab 0x76427a402d805a 0x16143674059859e 0x1400e80ab0276)))))) (q (q (q (q (q (w 0x11c32786590036 0x10ac2198028810f 0xb4002801b051a 0x253c0e54029803a) (w 0x98c0db80330a66 0xc9c440845f112e 0x23142c28711076a 0xf2400d801505aa)) (q (w 0x145c44984ab1072 0x741e08005019e 0x225c15880870052 0x6c12380ed04c6) (w 0x195c00e8087000a 0x2ac3064015805a 0x194428b82cb004e 0x11c0168087002a))) (q (q (w 0x16002801d0036 0x143a00ac2ab0c8d 0x76333801b8d0e 0x1b143ec83a9049d) (w 0x9e22086730f6e 0xa617085110f4d 0xb60c081830fb5 0x191a019c0b90c8d)) (q (w 0x47c09f40478a12 0x90432340878282 0x23615388128117 0x7c40e98503049d) (w 0x118a04ac311062e 0x163432340978a2e 0x26e17e876e8133 0x191a052c2d30c8d)))) (q (q (q (w 0xab432340a982d2 0x2de12d86468163 0x191a05cc25f0c8d 0x97432340c984c2) (w 0x3661508646819b 0x191a07ac2590c8d 0x2f432340fb8506 0x2d605a8646817b)) (q (w 0x191a059c0b30c8d 0x12d432340bb8176 0x45e0b68646820b 0x191a08dc29d0c8d) (w 0x8f4323411f853e 0x49e11f8646824b 0x191a096c24702e5 0x1ccc32341358a0e))) (q (q (w 0x4f638286468273 0x191a09fc30d0c8d 0x1d0c32341418dea 0x54e0f28646829b) (w 0x191a0acc70d0c8d 0x16d4323415d8f1e 0x5b63b0864682d3 0x191a0b7c80b0c8d)) (q (w 0x218c32340ef81de 0x5ce444864682e3 0x191a0bbc87b0c8d 0x22ec323417b880a) (w 0x6264928646830f 0x1a0a0c7c3030c8d 0x25343234193848e 0x66643c8646832f))))) (q (q (q (q (w 0x191a0cdc4af0c8d 0xad432341a38d72 0x6a62598646834f 0x191a0d5c6e10c8d) (w 0x155432341ad8fde 0x1de03b86468367 0x191a095c12b0c8d 0x2443234085810a)) (q (w 0x9601286468123 0x6de09c857b0331 0x4e20e2c48b07f5 0x5aa029c09100a6) (w 0x1c7a048c6c50ce6 0x8cc144872307ce 0x5ae16584e705c2 0x72e24c84a90171))) (q (q (w 0x103a0ecc6c701f1 0x776170844d0a26 0x4aa00dc01b0cf1 0x22c06641e38a2e) (w 0x156067805483cb 0x1cbc3f086210ee1 0xb9c3f141e789ce 0x132403b41e984e2)) (q (w 0x85416286b280ef 0x188c00e82bb041e 0x19ea00ec4410bf2 0x113436e8685038a) (w 0x9e1658026838b 0x18920f5c4170d91 0xca448f85af0e0e 0x35406885c90766)))) (q (q (q (w 0xf3c3ce86270c52 0x20120f6c3bd04e2 0x19cc428870107c6 0xb2c28884e70d8a) (w 0xb4434e85ae83e3 0x103405681f10afe 0xe2442941f1877a 0x7c61de82cb03e2)) (q (w 0x3aa0e2c1c50aad 0x5b4023800701ce 0x76605581d881d7 0x1902017c02f0699) (w 0x22c05c41c38386 0x2cc0f241f58166 0x5dc40c819883cb 0x124c29541778922))) (q (q (w 0x66618888410b22 0x7de24d84ad0199 0x1aca02fc05f0c81 0x6fc32041f98662) (w 0x9f40c58138837f 0x15ea0fec11b024a 0x45c09e40a5814a 0x4140d641ff8176)) (q (w 0x37c05984cd023e 0x18d40d581ff000e 0x5360a6863a8357 0x1d9413e82030079) (w 0x1e405280650daa 0x37c31880070066 0x47c266812501ca 0x18d40d5814d0292)))))))) (q (q (q (q (q (q (q (w 0xcc085403d8286 0x61c0c4819d006a 0x18d408f81ab007a 0x11a01ac4cd0286) (w 0xd40a3863b05fa 0x2240828168807b 0x9dc418819d0102 0x1e405e80e9024a)) (q (w 0x36413e406592c6 0xbf4266812500ca 0x46c0fe80fa80cb 0x18ec4b182fd00ca) (w 0x51c01e84cd0c62 0xd60a180350296 0xf631d81470c69 0x196201ac0050069))) (q (q (w 0x1961dd80350f3a 0x18f40ab85ad0c71 0x194002813d078a 0x5ec07180bf0202) (w 0x39406f80070fee 0x19608f814301c6 0x20608284c9031d 0xd408f80650066)) (q (w 0x2260a5863480cb 0x1c09a86c30f35 0x2f405a813900f6 0xa040ae894705e6) (w 0x49426480470102 0x18c401e80350286 0x9f201ac0650112 0x251c09c80171042)))) (q (q (q (w 0x54c06680b900f2 0x65c00381050992 0xd407480e7024a 0x50c01e80890c62) (w 0x2d4094401780ca 0x36400b40358232 0x19621d8640802f 0x18c203cc4cd0135)) (q (w 0x105415d40818112 0x26e20b84028113 0x232026c5110099 0xa3c0ee408d8992) (w 0x3ee145848e814b 0x1df2080c29b0371 0xef42a4411f8986 0xa614480288253))) (q (q (w 0x5aa0a4c51103d1 0xb2c048414d8a22 0xc608480308123 0x6da029c15100a5) (w 0x14443f0410982a2 0x54c3d781f682d3 0x138a0b5c4ad0936 0x13c4435417b8dc6)) (q (w 0x16c1ed84bf03d6 0x17ac2d381a50c82 0x176c49e81290b96 0x105c1de88990b8e) (w 0x10e4320405b8636 0x61e11386408253 0x19020c4c2290c81 0x10f432040a98152))))) (q (q (q (q (w 0x65e1528640831f 0x19020d2c22d0c81 0x88432041ab8446 0x1be0378640836f) (w 0x1902039c0730c81 0x1a4320407580ea 0x45e08b864080d3 0x190208dc11b0c81)) (q (w 0x634320418b8316 0x1b60368640831b 0x19020dac1b50c81 0x5432041918322) (w 0x6e60de8640802b 0x19020ddc1bb0c81 0x6840ce41bd8382 0x6860d0843e833b))) (q (q (w 0xf6c3ae86df0245 0x7761e2836a8383 0x78a0f4c2cb0f61 0x7bc36b41e3898a) (w 0xef40f685b1092a 0x12e40af831b00b6 0x7ae14a82cb03aa 0x73a0f6c4c5093d)) (q (w 0xe20f7c1890356 0xbc0d74039852a 0xbe2d185590092 0xd7a024c2cb1099) (w 0x9b2032c07500ca 0x15a20d7c2e1097a 0x71e0e381f78c22 0x1104339891b0d65)))) (q (q (q (w 0x1cb432e86f083fb 0x2e411881fd0afe 0x5840ad8451089e 0xa3c0ed875302ae) (w 0x11041ed84bf02fa 0xe3c1ac41618432 0x1ac13e81db8bce 0x1b5417885bd0f7e)) (q (w 0x55c06f80070582 0x6b4046803702a6 0x5843248125027a 0x195c209818f0882) (w 0x4140f181410a1a 0xeec09580b10066 0xf6c03184bf098a 0x13aa01bc0050caa))) (q (q (w 0x177432487490322 0x53c310861b0022 0x6fc0e181750416 0xe9c079815702ca) (w 0x1bfc3718075031e 0x1432a83bb0a2a 0x1ec4324408d8596 0x195c32682a70dc6)) (q (w 0x195401b82cb011a 0x1d5a01bc063000a 0x2360be82df1116 0x5ea01bc037109d) (w 0x3ce20983bb0a1a 0x18c20a7c18f0281 0x1b6c0aa82e704a6 0x72a0aac0370cb2)))))) (q (q (q (q (q (w 0x1c0a780bb022e 0x125c06e80e10466 0x1b8c1dd86630c76 0x195425c862f09ce) (w 0x53e01b8659000a 0x161c31786630e8a 0x1964371864f0776 0x5340194161806e)) (q (w 0x196408781110286 0xeec20c86e3006e 0x1a0a6c0050caa 0x194160803f03ca) (w 0x45c2cc8065861e 0x6fc0a7820b0902 0x9a40828175037a 0x5840a680bf05a2))) (q (q (w 0xf6c01b865905c2 0x3cc37184170c9e 0xeec209841902f6 0x1432a84150cae) (w 0x52400f876681e7 0x394373863b06fe 0x1401b865901c6 0x5361dd80770596)) (q (w 0x43c14081910de5 0x1c4c2508165829a 0x1b8c07986490992 0xeec20b84190c9e) (w 0x3ce20980050caa 0x11041a08343108d 0x63c32783db094a 0x11c4226851902f6)))) (q (q (q (w 0x144400286550776 0x6f20f1c0370cb2 0x213a0f2c1750416 0xcc08741fd867e) (w 0x45c03241ff8776 0x6f40df820b0902 0x53c134859902ea 0x193c27181ff017e)) (q (w 0xf6c0b086e305c2 0x1c4c32480050caa 0xdc32c85110776 0x78c32b812903fa) (w 0x28441e406581e6 0x8cc16880bf021e 0xf6c0b080650596 0x12e41dd87130c92))) (q (q (w 0x139c28880050caa 0x4a437180370cb2 0x7f407981e30cae 0x5840f2826a80cb) (w 0x12e417082330dd6 0x1b8c01b86590a22 0x3cc0f186570252 0x1941ed810503fa)) (q (w 0x19220a7c0050caa 0x1264250814f02ca 0x4a40fe864f00ca 0xeec37181e30cae) (w 0x1040ce406581e6 0x43c14082010f4a 0x194002814d0e8e 0x128415384e30992))))) (q (q (q (q (w 0x53642783bb0e26 0x3cc00281eb0ca9 0x3ce01b80650cb2 0x3cc32b84370c9d) (w 0x3ce032814d0dfe 0x14640a6c437109d 0x1324079812b00ee 0x552079c0370776)) (q (w 0x43c08980bf0a7a 0xb8428883bb0066 0x19240be80370cb2 0x194002865501e6) (w 0xb2c0ea412b8162 0x19407986490256 0x70a032c0050caa 0x8d40f784971022))) (q (q (w 0x841ae40f38566 0x5d4200832706d6 0xc4a095c1bd0386 0x4ac10581a50fee) (w 0x105c327871b025e 0x16242f48249127a 0x13ec31386290bb6 0xe9c1d280f30e9a)) (q (w 0x110448986570252 0x195425c83bb07b6 0x192414a8287000a 0x201416580650512) (w 0xdc32c84e70a22 0x92422283f08257 0xe9407986070e9a 0x1a142ee87a3074e)))) (q (q (q (w 0x12e409586150c36 0x139c28883db050e 0x196400d86570252 0xb2c0028655006e) (w 0x16ca079c065052a 0x18ec11a881f12e2 0x1e8c27e83cf0c0e 0x14441ed84b90d0a)) (q (w 0x4a438984a109ce 0x19641dd801b0cae 0xb2c0028655006e 0x6e1448649052a) (w 0x19400d858f01e5 0x128409487128037 0x18ec23b83070cae 0x6c16a82e70612))) (q (q (w 0x195401b86590596 0xa541448649000a 0x69a00dc3bb00ca 0x11c401b83bb0a32) (w 0x192414781e281e7 0x106c032801b01e6 0x5ea095c0050caa 0x1924147818f0a32)) (q (w 0x11c4095864f01e6 0x6c03280370776 0x2e408b874e81e7 0xa1c0028033021e) (w 0x4a40a084a9020a 0x195c032828f0036 0x19642783bb01e6 0x194324814d00ed))))))) (q (q (q (q (q (q (w 0xeec00d80f30cae 0x8040ce401b80c6 0x7140d8406584fe 0xa02079c219083a) (w 0x1c06f824500ca 0x1324002806100d6 0x6c4278065854e 0x155a095c3bf0c6a)) (q (w 0x6c41d683af0cfe 0x5f420c828f0f9e 0x18c4038884e829b 0x1432a814d042e) (w 0x18d4288812b0c92 0x10c01b8659077e 0x1d442740378036 0x6e03180370036))) (q (q (w 0x91414081750bc9 0x17c034800701be 0xcb4371801b0086 0x1432a84170992) (w 0x195c09481be806f 0x177c3ae874902ea 0x55c2dc85bf0dba 0x43c050882d12ce)) (q (w 0x6c02d831b017e 0xdc37180050caa 0xcc36d810c80c7 0x1fc2e8412b8dc6) (w 0x129422080250136 0x2fc06b812a804b 0x1924002865500b6 0x1bca03fc64f00c6)))) (q (q (q (w 0x436086811100be 0x227c37980690225 0x1b6c31d810d01c2 0x1fc14482330cde) (w 0xcb437180630c92 0x18e00286550c9e 0x1fe0e181fb037d 0x1432a80bf00b5)) (q (w 0x35c02d410d8c9e 0x35e00286550c9e 0x90c13d818b039d 0x24e2088c6010daa) (w 0x1b743af41138aa2 0x48c41685d9015a 0x105c1ed81570152 0x4a40c481c28257))) (q (q (w 0x154c36e8184829b 0x1d2404d85d90c22 0x4ac0a686570882 0x16c18d80d501a2) (w 0x19640888417006e 0x18ec06b86490c5a 0xcb437184bf0036 0x43400286550c9e)) (q (w 0x9140c880068257 0x1d220a7c6a30d3e 0x195c18d875d0dbe 0x5d40cf805f029a) (w 0x193c37180050caa 0x6240dc41558392 0x11e42e841618252 0x16a433686030e3a))))) (q (q (q (q (w 0x8741ca834f0b42 0x6c021806f0c62 0x106c095812f065a 0x145400286550c9e) (w 0x18c418d86aa82cb 0x195c0b281bb030e 0x53c324815502c2 0x1b8c002865509ee)) (q (w 0x616095810d0c9e 0x58432b86ef0335 0x1432a864902aa 0x61432c81c90dc6) (w 0x584252865682ab 0x58632c80050caa 0x106c33c844d05f1 0x195c01b814c8313))) (q (q (w 0x1c2be82d50312 0x5540b081750322 0x1b8c25f81850cb2 0x1432a864f065a) (w 0x63400340378256 0x2e4093808b039e 0x7c20aac6e30066 0x4140aa41618512)) (q (w 0x6160c585b282ab 0x195425f816102a9 0x614324864f000a 0x17ba0aac12b006e) (w 0x4143ae82cb0022 0x1432a812903da 0x1c741e480868023 0x15c4379866d0076)))) (q (q (q (w 0x25ac36d80490216 0x4da043c12f0036 0x49c05c80b7020e 0xee0c6803b039e) (w 0x41401d81f5000d 0x4432b8165010e 0x19240aa865905ee 0xcb43718175030a)) (q (w 0x18c00286550c9e 0x4601b812b021a 0x195c28a831b0049 0x17c0df84130252) (w 0x6c08281f5000e 0x1954327832d0dc6 0x44095812f000a 0x25ac1c48048804b))) (q (q (w 0x59201dc6e30036 0x12600286550dde 0x1bac01882f70cb1 0x4a40dc820b0356) (w 0x1c08c80490cae 0x195401d805f00de 0x18c32786e3000a 0xdc095812f021a)) (q (w 0x9ea012c0250022 0x440128649128e 0x4ac08686e3006e 0x16c36b882c8023) (w 0x49412280070046 0x6c32484c90502 0x55c09780050caa 0x139c19585d0804b)))))) (q (q (q (q (q (w 0x1b7430385a90e3a 0x17642f082670cda 0x16c18d81230382 0x12fc00d83db082e) (w 0x1432a864f065a 0x440ab812b025e 0x6d44b5882c8063 0x440ab8031004a)) (q (w 0x195400d812b025e 0x43432786e3000a 0x35c36e81128023 0x25ac2ec802b0002) (w 0x20b409181c1014e 0x45c1ed841700b6 0x1b8c25f801b02ae 0x1432a864f065a))) (q (q (w 0x440348009021a 0x3440ca809a8003 0x195c02d844101aa 0x18b432c8111029a) (w 0x195419684bf0036 0x1742004c009000a 0x110404d862b0722 0xf6c196801b094a)) (q (w 0x6fa012c31b082e 0x1b8c094814d030a 0x9601286568057 0x1954004863b0056) (w 0x43432786e3000a 0x26000801100d2 0x35c03f81290049 0x1a400080090c92)))) (q (q (q (w 0x195432780110006 0xeda000c6e3000a 0x1d4c336844b0e6a 0x10543a484410bb2) (w 0x1e7432c864d0cae 0x38c389863b0936 0x5d413c820b0992 0x6fc0e1807f07b6)) (q (w 0xc6400c8021017e 0x12fc00d800306fe 0x1d437180050caa 0xf140c7817b0a1a) (w 0x1a4c0ee40098002 0x63c03a80050322 0x1d40ee4011878a 0x4403f8041031e))) (q (q (w 0x1d43718005037e 0x4b40194011831e 0xfc0de810f03be 0xdac192833d0082) (w 0x63c03a86e3000a 0x40048011078a 0x52405f88748003 0x3ec324871b0f3a)) (q (w 0xb2c32b864d0cb2 0x6c0a082950dfe 0xf1400080050caa 0x176c32d81ca8013) (w 0x1efc2bf8319003e 0x38406e826906fe 0x18ec3a280bf113e 0xa3c0be82e105de))))) (q (q (q (q (w 0x131426486590c92 0x6c271850d0012 0xf1400080050caa 0x4c40d9850a8013) (w 0x227c0b780bb0266 0xb0401980f48023 0x112c008863b011a 0x110439e875302ae)) (q (w 0x196426286ff0a2a 0x12fc147817d014a 0x195c10c8413078a 0x19541ed8001086e) (w 0x76c2de4011800a 0x55c01082f104fa 0x5cc05c82c10daa 0x41409280bb0132))) (q (q (w 0xf1437f85150882 0x1324002865507b6 0x19641e7801c8033 0x38c003863b0032) (w 0x4432480e501be 0x104c0028655097e 0x400484370cae 0x43c37f80328023)) (q (w 0x2421b86570022 0x7d2004c3c50002 0x110439e810502ae 0x195432686570dfe) (w 0x5c2008c28f000a 0x4c08280b30116 0xbbc31d889f078a 0x3cc32b84570a1a)))) (q (q (q (w 0x85c008865905c2 0x18c4003828f02fa 0x194038806b0c92 0x6c004804300c2) (w 0x2600080050caa 0x192400281e90ca9 0x400482a70162 0x17bc2b087168013)) (q (w 0x1adc2b587b1060a 0x4614a841f02fa 0x1b742d4832b0df9 0x17642f085db005e) (w 0x1a2418d80ad014e 0x6c14a815f0072 0x24327841f097e 0x1432a83db0002))) (q (q (w 0x2fc01981ac8027 0x193c002865500b6 0x2c408284c50012 0x14e445040198026) (w 0xf6c20f805b0cee 0x15ac2f385db0b76 0x195400980190c92 0x243278001000a)) (q (w 0x6b431687728027 0x12fc00d84c90066 0x1954004864f065a 0x4140098659000a) (w 0x111c3e140198162 0x257c1d580af0016 0x103439b827301a6 0xa3c19682e10b6e))))))))) (q (q (q (q (q (q (q (w 0x64324817d083e 0x193c00080ed0036 0x196400286550012 0x4432a400b8026) (w 0xa544764011800a 0x2c16580010016 0x8c02780da8033 0x5d40ce89730602)) (q (w 0x18ec071881f0502 0xa5400286550036 0x4432482a70992 0x4004864f0016) (w 0x6c316823101da 0x1432a832d097e 0x2432780130cb2 0x7e3428270803b))) (q (q (w 0x1a92010c44d03cd 0xffc42b821102fe 0x15c436e84bf02d2 0x220a011c5770e2a) (w 0x11641b183a91252 0x15dc2d3801f0046 0x6c00e80190ae2 0x1432a832d083e)) (q (w 0x19640058011052a 0x4004864f0026 0x57c12a401181da 0xb2c0088001052a) (w 0x4ec2bc40018016 0x44004864f0002 0xee41bc83b68003 0x1c36a816c8013)))) (q (q (q (w 0x4e2005c1170152 0x4d409e80eb05f6 0x46000813d017a 0x2740c5816b0351) (w 0x1b540ac80eb04fa 0x4408b80a90016 0x193c0c7813f0a32 0xa1c000863501de)) (q (w 0x195408281250992 0xa6c238800507ba 0x18d414b82910c92 0x6c4ba40118002) (w 0xa6c09481ed0cb2 0x18d414b8105050e 0x251c06440138002 0x6608b80a912c6))) (q (q (w 0x4d44b1815d0271 0x1324009863b0032 0xa4432482870536 0x2f40008635052e) (w 0x4c31d8019027a 0x1924264829b050e 0x431a82970522 0x4c00886568027)) (q (w 0x4e09481ec8023 0x162c37682e311c9 0x76405583cd046a 0x145416580cb07de) (w 0xb9422d87a2803b 0x8dc0bc83fc803f 0x12dc22284f1107a 0x15c42bb86dd0bbe))))) (q (q (q (q (w 0x57c36882550642 0x8e25f83db0832 0xada012c75106c5 0x147c08a84e90472) (w 0xae10f856f0a96 0x18d2017c09f0d65 0x61c04940318002 0x14a019c15100f6)) (q (w 0x74a01bc3d3023a 0x25201cc5990e5e 0x15042a386c50b2e 0xfe36289188077) (w 0x251c0e7824304fd 0xcc41e5855c8083 0x58c2e382ea8087 0x8dc37b8905007e))) (q (q (w 0xb0c1278255004a 0xb2c28982970042 0xd8c2b683bf0156 0x9629883168043) (w 0xcc433685d11049 0xefc422870f0ae2 0x182c18b40498596 0x165c27a801f0bee)) (q (w 0x14fc2a386730d0a 0x13e28884e70a82 0x19cc05180590055 0x15fc30681f30d8a) (w 0x1b3c17086e5009a 0xb2c14b8233019e 0x2412015c51109ce 0x3fc30c8541007e)))) (q (q (q (w 0xea01fc0ab052e 0x3c128403b8596 0xec07c88fd001a 0x2ac1658297007e) (w 0x14441df83630ada 0x3e37c84f8801b 0xee04885c70d2d 0xda201fc01b00a9)) (q (w 0x52c015404d873a 0xa5c16586a90052 0x39c0034029819e 0x51c00e402b829e) (w 0x10c010401d852e 0xd8a010c51509ce 0x59c06282eb0112 0x1ef401d85c70bce))) (q (q (w 0xb2c2208415004e 0x7428a84bf052e 0x195400d81930042 0xaa00ec00501da) (w 0xc2010c14f01d2 0x12200ec657003a 0x9e16580cf0592 0x24431283e904a9)) (q (w 0xb6c3a6862702d2 0xf6c41e82350a22 0xae25f84e70596 0xd6a01dc197104d) (w 0x1b41b4833d0646 0x841cd80970006 0x4a4002807905fa 0xc2c0134003832e)))))) (q (q (q (q (q (w 0x1954306803f0052 0x2ac00e84710c92 0x86002864b0596 0xac1d980390b9d) (w 0x195400683cb0662 0x360558297000a 0x9e28884bb077e 0x12fc31d80cb03a1)) (q (w 0xec32a86590006 0x7409480ed000a 0xb2c1df80ab052e 0x11ba013c0270042) (w 0x1cc0d284910106 0xec01e80810746 0x13dc0a18129000a 0x9c010801d01da))) (q (q (w 0x1964001803c8053 0x9c01481290076 0xe00e80ed0042 0xc00d850d0019) (w 0xe641a5400d8976 0x22643ac831b01e2 0x1ba42d185c70c4e 0x6c2868471065a)) (q (w 0x3400286550296 0x102013c01d0006 0x1e84019849112c6 0x9c32783a300e6) (w 0x50c01e8081034a 0x132400e80ed001a 0x145c32c8021032e 0x3a001c01d0006)))) (q (q (q (w 0x12ec1e584590662 0x140118654801b 0xb2c05580030532 0x9f2001c031077e) (w 0x51c3e3400f8316 0x861d0804c803b 0x1ee2011c1b70a39 0x784244402787ee)) (q (w 0x64408d81b9037e 0x5b400340298006 0x49417e86a301ce 0x5da015c00301b2) (w 0x1a019c00302a2 0x33201cc05d00ce 0xc082403b8006 0x1060018124807f))) (q (q (w 0x11a021c0030269 0xc09c40478006 0x136001813c8093 0x54a029c003027d) (w 0xc0d140558006 0x17600181a680b3 0x2d202fc00300ed 0xc06c40618006)) (q (w 0x196001808480c7 0x422033c0030179 0xc00a40698006 0xd60018034802b) (w 0x2a00bc003002d 0xc00c400b8006 0xe00180368033 0x13a003c067000d))))) (q (q (q (q (w 0x1aca01bc3cb0c66 0x12c07b404f8302 0x1ca42b4802d0a4a 0x150c13680c30926) (w 0x6040c186710ce6 0x1c9c2c785910b26 0x1454081821d062a 0x1212025c4c10296)) (q (w 0xb6016804f0662 0x944b2839306c5 0x52c16684430dda 0x7e43574025843a) (w 0x33c1998025005a 0x52c16b82dd077e 0x1f042b28314804b 0xba027c475018e))) (q (q (w 0xb6427982cd0bfe 0x1d54376854505c6 0x145406583bf06ea 0x1e0308006805f) (w 0x13e2c88541009d 0x1a143cf802704d1 0x33c008801b0ce2 0x1982013c2e10062)) (q (w 0xa0416a81750762 0x10425d80bf008e 0x1a1436e84c900c6 0x12ec42c81ae808f) (w 0x4401880cf09ce 0x7c0c0872480c3 0x75c03082390d66 0xb84006858f0c2a)))) (q (q (q (w 0xf6c2888011004e 0x12ec06780050caa 0x9e273801b0062 0x1340218029000d) (w 0x18c32b81290032 0x18ec01386490992 0xc4273801b0d62 0x48402440078a22)) (q (w 0x15401d83a3128e 0x3e402880a10c62 0x193c1e4803701fa 0x7c023805b076e) (w 0x195c25d866d0d0a 0xf6c031803f0082 0x9c32480170022 0x139c00d86b10c76))) (q (q (w 0x1c20c85110062 0x1aca00cc0050caa 0x642c785f70a5a 0x5c00680070d2a) (w 0x139c00d85110022 0x1432a80270c92 0xb5410c867c800f 0x1324029827d031e)) (q (w 0x9c324804100c6 0xfe43c8864f02ea 0x12ec27b85190bf2 0x195420a844d08e2) (w 0x3f2003c007000a 0x1ea2006c3bf0bda 0x460068435008a 0x6622282cd0331))))))) (q (q (q (q (q (w 0x151c3c480c10289 0xb43ab811f0b0a 0x51c06781030032 0x94025401985be) (w 0xbec007401f819e 0x3e26681970082 0x1a2012c0070cb1 0x1cc00180210046)) (q (w 0x4c32b400382a2 0x4e00a803f004a 0x171c02b85db07e5 0x174429a88bd08d6) (w 0x22010c0070b5e 0x28401080890d36 0x7c31d86310006 0x105406780190666))) (q (q (w 0x130c22080250caa 0x4c28a801b000a 0x192432780310522 0x1d243b585d88007) (w 0xc400986550636 0xe3248003000a 0x12402180590015 0xc0078015007e)) (q (w 0xe40194003804a 0x85c2d240098746 0x164442d400b8006 0x108c001400f85e2) (w 0x27c1cb847a8027 0x12200ac4410026 0x54403e8035011e 0x19400440198012)))) (q (q (q (w 0x1cf40ad86b28013 0x5f43a98451089e 0xc009844107b6 0x246c49586148037) (w 0x110410c83db0036 0xb340e3401b8006 0x73400682d905c6 0x32c1df80510202)) (q (w 0x52006c003000e 0x4200ac5950bfe 0x74166856903ee 0x3400a86bf0f82) (w 0x32c10c801704c6 0xea41f5400d8006 0x13c22080130bb6 0x34245848d0d2a))) (q (q (w 0x8640098017005e 0x992006c003077e 0x106426986b50662 0x3a008c003077e) (w 0x13401d81570582 0x18c00b8041007e 0xb7c008400f8006 0x22008c03d0c76)) (q (w 0x2c318801102a2 0x7b414383bb019e 0x1fd41e284370832 0xc40be8025007e) (w 0xe7c00c40098006 0x24005894f0c62 0x5f401880cf0022 0x7b414383bb0832))))) (q (q (q (w 0xfc3fa83c5086e 0x1432a8003004a 0x145c21b80530c92 0x15d40184009804a) (w 0x1432a80030012 0xf1c02e86488017 0x9428b803101da 0x6a004c00b0012)) (q (w 0xa3c00486570a2a 0x1432a80030986 0x18ec033802a8017 0xa6c28a800d001e) (w 0x196401886490cae 0x2c19f80090832 0x1432a80070006 0xc42ba8648800f))) (q (w 0x68400083c700be 0xc0028009000e 0x50caa 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h46 h62 h96 h107 h112 h114 h124
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3952 u14 14) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u43 := (R (R (R Z4124 u48 48) u107 107) u112 112)
  have u50 := (R (R (R Z4133 u48 48) u112 112) u114 114)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2752312 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1166 85),Z2620,Z3830⟩,⟨Z334,Z1391,Z2905,Z334⟩,⟨Z595,(R Z1600 u96 96),Z3258,Z595⟩,⟨Z954,(R u101 Z1987 101),Z3575,Z954⟩⟩,⟨⟨(R u65 Z71 65),Z1214,(R u50 Z2659 50),Z3879⟩,⟨Z459,(R u124 Z1424 124),(R u121 Z2934 121),Z459⟩,⟨(R u78 Z705 78),(R u50 (R u42 Z1732 42) 50),Z3321,(R u78 Z705 78)⟩,⟨Z989,Z2050,Z3652,Z989⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),(R u62 (R u50 Z2764 50) 62),(R (R Z4025 u48 48) u112 112)⟩,⟨Z513,Z1500,(R u57 Z3014 57),Z513⟩,⟨Z776,Z1820,Z3433,Z776⟩,⟨Z1040,(R u43 Z2232 43),Z3713,Z1040⟩⟩,⟨⟨Z176,Z1340,Z2839,Z176⟩,⟨Z543,(R u32 Z1560 32),(R u124 Z3103 124),Z543⟩,⟨(R u50 Z899 50),Z1870,Z3515,(R u50 Z899 50)⟩,⟨(R u85 Z1104 85),(R u50 Z2545 50),Z3782,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1170 85),Z2642,Z3835⟩,⟨Z400,(R u32 Z1395 32),Z2910,Z400⟩,⟨Z609,(R u32 Z1611 32),Z3262,Z609⟩,⟨(R Z962 u17 17),(R u101 Z1999 101),Z3591,(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z92 1),Z1221,(R Z2672 u60 60),Z3883⟩,⟨(R u42 Z474 42),Z1434,(R u121 Z2938 121),(R u42 Z474 42)⟩,⟨(R (R u78 Z720 78) u110 110),(R u43 Z1770 43),Z3328,(R (R u78 Z720 78) u110 110)⟩,⟨Z1010,(R u46 (R u42 Z2135 42) 46),Z3658,Z1010⟩⟩,⟨⟨Z151,Z1290,(R (R (R Z2804 u114 114) u117 117) u126 126),(R (R Z4056 u48 48) u112 112)⟩,⟨Z518,(R u32 Z1511 32),(R u124 (R u121 Z3029 121) 124),Z518⟩,⟨(R u32 Z785 32),Z1839,Z3439,(R u32 Z785 32)⟩,⟨(R u85 Z1060 85),Z2382,Z3719,(R u85 Z1060 85)⟩⟩,⟨⟨Z181,Z1362,Z2850,Z181⟩,⟨Z555,Z1565,(R u62 (R u57 Z3112 57) 62),Z555⟩,⟨Z920,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3524,Z920⟩,⟨(R u85 Z1110 85),(R u50 Z2560 50),Z3787,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1193 32),Z2646,Z3866⟩,⟨Z404,(R u32 Z1400 32),(R u57 Z2923 57),Z404⟩,⟨Z616,(R u32 Z1629 32),(R u62 (R u32 Z3268 32) 62),Z616⟩,⟨Z970,Z2017,Z3615,Z970⟩⟩,⟨⟨(R u65 Z115 65),Z1235,(R u124 Z2681 124),(R (R Z3909 u48 48) u112 112)⟩,⟨(R u78 Z486 78),(R Z1441 u96 96),(R u121 Z2943 121),(R u78 Z486 78)⟩,⟨Z756,(R u43 Z1782 43),Z3339,Z756⟩,⟨Z1014,(R u43 Z2188 43),Z3666,Z1014⟩⟩,⟨⟨Z158,(R Z1312 u58 58),Z2813,Z4110⟩,⟨(R u43 Z525 43),(R u78 Z1532 78),(R u124 Z3090 124),(R u43 Z525 43)⟩,⟨(R u78 Z805 78),Z1844,Z3500,(R u78 Z805 78)⟩,⟨Z1076,(R (R Z2406 u45 45) u48 48),Z3752,Z1076⟩⟩,⟨⟨Z185,Z1366,Z2859,Z185⟩,⟨Z570,Z1579,(R u62 (R u46 Z3166 46) 62),Z570⟩,⟨(R (R Z932 u81 81) u114 114),(R u101 Z1941 101),Z3563,(R (R Z932 u81 81) u114 114)⟩,⟨(R u21 Z1131 21),(R (R u50 Z2566 50) u58 58),Z3794,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1200 32),(R u50 Z2651 50),Z3875⟩,⟨(R Z429 u41 41),Z1408,(R u121 Z2930 121),(R Z429 u41 41)⟩,⟨(R u78 Z645 78),Z1712,(R (R (R Z3314 u96 96) u112 112) u126 126),(R u78 Z645 78)⟩,⟨Z982,(R (R Z2035 u38 38) u48 48),Z3619,Z982⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1248 57),(R u124 Z2691 124),Z3969⟩,⟨(R u78 Z497 78),(R u85 Z1475 85),(R u57 Z3010 57),(R u78 Z497 78)⟩,⟨Z772,Z1801,Z3403,Z772⟩,⟨Z1031,(R u43 (R Z2194 u41 41) 43),Z3707,Z1031⟩⟩,⟨⟨Z172,Z1335,Z2823,(R (R Z4140 u48 48) u112 112)⟩,⟨(R u43 Z532 43),(R u32 Z1556 32),(R u124 Z3099 124),(R u43 Z532 43)⟩,⟨Z894,Z1866,Z3509,Z894⟩,⟨(R u21 Z1083 21),Z2488,Z3775,(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1384,Z2884,(R u78 Z284 78)⟩,⟨Z588,Z1596,Z3232,Z588⟩,⟨Z943,(R u37 Z1969 37),Z3569,Z943⟩,⟨(R u21 Z1144 21),Z2615,Z3826,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1167 85),Z2630,Z3831⟩,⟨Z335,Z1392,Z2906,Z335⟩,⟨Z598,(R Z1603 u96 96),Z3259,Z598⟩,⟨Z956,(R u101 Z1995 101),Z3577,Z956⟩⟩,⟨⟨Z88,Z1215,(R u50 Z2660 50),Z3880⟩,⟨Z462,Z1428,(R u121 Z2935 121),Z462⟩,⟨(R u78 Z708 78),Z1751,Z3322,(R u78 Z708 78)⟩,⟨Z990,Z2056,Z3653,Z990⟩⟩,⟨⟨Z141,(R u121 Z1274 121),(R u62 Z2768 62),Z4030⟩,⟨Z515,(R u32 Z1501 32),(R u57 (R u43 Z3015 43) 57),Z515⟩,⟨Z777,Z1823,Z3434,Z777⟩,⟨Z1041,(R u42 Z2238 42),Z3715,Z1041⟩⟩,⟨⟨Z177,Z1341,Z2840,Z177⟩,⟨Z544,(R u32 Z1561 32),(R u124 Z3104 124),Z544⟩,⟨Z900,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u45 45) u53 53),Z3519,Z900⟩,⟨(R u85 Z1106 85),(R u50 Z2548 50),Z3783,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,Z2643,Z3841⟩,⟨Z401,Z1396,(R u57 Z2919 57),Z401⟩,⟨Z612,(R u32 Z1616 32),Z3263,Z612⟩,⟨Z967,(R u101 Z2000 101),Z3610,Z967⟩⟩,⟨⟨(R u1 Z102 1),Z1224,(R u124 Z2678 124),Z3884⟩,⟨(R u42 Z475 42),(R u124 Z1435 124),(R u121 Z2939 121),(R u42 Z475 42)⟩,⟨(R (R u78 Z721 78) u110 110),Z1771,Z3331,(R (R u78 Z721 78) u110 110)⟩,⟨Z1011,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3661,Z1011⟩⟩,⟨⟨Z152,Z1296,Z2806,Z4058⟩,⟨(R u43 Z519 43),(R u62 (R u32 Z1513 32) 62),(R u121 Z3036 121),(R u43 Z519 43)⟩,⟨(R u32 Z794 32),Z1840,Z3443,(R u32 Z794 32)⟩,⟨(R u85 Z1062 85),(R u43 Z2399 43),Z3721,(R u85 Z1062 85)⟩⟩,⟨⟨Z182,Z1363,(R Z2855 u117 117),Z182⟩,⟨(R Z560 u107 107),Z1566,(R u57 Z3118 57),(R Z560 u107 107)⟩,⟨Z921,(R u101 Z1932 101),Z3525,Z921⟩,⟨(R u85 Z1112 85),(R (R u50 Z2562 50) u58 58),Z3789,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1196 32),Z2647,Z3868⟩,⟨Z405,Z1402,(R u57 Z2925 57),Z405⟩,⟨Z617,(R u32 Z1630 32),(R u32 Z3273 32),Z617⟩,⟨Z971,Z2021,Z3616,Z971⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1239 57),(R u124 Z2682 124),Z3924⟩,⟨Z488,Z1447,(R u121 Z2945 121),Z488⟩,⟨Z757,(R u43 Z1785 43),Z3341,Z757⟩,⟨Z1015,(R u43 (R Z2191 u41 41) 43),Z3668,Z1015⟩⟩,⟨⟨Z160,(R Z1313 u58 58),Z2814,Z4113⟩,⟨(R u43 Z528 43),(R u78 Z1543 78),(R u124 Z3091 124),(R u43 Z528 43)⟩,⟨Z808,Z1849,Z3505,Z808⟩,⟨(R u21 Z1077 21),Z2424,Z3756,(R u21 Z1077 21)⟩⟩,⟨⟨Z186,Z1367,Z2862,Z186⟩,⟨Z573,Z1591,(R u62 (R u46 Z3178 46) 62),Z573⟩,⟨(R (R Z934 u81 81) u114 114),(R u37 Z1959 37),Z3564,(R (R Z934 u81 81) u114 114)⟩,⟨(R u21 Z1133 21),(R (R u50 Z2567 50) u58 58),Z3820,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1201,Z2653,Z3876⟩,⟨(R u65 Z434 65),(R u32 Z1411 32),(R u121 Z2931 121),(R u65 Z434 65)⟩,⟨(R u78 Z647 78),(R u50 (R u42 Z1726 42) 50),Z3317,(R u78 Z647 78)⟩,⟨(R Z983 u81 81),Z2043,Z3620,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),Z2692,(R (R Z3972 u48 48) u112 112)⟩,⟨Z499,(R u85 Z1481 85),(R u57 (R u43 Z3011 43) 57),Z499⟩,⟨Z773,(R (R Z1813 u97 97) u107 107),Z3412,Z773⟩,⟨Z1036,Z2223,Z3708,Z1036⟩⟩,⟨⟨Z173,Z1336,Z2824,Z4150⟩,⟨Z533,(R u32 Z1557 32),(R u124 Z3100 124),Z533⟩,⟨(R u50 Z896 50),Z1867,Z3510,(R u50 Z896 50)⟩,⟨(R u21 Z1085 21),(R u57 (R u50 Z2490 50) 57),Z3776,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1388,Z2885,(R u78 Z287 78)⟩,⟨Z589,Z1597,Z3233,Z589⟩,⟨Z944,(R u37 Z1970 37),Z3570,Z944⟩,⟨(R u85 Z1156 85),Z2616,Z3827,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1168 85),Z2639,Z3832⟩,⟨(R Z349 u69 69),Z1393,Z2907,(R Z349 u69 69)⟩,⟨Z600,(R u32 Z1608 32),Z3260,Z600⟩,⟨(R Z957 u17 17),(R u101 Z1996 101),Z3578,(R Z957 u17 17)⟩⟩,⟨⟨(R u1 Z90 1),Z1218,(R u50 Z2663 50),Z3881⟩,⟨(R u42 Z463 42),(R u124 Z1429 124),(R u121 Z2936 121),(R u42 Z463 42)⟩,⟨(R u78 Z718 78),(R (R (R Z1763 u97 97) u106 106) u114 114),Z3325,(R u78 Z718 78)⟩,⟨Z992,(R u46 (R u42 Z2128 42) 46),Z3654,Z992⟩⟩,⟨⟨Z149,(R u121 Z1277 121),(R u62 (R u50 Z2771 50) 62),Z4034⟩,⟨(R u43 Z516 43),(R u62 (R u32 Z1504 32) 62),(R u124 (R u121 Z3026 121) 124),(R u43 Z516 43)⟩,⟨Z782,Z1825,Z3436,Z782⟩,⟨(R u21 Z1050 21),(R u124 Z2269 124),Z3716,(R u21 Z1050 21)⟩⟩,⟨⟨Z178,Z1352,Z2841,Z178⟩,⟨Z546,(R u32 Z1562 32),Z3105,Z546⟩,⟨(R u50 Z901 50),(R u101 Z1889 101),Z3521,(R u50 Z901 50)⟩,⟨(R u85 Z1107 85),(R u50 Z2553 50),Z3784,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1187 32),Z2644,Z3854⟩,⟨Z402,Z1397,(R u57 Z2920 57),Z402⟩,⟨Z614,(R u32 Z1627 32),Z3264,Z614⟩,⟨Z968,Z2009,Z3613,Z968⟩⟩,⟨⟨(R u1 Z103 1),Z1227,Z2679,Z3885⟩,⟨(R u42 Z479 42),(R u124 Z1436 124),(R u121 Z2941 121),(R u42 Z479 42)⟩,⟨(R (R u78 Z723 78) u110 110),(R u43 Z1773 43),Z3333,(R (R u78 Z723 78) u110 110)⟩,⟨Z1012,(R u43 Z2175 43),Z3663,Z1012⟩⟩,⟨⟨Z155,(R Z1310 u58 58),Z2811,Z4064⟩,⟨(R u43 Z521 43),(R u62 (R u32 Z1515 32) 62),(R u121 Z3038 121),(R u43 Z521 43)⟩,⟨(R (R Z799 u14 14) u48 48),Z1842,Z3446,(R (R Z799 u14 14) u48 48)⟩,⟨(R u85 Z1066 85),(R u43 Z2400 43),Z3722,(R u85 Z1066 85)⟩⟩,⟨⟨Z183,Z1364,(R Z2856 u117 117),Z183⟩,⟨Z565,Z1571,(R u121 Z3143 121),Z565⟩,⟨Z923,(R u101 Z1934 101),Z3531,Z923⟩,⟨Z1129,(R (R u50 Z2563 50) u58 58),Z3791,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1197 32),(R u50 Z2648 50),Z3873⟩,⟨Z406,(R u32 Z1405 32),(R u57 Z2927 57),Z406⟩,⟨(R (R (R Z640 u5 5) u14 14) u45 45),(R u32 Z1631 32),(R u62 (R u32 Z3279 32) 62),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨Z972,Z2030,Z3617,Z972⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),Z2683,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u78 Z491 78),(R u21 Z1449 21),(R u124 (R u121 Z2976 121) 124),(R u78 Z491 78)⟩,⟨Z768,(R Z1788 u33 33),Z3353,Z768⟩,⟨Z1018,(R u43 (R Z2192 u41 41) 43),Z3670,Z1018⟩⟩,⟨⟨Z161,(R Z1314 u58 58),Z2815,(R (R Z4134 u48 48) u112 112)⟩,⟨(R u43 Z530 43),Z1553,(R u124 Z3095 124),(R u43 Z530 43)⟩,⟨(R u78 Z814 78),Z1853,Z3506,(R u78 Z814 78)⟩,⟨(R u21 Z1078 21),Z2428,Z3757,(R u21 Z1078 21)⟩⟩,⟨⟨Z187,Z1372,Z2880,Z187⟩,⟨Z576,Z1592,(R u62 (R Z3180 u58 58) 62),Z576⟩,⟨Z936,(R u37 Z1960 37),Z3566,Z936⟩,⟨(R u21 Z1140 21),Z2594,Z3823,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u32 Z1202 32),Z2654,Z3877⟩,⟨(R u65 Z447 65),Z1422,(R u121 Z2932 121),(R u65 Z447 65)⟩,⟨(R u78 Z648 78),(R u42 Z1727 42),Z3318,(R u78 Z648 78)⟩,⟨(R Z985 u81 81),Z2044,Z3645,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),(R u124 Z2693 124),Z3974⟩,⟨(R u78 Z502 78),(R u85 Z1482 85),(R u57 Z3012 57),(R u78 Z502 78)⟩,⟨Z774,(R (R Z1817 u97 97) u107 107),Z3424,Z774⟩,⟨Z1037,(R u43 (R u42 Z2225 42) 43),Z3710,Z1037⟩⟩,⟨⟨Z174,Z1337,(R Z2829 u53 53),Z4153⟩,⟨Z539,(R u32 Z1558 32),(R u124 Z3101 124),Z539⟩,⟨Z897,Z1868,Z3512,Z897⟩,⟨Z1102,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3778,Z1102⟩⟩,⟨⟨(R u78 Z288 78),Z1389,Z2893,(R u78 Z288 78)⟩,⟨Z590,Z1598,Z3234,Z590⟩,⟨Z945,(R u37 Z1972 37),Z3572,Z945⟩,⟨(R u85 Z1157 85),Z2618,Z3828,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1169 85),Z2641,Z3833⟩,⟨(R Z352 u69 69),Z1394,Z2908,(R Z352 u69 69)⟩,⟨Z604,(R u32 Z1609 32),Z3261,Z604⟩,⟨(R Z959 u17 17),(R u101 Z1997 101),Z3579,(R Z959 u17 17)⟩⟩,⟨⟨(R u1 Z91 1),Z1220,Z2666,Z3882⟩,⟨(R u42 Z469 42),(R u124 Z1430 124),(R u121 Z2937 121),(R u42 Z469 42)⟩,⟨(R (R u78 Z719 78) u110 110),Z1765,Z3327,(R (R u78 Z719 78) u110 110)⟩,⟨Z999,(R u46 (R u42 Z2130 42) 46),Z3656,Z999⟩⟩,⟨⟨Z150,Z1288,Z2795,(R (R Z4041 u48 48) u112 112)⟩,⟨Z517,(R u62 Z1507 62),(R u124 (R u121 Z3027 121) 124),Z517⟩,⟨(R u32 Z783 32),Z1836,Z3437,(R u32 Z783 32)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3718,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z180,Z1355,Z2849,Z180⟩,⟨Z550,(R u32 Z1563 32),(R u62 (R u57 Z3106 57) 62),Z550⟩,⟨(R u50 Z903 50),(R u101 Z1891 101),Z3522,(R u50 Z903 50)⟩,⟨(R u85 Z1108 85),(R u50 Z2554 50),Z3786,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1191 32),Z2645,Z3861⟩,⟨Z403,(R u32 Z1399 32),(R u57 Z2922 57),Z403⟩,⟨Z615,(R u32 Z1628 32),(R u62 Z3266 62),Z615⟩,⟨Z969,Z2011,Z3614,Z969⟩⟩,⟨⟨(R u1 Z104 1),(R Z1232 u96 96),Z2680,Z3886⟩,⟨(R Z480 u14 14),(R u124 Z1440 124),(R u121 Z2942 121),(R Z480 u14 14)⟩,⟨Z724,(R u43 Z1774 43),Z3337,Z724⟩,⟨Z1013,(R u43 Z2179 43),Z3665,Z1013⟩⟩,⟨⟨Z157,(R Z1311 u58 58),Z2812,(R (R Z4105 u48 48) u112 112)⟩,⟨(R u43 Z522 43),(R u62 Z1518 62),(R u121 Z3040 121),(R u43 Z522 43)⟩,⟨(R u78 Z804 78),Z1843,Z3473,(R u78 Z804 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u43 Z2401 43),Z3724,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z184,Z1365,(R Z2858 u117 117),Z184⟩,⟨Z568,Z1572,(R u121 Z3144 121),Z568⟩,⟨Z926,(R u101 Z1938 101),Z3546,Z926⟩,⟨(R u21 Z1130 21),(R (R u50 Z2565 50) u58 58),Z3792,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1199 32),(R u50 Z2650 50),Z3874⟩,⟨(R u1 Z408 1),(R u32 Z1406 32),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R u1 Z408 1)⟩,⟨(R (R (R Z642 u5 5) u14 14) u45 45),(R u32 Z1632 32),(R u124 Z3295 124),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨Z980,(R (R Z2033 u38 38) u48 48),Z3618,Z980⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),(R u124 Z2690 124),Z3933⟩,⟨(R u78 Z496 78),Z1470,Z2999,(R u78 Z496 78)⟩,⟨Z771,Z1797,Z3372,Z771⟩,⟨Z1020,(R u43 (R Z2193 u41 41) 43),Z3689,Z1020⟩⟩,⟨⟨Z164,Z1331,Z2816,(R (R Z4137 u48 48) u112 112)⟩,⟨(R u43 Z531 43),(R u32 Z1554 32),(R u124 Z3097 124),(R u43 Z531 43)⟩,⟨Z883,Z1865,Z3508,Z883⟩,⟨(R u21 Z1080 21),(R (R Z2430 u107 107) u112 112),Z3763,(R u21 Z1080 21)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),Z1375,Z2881,(R (R (R Z269 u5 5) u14 14) u38 38)⟩,⟨Z586,Z1595,Z3211,Z586⟩,⟨Z941,(R u37 Z1961 37),Z3568,Z941⟩,⟨(R u21 Z1142 21),Z2613,Z3825,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1205,Z2657,Z3878⟩,⟨Z455,Z1423,(R u121 Z2933 121),Z455⟩,⟨(R u78 Z698 78),(R u50 Z1728 50),Z3319,(R u78 Z698 78)⟩,⟨(R Z988 u81 81),Z2049,Z3651,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),(R Z2696 u114 114),Z4018⟩,⟨Z512,Z1496,(R u57 (R u43 Z3013 43) 57),Z512⟩,⟨Z775,Z1818,Z3432,Z775⟩,⟨Z1039,(R u43 (R u42 Z2227 42) 43),Z3712,Z1039⟩⟩,⟨⟨Z175,Z1338,Z2837,Z4164⟩,⟨Z541,(R u32 Z1559 32),(R u124 Z3102 124),Z541⟩,⟨(R u50 Z898 50),Z1869,Z3514,(R u50 Z898 50)⟩,⟨(R u85 Z1103 85),(R u50 Z2542 50),Z3780,(R u85 Z1103 85)⟩⟩,⟨⟨Z331,Z1390,Z2894,Z331⟩,⟨Z591,Z1599,Z3246,Z591⟩,⟨Z946,(R u101 Z1985 101),Z3574,Z946⟩,⟨(R u85 Z1159 85),Z2619,Z3829,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
