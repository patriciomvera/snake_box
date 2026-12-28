import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2733713 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138555109113976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745419407) (lf 136903762043093) (lf 141304224555201)) (node (lf 10134659219) (lf 8120705049) (lf 106390194929471084095537232) (lf 3383707)) (node (lf 720660063086346376) (lf 869299194305052832) (lf 1957999) (lf 12080930868)) (node (lf 106113677910169) (lf 16040845519) (lf 17114783975) (lf 16107700288))) (node (node (lf 11074117765) (lf 1080961229026328720) (lf 16846135515) (lf 3522845)) (node (lf 117108257235077) (lf 68723570810909) (lf 8302034753247350751392) (lf 85772107743256)) (node (lf 981886983952621714) (lf 6778626117) (lf 132507057856689) (lf 15435874339)) (node (lf 8265006124671624773776) (lf 1008921229322190992) (lf 8389615675) (lf 1966147))) (node (node (lf 1122313) (lf 1098977826827436180) (lf 123709890863261) (lf 3473751)) (node (lf 47832446984199) (lf 139100905906333) (lf 135805324288167) (lf 136349643374616)) (node (lf 122608365609119) (lf 12101532535098593280008) (lf 2056439) (lf 117659824472116)) (node (lf 127005875364007) (lf 9003002017000365523092) (lf 9445872510601273245884) (lf 2080980))) (node (node (lf 112711552966797) (lf 4362526773) (lf 140202833862875) (lf 3457383)) (node (lf 6715326495144419672198) (lf 140200551866527) (lf 991337) (lf 17046929436)) (node (lf 35736342749201) (lf 15906480325) (lf 16712114389) (lf 12214632502)) (node (lf 11879686309) (lf 8191327264458147414166) (lf 70926889394241) (lf 1966180)))) (node (node (node (lf 1597573) (lf 16040452239) (lf 136903762043033) (lf 141303419248833)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 106390194929469984315408416) (lf 10939924496)) (node (lf 972865490711134344) (lf 1153027620231053472) (lf 140203907735759) (lf 12886237248)) (node (lf 123708011454623) (lf 1712209) (lf 16577781943) (lf 1736771))) (node (node (lf 13221798021) (lf 12148170899) (lf 1810525) (lf 3522871)) (node (lf 117110136348821) (lf 103916399665309) (lf 9445746396616225063072) (lf 98966247473176)) (node (lf 121508719730843) (lf 5839118407) (lf 9445818464106941382832) (lf 1966115)) (node (lf 1368227) (lf 5839151123) (lf 17114816731) (lf 16912449603))) (node (node (lf 204809) (lf 93696104730988573316399126) (lf 139103053652125) (lf 3375457)) (node (lf 118207768879251) (lf 1564735) (lf 9076870068535266394278) (lf 10940022812)) (node (lf 122608365592727) (lf 1794253) (lf 2056403) (lf 12080472116)) (node (lf 1035927981061849222) (lf 103367511432038939215151174) (lf 140204578824415) (lf 16107880534))) (node (node (lf 113810124972175) (lf 532535) (lf 140202833862863) (lf 3482023)) (node (lf 7896026205551422750854) (lf 140200551768223) (lf 909419) (lf 100066161770526)) (node (lf 53328528777241) (lf 8707854109071898083468) (lf 16443416757) (lf 16107618358)) (node (lf 11611185293) (lf 9076798001593970114710) (lf 141304359002305) (lf 15435915366)))) (node (node (node (lf 1335443) (lf 132504104607919) (lf 136904298930329) (lf 3252619)) (node (lf 117108257235091) (lf 16845889723) (lf 123710025179297) (lf 13087408144)) (node (lf 87421711769747) (lf 581699) (lf 140203773452463) (lf 1736739)) (node (lf 106113677893777) (lf 132506252353743) (lf 9445854497302812360920) (lf 15033172035))) (node (node (lf 11208302727) (lf 1482805) (lf 68725987057693) (lf 3424585)) (node (lf 7822230220957683957892) (lf 106115557138589) (lf 107598678058756990325784612) (lf 13087473688)) (node (lf 8117288054694580748428) (lf 127008023044231) (lf 974931) (lf 16912769148)) (node (lf 6778429477) (lf 14698602707) (lf 114852675792889672658419804) (lf 14363033686))) (node (node (lf 83572078723204) (lf 135802505322647) (lf 9298167940976811278492) (lf 3490145)) (node (lf 100615582834823) (lf 106115691372719) (lf 7047274597) (lf 10469531676)) (node (lf 8191210140627843104910) (lf 1794243) (lf 2007157) (lf 138550545711156)) (node (lf 1417379) (lf 103367511432038939215052822) (lf 9445881521099734106302) (lf 15033204832))) (node (node (lf 927837191354310790) (lf 8120623129) (lf 140202699579599) (lf 3449251)) (node (lf 88520954929301) (lf 1581121) (lf 2056427) (lf 14228373534)) (node (lf 35736342700049) (lf 7449747535) (lf 8121147447) (lf 12885450816)) (node (lf 8707709976289488437388) (lf 53332287348761) (lf 141304358904033) (lf 17047535718)))) (node (node (node (lf 9463472261) (lf 132503030833297) (lf 1117015867454554264) (lf 3326231)) (node (lf 86321931657349) (lf 68723839311931) (lf 141302345474257) (lf 16107307024)) (node (lf 120409073901723) (lf 1630403) (lf 132507192074449) (lf 15033172003)) (node (lf 123705863905425) (lf 123709085556881) (lf 1153058410315186392) (lf 15435874371))) (node (node (lf 13355835527) (lf 134702859460757) (lf 121510733455517) (lf 3293515)) (node (lf 47830836387863) (lf 139101174472861) (lf 108203214755541699262988326) (lf 10201366552)) (node (lf 1302559) (lf 8486466157489704943750) (lf 2056437) (lf 105565196386356)) (node (lf 1368103) (lf 9003002018649834406084) (lf 9445872513900345131228) (lf 1925332))) (node (node (lf 112709673787525) (lf 1107989974220161174) (lf 53332690001999) (lf 3391845)) (node (lf 118209782145171) (lf 140200686117039) (lf 860263) (lf 123155772080156)) (node (lf 35736342749213) (lf 7315497029) (lf 8389566565) (lf 13087719478)) (node (lf 1925295) (lf 119311441649815) (lf 9408965512754617893054) (lf 136354475212896))) (node (node (lf 7674638247921714299016) (lf 991285) (lf 9371954918371161129118) (lf 3375485)) (node (lf 119307817394327) (lf 141300197744801) (lf 132507057627309) (lf 136350046027806)) (node (lf 88521357631633) (lf 14966989007) (lf 17114800375) (lf 123158187999296)) (node (lf 12819243183) (lf 6510288921) (lf 141304224751841) (lf 2081003))))) (node (node (node (node (node (lf 1106053) (lf 17047683192) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 119311441764505) (lf 141303956250849)) (node (lf 14161191059) (lf 991257) (lf 106389051217826615441096736) (lf 83572547584016)) (node (lf 7969714099905612644488) (lf 1153027620231151792) (lf 1648378493627121710) (lf 12214255651)) (node (lf 123705863954585) (lf 14966972559) (lf 17114783959) (lf 136352327729216))) (node (node (lf 13221601413) (lf 1466419) (lf 14832853147) (lf 3457321)) (node (lf 117110136316053) (lf 106115557187765) (lf 9445746397716005191840) (lf 86871619387416)) (node (lf 1286173) (lf 117111747289221) (lf 141303419314385) (lf 15436374118)) (node (lf 1335331) (lf 1080978823360118928) (lf 17114833147) (lf 1966275))) (node (node (lf 1677795335) (lf 9002857884217955877012) (lf 139103053717709) (lf 3539287)) (node (lf 84022336846697872777953286) (lf 7084401006900703232156) (lf 128108608413863) (lf 138548666662936)) (node (lf 87421577519247) (lf 12175328519692063703106) (lf 2023635) (lf 123157382692916)) (node (lf 127005875298439) (lf 9003002018649834291348) (lf 141304358985919) (lf 123159664394326))) (node (node (lf 918828892453707908) (lf 450613) (lf 123710025195679) (lf 3539303)) (node (lf 7895918115861830975622) (lf 105015642808479) (lf 136905372803303) (lf 10603487262)) (node (lf 53328528793617) (lf 13758931085) (lf 16712114357) (lf 126456051843126)) (node (lf 12685025453) (lf 9076798002144061571222) (lf 70926620958785) (lf 16643981412)))) (node (node (node (lf 1204359) (lf 8781505959783715618958) (lf 136904298930389) (lf 9482770506746634698944)) (node (lf 1220629) (lf 16845873339) (lf 123710025212121) (lf 98965710602256)) (node (lf 972865490711117960) (lf 1153027620096835744) (lf 140203907735727) (lf 1597475)) (node (lf 88521223381137) (lf 6510223439) (lf 16577650871) (lf 1736899))) (node (node (lf 2617434119) (lf 12550856883) (lf 68725987057755) (lf 3547567)) (node (lf 117110136283269) (lf 139100906021045) (lf 6913040483) (lf 100065759117336)) (node (lf 121508719763613) (lf 6912925767) (lf 9445818463007429755056) (lf 1966243)) (node (lf 1466531) (lf 14430150867) (lf 17114816699) (lf 16913031292))) (node (node (lf 84122371432583) (lf 105015642841255) (lf 9298167940976811344076) (lf 3408225)) (node (lf 87421443301511) (lf 106115691405495) (lf 9076870067985174806694) (lf 98966515908636)) (node (lf 7010483411371519295630) (lf 1695939) (lf 2056371) (lf 15772057652)) (node (lf 10920940892388130586632) (lf 103366625961301253300994070) (lf 140204578693311) (lf 136353804124246))) (node (node (lf 113811198713999) (lf 8120705079) (lf 140202833862815) (lf 3375481)) (node (lf 1253401) (lf 7084410014100092207262) (lf 1941739) (lf 105563719991326)) (node (lf 35736342732817) (lf 1695823) (lf 2023543) (lf 136351656640566)) (node (lf 15906218149) (lf 1777753) (lf 141304358969585) (lf 16108011622)))) (node (node (node (lf 1597587) (lf 132503030849681) (lf 1117015867454570708) (lf 3350935)) (node (lf 99516339626131) (lf 16845856923) (lf 123710025113761) (lf 14228258832)) (node (lf 102815008792731) (lf 680003) (lf 140203773255855) (lf 1736867)) (node (lf 123705863938193) (lf 123709085573265) (lf 1153058410315284712) (lf 15033983072))) (node (node (lf 13355786375) (lf 103915996995749) (lf 123709890978005) (lf 3457353)) (node (lf 1237015) (lf 139101174472885) (lf 1892455) (lf 14228324376)) (node (lf 8117414157133615939732) (lf 963883583311200390) (lf 1007699) (lf 2080803)) (node (lf 99517413499013) (lf 14430134419) (lf 114852675792889672658288700) (lf 15034122336))) (node (node (lf 24740957921293) (lf 135801968320663) (lf 9298167940976408625308) (lf 3514795)) (node (lf 118207768879239) (lf 106115691372703) (lf 7047274597) (lf 13087506460)) (node (lf 8191210140627843072142) (lf 1925339) (lf 8389599349) (lf 17047126068)) (node (lf 1532077) (lf 122610110882003) (lf 9445881521099733975230) (lf 126458870415456))) (node (node (lf 114910844559501) (lf 532533) (lf 140202699579551) (lf 3473785)) (node (lf 84122774184073) (lf 106115691421873) (lf 1941613) (lf 117658348077086)) (node (lf 53328528744465) (lf 6375989319) (lf 7986798679) (lf 13087801408)) (node (lf 1433647) (lf 8120901719) (lf 141304358904001) (lf 1966315)))) (node (node (node (lf 10000343173) (lf 132504104607889) (lf 104576584825608357357961242) (lf 3375385)) (node (lf 99516339658901) (lf 68723570860061) (lf 123709890896033) (lf 136349106503696)) (node (lf 981871590655615122) (lf 1728707) (lf 132507192074417) (lf 15033720928)) (node (lf 123708011454617) (lf 132505178579089) (lf 1153058410180968664) (lf 15436636262))) (node (node (lf 11208417415) (lf 846776247694688404) (lf 123709890928845) (lf 3342667)) (node (lf 47832447000599) (lf 103915996946589) (lf 108203214782563847118569510) (lf 126454038577176)) (node (lf 105014166282391) (lf 12101532535098593296452) (lf 2007267) (lf 12080144436)) (node (lf 6912598055) (lf 8117540287063797563540) (lf 9445872513900345131196) (lf 1966292))) (node (node (lf 95118293082253) (lf 1107986125593821334) (lf 53332690001951) (lf 3506533)) (node (lf 100615985488007) (lf 140200686117023) (lf 8121032805) (lf 126454307012636)) (node (lf 53328528793629) (lf 14832771277) (lf 8389566517) (lf 14228570166)) (node (lf 1532067) (lf 122609976631447) (lf 2105473) (lf 138553498501216))) (node (node (lf 7674638256168252850316) (lf 8120606745) (lf 1843297) (lf 3391869)) (node (lf 119307280507017) (lf 106115557105825) (lf 1135039063399415980) (lf 138549069316126)) (node (lf 106113677910173) (lf 16040730831) (lf 16712130791) (lf 12885721152)) (node (lf 11879702671) (lf 66526963769369) (lf 141304224751809) (lf 16644964472))))) (node (node (node (node (node (lf 1204357) (lf 17047715964) (lf 1204357) (lf 1204357)) (lf 12819226767) (lf 136904298930391) (lf 141303956250817)) (node (lf 10403111059) (lf 12819341499) (lf 106390194929471084095537184) (lf 85771570872336)) (node (lf 972865490711134356) (lf 1153027620231151776) (lf 140203907735783) (lf 12215148598)) (node (lf 106113677910161) (lf 16040714383) (lf 17114783927) (lf 138551351017536))) (node (node (lf 11074183301) (lf 12282405043) (lf 16846119067) (lf 3195179)) (node (lf 99516339626117) (lf 106115557187741) (lf 9445746397716005126304) (lf 10200834072)) (node (lf 85837127663781805736280084) (lf 112163408068740) (lf 9445818464107210014896) (lf 1925155)) (node (lf 319523) (lf 1728595) (lf 16980599003) (lf 16643981379))) (node (node (lf 1677795333) (lf 1098981675319459988) (lf 121510330736797) (lf 3391835)) (node (lf 87421443301523) (lf 9298023808194401632412) (lf 131407143297191) (lf 17046896664)) (node (lf 122606218076311) (lf 1695949) (lf 2023603) (lf 12080414772)) (node (lf 819750800901554310) (lf 1761367) (lf 141304358887647) (lf 126458199326806))) (node (node (lf 87420906365063) (lf 3691421721) (lf 123710025162959) (lf 3211631)) (node (lf 7896026205551489900690) (lf 140200551833775) (lf 16108036326) (lf 10940039198)) (node (lf 53330676293663) (lf 15906611405) (lf 16980549845) (lf 12214689846)) (node (lf 15906250925) (lf 9076770979996205891734) (lf 141304359002361) (lf 16912449636)))) (node (node (node (lf 1335431) (lf 1450033) (lf 123709622493337) (lf 9482761497348356702400)) (node (lf 86321931657363) (lf 12819325107) (lf 141302345490653) (lf 100065222246416)) (node (lf 32437673631771) (lf 1597507) (lf 132507191861423) (lf 1335363)) (node (lf 106113677893785) (lf 6510223437) (lf 2039929) (lf 14362001475))) (node (node (lf 9597689991) (lf 12282388627) (lf 68725718605853) (lf 3375433)) (node (lf 6641530511650192507012) (lf 139100906021021) (lf 1053968771877191842) (lf 105563317338136)) (node (lf 103914386137229) (lf 127008023109831) (lf 958547) (lf 16643981347)) (node (lf 1859747) (lf 14698586323) (lf 9372081034554964132026) (lf 2080835))) (node (node (lf 84122371432581) (lf 105015642742935) (lf 8265136760400524181660) (lf 3440993)) (node (lf 100615985504407) (lf 106115691405471) (lf 1908841) (lf 100066027552796)) (node (lf 8191075032088930599054) (lf 1794255) (lf 1728691) (lf 16107601972)) (node (lf 10994736881380318609442) (lf 103367511432038939215151126) (lf 140203773386943) (lf 138552827412566))) (node (node (lf 96217938911367) (lf 450585) (lf 140202699612375) (lf 3408249)) (node (lf 18143619768329) (lf 9371810785588751483038) (lf 1958123) (lf 10603749406)) (node (lf 53328528777233) (lf 5436465223) (lf 8121147495) (lf 138550679928886)) (node (lf 12684992653) (lf 6510288983) (lf 141304358969569) (lf 136354877866086)))) (node (node (node (lf 873787397950718084) (lf 106114751766673) (lf 1008925627905638552) (lf 3449251)) (node (lf 117108525670547) (lf 9224227824150620029082) (lf 123709890961617) (lf 117657408552976)) (node (lf 120407194837147) (lf 811075) (lf 8855513644349823500462) (lf 14362001443)) (node (lf 123708011454621) (lf 132505178595473) (lf 1153058410315284696) (lf 819267))) (node (node (lf 10134610055) (lf 103915996881045) (lf 123709890977949) (lf 3490121)) (node (lf 47830433718291) (lf 106115557073053) (lf 108203214782563847118798918) (lf 117657945423896)) (node (lf 8117414157133615939724) (lf 1035941177349128326) (lf 811091) (lf 2080931)) (node (lf 94569074278532) (lf 8043744303020015894674) (lf 141304224522429) (lf 1736804))) (node (node (lf 42333143965709) (lf 855784546461073558) (lf 1826911) (lf 3539297)) (node (lf 118209782161559) (lf 140200686117047) (lf 8121032807) (lf 14228357148)) (node (lf 1318945) (lf 1053962173398220994) (lf 8121131109) (lf 105565330604086)) (node (lf 1925293) (lf 122610110881991) (lf 9445881521099197104318) (lf 15772418144))) (node (node (lf 6493974569610265067656) (lf 8120705077) (lf 140202699514015) (lf 3506553)) (node (lf 119307280507029) (lf 106115691421857) (lf 139104396091597) (lf 123155906297886)) (node (lf 53330676293657) (lf 7449862223) (lf 7986798647) (lf 14228652096)) (node (lf 7449468967) (lf 5973401625) (lf 141304358772929) (lf 16644923512)))) (node (node (node (lf 11074084997) (lf 864788446912544912) (lf 14967087323) (lf 3473689)) (node (lf 117108525703317) (lf 68723839311925) (lf 141302345474209) (lf 138548129792016)) (node (lf 981886983952629915) (lf 1859779) (lf 132507191877809) (lf 819235)) (node (lf 123708011454609) (lf 132506252353681) (lf 2056315) (lf 1925187))) (node (node (lf 13355901063) (lf 1098981675319574692) (lf 139103322218709) (lf 3359063)) (node (lf 47832446984211) (lf 139100905971885) (lf 128108608643239) (lf 15771828248)) (node (lf 122606352326807) (lf 12101532535097922191368) (lf 2007251) (lf 13087703092)) (node (lf 6912663591) (lf 9003002018649834406036) (lf 9445872513900345000124) (lf 16644735096))) (node (node (lf 112710479126669) (lf 1107989974220062870) (lf 52232909938719) (lf 3359079)) (node (lf 118209782210711) (lf 105015911309471) (lf 8121032805) (lf 16107405340)) (node (lf 35736342749209) (lf 15906513101) (lf 7852564533) (lf 117659958689846)) (node (lf 1053944579064430754) (lf 122609976533143) (lf 70926889590881) (lf 17047486560))) (node (node (lf 7674638256168252850312) (lf 532505) (lf 53332690051105) (lf 3416479)) (node (lf 88520954912905) (lf 141300197728433) (lf 1080994218401956012) (lf 17046945822)) (node (lf 123705863954589) (lf 14966972615) (lf 16712130775) (lf 126456722931776)) (node (lf 16040468655) (lf 8120901657) (lf 141304224686305) (lf 16913399932))))) (node (node (node (node (lf 1335429) (lf 16040583343) (lf 123709622509721) (lf 141303956119745)) (node (lf 14161207443) (lf 12685107379) (lf 106390194929471083827036192) (lf 86871082516496)) (node (lf 972861642219094152) (lf 9445602264933595480224) (lf 132507192058031) (lf 12885426211)) (node (lf 123705863954577) (lf 8781650092566125265038) (lf 16577781975) (lf 17047224384))) (node (node (lf 13221666949) (lf 12550840499) (lf 9224371956933029675162) (lf 3309867)) (node (lf 117108525670533) (lf 139101174472891) (lf 9445746397715736690848) (lf 10939990040)) (node (lf 85837127663781805736230924) (lf 1630279) (lf 9445818464107209818288) (lf 1925283)) (node (lf 1351843) (lf 6107619411) (lf 16980598971) (lf 16644595832))) (node (node (lf 139273) (lf 1499191) (lf 139103053717661) (lf 3318163)) (node (lf 100615582834835) (lf 9298010295745849426076) (lf 9076870068535266394310) (lf 86871887822876)) (node (lf 105014031999119) (lf 1679555) (lf 2056419) (lf 126455917625396)) (node (lf 1035923583015338118) (lf 52232641470535) (lf 141304358756543) (lf 15772336214))) (node (node (lf 96217938927759) (lf 8120623157) (lf 140202833862871) (lf 3244399)) (node (lf 7896026205551489900678) (lf 140200551833759) (lf 16644907238) (lf 98966650126366)) (node (lf 35736342732825) (lf 14832738445) (lf 16980549813) (lf 15772074038)) (node (lf 12684992677) (lf 9076798002144061472918) (lf 141304359002353) (lf 2080868)))) (node (node (node (lf 1597575) (lf 106114751783057) (lf 136903762026649) (lf 3227907)) (node (lf 99516071190675) (lf 12819325083) (lf 123710025212065) (lf 9664225296)) (node (lf 50029859676187) (lf 565315) (lf 140203773452495) (lf 1597603)) (node (lf 123705863938201) (lf 6510223377) (lf 113643749955258445950943320) (lf 14362894422))) (node (node (lf 10134560903) (lf 6863008549520194945170) (lf 68725987057741) (lf 3408201)) (node (lf 7822122132367603810436) (lf 106115557138605) (lf 107598678076773038304280612) (lf 10201096216)) (node (lf 6936696433977169445004) (lf 118211393151111) (lf 1007735) (lf 16644333688)) (node (lf 1351717) (lf 14295916691) (lf 2072701) (lf 2080963))) (node (node (lf 79174032212100) (lf 135802505322663) (lf 9298167940976811344028) (lf 3473761)) (node (lf 118208171548823) (lf 140200686117051) (lf 66527500755045) (lf 105563585773596)) (node (lf 8191210140627843104918) (lf 1925327) (lf 9224480056518695862450) (lf 136351522422836)) (node (lf 1433773) (lf 103367511405016791359471638) (lf 9445881521099734106334) (lf 17047404630))) (node (node (lf 927828394321764486) (lf 991287) (lf 140202699612319) (lf 3424633)) (node (lf 84628054144109948558278664) (lf 9371806279240076607646) (lf 1925347) (lf 13087522846)) (node (lf 53330676293661) (lf 6376005711) (lf 8121147479) (lf 17047142454)) (node (lf 15906349229) (lf 66526963769431) (lf 141304358969537) (lf 138553901154406)))) (node (node (node (lf 4630585349) (lf 132504104607917) (lf 1117015867454570648) (lf 3547567)) (node (lf 117110136283283) (lf 1548349) (lf 141302345474265) (lf 123154966773776)) (node (lf 102814874558611) (lf 1614019) (lf 132507192107185) (lf 14362632278)) (node (lf 106113677861009) (lf 132506252353741) (lf 1121531563521933528) (lf 1597540))) (node (node (lf 11208351879) (lf 134702859460773) (lf 139103053766869) (lf 3195211)) (node (lf 30238650343447) (lf 139101174472877) (lf 108203214782563847118798886) (lf 123155503644696)) (node (lf 8117414157133615890572) (lf 1035945575395639430) (lf 2023669) (lf 100067638165556)) (node (lf 98967120789636) (lf 121510599237781) (lf 139104127525053) (lf 15436775526))) (node (node (lf 86321394720901) (lf 1107989974220161190) (lf 53332690034775) (lf 3375461)) (node (lf 100615985488019) (lf 106115691307167) (lf 8121032807) (lf 117658213859356)) (node (lf 18144022470673) (lf 1679437) (lf 8121131061) (lf 12214362166)) (node (lf 1532079) (lf 122610110881943) (lf 9445881518900173848766) (lf 16107962464))) (node (node (lf 7674566190327676371080) (lf 434201) (lf 8265145767599913156766) (lf 3219847)) (node (lf 88520954929289) (lf 141300197744829) (lf 139104396091565) (lf 16107421726)) (node (lf 53330676293649) (lf 14027448519) (lf 7986667575) (lf 117660629778496)) (node (lf 11879702695) (lf 8120967257) (lf 141304224751857) (lf 16913358972)))) (node (node (node (lf 13221568645) (lf 1080969475564880044) (lf 14832853203) (lf 3522841)) (node (lf 99516071190661) (lf 68723839311901) (lf 141302345441489) (lf 17046831120)) (node (lf 981886983818403986) (lf 1613893) (lf 132507057856721) (lf 1335396)) (node (lf 8264866511433774596240) (lf 1080987069898670284) (lf 8389615707) (lf 1925315))) (node (node (lf 13356032135) (lf 1098981675319574676) (lf 123709890928797) (lf 3408215)) (node (lf 47832447049751) (lf 139100905971869) (lf 131407277777063) (lf 16107372568)) (node (lf 122606352326799) (lf 12101532535098593296392) (lf 2007219) (lf 14228553780)) (node (lf 100617059360903) (lf 9002984002601856041108) (lf 9445872513899808129212) (lf 16913170556))) (node (node (lf 95118293049477) (lf 9076653868811560468630) (lf 123710025195735) (lf 3408231)) (node (lf 118209782145159) (lf 140200551866551) (lf 860261) (lf 136349911810076)) (node (lf 53328528793625) (lf 14832738501) (lf 16980582645) (lf 123157516910646)) (node (lf 7315365933) (lf 9076798002144061571270) (lf 70926889590849) (lf 15435874404))) (node (node (lf 7674638256168252833928) (lf 991297) (lf 53332689952801) (lf 3441021)) (node (lf 119307817394325) (lf 141300197728417) (lf 1135037413930401964) (lf 12080021539)) (node (lf 88521357598865) (lf 16040714439) (lf 16712130743) (lf 15772155968)) (node (lf 12819226791) (lf 123709622509781) (lf 141304224686273) (lf 2081008))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x201e19583ed0791 0x20263d883ef0f65 0x202e025804d0029 0x95612a854504b9) (w 0x8ee11d853f0489 0x97605281b30576 0x4ba406c22504b1 0x772407c1e703d2)) (q (w 0x1962167c2cf05b2 0x14c41e546598cfa 0x14e42df43cb87a2 0xfc41e543d18b82) (w 0x11c41ef45bf88b6 0x1a0431e45c18b06 0xf2c409c62d1023 0xcac26c833d102b))) (q (q (w 0x19ee33e867a902f 0x1614175464b8c96 0xc9240cc5cf0baa 0x15941dc83bd004e) (w 0xa24090481b875a 0x186a40ec131026e 0x11841aa481f9022 0x14f41dd482188d2)) (q (w 0x168c2dc43bb8786 0x160c1f143c38aca 0x23c04f80149047 0x444049812e904b) (w 0x3140658014904f 0xf842a183e69053 0xf9e05c85be87c3 0x16fe2b185671001)))) (q (q (q (w 0xb3616682d703b9 0x12d216bc1810211 0x17a42de482b8956 0x28c1de482d8b46) (w 0x17bc2f28784905f 0x20142fd87869063 0x14dc2cc48319062 0x19dc31b459b8b36)) (q (w 0x20d62d185bc9067 0x20de15985671059 0x164241cc6810c91 0x11cc411483b8ac2) (w 0x1b9c39f87530756 0x1e0a41fc741107b 0x20c440088030bd2 0x198433486409063))) (q (q (w 0xb5428285d09083 0xb9c12a48438b46 0x16141738258908b 0x20e641c863c908f) (w 0x194c32848498792 0x1e1c42387548ca3 0x21362af85949097 0x20ba427c5a30b75)) (q (w 0x28c36a482f8ad2 0x151411f48518d96 0x1ee416787c090a7 0x28c3ad48558e26) (w 0x28c3de48578e6e 0x16ea42dc74f10b3 0x77242ec53f0a96 0x15943de485f83d6))))) (q (q (q (q (w 0x159439f48618abe 0x219605187c090c7 0x159c43148678ea6 0x189c323863890c7) (w 0x1652313c1cd0686 0x15fc2ca46398afa 0x25c114823e8c8f 0x21ae04b801490d3)) (q (w 0x21b60c082db0611 0xef2437c18d0e71 0x161412c48718756 0xafc2b385bc90e7) (w 0x26c04e873e90eb 0x8fa428c85110ef 0x21ee2b48879844a 0x772309c6130c31))) (q (q (w 0x1e9c00a461983c2 0x13d41e8487d8e5e 0x168c43a44498892 0xafc11f487f888e) (w 0x220e16f81dc9103 0x22163a1819b0e71 0x221e3d9819b0ee9 0x22263e1819b0eed)) (q (w 0x1972445c6710cdd 0x153412d488d8d02 0x161412d488f8a86 0x224e2bc85949123) (w 0x225620e835f06a9 0x42a44bc5390ba5 0x5244cc18d0136 0x96a377c6e50dde)))) (q (q (q (w 0x6ac382889b8b16 0x159c440489d8352 0x31c00a4881844a 0xfbc1e5489f81a2) (w 0x1ebc44f876e9143 0x63415c830a9147 0x19fe338867e914b 0xef2435c0ab10d5)) (q (w 0x1eea44ac3bf112a 0x22a63e088a78bd6 0x22ae36285eb0d7d 0xc02456c5eb0f81) (w 0x165a457c1ff03ee 0x179436248b18ac2 0x22d60b286a29167 0x20ce1a188330cc9))) (q (q (w 0x19c632686710c61 0x173a45bc487067e 0x18c419f48b98b46 0x185632680470c2a) (w 0x153a318c0470d05 0xaf40ee48bb8b5a 0x152c2ec48bd8556 0x192e32585b2917f)) (q (w 0x6cc12048c18912 0x231611282409187 0x15ec2b088ab0b25 0xb040ee48ab8986) (w 0x6c425842ad855a 0xb740f381dc918f 0x8944068241047e 0x232e115854e9193)))))) (q (q (q (q (q (w 0x153a466c22b03b9 0x137c25845a58b4a 0xb2c18248cf8362 0x22ae45586b291a3) (w 0xd52424c8490909 0x14a4292837709f2 0x192c24248d38632 0x14e41ea85ce8c97)) (q (w 0x16421eac5930b36 0xcca46ac5610802 0x158420a48d786fa 0xf1446cc5930b36) (w 0x236e261847b0af6 0x164c1ea85610f61 0x237e2d581dc91bb 0x130c2bd88db11b9))) (q (q (w 0x194c31a48db898a 0x187e30b861e8c6b 0xb32329c5610f81 0x5ec1858309056a) (w 0x15ec329859291bb 0x246dc8db0986 0xc0a000c6110c1e 0x13fa307c1ff03ee)) (q (w 0xd76292852906ba 0x53a292c4df0679 0x12429245298226 0x70446682588a4b) (w 0x89411e46118352 0x185e30b8628919b 0xcf2314c4f30b61 0xa8c0ee48e18092)))) (q (q (q (w 0xaec15481dc91c7 0x23963bf86cf0553 0x16a42378115084d 0x23a6012823e91cf) (w 0x18ca475c1e7047d 0x5a436746338cd2 0xb542e848ed82ea 0x237e27888de91df)) (q (w 0x1d52478c26d0eb9 0xa52479c26d04fa 0x168c2e848f58456 0x23e605c86e891ef) (w 0x164a47dc3190665 0x17943e048fd8af6 0x240600f801491ff 0x1dba481c26d1155))) (q (q (w 0x240c46d87690bd6 0x10042cb49038382 0x241e13e8786920b 0xa8c14582850bb2) (w 0xccc1a7837d03ba 0x165c11f81e70802 0x240c0e28225118a 0x6a42bd831910d6)) (q (w 0x22ac26284c3007e 0x22a446d49038ac6 0x1762481c90311b7 0x16c03d490985ce) (w 0x243630287fe9217 0x222487c7870bde 0x17ac3a949118222 0x1d4a48ac74d1227))))) (q (q (q (q (w 0x176248bc7390bde 0x9f448b491985c2 0x22ac13b89031156 0x1584261857b0b26) (w 0x1a0431648ab91b6 0x240e134876e91b7 0x1da48bc2730ee9 0xed42a7491b809a)) (q (w 0x44408b82ec923b 0x23fe47f87be822f 0xef2458c40f1161 0xeac1f1491f888e) (w 0x248e10080749243 0x211a48cc5ab1231 0x22fe06682e7117e 0x238a492c5630b2d))) (q (q (w 0x79c16248e3855e 0x130c45888a8924f 0xed2454c8ab0af6 0x173c3e04929810e) (w 0x14e4204833306fa 0x15ec45885930b32 0x1314261803f0632 0x20ea199c8a91156)) (q (w 0x235c2e74599881e 0x15ec2c983d50a72 0x1314261803f0632 0x15ec329859087ab) (w 0x22a420587c09153 0x130c19983d50fba 0x22a62b1859287ab 0xccc3ee86030ffd)))) (q (q (q (w 0x104449248ab87aa 0x24ae1d583be91af 0x1f5a340c6810cad 0xf5445585eb0bda) (w 0x33412c43338666 0x22ae2b0890487ab 0x52482c20100e1 0x233411f8081004a)) (q (w 0x6a40e0822511c6 0x6d2496c03f0632 0xc2c052892f83c2 0x654158823f047a) (w 0xc0c0c482ee9263 0x7840e781d30616 0x24ce11f8025036a 0x24d62b085630e7d))) (q (q (w 0x102c39f493784ee 0x1ce449cc6070b2a 0x2ba49dc57f04ee 0x94040893d9262) (w 0x894471823f119a 0x1e7c494854e927f 0x24a6278835309de 0x2506008800d01c5)) (q (w 0x10142058929127e 0x181c16982d10b2a 0x1dd249fc2250afe 0x15fc2ca89438816) (w 0x251e2f68786928b 0x96c12b893f128a 0x15fc49b893b044a 0x83c471493781d6))))))) (q (q (q (q (q (q (w 0xb3a49dc309060a 0x2526182830b042a 0x15e42ca840b0eb5 0x252e30385630ede) (w 0x8f231cc4050c71 0x7942dd854b03c2 0x207e40f80ee929b 0x3ba499c9330479)) (q (w 0x15e43b7494f8116 0x1cdc4a588f292a3 0x9b413b893712a7 0x25562c28802926f) (w 0x43c313495784ae 0xb54401410d821a 0xa0c136876b0c4f 0x9b43b5822512ae))) (q (q (w 0x1e0c14182770e9e 0x1ef249bc283126e 0x24fc12b49578ad2 0x1584205859492b3) (w 0x138c301859292b7 0x74c176495d8af6 0xc071495f839e 0x8940724961800a)) (q (w 0x158c0f3823f0452 0x25844a081b7036a 0x259602d813692c7 0xc140fe81e30441) (w 0x181c31c49678612 0x25664ac825a92d3 0x119c3a9496b844a 0x158c3a0840507be)))) (q (q (q (w 0x1d024b6c57f0a7a 0x1ec24b4c73912d2 0x181c31c85950816 0x23a4466496f8afe) (w 0x251c31c48e9844a 0x9dc4b6896f0eee 0x1ef41ff892a92db 0x96406c887d0052)) (q (w 0x8fc47181bf03fe 0x8943fa81a90482 0x2ac3de49718b16 0xf924b9c74f12e2) (w 0x25d62c580d90766 0xd540ca84410269 0xec423280af0242 0x25d41f283e10756))) (q (q (w 0xffc3de49778b16 0x77446681e912ee 0x7fc16982cb11c6 0x1e9c3fa81a9101a) (w 0x36443e49778b16 0x25c44b989770076 0x8ea4b8c74f01d6 0x174a4b9c30b03c2)) (q (w 0x25de2c582d508ce 0x1d3c3e5895712e1 0xa0c13b896d0f06 0xa0c313496d926e) (w 0x25c64b081b48c4f 0x1e0c1e280eb0312 0x17d4401497983ce 0x25e44bec30912f7))))) (q (q (q (q (w 0x90411f88e303ee 0xec3de856910d6 0x1e9c3fa81a904b2 0x2554435c2250f06) (w 0x9dc3c1874f0c4e 0x189e4b689370506 0xc2424885d70f81 0x102c10181f703fe)) (q (w 0x15fc30385630b2a 0x153c04183b492f3 0x238c27883530f3e 0x158c2bf88cd118a) (w 0x1fdc4714083844a 0x2e4378497f8566 0x1874169815501de 0x784334880d0616))) (q (q (w 0x6d404586230102 0x23a411f81cb015e 0x6bc3dc88e30092 0x71c25e89310106) (w 0x6a40dc80eb12f2 0x22a42668225078a 0x158c2ca840b07d6 0x8fa041c57f0c0e)) (q (w 0x16542058225127a 0x12f62bf86070ac6 0x13c41a984ef1239 0x3c0df84bd11c6) (w 0x102c041800b0006 0x3ac2b182250b2a 0x181c2bf83c50352 0x12f62b0873e8107)))) (q (q (q (w 0xa9615282b503b9 0x174a30ec4bd1271 0x15fc30e491d88d6 0x20e13b80830c3b) (w 0x2512425c84b0dd5 0x20c39c89470ac6 0x9dc49b896d0c4e 0x2cc05c884a8c4f)) (q (w 0x24c64a385949097 0x74c11381b50479 0x189c4a9876a926f 0x189e136828304ee) (w 0x24e63b5894b0e6d 0x24f6136828304ee 0x25642b1808312dd 0x894075857f0ac6))) (q (q (w 0xdf42338338928b 0xec10181c10bae 0x17d416a880d04ae 0x1cbc40181dd0b0a) (w 0xabc15189450fea 0x24f418c8283044a 0x25a429c89768673 0x38a4a9c6070e82)) (q (w 0x152c116803d123a 0xf14041825704aa 0x15fc30382d512a6 0x24f419c874f0ea6) (w 0x189c141827701d6 0x8b401e80148673 0x62412b825512c2 0x254c18283c50106)))))) (q (q (q (q (q (w 0x1d4c2bf860705aa 0x9dc075874f0e02 0xce431383190506 0x158c2bf896a8107) (w 0x24b429c85d0927b 0xec0fb81c7098a 0xb54406830304ae 0x1cbc40185850bea)) (q (w 0x20c11289450fea 0x24e419c86270506 0x20e136828304ee 0xce601e803f04b5) (w 0x2334040802510f9 0x12e2262c225047e 0x25743c0492d8a6a 0x1e0c13b87390ac6))) (q (q (w 0xcda49cc0830506 0x24e44988319080a 0x15fc2b182250672 0x20c3c1873911e6) (w 0x20e13b82830c4e 0x47a313c1ff038d 0xc408449398846 0x96419c8626928b)) (q (w 0x189e06a83e504b6 0x251c2ca85610ee9 0x251e04186ad0822 0x27c085801d0481) (w 0x20a60c1882912a7 0x251c4acc5790f0d 0x25a61088308928f 0x10444b5c40b0d65)))) (q (q (q (w 0xa924b6c6070b36 0x25be184830b05a2 0x8440ee82a511a1 0x1aca468c96f042e) (w 0x25ac2ca49778ac2 0x181c4bcc97712d7 0x260e2bc86c49303 0x15fc4a849819302)) (q (w 0xc2c10b82cc930b 0x19a43304987860a 0x6d443382408cc3 0x15e43038933055e) (w 0x15140cd89530afe 0x15e439a84110a6e 0x15e44c282630ea6 0x24ce4a380831302))) (q (q (w 0x189c44ec0d51139 0xe4423284a68c4f 0x174428d830888cb 0x98c3ad87c105aa) (w 0x66c4b684e50e7e 0x16542b185610a72 0x260420886071266 0x71a499c083128e)) (q (w 0x9640d481f701a2 0x12fc12b494784ae 0x1eea4b6c2d50ba2 0x166c2ca856109c6) (w 0x26062bd86070822 0x130e1f284c304b5 0x2cc12d498581aa 0x6c02749898372))))) (q (q (q (q (w 0x424082825b0062 0x263627187fe9317 0x263e084801b0209 0x166a4c8c4290775) (w 0x2656301899389c6 0x90411f8285124d 0x26044ca8780924f 0xc224c0c9330822)) (q (w 0x257435f499583ee 0xb4410b81dc932f 0x2666182830b0596 0x95a4bbc977132d) (w 0x26044bb49978382 0x19ba499c0831266 0x19be2c785b30cfe 0x7dc2eb84910611))) (q (q (w 0x16142fa82570406 0x238c11286c505a2 0x9bc35586a70d7a 0x19fe36082790d52) (w 0xf2c4bbc8110cd5 0x266e1f9832b0b1e 0x38c04088950d65 0x1524234846b08ce)) (q (w 0x6fc2e885d70a72 0x17d440682570406 0xb4433f86c50b0a 0x1af435886a711c6) (w 0x1aa413786ab044a 0x1afa33fc6c104f2 0xf3244ac60f0c12 0x1b124bbc58f12ee)))) (q (q (q (w 0x225412b899d8b0a 0x9bc355822505a2 0x77244ac2790d52 0x44c14a499f8596) (w 0x161416a82569343 0x1aac11286c51347 0x269613c86a904de 0x1b124d3c31f0961)) (q (w 0x9bc35589a985aa 0x7411d49ab8d82 0x44c099401b8036 0x1aa42b486b28227) (w 0x26be3608279135b 0x542c480811019 0x267440649b1838e 0x8fc01289b10076))) (q (q (w 0x26944d589af119a 0x1aac112867f112a 0x1b0413c826f0d52 0x20c35386b10d5a) (w 0x27c0da40839266 0x894466823f03c2 0x2256137875a8cff 0xc4084840d1006)) (q (w 0x17d433f81c50076 0x66c4578301060a 0x20940df88e28603 0x28c3c587b90eb6) (w 0x19fe2fa880304de 0x7dc457c7b911c5 0x28c0cd867f0612 0xd4445d467f8602)))))))) (q (q (q (q (q (q (q (w 0x1ffa45dc31b063a 0x7dc184899d8c12 0x10344a949a58336 0x238c3cf8929113e) (w 0x66c12980d5134a 0x154c3df4929844a 0x24ec33985db0b1e 0x71c31181d90cd2)) (q (w 0x162427081cb009e 0x1034020801d0ad6 0x414080880d07d6 0x6be0d781b90336) (w 0x238c46f84ed0ba1 0x24a42fa830903ee 0x72e157819b04a6 0x72c0808031035d))) (q (q (w 0xacc0cd82250482 0x8a448083be835f 0x18243b441cb8a9a 0x238c0fb83090c47) (w 0x66c13781af0ece 0x238c0fb897c835f 0xc0433f81af0fea 0xc40e241af8336)) (q (w 0xc0611f8101044a 0x1fd4471819b10b2 0xec0e2466983fe 0xc020e2c1ff049a) (w 0x8c43b388e310ae 0x19fe0e281ff0336 0x13c427585bb0fed 0x233418581e103ba)))) (q (q (q (w 0x101c08447f792fe 0x153c41283b50062 0x13c41a984ef0f3e 0x23c05181e103ba) (w 0x66c18088cd0616 0x1fe447143b5844a 0x219418043b5876a 0xb2c12783b505ee)) (q (w 0x19a4137867f05aa 0x66c0d781ff038a 0x1d6c11289a2835f 0x7163de87c104de) (w 0x1a0431e424f881a 0x93e0d7824e8603 0xed63fa826f0ecd 0x1ef230cc1f90c31))) (q (q (w 0x784122463d881a 0x1862334c2af0616 0xc2c11f8245044e 0x19fe206875a848b) (w 0xb2c2d786010fed 0x28c0e2468185a2 0x22ea0e2c19b020a 0x71444f82510f3e)) (q (w 0x254c4d182cb0d02 0xefa0e2c19b044a 0x228c12a42518146 0x8944d18953038a) (w 0x7720e2c26f0336 0x27c0fc894d126e 0xacc18282450616 0x1fde0cd876d0d03))))) (q (q (q (q (w 0x1fdc13786811001 0xbc449983b50336 0x1fde13788008d03 0x24cc34086010eda) (w 0x24cc3fd460185e2 0x42a340c60905e2 0x22ee0cd823110ae 0x240612089530369)) (q (w 0x9bc3b441cb8396 0x1a0630486811253 0x160426585470ba1 0x8c442d810a92fb) (w 0x24bc11d49a58336 0x24cc31e89a4925f 0x7f418449a585e2 0x160c23382cf0bae))) (q (q (w 0x15a41d582509357 0x66c4d58802935f 0x1fea4d5c8e3055e 0x3a416683090422) (w 0xbc0cd80051356 0x13fa4d5c8e3055e 0x26c629384a906ca 0x81c4d8839d009d)) (q (w 0x17424d8c2110612 0x26c43fd49b383fa 0x66c15788e31356 0x24ba4d5c02f0b5e) (w 0x66c4d5830b0036 0x14c086492f81e6 0x14e0ab8125024e 0x24cc34083b5125d)))) (q (q (q (w 0x149a086c9a505e2 0x4961088309040e 0x4340abc85b0209 0xbc4499819b0462) (w 0x43617889330c7a 0x72a1a0c0470681 0x15a40828669005e 0x66c118875b10ae)) (q (w 0x238a0e5c8bb0eb2 0x19fc0e546698422 0x436340810d04de 0x16fc340c26f0ed9) (w 0x43608686010ace 0x1806168899504ad 0x6c4a988e30a6e 0x894082810b113e))) (q (q (w 0xc44d1880290af 0x27c412889f0212 0x22ee3d382250336 0x66c45d897b10ad) (w 0x24cc31e87a70fea 0x71242bc10d05e2 0xbc4499853704a6 0xb2c30c48bb821a)) (q (w 0x238c182830b0476 0x66c08288bb0c02 0x71245dc10d044a 0x4341788933035e) (w 0x262c12388a2835f 0xb5416581dd042a 0x238c04f83050616 0x6bc29b86011176)))))) (q (q (q (q (q (w 0x66c086822510ae 0x14e429b88ee838b 0x15a43dc81c49147 0x1f820e2c857035e) (w 0x17d43e048bb89ba 0x6bc2b481c511df 0xb543e041af90ae 0x1ee44718305038b)) (q (w 0x23bc29b82250c02 0x66c0d7840d049e 0x43608682f11266 0x25ea0d7c1c304b5) (w 0xb44471424f8c0e 0x18f242bc30b0612 0xb543fc463d8822 0x23be0cd830910ae))) (q (q (w 0x83447785f51339 0x158c4ab48ef821a 0x18e631c8802925f 0xb3407480051361) (w 0xbc15782b311c6 0x16542a288289267 0x7643cf87f505de 0xa8c18486391266)) (q (w 0x7660cd810b0616 0x76416788930fe9 0xc2c1578309125e 0x151448041d98336) (w 0xabc49787fb0b2a 0x83447781d90616 0x1f020ecc10d0336 0x8e43de85950af2)))) (q (q (q (w 0x66c18581d90146 0x4120ecc10d041a 0x2192177c19b10b2 0xc2c11c85950af2) (w 0x414177820d0336 0x436086819b03b2 0x4320ecc32b0975 0x19c0a9410d849e)) (q (w 0x43631e810c8473 0x9bc33f86230395 0xbb2086c8ef021a 0x14140e341cb850a) (w 0x16142e882570a16 0x230a127c2df0516 0x227c12782c512ae 0x8943d380f101a2))) (q (q (w 0x1dac0c788030b5e 0xbbe086878304d2 0x8c4177885b020d 0x124c29c881885df) (w 0x79c0f785270482 0xc40e382c50a0a 0x203412d828505ca 0x161417780f701fa)) (q (w 0x9a43b582251006 0x1e0c0c781830b5e 0xb9444140fd821a 0x3444ab84c48307) (w 0x6cc018804e85df 0x77442d823b020e 0x203412d82e505be 0x3f417788030b0a))))) (q (q (q (q (w 0x1dac11287f50462 0x664086878304d2 0x13160eb82c481fb 0x8ea10ec1e3043a) (w 0x203416f861910b6 0x87417788030b0a 0x1dac3fa823101fa 0x63c0cc85af04d2)) (q (w 0x3f63fd810d0f06 0x1e9c44f895712a5 0x3f41188157044a 0x4343c182690ed6) (w 0x876101825681fb 0x16142d182e50ba2 0x20340ff825a85df 0xbbc4014623844a))) (q (q (w 0x1fd415e82ab03ba 0x1e0c134876b044a 0x18e607e8801021a 0x20342dd82df10bd) (w 0x200c2c285a305de 0x18e411f823d01e2 0x9a43b582250fea 0x16fc400810d0f06)) (q (w 0x227c0ab463981fa 0x3f42df863912a6 0x1dac11287a70462 0x3f6086878304d2) (w 0x9fc0abc5690ee9 0x123c1b488208b7f 0x93c2e984fb0926 0x161416282df0516)))) (q (q (q (w 0xaac17781dc8517 0x230c01080290516 0x1dfc3b985bf0482 0x9fc1378755044a) (w 0xa2c0ab823e8517 0x9fc1378755044a 0x123e25584b68517 0x1e1a249c589132d)) (q (w 0x209444f818f0516 0x9bc3aa877301a2 0xa2e07e827f021a 0x227c145815712a5) (w 0x9bc3aa82250ee6 0xa2e08680fd04fe 0x72a25bc5891019 0x9020e5c80d0c46))) (q (q (w 0x28c3ba44fb91d6 0x20340c1822509f6 0x208a2dfc77f0b0a 0x55c2df463988ce) (w 0x9fc13787550f0e 0x3f6145810d01fa 0x15e408689030f0d 0x3f42b185950afe)) (q (w 0x1e1c2f8878081fb 0x200c2f887fa82af 0x3f4086815704fe 0x180c2f687fe82af) (w 0x1d5207ec15701fa 0x1daa0abc78304de 0x55c13f828b84d2 0x954100815282af))))))) (q (q (q (q (q (q (w 0x7dc12a45bf85c6 0x19fe0c1880c8c7b 0xcac3cfc4ab0971 0x3f420687749033) (w 0x241448d410d821a 0x174c410846900b2 0x87a02cc58504ae 0x23240e5482583c2)) (q (w 0x20a6112823f0c46 0x206233fc5850cfd 0x9fc3de48198ae6 0x3f4208840d021a) (w 0x904233897081fb 0x238c10188a30bae 0x215c1818189055e 0x17d416a85851346))) (q (q (w 0x89435e820d0d8a 0x80c23385d6821b 0xec0c488e301c6 0x16144d188570606) (w 0x20436285f505aa 0x89435e820d021a 0x21663048998821b 0x217e16a85851019)) (q (w 0x1ab4355810d0d8a 0x3f4041828304de 0x15fc2b18930821b 0x22f2432c10d0f06) (w 0x1742441c22505de 0x250c43248c391be 0x21aa432c10d0f06 0x191a129c2d104a6)))) (q (q (q (w 0x23262b1886b8c0e 0x94c2eb84670f95 0x268c18188e30406 0x200c2fa82d50b0a) (w 0x94e11286c10fea 0x38c04089631189 0x24fc184803b0312 0x181c49e88c9080a)) (q (w 0x83443282530ac6 0x62608680fd0106 0x94e018803700e9 0x1eea202c85f1005) (w 0x2bc00581c712ba 0x23a411f830b032a 0x2324311840b115e 0x158c303893d0afe))) (q (q (w 0x8940c48865080a 0x43407e8083041a 0x2be47986ac8107 0x1b040c4c26d0ed5) (w 0x39c00580e4832b 0x158c303896a81cb 0x9b44a540e79306 0x20c057819501ce)) (q (w 0xcf2041c0fd021a 0x25aa073c65d11b6 0x15fc2b186bf0c06 0x9a4355827f0d82) (w 0x20e041827d01fa 0x227207ec03b04ad 0x268c39a410d848e 0x10160d481ab032b))))) (q (q (q (q (w 0x158c12080a30e25 0x1014382826f0e5e 0x20c38481a70356 0x1cbc49e8704880b) (w 0x1014353828304da 0x101604181a90e12 0x165404d85f90589 0x10442bf823d0482)) (q (w 0x1cbc35387050ac6 0xbc413f827d04d2 0x6ac0d381db080a 0x962041c08303a2) (w 0x774115824f01a2 0x93e0f182d50422 0x8841df854d0c01 0x284085880b003e))) (q (q (w 0x52202c0c7113e 0x263c12a80910062 0x93c20281050212 0x1d4c16a830903c6) (w 0x1cfc206874b0e7a 0x19762fa8752880b 0x11ec4428739080a 0x101613c808304fe)) (q (w 0x9e420285850ea5 0xa9c0ee44058106 0xe6402c480b856e 0x78c127889f0442) (w 0xc2412c88210076 0x24742e989a30c02 0x14e429b85f505aa 0x1ce420287530a7e)))) (q (q (q (w 0x1cf413f847b110a 0x16604182790e96 0x221439c89990e99 0x9e43a5827f08f6) (w 0x1ce432e80590106 0x166041827904fe 0x10160e781d7058d 0x7f432ec54b0ba1)) (q (w 0x208616a83090c02 0xc240f1824f0441 0x17d416a8821060a 0x284085804d1006) (w 0x1fd444f87bd081a 0x9cc3c1819b0f4e 0x88602c80830e9e 0x93e168863d0611))) (q (q (w 0x202c0f1822b058d 0xc141848259054a 0x1fd4127880305aa 0x1d3c13987830336) (w 0x25ec11080590106 0x20c3a782730f06 0x204c19f422180b2 0x18f600f83be858f)) (q (w 0x150c29b80a10216 0x204e19583c88f4f 0x16602c89550441 0x16542b080830e7d) (w 0x66c48b82218afe 0x10442bf85950ac2 0x9cc3c0482180b2 0x17b4301875310cb)))))) (q (q (q (q (q (w 0x164041819b1042 0x16420882209043 0x15fc2ca8561122e 0xc22110c0590822) (w 0xbc44c0820d038a 0x10442ca85610442 0x83641080590afe 0x8342f680830ea5)) (q (w 0x9cc3c3422180b2 0x181c2f682211043 0x1cda02cc059041a 0x8863a7820d84de) (w 0x9e444ec2630ed5 0x1d4a110c221113f 0x1cfc2b085950af2 0x88413487390c0e))) (q (q (w 0x88420880830e6e 0x1652457c08300b2 0x181c3ad856112a2 0x88413982630eaa) (w 0x20c11084110106 0x1d3a02cc059115e 0x1b02457c6a90506 0x236e13c88c984ee)) (q (w 0x187439b48af915e 0x1aa413e826d0e72 0x18760418059115e 0x1aac303857f12f1) (w 0x9cc13b82630d5a 0x20c02c88af0c3a 0x1c240ca870480b3 0x6a4380827304c6)))) (q (q (q (w 0x16604180590356 0x237a041c56f1005 0x6562eb85d30a16 0x187611280cd108d) (w 0x19a642b86691331 0x23ae15782170615 0x237c0ee82e10ba5 0x152c27585ba91df)) (q (w 0xacc182823f048a 0x17542a085d6848b 0x89411480e88bab 0x840f481b48baf) (w 0x240601b890483d3 0x7220f4c1a703d1 0x6ac11741c98352 0x16b627885ac845f))) (q (q (w 0xcd228ac4ed0a29 0xc7425643358632 0xc9618b8324895b 0xcda0e3c1a9038d) (w 0x13ac27e43378632 0x13ae27584fe89fb 0x6da0dac1a70369 0x158c46641b7834e)) (q (w 0x24162bf880c89ff 0x231246ac57d11a9 0x15fc45448c58ac6 0x22ae2be88aa9237) (w 0x186248ec403135d 0x13a42814619834e 0x239638488e48a07 0x9421eac57f07a9))))) (q (q (q (q (w 0x134440c42518ad2 0x201e2b988069033 0x2532467c55d119d 0x1624308492f857a) (w 0x7560ea88d28c23 0x24da425c0bb1095 0xd4440d48d383b6 0x24c62c389849037)) (q (w 0x25b2499c5731335 0x91c31349378b0a 0x73631281cc8c4f 0xd0a312c6370685) (w 0x191420d43438c76 0x18ac310441b8cfa 0x73633b81cc8c43 0x52312c6770c49))) (q (q (w 0xc6c00a434b8696 0xc5e18b80148637 0x52315c70b0029 0xc6400a430d861a) (w 0xc7618e80148633 0x521a3c3470029 0x1e5c00a435186a2 0x18ee3c580148c6f)) (q (w 0x52322c7730029 0x1ebc00a46778f56 0x1c2e3d180148cfb 0x523b9c78f0029) (w 0x1e6c00a47598eb2 0x1ac635880148f17 0x523c7c7930029 0x1a4400a473d8e7a)))) (q (q (q (w 0x5636980148d23 0xd52009c01306a9 0x241aa46d38e1e 0x3e00783548013) (w 0x12b21aac7270da5 0x68c31544ad835a 0xc36386830c8c57 0x23a218ec1ad0639)) (q (w 0x1c7c31b46d38ac6 0x1c3e389863a8c6f 0x19da322c7090c89 0x1cd433e46778e62) (w 0x1c2e395870a8cfb 0x1d62393c7170ee5 0x1c8c3c547598e0a 0x1ac635386b08ee7))) (q (q (w 0x1cf23c5c71b0f1d 0x1a24348473d8e02 0x5636480148d13 0x952348c567125d) (w 0xd2440d46118c22 0x1e4e26a89328f1f 0x6d2313c58b0c4d 0x1e5e12084fb003a)) (q (w 0x24007801310f9 0x31c18b479b8fea 0x11a400747a381a2 0x7bc2de47ab88c2) (w 0x21ca40dc4fd0f5f 0x9d439b48e98306 0x81c175492f84d6 0x24ce2d188b90ba6))))))))) (q (q (q (q (q (q (q (q (w 0x1b2a49ec4db0fcd 0x16e249fc29d053e 0x155c3a2481b9036 0x136c3a249438aaa) (w 0x253616c83089297 0xc141078215133d 0xb4418442158616 0x255618f83c092a3)) (q (w 0x255e0fc820500e9 0x89c4aec0250479 0x7e40ee88d391a6 0x91418583050d22) (w 0x8ec0f48136848b 0x25b60f584fc92d7 0x16f411e897186ca 0x25e62a085450b76))) (q (q (w 0x15f42b084010b29 0x26062d185d292f7 0x91615985670489 0x8fc01281eb0369) (w 0xf442de854b047a 0x89c469823e9307 0x123e0de848e91a7 0x1b324c2c2271341)) (q (w 0x26024c5c68d0322 0xb6c374498f8b06 0xb5437e49958ede 0x1e6a4cac99505a6) (w 0x169c2de499788da 0x11cc16d898e9337 0x7840da499d8bd2 0x267e014832483c3)))) (q (q (q (w 0xef24d0c1bd0971 0xd942de49a58152 0xd9421b879a9357 0x26be2d1884f0b7a) (w 0x19124d8c0ab0779 0x26d6004800f0026 0xc1a4dbc5e91301 0x8c19249b985b6)) (q (w 0x2a409b83c106c6 0x16842d949bb8ad2 0x213a14dc29b0b43 0x17cc4dc49bd8bd2) (w 0x26fe2f388b89373 0x14924e0c2e71301 0x652292c311061e 0x17cc16a8303055e))) (q (q (w 0x37c06c86769387 0xa6614c85a0938b 0xdce1b983750969 0xdd62b382b310f1) (w 0x1dd22d0c38f0905 0x233243fc78710fe 0x1e624e3c5670566 0x1e843b887ad1086)) (q (w 0x152c2de48438f52 0x17a43c049c98486 0x17fc3ff49cb8bce 0x27224e5c9cb0f0e) (w 0x14142ea49c98ace 0x273e2b487be939b 0xcfa3cfc56d0f3d 0xe2c19f49d18092))))) (q (q (q (q (w 0x274e01483168717 0x6d24eac1c104bd 0x141430649d789ee 0x273a4ecc5d30bb2) (w 0x162c40649cf8ace 0x2776055867693b7 0x25fa4efc6350ce9 0x274a4bfc2b30e62)) (q (w 0x1dfc4da49d3834e 0x178c2ee8784936b 0xefc1af845093c3 0x19ce330867293c7) (w 0xaf44f2c4f7109d 0xe5403d49e78ace 0x179c41a49e980d2 0x85c18348358ace))) (q (q (w 0x17cc16d817b032a 0x141c0e084c8860f 0x27b62f389e693d7 0xb544e182170329) (w 0x1c9a4e1c5f30b0a 0x1f1c0098009001e 0x27c6169830293df 0x652247c575091d)) (q (w 0x230a4f9c5f3059e 0x17cc10b8211059e 0xac4054887893eb 0xd7c19249f78ad2) (w 0x27ee1de83bf13f3 0x23ba4fec005012e 0x279c4c788b9040e 0x233436981b493ff)))) (q (q (q (w 0x13dc2dd4a018ac6 0x153a501c1dd117a 0xf5c25689050b96 0x246c2ca84e307a6) (w 0x8942be85630bd6 0x72c4af8a008b97 0xf4c2a741cb920a 0x172c2ca84f109de)) (q (w 0x8942be85630bd6 0x172e30b866287a7 0x185e1d584010779 0x213a331c3bf13f2) (w 0xddc1cf49f98bca 0x51c09d8076940b 0x51e21884848277 0x281e10b821103b9))) (q (q (w 0x282627885cf0ff1 0x282e0d581a70479 0x1a4a504c4ed1411 0x279c1674a0d871e) (w 0x283e2a5824093cf 0x1ea508c33107c9 0x3c3854a138426 0x12b250ac7f30026)) (q (w 0x257411f44ad89de 0x1e042f087fc92bb 0x28661038514942f 0xc6a50dc9ab13f1) (w 0x17409b4a1d8766 0x288628585d0943f 0x288e27a84430785 0x289628582e90ba1)))))) (q (q (q (q (q (w 0x8fa500c8831401 0x13fa513c0a90552 0x220c50085bb03d6 0x28062b185e50b46) (w 0x28a60f4854d0485 0x8f205bc0b70de5 0x15142dd895d13ae 0xd8419246f38a82)) (q (w 0xdce1b9848693af 0xdc61b8836d0969 0x1994281437386e6 0x1f400c807a9457) (w 0x28b623683de8033 0x14c629885330cdd 0x1934297888b0b1d 0x1322337c4850c96))) (q (q (w 0xcce2bc84c70666 0x16b2264c0850241 0x1652148c5c30522 0x113a2e1c57d0812) (w 0x19d2227c4530692 0x17e442644538ca2 0x17b62f68892909b 0xe0e1c1803500e1)) (q (w 0x25ca517c561077d 0x25ce2fa82cf055e 0x163a518c58511ed 0x15fc4264a3389aa) (w 0x281c4a8484d8822 0x25464cc82a71016 0x27d20d7c589035d 0x224a51ac5810a0a)))) (q (q (q (w 0xc408348938bde 0x20e41e64a3784b6 0x148c5024839890a 0xd2403181f900f2) (w 0x11e44af81a105da 0x8ac12a85c70282 0xce4197803f0072 0xe61d583e507c6)) (q (w 0x155c21882a10cdd 0xc0c28b89bc80c7 0xbb647b850b1016 0x2542197c5e911ed) (w 0x13408545178bfe 0x157c2fd85948a47 0x157c2fb85948aaf 0x35444783e492a3))) (q (q (w 0x257e1be8334911f 0x12c0bf80cb0211 0x23ac1678304940b 0x1bce37989789473) (w 0x42a4bcc0290369 0x8ea51dc105005e 0x7c014810b05fe 0x28fe2998838947b)) (q (w 0x17cc4364a418c96 0x291627d81b49487 0x16240e34a478482 0x114c2404a498402) (w 0x292e2b7845b0b1e 0x201a526c569047d 0x138c2c9492d925a 0x7dc03a4a4f8af6))))) (q (q (q (q (w 0x81c10e4a5180ce 0x294e1d583e4843b 0x8942bf80fd1209 0x38c017807881fb) (w 0x4f41eb819f0706 0x29564f382ec8707 0xf2a52bc3890a4d 0x19744d14a598656)) (q (w 0x296e0e085110cbb 0xc0a52ec03b038d 0x7941814a5f8a42 0xf2c42084b894c3) (w 0x96412b80b30372 0x6d400d807894c7 0x15e44c04205840a 0x174c10e88de94cb))) (q (q (w 0x71a533c1830baa 0x13ec4bc4a69897e 0x87453489a294d7 0x164c2e985d50a96) (w 0x17bc44b857f0bde 0xffc43848978afe 0x29b60fb81c694d3 0x294a537c62d067d)) (q (w 0x5140984a7181be 0x2ec1e74145827a 0x29d630187a094e7 0x29de1dc80270779) (w 0x8a44e94a798ac2 0x1e2253dc23b047e 0x15e43d64a7d8816 0x2a0628585d494ff)))) (q (q (q (w 0x20e622d815b1071 0x173a541c39d0949 0xcf2542c5810a0a 0x11a42ea49df93be) (w 0x241864a878a12 0xfdc3c84a898026 0x2a362c383e49517 0x2682547c1810209)) (q (w 0x1d5a4d0c3150622 0x11d42ea4a9184de 0xadc2dd4a938a12 0xc5418788c6952b) (w 0x28962d18a24918f 0x2a5e1f1837d07c9 0xf8a54cc19b0209 0x1e2254dc57d0802))) (q (q (w 0x17945324a9d881e 0xef41af83be94cb 0x278e4f183bc953f 0x1702550c5eb0f41) (w 0x13644d045c1865a 0x158c11f45758aea 0xa4c14785d29343 0x1044303859a851f)) (q (w 0x15ec27185908527 0x16442b087889547 0x2a961d587888b23 0x2a9e1ef803d07c5) (w 0x2aa62be83ab0802 0xf9246ac8d50f11 0x2a843d64aab8076 0x173c50c85d29543))))))) (q (q (q (q (q (q (w 0xc441f88a729433 0x1eb2556c5770626 0x27448f4aaf8bd6 0x9bc3d2491f8aca) (w 0x8a41d980889563 0x2a22114c0c9011e 0x149a1d9c79d001e 0x277c2c741f983f2)) (q (w 0x109a4efc30f0622 0x1752544c4610b52 0x1eb2559c37906f6 0x2ad62b185ed8bda) (w 0x2ade27185750f31 0x16462bd84e30b21 0x19644678ab50e75 0x1e643ca85750cbe))) (q (q (w 0xc5418787a10b22 0x29d454887a50eae 0x2a9a2baca910f4a 0x24418645918762) (w 0x1e9453e8574861b 0x28418645759522 0x158c53f8594861b 0x197c32c88cf0e76)) (q (w 0x1e5418a8757156e 0x1e84557830f0f42 0x2a842cc8788862b 0x1e3218aca7f062a) (w 0x2a7418a48cf91aa 0x18cc2928794862b 0xfe43ab8aad0c82 0x15d43c883150d5e)))) (q (q (q (w 0x14963d08aaf119e 0x149426680e7156d 0x1d5c18783110092 0xc5435783f90f42) (w 0x2892073c5750f22 0x179c4ff43158bce 0x15d622d84848a4b 0x39e3ab80e71561)) (q (w 0x1d5e051840310e1 0x1bb2438c3b107c5 0x251a467c79108b6 0xc2451a8a070456) (w 0x1c343d6858505aa 0x23562ed80e70f3a 0xe24ffc0d1146d 0xe6084825505f2))) (q (q (w 0x2aa4019803f091a 0x1236068857f14e2 0x6660cc817f119d 0x1cea467c58b04bd) (w 0x23543d04a2584ea 0x7d428148d58336 0x157c2f28594946f 0x1bb428288be94eb)) (q (w 0x162422a845b0f5a 0x178c42148bf81ce 0x1e642c485db0bba 0x136c2c7484381ce) (w 0x2044335884314fb 0xc443cc88bf0792 0x15542b787a10626 0x2114376479987de))))) (q (q (q (q (w 0x1eb422d80b30372 0x22341e483cf0f3e 0x39c18983111022 0xc4e26783ef0ade) (w 0x1e242b2858505d9 0x1ea43b887ad05aa 0x163c2ed85dd0bc6 0x1e6426783130cd6)) (q (w 0x1c342b7855507de 0xc4e3d080e70f3a 0x1bb62b0840f0b29 0x39c2bf85eb0f12) (w 0x17dc2c947998f5a 0x1e643d248438abe 0x1e663ca87a10626 0x177403184450da1))) (q (q (w 0x10740aa87a90766 0xefc1dd81050aca 0x115448e873b07ee 0xeac1f183e506fa) (w 0x100c073858b01aa 0x1e5426d87990f1a 0x1ea414e866e80c7 0xb54221877113c2)) (q (w 0x10a420e84790766 0x4241dc814102aa 0xfc019853f04aa 0x136c031830d0672) (w 0xf9439d845506fa 0x100c1d5891d07c6 0x39c06a858b08f6 0x1e542aa87990f1a)))) (q (q (q (w 0xb5412a406387ee 0x18e0318788908b 0x28404e848d0619 0x22c41d583bf0772) (w 0x39c2c5856112f6 0x1e3403187a50812 0x18e2031c7890f32 0x1e343d680d5154a)) (q (w 0x18c02c8790891b 0x28c2b4824080c7 0x22fe33f87ac8f33 0x1e6427d80290f46) (w 0x1e7438680a30ad2 0x29fe073822500c6 0x2a4600f8027020d 0x162c0188033111d))) (q (q (w 0xfac1f9848c911f 0xe2246ca8b01ce 0xc3404e888f007e 0x18c54888b112f6) (w 0x3543c483ab07ca 0x39c24687a50afe 0xfac3c883ed0f1a 0x2a7c20e83b28073)) (q (w 0xf941be80390c2e 0x3542b083ab07c6 0x1e441f6878d0f12 0x12343d2857f07d6) (w 0x15842f6403981ce 0x12343d280390f12 0x15fc458403987d6 0x277c2b7878c8767)))))) (q (q (q (q (q (w 0x4241868041111e 0x123601c80e7020a 0x15a42f6ca6b0f31 0x9cc39d82250146) (w 0x185e03180e70ee2 0x1154490c58b1241 0x1374189866f0f1a 0x5542ac803901ce)) (q (w 0x1e440c686d10862 0x1bb2368c6170336 0x12324efc57f0c0a 0x1e9426e85590da2) (w 0x185c07387a113be 0x1e44189878c891b 0x1234368c40d0806 0x39c30b89df0f4a))) (q (q (w 0x65c027448d8f42 0x2a440838105111e 0x28c13c873a8c2f 0x1b4407380630c2e) (w 0x1cec428887a8c2f 0xa5c073829d053e 0x1c340cd8858853b 0x1e3242cc0e70f3a)) (q (w 0x1e443d283130c2e 0xa743b8885913be 0x1e84073848d052e 0x177446a8790853b) (w 0x123607389df0f4a 0x1e9430bc57f0dd9 0x176c24687710bbe 0x1e543d080e7053a)))) (q (q (q (w 0x28c27d88be853b 0x1c3413a873b044a 0x1ea42b280e70f3a 0x28c1ba448d853a) (w 0x774530884e8f43 0x95411582031016 0xb5419785e904b2 0x12343b887ad0b0a)) (q (w 0x1594073879d0e1a 0x1eb2246c29d0f52 0x1e942bf840f14ea 0xa743d480e7091a) (w 0x29fc5128770853b 0xc4c08587910336 0xc3406a878d0da2 0x1e8c3ca801f01a2))) (q (q (w 0x18c38680e7053a 0x664023868e8627 0x204431a83cb067a 0x157446386570cb6) (w 0x22c4085873b099a 0x1e942bf840f118a 0xc3400f87950626 0x31c3d1878d13a6)) (q (w 0xa7405980d501a2 0x39c187870d0622 0x210a01cc03900c6 0xe43c4406389c6) (w 0x6662c289088073 0xa762c282e704bd 0x3c00480130e1d 0xb844c2430d8f72))))) (q (q (q (q (w 0x77446f82a9061f 0x1c3a188c2190426 0x2872189c08f013e 0x161c1f083e30662) (w 0x110402e8130891b 0x1a3e205883a8caf 0x3b619f80ed090d 0x158411280a90481)) (q (w 0x5dc0b286868da3 0x1dc60ba88b48e1b 0x2400780130d61 0x60c51847898d7a) (w 0x7bc14281dc8f1b 0x28523c8c5bd0b72 0x28b23cac7f30012 0xefa3cec5830762))) (q (q (w 0x150c29b840f0122 0xe3c0b184868f4b 0x1ea604f84fa890f 0x1452209c4130209) (w 0x1ca2104c209070a 0x17bc39945158bd6 0x206442083ca8f5b 0xa7c325483b8656)) (q (w 0x204315429f8862 0x21ee3698859847e 0x1c4245ac2e50e65 0x215a315c62b0156) (w 0x1ccc2f78897027a 0x7dc01d824d12c6 0x23140d1872511c6 0x9342008710849b)))) (q (q (q (w 0x15fc2b187ad0b2a 0x93613e870701d6 0xec12680810c55 0x158c112803b10f6) (w 0x9344d18732849b 0x93613e8707044a 0x1c1c315c85f0e65 0x1c42126c24d04fa)) (q (w 0x934352857f0dda 0x103c128424d8a2a 0x93612687328a2b 0x189a3d6c0d507c9) (w 0x25c52348579262 0x21664ae885890f7 0x1cca44bc937038d 0x69441d48bf8b0a))) (q (q (w 0x22d412b81c10e42 0x2cc06a87150e3a 0x1c620d2c2250c46 0x115422d85d50bea) (w 0x22d4399821d034a 0x1b8c06a8715044a 0x69645f8623019a 0x1a940d2827f0e0d)) (q (w 0x25da0d2c24d0e5a 0x17442ec85db08aa 0xfcc0d246e38ade 0x1cb435280d50e2a) (w 0xa0c45f8623049a 0x1c420d2c24d0e5a 0x89406888590ad2 0x1c1c47182830d4a)))))))) (q (q (q (q (q (q (q (w 0x1c94126872d04fe 0x1c1c31581a3034a 0x68e126872d04fe 0x23da0d2c54d0481) (w 0x170a126c5050b02 0x11542ea462b8ac6 0x17ac2c947158a02 0x1c762bc86ec8e33)) (q (w 0x1ca430287110e66 0x68c381826d0d4a 0x1c8413487068e43 0x22a2390c1a30e06) (w 0x9bc38147258bde 0x68e390872d0346 0x23ac47182cf12d1 0x20cc28147039472))) (q (q (w 0x68c13c86fe8e43 0x57e0af85748e53 0x15d60d182730dfd 0x1bfc37682770d49) (w 0x1ccc2f785790346 0x1cb20d1c5750e0e 0x68e38881a30e52 0x15d62bd84e31161)) (q (w 0xf02352c5050665 0x142c40546ff8a92 0x1c460f284fc8e0f 0x14142c9853b0665) (w 0x1a92199c5eb09c6 0x14fc31346a589c6 0xe7425346278a7a 0x1cb615c84488e53)))) (q (q (q (w 0x27e201cc0390d5d 0xeac54d46af8abe 0x9362f3824c8e67 0x29d2189c0a30625) (w 0x15a43ab48338af2 0x1c962bc87248eaf 0x1cb2199c5810665 0x133c3cf472d8bfe)) (q (w 0x21662c58a708f3f 0x195a45ac5691361 0x10dc3c746578326 0x22fe2b489fc8f1f) (w 0x29ca463c5a31435 0x15944d748d58aee 0x24262b48a2691d7 0x1bca298c52d0a61))) (q (q (w 0x159c4c146f38a6e 0x258e0138a3c9263 0x279a381c5f30e05 0x162452d49698be6) (w 0x130e2c484c292ef 0x299a4c1c5671405 0x16044ec49858b0a 0x19be2a9866e935f)) (q (w 0xbb24d8c5f314a9 0x12441c142ed8bd2 0x123e269848e8707 0x231a248c3af117d) (w 0xb944bb48bf8bca 0x14962c18524918f 0x26c2337c5dd0cdd 0x15fc0e549778ace))))) (q (q (q (q (w 0xe0e07c83828397 0x1f7e26b84dd0fbd 0x4d61af83630269 0x12ac0d8855d0961) (w 0x7ac4bc83c086c7 0x21d44e483d10a92 0x159422380a9057e 0x12c60248630857f)) (q (w 0x14dc28784690b9d 0x17c4541450f8a72 0x27b418a88ee8c63 0x116c3c386eb0af2) (w 0x21d63bf870908aa 0x1dda43fc5f710fd 0xedc49849b192f6 0x231430f894e9393))) (q (q (w 0x25841e581b50c86 0xaf431182e30166 0x187e2bf83c5117a 0x187c49883b7047d) (w 0x1654476887514c6 0x1642bf82250ef2 0x1c243568049015e 0x133443f855f0efe)) (q (w 0xcac2b9877b0956 0x1df42fb87751362 0x17b412840af89c6 0x28c2ca85430a8a) (w 0xfd405745ed881e 0x1dd44d885ed0d5a 0x164a057c5f70abe 0x17dc2af80af12b2)))) (q (q (q (w 0xea405a83ce815f 0x2d62b9832b07ea 0x267a30fc5851381 0xcac25a4643953e) (w 0x255243fc4ab10eb 0x20441e4833b074a 0x23b633a86350cd6 0x253e2d185850a9d)) (q (w 0x255627b82bd07a1 0x114e2c784530911 0x2c600580030161 0xf3e2b9832b079d) (w 0x25662c183b107d1 0x412291c09f0a45 0x1e624d8c0c9011e 0x27060518569148a))) (q (q (w 0x2766206819b0215 0x1f3a4efc38f08a5 0x1d724f3c6fd08b6 0x17624fcc56f0ae2) (w 0x15dc3e549fd8a22 0x1ff24fcc9f90ed6 0xfdc3374a038bba 0x285636b87cd0862)) (q (w 0x129250dc5e51171 0xf8250ec3970882 0xf82512c03b007e 0x22513c02f0066) (w 0x14a516c3990726 0x68c00040538346 0x68e0d181cc8003 0x25420e6c41d08ed)))))) (q (q (q (q (q (w 0x100c3e54a318afa 0x103c35a4a398d82 0x1aca51cca390802 0x1eea51ec7b10812) (w 0x1d8a522c6bf081e 0x11e252ac761099e 0x28e451e4a5b883a 0xe3c34e4a3d8b1a)) (q (w 0x286e2bc8a1a94c3 0x4c004800f0f15 0x5bc0a34a638faa 0x10741c08788828f) (w 0x20dc1b289f3065e 0x25a41598567137a 0x1bcc4f686bd0d4e 0x1af635f82b30bd2))) (q (q (w 0x1fc2383c707065d 0x35412c4a678ada 0x2482535c54d0a86 0x75c161492181aa) (w 0x60c2ec4a71839e 0x25462bf895094e7 0x29d62b480ab0781 0xefa53fc5610f71)) (q (w 0xb6c23b4a8392f2 0xd4c1a787f91412 0x1d2e13c874a9517 0x1742548c53d07d1) (w 0x1fca54dc5ef0af2 0x297412c4a9d8be6 0x297412b4aa184ae 0x153a52ec225101a)))) (q (q (q (w 0x13bc27883ab0b16 0x1742277c569044a 0x155453e4aa58b02 0xcbe2c0832e94fb) (w 0x41a4a2c03b1289 0xc62556c0c90122 0x62c0818099011a 0x26613f87f4811b)) (q (w 0xf02557c43f0949 0x14fc12b49a7934e 0x24b6195892c9563 0x1ee23b3c2690ecd) (w 0x1643ea4ab592b6 0x2ae606a8254956f 0x24b2555c03f1555 0x1fe2496c811111a))) (q (q (w 0x15fc2c94abb8bd6 0x2afe2f787f8957b 0x14fc43985c71045 0x15e43fc4ac18a7a) (w 0x1fe45458a9a9587 0x11ec1e284ed09e2 0x1f1c20087b89517 0x29fc55f85951516)) (q (w 0x1f543038ab494ff 0x1d9a3eacac314fe 0x17442e7847705ce 0xd3c27684f10af2) (w 0x11ec3ea877f06a6 0x1ee23b3cab70ff2 0x4123b3c76712f6 0x2aec3b347d5813a))))) (q (q (q (q (w 0x12c08447678fe6 0x264618f89908fe7 0x174450482e708ed 0xd4c1a784ed09e2) (w 0x12ea1a7c7f90b0a 0x11c19f43538372 0x1dfc3b3809889db 0xf1423d834f153a)) (q (w 0x1d9c1da87f9156e 0x30606080008133 0x2643e384ef0f71 0x1fd43a58767076a) (w 0x6343ea40998ece 0xed61168910869f 0x54c01b8201038d 0x13be0be829d05ce))) (q (q (w 0x1b34370829d0d8d 0x13be23584ee89e3 0x17523a5c46b0c61 0x1b3a3b3c2e70be2) (w 0x1dfe37086cd10be 0x217c40685890fe1 0x16242c287f08f73 0xad40ca47c784b6)) (q (w 0x187437a4307860e 0x1f1c0d4867e8fab 0x25aa3e3c099044a 0x26c44047f58576) (w 0x1f563ea875e8ff3 0x22063b4861d0ded 0x1aa436186bd0d89 0x282616a82589223)))) (q (q (q (w 0x29fe402885f0ed9 0xb2c16881a903b9 0x2a2e04c825904b6 0x282254ec2251121) (w 0x161412f4a098b0a 0x1b3415c8754956b 0xb543848182956f 0x2afe55a8abb8132)) (q (w 0x1dba3bfc77f0d95 0x8ea561c75306ea 0x2b0c402497f92fe 0x2b1601b81c69587) (w 0xe160a983850bb1 0x1de208bc1170111 0x26da2fec5fd0bfe 0x95a4dbc58505aa))) (q (q (w 0x2a92563c1ab0352 0xb542e94ac98a0a 0xdc5244acb8b0a 0x2b3606886769493) (w 0x2b2a3eac7d50d6d 0x1d4c39b87390b46 0x1e1c30e86ea959f 0x17a45674ad18d5a)) (q (w 0xc12567c7530e72 0x2b4e04c819b12e6 0x772167c099059d 0x26416641dd8132) (w 0x184604c8610859b 0xd7246ec09911b9 0x264156435d8132 0xaa604c82a8855b))))))) (q (q (q (q (q (q (w 0xa92471c09911c5 0x2644b742a58132 0x261e04c898692df 0x1862334c0990cd1) (w 0x2640c146198132 0x266604c89988307 0x22f2405c0991015 0x26447748bd8132)) (q (w 0x20a604c882891df 0x19fa441c0991105 0x26449d467f8132 0x23a604c88e89277) (w 0x912004c0990011 0x26410a42458132 0x252604c8948842b 0x4a007c099001d))) (q (q (w 0x2643d540138132 0x149604c85248f57 0x260a4fac09913e9 0x2644f949838132) (w 0x242604c890893e7 0x25da4b9c09912e5 0x26417649778132 0x281e04c8a0685db)) (q (w 0x1c0a500c0991401 0x2644b447038132 0x28d604c8a3492d3 0x234228bc0990a2d) (w 0x2644c248d18132 0x1e4604c8790930b 0xc423c6c0990f19 0x26451643118132)))) (q (q (q (w 0x29ce04c8a72945b 0x1d3204cc0990e0d 0x2b443aa47078be6 0x1b84158887895a3) (w 0x18243344ad58ede 0x1d0c3ea87dc8c13 0x2b5e004873c8fab 0x95412c8a4902a5)) (q (w 0x292611280cd05a6 0x1b8256cc0db04a9 0x2b6e36686c70c3a 0x1aaa56ec9a30eb1) (w 0x1d4256fc6a71386 0x4c3ac4acf959e 0x6743944ae18012 0x1ca615782ce833b))) (q (q (w 0x2b5e009800f15ad 0x1c00681a915b9 0x174a56ec0110356 0x33417388470a96) (w 0x2aec0ca4ae38b0a 0xba45404ae58b0a 0x12ba574c8bd15cf 0x89c49944af8956)) (q (w 0x14dc4294aeb8a8a 0x2bb628588bc90a7 0x902577c1710d09 0x1752578c1ab034e) (w 0xba44fe4af385d2 0x2ba441a49fd8b02 0x250412d48358bce 0xb740ee4ae98352))))) (q (q (q (q (w 0x24443564af585c6 0x29fe53f875095ef 0x11da1bfc37f0b9d 0x2be64c088f70702) (w 0x2bee23784751369 0x24009800f0029 0x6a4448870495fb 0x29435848918356)) (q (w 0x106a57fc6a10126 0x2b343b6441b8b3e 0x212c4ca8872959b 0x2b82425c0b90166) (w 0xb2c0ee4873801e 0x16243114ae185a2 0x35c06d878a9603 0x2bd429481dc9607))) (q (q (w 0x2c160f581dc8a53 0x69c38088c50e5d 0x36c06b887c960f 0xf3c42088189613) (w 0x2c3617287909617 0x89427d8a8b1051 0xe4c1cc879a961f 0x77446f830e9623)) (q (w 0x2c4e2868526861f 0x1d6258ac46f0f35 0xaa411d4b17818a 0x13f4357409b8136) (w 0x210443f4b19917e 0x10d422080129083 0x2c5623a8b149637 0x1c2a58ec41d0899)))) (q (q (q (w 0x32c58b40c5818a 0x192e297864a8197 0xc62420c841100d 0xb8c12f4b178672) (w 0x2c861cb84a8963f 0x15de2b985770ec5 0x1dba591c2e707a9 0x2c9e3b18b258666)) (q (w 0x2ca60c682a50615 0x129a595c5af1061 0xab42de4b2d8822 0x146e28d89f4965f) (w 0x168c2e883811301 0xa36146854e9303 0x17ee2fd82b30de5 0x183e12b860f1541))) (q (q (w 0x213c18281e5059d 0x79615c818d114a 0xb3a15cc57310e9 0x13dc166487589ee) (w 0x1ce2452c5bb0606 0x21d44274b31815e 0x10743cd4875849a 0xcbe288832e9667)) (q (w 0x93a59ac6f312ed 0x14a127c181019a 0xcba029c12700aa 0x15640582b7059e) (w 0x161416a82ef14b9 0xb4c5634127844a 0x297627b81dc865f 0x1e32563c2e103b9)))))) (q (q (q (q (q (w 0xab615682c10a16 0x174a160c4d3095d 0x1e340c185091666 0x213c2de84f709ea) (w 0x16142f385a30e5e 0x2c5658a861e895f 0x87a599c1670db1 0x7ee03f807703f6)) (q (w 0x187c23784750f29 0x2cde0c9807c8c3f 0xb0a409c5731025 0x70458f4b39850a) (w 0x77411583d4963f 0x162458f43d595ea 0x22fe2af88be963f 0x24824acc46d12b1))) (q (q (w 0x33406549218806 0xd8e26983628197 0x1d2a269c4031559 0x16244f54187830e) (w 0x149623985248e97 0x21fa0afc3f102bd 0x15842f643f18ae6 0x21fe2c28a728bdb)) (q (w 0x2ba20a3c5e1028d 0xaa418749eb8356 0x29ce2af8b18861f 0x24b2156c5e70559) (w 0x17d4569492d8ae6 0x2b4e1128aea955b 0x20a20f2c5e903c9 0xb6c183482995e2)))) (q (q (q (w 0x212e123884a860f 0xc92076c3f901d9 0xd861dc836114f2 0x10f42dc840b0a86) (w 0x17e42af895b0a82 0xfc626883f08773 0xc1a2fcc1811491 0x15ec03143078be6)) (q (w 0x1ffc3958a0080c7 0x224407a89ea92b7 0xb9c5008247160e 0x179441982ef1542) (w 0x2246112857f0462 0x2972524c1b91259 0x169e2de83d10b4e 0x29763a380630e99))) (q (q (w 0x155a2cbc57f0b2d 0x29e63aa876f0af2 0x1c462dd87110615 0x2ba62a0854b04bd) (w 0x8e657a82390a51 0x1cbc2578aed0f19 0x2bae4f685e70ace 0x2c124d5c9ab109d)) (q (w 0x220c11e884f11a6 0x4540a7423d85de 0x159c112823c85df 0x5bc0ba86a0847b) (w 0x3c47786ee95db 0x142c1aa80090026 0x17942bc88b90a12 0x159c15588d2960b))))) (q (q (q (q (w 0x12960be84a48557 0x2a8a469c797020d 0x135c3f84aa38bee 0x1d1426787469633) (w 0x2cf606d867c9677 0x159c45e899b03b9 0x2cfe00986ee9337 0x1d12058c18f0161)) (q (w 0x9f4354418f89be 0xb544c04b4184e6 0x12cc13b8a5c9687 0x6460c8896e94bb) (w 0x297652e80630d7d 0x22ba5a2c0250775 0x1ebc1e14a5d94ba 0x96a3d7c5650b46))) (q (q (w 0x22ba5a3c1ab0352 0x28b403b4b498b1a 0x54a5a5c1150286 0x110c3cd4b4d80d2) (w 0x5f45a5479b886e 0xcbc4f54b4b80ae 0x27ae20e830c865f 0x2cbe2b28447165d)) (q (w 0x23e2224c2ad0891 0x10a40af48f98176 0x2d4623a8a1a969f 0x2d4e1a2834908ed) (w 0x2d5621b844315ad 0x8e011801f00ed 0x1da5abc2630d55 0x2b843084b5980ca)))) (q (q (q (w 0x161416a82ec8c23 0x16dc17d8b1296b7 0x16145a14b139016 0x2be421b881a96bb) (w 0x26dc16a8b5f96a6 0x2d862d185650b0a 0x1544758b430441 0x2d0e39782310b02)) (q (w 0x1fea5b1c5e30ff5 0x2d6c44e4b6584f2 0x2d965b2872f0aca 0x1e0a02ac05510e9) (w 0xde4293487584c2 0x78c3cd85091172 0x168c0c1879109ee 0x159425785850e5e))) (q (q (w 0x2da63b582e516cf 0x202c3c484371059 0x1a9c2b2850b0a12 0x16f408c82c296d7) (w 0x150c21b84270f5e 0x159454985d3136a 0x288c57d8ae7165e 0x2afa08cc7090b46)) (q (w 0x6ac0d487051282 0x295c2414b2f83a2 0x23ea52bc4290b6e 0x6a40d684cb06fa) (w 0x60428b437d801a 0x150c2a6825691f7 0x2dbe0de892c96db 0x2dc640185e30f0d)))))))))) (q (q (q (q (w 0x154282837d1509 0x1e525b9c5810b46 0x2d925bac4370886 0x14d44d34b6584f2) (w 0x9e440149a7874a 0xa1c4a74b6596ca 0x1ebc25682c3129f 0x7725bbc437075a)) (q (w 0xeb43d784ad129e 0x29c45b38af9086e 0x9843b58585055a 0x1cbc1188565078a) (w 0x21d45b4494f8f06 0x253e4a78875849a 0x12bc5b3c2610ed5 0x1e0c23d8565129e))) (q (q (w 0x288c58a8b66895f 0x9e43c18b63095e 0x12be2ed8b6516e2 0x774285878d0419) (w 0xacc15b82a70e02 0x16143798736841b 0xb5438282ce929f 0x13dc137894f15f2)) (q (w 0x83441689bd086e 0x83623d8565078a 0xdd63a683751251 0x1afc1388b5d0ed1) (w 0x110c3ca83750146 0x8343a68837086e 0x1b121bac4af0bb6 0x1dbc3d0894f8506)))) (q (q (q (w 0x12bc1ba875304de 0x142c21b899a86eb 0x161455d878d15f2 0x1c244f6826f0eaa) (w 0xdd439c8b710f02 0x12bc23d85db078a 0x11bc57343758bc6 0xa9c3808ad703ba)) (q (w 0xb6c54982b3056e 0x9bc09387589337 0x3c56b80130012 0x2a4c4cd882d086e) (w 0x15941e28a2316e6 0x187c494499b85b6 0x266c3a688370886 0x1a4634881b48c3f))) (w 0x2b0c4e389f10156 0x1d4c159826f0ede 0x12bc2ed85af0c3e 0x99b86ea))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965337157812228),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,7674638256168252850309),(13,103366240837765),(17,7674732831760427630725),(28,548888),(41,3166850113202627106908418604445470220431294481),(42,633902378470266645471005515938),(44,225),(49,139104932995303),(65,139654620700759),(70,4381493223491685054086858595696774),(76,631425893670518123384773517474),(77,6678505071188846551193),(87,9335174030108285902912),(88,68009899583546597808709767),(90,1540287703248216083),(91,7895918079571503816727),(96,119989097627488584571437060),(98,8855153311844110745732),(101,716156463525953590),(114,963870386419859607),(115,1491011),(118,58492684761830381863125628733263912983),(126,1121500773102297223),(134,118209782243481),(137,66497856896837421320347796),(139,42207248647614553676782130088520089747),(140,42540468506036744627091903979191525440),(146,77380144848943669407244448),(147,77380661434351021567959221),(154,7564052382712339865754),(157,62871189992352237745176712),(162,67405731727066671241920652),(163,106390084249006641569603613),(171,16644571318),(175,106390194929469984247898137),(193,1148522920622260386),(195,9408924968811890991249),(196,136351656640537),(199,12080455732),(200,77378373722804218773086353),(202,633902378211998707192077582498),(204,9408965508355497320607),(206,77380144799411771631214737),(209,1769972931565568044),(210,1098994319703179412),(215,1040432131183132807),(218,11544076420),(219,12080947332),(226,116561186119863),(227,126455515504774),(228,126456052375686),(229,76775976888869405867622550),(230,8265145769249180598430),(234,633898146676441616215547707565),(236,108203214782563847118708774),(238,102266259734690),(240,11879620740),(242,77078356151918329744040089),(244,1351821),(252,77380144857966262831538351),(253,594274090083926924079702048904),(258,34563802296162275323232641274136895628),(260,131957436235919),(262,348491518001453011985173626738056566071348),(266,77378373745326065200660625),(270,1108016912255041711),(272,16644489396),(276,968373436022988947),(279,837769598330101906),(284,4503148070054836992469201363058833),(285,103366241058964),(286,9445881522744773222562),(290,9445872482560035274912),(294,1148557009375518910),(295,9445602261084432228505),(296,7969952822025031950489),(297,6494006103054195196039),(298,104465886920854),(302,99517413433477),(325,136351656640577),(326,75566940623001156505297083),(327,9445881518899099820187),(328,1157563659545428159),(329,1121523865665151129),(332,114852675792886372512571451),(333,114852675792886372512522269),(334,9408663734191356371094),(335,21270183535851542438757254739848855581),(338,869298643609600157),(340,851279847053607069),(341,16980074677),(342,77078356138405333248000157),(348,13208364209916567371863),(351,1153060607123431581),(352,13134604257418516668452),(355,12654934857309879844872),(358,869299742987010207),(359,1148524020670759074),(363,7969862721992052097160),(374,631425893670531660572136030370),(375,67103463518288104782012566),(384,2924887),(387,631423777865780788651822932125),(390,119860996194508),(391,77075699505508196780597405),(392,631422264494694302494345109649),(393,99516071190662),(394,9408979023553700946079),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(402,13691822212),(407,9076761960700511019160),(409,140204444623079),(410,126457663250566),(411,126458200121478),(412,1107994922022486151),(416,12101532535098593280017),(417,15053020595190753755202),(419,923326993851793540),(421,932334193106534532),(423,7969952812676565639318),(424,986377388634980484),(425,108205022599515166275854406),(426,119860593524899),(430,77380550699847784445903020),(432,75264635349592708849770706),(433,1603338098971279413),(440,108203214755541699263078479),(441,487342838059039030530517150028707184369696),(442,626472621138243141175803125847),(446,9076870067984973611171),(447,77380661420849020725223623),(449,37056632180424777868648959363538632844),(450,5172633493307947841262007134445718),(453,99135754568064471581376520),(473,1121523864859762841),(474,63475357754257671850197139),(476,139104932864213),(477,990910679573102740),(481,9445881522748330311893),(485,12617996333166656798742),(487,12618036865563303231510),(488,1153060608667254972),(489,77078208564471437416915125),(490,75262384563062547856744601),(496,999917878962077846),(499,12618009843414641926169),(504,1612349146651205719),(514,1135011022027219100),(521,614085967227608350223638904980),(525,126035128804232467466305562),(548,633902378470253114877692625053),(551,1135030266232471708),(553,21270102396309607776060446783033704480),(562,77380144799408473029337248),(579,106390194929471083826634769),(582,69823657410009289765077124),(583,1612349146651205687),(584,118761551470739),(585,1040435979809603759),(594,77379554490089513994674333),(598,1884387),(599,76473708635023500877946933),(600,10201726985),(603,1040435979809628310),(606,136905640804404),(609,576949881743031782161245421718),(610,9298023808193663434908),(612,981886983952621719),(617,968391028141875336),(629,138554371571884),(630,12101532535098593296401),(631,631418941572030871144412455062),(632,53803323994527478711566364),(637,1098977826827509908),(638,131957301805228),(639,1121499673590669476),(641,201218077605934),(647,9445881518349948297423),(650,9187437930889862357145),(651,9335137974922383736992),(653,77078097884012491241300130),(657,7969808679346279424133),(658,77078356138419626764943519),(660,4503148070659668846165739286274198),(664,316950433453500798318284529724),(683,1139547611432943809),(698,1121528813870293145),(699,126456051982423),(712,9076798003793396162695),(715,1121530463204868279),(716,9445854497302006898841),(717,140754200363224),(720,106389051217826615440703505),(722,76473634987712128990462130),(723,633901773675301922483006193826),(726,1144052860663316666),(735,8191178623676855869590),(736,9408879927867479834831),(737,1153058410180829337),(741,2941239),(746,1153061708313116862),(747,7896021713497137275014),(758,1153058408100176025),(764,8191223664072585371801),(765,1139547611499864245),(766,1157564208629153856),(768,77380329122715877623849120),(772,72846082535909922618753184),(775,633899657538392573543294886066),(776,8523265057398753345686),(777,3350807),(778,13023869738784070877201),(779,1153058408100192409),(780,105015844151461),(782,1148518522441425049),(783,5192928284427280445353537829527604),(784,3547421),(785,1107986125795221654),(786,14499618272979467206722),(787,9039940542793661210777),(788,114856697196610189892943964),(789,1153058408234393753),(792,77077913344508114605703313),(793,3481929),(794,3514697),(795,80273342496868),(796,9408852906269715611798),(797,954852191243387012),(798,73752444949314401467441285),(801,73752444949314404756005012),(802,864771401797632064),(803,1153058410180837559),(805,21270183528423902203044975291021099040),(808,3514721),(809,17047691509),(811,8301958157414907936913),(812,3416421),(814,633902378211985180450276958374),(816,3481959),(817,616567892009077700153914327172),(820,77380144655275140729553056),(823,2535600813381616266739538607964192),(824,2892105),(825,3088743),(827,1134987379439861884),(829,3416445),(830,139647775719556),(831,9408663735841026490518),(832,138550679928953),(836,657604719426961424),(839,9445854497302006997205),(840,9445872475962697097348),(850,1148554810352263394),(855,1148557009912430780),(856,684627416702812184),(862,9408978994412616089624),(872,9187437916045448609949),(873,1121499673590669445),(881,2843685336058163943334888858323959250065965078),(886,1153058410315030681),(887,711649014467035166),(889,1153060609405190325),(895,9261364524271848161428),(897,9408924951217087725728),(899,1157565304920244276),(901,131951194325124),(902,711647912471830561),(903,116558031536260),(904,5192923331761572848947962674905248),(906,1153061705090981983),(908,9408961009155393331432),(910,1153061709051240601),(912,33551602609416438540681262),(914,1148554809747972277),(915,963850593599782998),(916,9408708777335999340706),(918,1139543210634780829),(921,1121518367436087446),(926,810728206269186100),(933,8892375605650314944687),(939,990910129817165977),(940,819735405523927094),(947,77077913403056559163367583),(952,711652310518341665),(953,1035908187637710950),(959,5756059726129482072092),(964,981897982155882520),(965,1008886589873487968),(966,77380661434355418943291554),(967,139102919524565),(968,633901773896676362166604251298),(969,38690090862208159234842646),(970,131956026753228),(971,1098977826827305097),(972,959366238378950809),(973,9335169515514951745656),(974,1148538315999994054),(975,13208413748962578186278),(976,9335011874132817518745),(977,7268841412844082880644),(978,9187591054926460166291),(979,9113664467040757555333),(980,9002826357370961207429),(981,1148541615004549255),(982,74356907868128918665355417),(983,9445881522747256512685),(988,7121298996998549192806),(995,9408663735841026392166),(1002,8264573720276410548248),(1007,15436030057),(1017,7969714099905612619911),(1018,8117382639083251277972),(1019,138555109113911),(1020,1139511323186667673),(1027,12618036870511575359570),(1028,1008923978503233625),(1029,1139516821281816738),(1030,1107989974220185750),(1031,6383316631413488566420),(1032,3383639),(1033,12618036868861905264722),(1034,12138380987250208456726),(1035,31133308239327159172382728),(1036,1612345298226176038),(1037,77380587633871627583455436),(1038,544759509646406076895413289100),(1039,103668635803040358059900936),(1040,17047224373),(1041,9408839395470833500310),(1042,1080969475564880037),(1043,56826191963905616159858828),(1044,628947897897755379059177734292),(1045,108203214782563847118823494),(1046,9408979022452780179644),(1047,8117540287063797440665),(1048,141295566651456),(1049,140204713124056),(1050,631425893485965129097560735903),(1051,1148557007965921461),(1052,21270041497080061025804663764105273366),(1053,31133566520766339901341718),(1054,7969961812728524210206),(1055,7969804170244596858910),(1056,2393596711475411687862691156385874),(1057,1139547611433148648),(1058,1148524020133838998),(1059,1148518522240098454),(1060,21270041497080665636292930020198367264),(1061,77075773310452154306338839),(1062,1139547610023387289),(1063,9445881522748867313852),(1064,84122639171612),(1065,135802303979668),(1066,116561186119852),(1067,70427898954381372840886425),(1068,7969961830873688367239),(1069,1116976830227611700),(1070,1153060608666992819),(1071,1148524020133961878),(1072,16980549752),(1073,16980549684),(1074,16107700277),(1075,139648245604404),(1076,1098995419684708499),(1077,9187577550725990326455),(1078,9445881489758954447001),(1079,6641553032397376192564),(1080,9076798003793396162710),(1081,981897982156128310),(1082,42540468506038861280469550738638307381),(1083,86321931657268),(1084,1098981675453816980),(1085,9002970474208640000132),(1086,1116972980930379896),(1087,77078245444448234050519202),(1088,9408920441018510655518),(1089,77380661434328480908484770),(1090,6641553030194527731764),(1091,954851641957023808),(1092,7895931627206777421888),(1093,3449209),(1094,3383655),(1095,7969961814377993674887),(1096,631425893781149059775532015736),(1097,1148554810553467073),(1098,14228570233),(1099,42540468498606685801830091128946614406),(1100,7969862734086948462728),(1101,968374537145335958),(1102,136351656640565),(1103,16644489269),(1104,103367622126017478889357334),(1105,9445881518350417797303),(1106,42540427933790804815425656034757460127),(1107,141304358969556),(1108,1153058410315186357),(1109,136904768676053),(1110,141303956250836),(1111,16644472984),(1112,1121531562716471449),(1113,1157564209166483480),(1114,8117540287063797440645),(1115,2596405950115504683263794436374536),(1116,9445881522749001547998),(1117,16107118697),(1118,1139514621721690274),(1119,1148557009912176828),(1120,21270183535851542438748247541600976928),(1121,633902378211985178799935684770),(1122,1121496924677243028),(1123,9445881510650816422063),(1124,136349643374645),(1125,75566940623001156505264311),(1126,1098981675453816996),(1127,7932955736241568268438),(1128,77380144655275139454468253),(1129,73752444805181621541191828),(1130,103366404595866019574505497),(1131,9187586561774139646105),(1132,77380440041898041254002840),(1133,16644243509),(1134,9445602257235269116061),(1135,1148555905367113890),(1136,12101532535097922191385),(1137,869298644079460514),(1138,7084401004151520624668),(1139,9408830389920510238877),(1140,9408663734191759048854),(1141,633902378470284644474674446456),(1142,4204022622071227701916506236163411483590000710),(1143,633902378211913112409670434975),(1144,117659958689817),(1145,12886392857),(1146,9224227824150620070042),(1147,9445881522749001547966),(1148,819741999438700567),(1149,76473450290564167573430425),(1150,1153058410180968679),(1151,141303956013180),(1152,113260906135695),(1153,17047142465),(1154,1121500773102297238),(1155,17047224345),(1156,7859128224801036189853),(1157,62870636653085369849487502),(1158,141304291860673),(1159,141304291860544),(1160,869278299288141848),(1161,1157562009606586420),(1162,141303955750964),(1163,14228652085),(1164,9408947493956987871391),(1165,1153058409375260853),(1166,968391031027835033),(1167,9335025395928627650713),(1168,999917329071923353),(1169,53199193175658590463164552),(1170,1121531562716496053),(1171,623995531359238162279860240532),(1172,16107618425),(1173,9002984003701568995476),(1174,124825428261901888117202982),(1175,100067638714433),(1176,1153060607593250997),(1177,5192928284428498061084938158391454),(1178,16712114228),(1179,633902378359536635932738773170),(1180,995397782700515474),(1181,77378373754332164943773841),(1182,17046642793),(1183,810733703222796349),(1184,963859941059395735),(1185,12080586869),(1186,972869339471618183),(1187,74357424264358147099336857),(1188,77380661164111952100982929),(1189,98964167532596),(1190,9445881489758954578080),(1191,17046896761),(1192,1139547611097399479),(1193,73752444805181622010978437),(1194,9445872508950931742893),(1195,7047444454062500708488),(1196,1148538315932745878),(1197,1139547611030020277),(1198,1098981675319574661),(1199,126458804101254),(1200,963857191877664901),(1201,77681453790995008613195909),(1202,66497856833787026402869393),(1203,77380107968958074331594896),(1204,77078356138407532808282274),(1205,8117414168678689382548),(1206,131957301805221),(1207,77378373722804218773110941),(1208,131957301944485),(1209,631417429234200762587020525716),(1210,972895730301067411),(1211,77078356160951919358419106),(1212,13221855397),(1213,140754200223957),(1214,77380661366797577248817318),(1215,7121258459652959666300),(1216,9445881522749001294014),(1217,633901773896662832675353378978),(1218,77380661294713593589498018),(1219,77380144655277888233537695),(1220,1107986125592780823),(1221,7121262956098378498064),(1222,139654688743655),(1223,9445881522747390746814),(1224,972894627433259077),(1225,1153058409979633880),(1226,106115690315806),(1227,77078171589914098054824056),(1228,77380144655277889642840224),(1229,626472621138400767162761093207),(1230,1148557007630377119),(1231,13691822245),(1232,1121499673456427156),(1233,1148524020133937318),(1234,73752592536779443454517405),(1235,59155595265130045398023377827142459428),(1236,869299743725125656),(1237,77380661434362020106969276),(1238,134700375375896),(1239,5172638446277990141194655717916862),(1240,7969961813278951940243),(1241,77380661420849018577494191),(1242,981897982156210240),(1243,1148557008100139191),(1244,77077913200374231879385247),(1245,66498779337639292866658461),(1246,9408979022453853921468),(1247,9408979023553701462238),(1248,959366238378860676),(1249,77077913330981370322133154),(1250,9298127387684947132540),(1251,1139516820879220900),(1252,77380587485235793960018069),(1253,17249050688),(1254,9445881516150925017278),(1255,16443154556),(1256,12101532535098593296409),(1257,108312969494662),(1258,74357461157846294518423702),(1259,15906414724),(1260,8301994206003069091976),(1261,968378385771700374),(1262,76170185763930494244798588),(1263,21270102396309607776060446783033311249),(1264,1135012667871666273),(1265,5111771402567281864138860839272596),(1266,77380661434358721370620077),(1267,1144031963700273247),(1268,72845418376549429549342860),(1269,1004424227167256780),(1270,1148557009375109293),(1271,981902380337037398),(1272,9445602263833748308127),(1273,77078097884006443927306402),(1274,77078097884015240020369570),(1275,959372835784401053),(1276,136353804632183),(1277,9002984002601855647876),(1278,9408965504507206557855),(1279,74356907723996135383269511),(1280,9408979025199076122786),(1281,1135039056150732897),(1282,972864940955279495),(1283,1085473625552068770),(1284,1148524020133937302),(1285,134153036538019),(1286,116557897015377),(1287,1130537659036631188),(1288,74357461274957479163379847),(1289,72845455265533976401526924),(1290,41875022689153897554382303589927714848),(1291,1135039060378656865),(1292,633902378359595187678180262094),(1293,1148557009912447198),(1294,77380144799411770892746909),(1295,66498484090639526938181777),(1296,77380661420849022000152751),(1297,9445881522748665798861),(1298,999917878961823879),(1299,999917878961578119),(1300,9002961470857877291149),(1301,215511728767022),(1302,1013429776952729733),(1303,9187451443338951557268),(1304,1139547611097399511),(1305,113643749955258445950935128),(1306,9408924972108614082722),(1307,201218077605927),(1308,977398225181523992),(1309,972865490711117959),(1310,136903760986136),(1311,21270142961123072312800723517537779734),(1312,1427417853497886287820331148575534319357132822),(1313,9408924951216752156825),(1314,136905305563160),(1315,1098977826827305092),(1316,124827752556162073884344407),(1317,21270102391354220583183144566752149535),(1318,959370086871089300),(1319,1153058410181042407),(1320,52896666541324006669254792),(1321,9076770979996407218326),(1322,1035927977974374454),(1323,3925279646126840730635576269775857167763177504),(1324,12618036868861905264662),(1325,9371954918371362455710),(1326,139103724535960),(1327,77380144853461012930085052),(1328,1134986279256858705),(1329,1008926177124515936),(1330,1148557009912316094),(1331,139653412757623),(1332,9003024538847128756372),(1333,968389931113570457),(1334,126455716831366),(1335,15200585539481797967880),(1336,864795044384989340),(1337,9408979025202901385388),(1338,8117526774614708363397),(1339,9003002018649834406021),(1340,9335174016363718508598),(1341,9002898420463094104198),(1342,13872528070710259392600),(1343,9298028290349390544948),(1344,9445881516150320775343),(1345,73752444949314403078283412),(1346,9445881521099398504670),(1347,9445881516150522241214),(1348,9408852908469007302810),(1349,9076667379610442629270),(1350,8523368657784919343254),(1351,7969862721992052097172),(1352,9076901588234025877654),(1353,9445881516149314142367),(1354,77380587633871627314798765),(1355,9076770979996205965462),(1356,8302007716801951219860),(1357,9408965514403885097150),(1358,1148518522441482390),(1359,9002984002601856114836),(1360,9076834016645281628334),(1361,9335174031760842088664),(1362,9445881521099197178046),(1363,9076798002144061571207),(1364,1121518367436087431),(1365,9076770979996205637767),(1366,631417429234187251788138356884),(1367,77379554490085665703985309),(1368,1108020211259728038),(1369,1153061706366836926),(1370,9408695262138332397718),(1371,9334903781686459678748),(1372,968378385771577497),(1373,1148522920622260288),(1374,1153058410180968631),(1375,77075773310498890396647488),(1376,77682892853218186737672342),(1377,9371815265544717123636),(1378,126455515504783),(1379,9408699760789754757279),(1380,9445881521099398504638),(1381,9445881521098123124919),(1382,76167972019532010070442038),(1383,8191165084833983938612),(1384,7084364911025018093592),(1385,633902378470167539337812926622),(1386,76775792425931166672404508),(1387,981897982156111924),(1388,855784545655709831),(1389,6678424000340991131676),(1390,140200685887542),(1391,631422266007399384577456128024),(1392,869299743725289634),(1393,9445881505702342811801),(1394,633902378027445676620377243712),(1395,9445881516150320652447),(1396,1130507972356915350),(1397,77078356169959117942071416),(1398,702645111263600673),(1399,5756032705080064180249),(1400,134152566628500),(1401,9445881514501053210783),(1402,860288145685758111),(1403,684615317376630808),(1404,5192928284428498070106432943407262),(1405,9408843892471847182400),(1406,981897982155915292),(1407,6678405983748827086872),(1408,1040432131384664214),(1409,8264965591174996852832),(1410,5172640921855578962098819899424798),(1411,824248351939559476),(1412,9150409306713055330424),(1413,31133566493744192045760534),(1414,5192928284428645734132113135296674),(1415,628947897897714845561744703636),(1416,9150598490336890331256),(1417,42540427911500931567403971248422928545),(1419,74356280534697629862477956),(1420,139653412757609),(1421,1013431426018943123),(1422,8265145769249046364316),(1423,8523220018653901873302),(1424,77380144799410672119685280),(1425,9408960974516347199641),(1426,1121528813870039094),(1427,1121528810581049398),(1428,77378373691277921869865113),(1429,141304223694912),(1430,77380439947316950446899353),(1431,77076916941069768456667190),(1432,9335174030108284944436),(1433,8264843959344669401113),(1434,633902378470253108280958558370),(1435,68009751991577410062631048),(1436,7084410015749225414812),(1437,1035926878462746676),(1438,9371770235597570064516),(1439,65894058146376852752597022),(1440,12080840769),(1441,5192928284428571888605174984278069),(1442,8117540287062857785477),(1443,135252212474006),(1444,12080840825),(1445,557121078272726585324201902213),(1446,67103020796430335752716433),(1447,106393626163482031452053529),(1448,9408979025202767323295),(1449,1008928926440464542),(1450,9335047913926496256052),(1451,100065759109144),(1452,62870046294216368882516103),(1453,77078356151944720103694498),(1454,9445881522746383933623),(1455,23386869886714558034644456554800150180496017965214),(1456,42540468506036442801564461780566466718),(1461,5172640919437653495353172745715736),(1462,116011228913830),(1463,124825428261901888117202999),(1464,1144050657679908961),(1465,633902378470266645471005688001),(1466,1139542661952872654),(1467,2854842515467963963509174688241509932788514972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733713,get4 s2733713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c4da82e11525 0x2bec41a8ae7086e 0x1e0438485a31446 0xdd44cd873916e2) (w 0xdd625785db0bc6 0x23ac379c6f31301 0x176c39789690566 0x1d3c575828a9337)) (q (w 0x1d3c4cd828b8f06 0xdd43fd8375095e 0x1a421bac3751006 0x271c11289f112ba) (w 0x103c2ab44af8566 0xadc16780988aaf 0xd541d6854e8133 0x652348c1ab035a))) (q (q (w 0x13dc21b82cf08ee 0x1a4404c86af105a 0x288c2bc85a30aca 0x2cbc13286a6832b) (w 0x13dc357499b878a 0x27c62bc8099059e 0x26044f8899b0e01 0xf141788557032a)) (q (w 0xdd42bc847b0bb6 0x24cc18d828c832b 0x11dc0098009001e 0x2be42d185650d22) (w 0x2544eb83c0851b 0xa1c11782c3000a 0xeb43d783c30a9e 0x18c256828d086e)))) (q (q (q (w 0x288c2bc85a30aca 0x9345bb8af8812b 0x9cc4da428d8aca 0x29c41468791086e) (w 0x11ec1e28095055a 0x168c2bc8a230d22 0xa1c2a740958aca 0x60c1328758851b)) (q (w 0x4c004800f0f12 0x16f427b843715f2 0xf1434880950d5e 0x15e42d1847b0aca) (w 0x149a04ac71d1446 0x1d52132c4f703c6 0xf321e0c26304e6 0xe942b982c10602))) (q (q (w 0x1dcc05c855d0362 0x1a9c1be871f0a9e 0x1c00681ad0dca 0xf0415680110356) (w 0xb0c22383c309e6 0x15941e2828504ca 0x15e44c0871d0b46 0x142450d837908aa)) (q (w 0x6541e042ad812a 0xb0c1398aba8587 0x13dc04a85791302 0xdd40ca82ad0d5e) (w 0x99204ac5db07da 0x2d0439c426586f2 0x176c0ca871d012a 0x2d7c532409586ea))))) (q (q (q (q (w 0x168c23d8565078a 0x98c3b441958af2 0xab63a6819505aa 0x2542ed819506e9) (w 0x24cc5a9881a832b 0x168c2b285bd050a 0x73c0e982ea8587 0xbac59c8a7285d7)) (q (w 0x103c32382c3088e 0x15e423d8565078a 0x2542ed8375055a 0x9dc35f4195832a) (w 0x65604a8195055b 0xb0e30d881107cd 0x25604a81950e99 0x2a4c237835505d9))) (q (q (w 0x15e42b282db14ca 0xa320cac5db1446 0x2400781dd0636 0x11bc25683550026) (w 0x168c532824d1526 0x2c12146c579062a 0x1e44348834d08ea 0x15943d785bd051a)) (q (w 0xc5451181390b46 0x9cc08c428d8af2 0xbae2848b508233 0x46417082e7045d) (w 0x15e41aa831b0a9e 0x1594004800f063a 0x10dc17580130b46 0xbac56b8a23051a)))) (q (q (q (w 0x288c0ca828d086e 0x25604a83750bb6 0xab41ba85db0e39 0x25604a874d012a) (w 0x4662b283610b71 0x18520caca5f0b75 0x2c4c52b868d0712 0xcac184850d032e)) (q (w 0x1d8c503880b02b6 0x1ba44398705156e 0xbc40ca82a704c6 0xf144f384cd0a82) (w 0x22c3108052832b 0x295c517868d0caa 0x7cc1038325072a 0xbcc40587a7024a))) (q (q (w 0xe414b85b705ea 0x1d94382842901d6 0x110c3c7887306d6 0x1b340ad85410232) (w 0x150c48f85650c8e 0x1a3201cc40f0aae 0x196c0cb86510b42 0x13cc29082c10616)) (q (w 0x6c40ad80390b76 0x1d843b186cd0aba 0x279c0ca82630dd2 0x15943238aa3078a) (w 0x10a448f878f0b36 0x15042a181190886 0xc2a01cc40f0aae 0x52a029c5bb0a42)))))) (q (q (q (q (q (w 0x1d64166880b00da 0x98c08f87050196 0x1e9402982b7054e 0xe40c087a7064a) (w 0x1e3c48f81190886 0x191c2cd85410a86 0xe62b2840f0aae 0x9640dc80b31075)) (q (w 0x9dc362405384ae 0x1d4c01cc03900db 0x2541ba83ed0bb6 0x466131876e8197) (w 0x15942ed840f0c8e 0x2742092c09506ea 0x9cc356414b8c66 0x32c092819584ee))) (q (q (w 0x2543ff80950ea6 0x16bc2ab8910812b 0x9a450086aa8197 0x32c05786ed0d4e) (w 0x17b436282310af2 0xacc50589768197 0x1a9439141258af2 0x224447941f3835a)) (q (w 0x8be2c683c50966 0x8bc0f98a0111e5 0x4960658565024a 0x2bc15989c91585) (w 0x9b43b7864704fa 0x15942d780cb024a 0x176c1ba80950462 0x7ce13686be824b)))) (q (q (q (w 0x176c04a83750bda 0x8bc5008768845f 0x25604a83750e56 0x16ea117c5fb0b29) (w 0x2543ff428d92da 0x8140cf4095824a 0x22944c184f70a3e 0x8ec2a581e90b76)) (q (w 0x281c1db83031342 0x17ec15589311152 0x8bc2f682bf048a 0x2bc2b282b31416) (w 0x8ec2a5828c815f 0x24c422183b71342 0x4962b2822f0566 0x22e2102c2790ea5))) (q (q (w 0x14242c2878d04ca 0x25413c8742845f 0x2a12122c0950fb2 0x164122426588c2) (w 0x10dc3798a62848b 0x1c6c159883712d2 0x6f440c428d9446 0xaae13f87d8854f)) (q (w 0x1f64146827f0ef1 0x271c4ae81b4851b 0x1f7215fc2b3044a 0x25412285db051a) (w 0xb0623a8ae6848b 0x269a122c0590489 0x202c2d342cd8a5a 0xf2c4c4881885c3))))) (q (q (q (q (w 0xbae1958811111a 0x298a179c2db1525 0x25fa180c4370886 0x2543eb43158146) (w 0x22341534245848a 0x16412243618cd6 0xdae2078646848b 0xdac1bac27d0d6d)) (q (w 0x17b4131874286fb 0xedc13686b6876f 0x1adc13b8742876f 0xedc3af836b015e) (w 0x25412285650bb6 0x9a41be875e86d7 0x9142b285db06d6 0x25604a87d7012a))) (q (q (w 0xc6a1b5c40f0b35 0xee404a435586aa 0x49c44a4095848a 0xf145b982790e7e) (w 0x218a093c0950bb6 0x1f043dd812704f2 0x49e04a85e30eea 0x260441688bf13d5)) (q (w 0x15e44f8809914ca 0x9163de88610e26 0x1ecc09385db0f82 0xdf604a87bb012a) (w 0x1d6c44889170e7d 0x49c3de83c504d2 0x1ecc1be87750f82 0x1ef43dd8063012a)))) (q (q (q (w 0x16404a87b3024e 0x49e1598b34812b 0x832146c28d0e85 0x163413c828d0c3e) (w 0x2a4c1608ac6841b 0x9bc11e8754851b 0x9e410687390e12 0x65c28b420d84fe)) (q (w 0x1bf45a789108583 0xafc25787a112aa 0x19d4328826f0ede 0x1e1c49e87530b1e) (w 0x15bc2b280950b5e 0xfcc10682790aaa 0x57c0ad86a0857f 0x8343ee415f890a))) (q (q (w 0x8343f3827f057e 0x84e10981dc841b 0x1d4c5b0824f1015 0xafe11087390e02) (w 0x1c240ab823d0f0d 0x16bc57b82bf0566 0x16341e282790506 0x24c43a9423d841a)) (q (w 0xafe2b2882d04f2 0x5542b285a30e21 0x2b3a1bec4850ffe 0xdf422a827904de) (w 0x250c2c786750ca2 0xfbc2b780950b5e 0x22ec15f84430852 0xc541418af686fb))))))) (q (q (q (q (q (q (w 0x213c27e81eb039e 0x16bc11884430aca 0x1e043ff82bf06fa 0x8f613f820d047a) (w 0x87a15fc06902a1 0x65c184431583c6 0xede505870086fb 0x1f5a1e0c51315e5)) (q (w 0x2c3a11ec20d047a 0x4da1e1c0a3019a 0x8f2223c9bb1452 0x1d3211ec47b1396) (w 0x9fc11e44779102 0x2f605e80c0847b 0x30627483f10fd1 0x12be31281f51455))) (q (q (w 0x30606083f11032 0xf1e29a83c70969 0xf1e1e38a370971 0x83225cc0d71679) (w 0x9fc11e85fd00b2 0x13a619588e0841b 0x164106823d0fad 0x8f61d688e6841b)) (q (w 0x97a279c8670d89 0x2ac35844fd81b6 0xb2e16588f48a1b 0x1e0a27ec1c309f9) (w 0x1f6228fc5f70bfe 0x2d6c401452187da 0x1fec106872f0aca 0x15561b587830ed6)))) (q (q (q (w 0x1554123836b0441 0x1fea1b5c20d1656 0x1556401820d0bce 0x9a43a783b30e6d) (w 0xdae106836b04e6 0x1594207864714f1 0x20cc3a943b38bee 0x139420783b304c6)) (q (w 0x1cda1d9c36b09ce 0xecc139855d84d2 0x139420785f70c8e 0xdae2b2836b09ce) (w 0x23da1d9c9f105d9 0x15e43538b6b13e2 0x98c35445a19446 0x168401c45a784da))) (q (q (w 0xfb42bf88d909ca 0x9dc0ca86b70d56 0x22bc1068b2b078a 0x1d4a01cc36b0b4e) (w 0x15fc46c84e50766 0xe438087390e6e 0xf1459588af0b4e 0x2d041b5820d0aca)) (q (w 0x8343fd403986d6 0x168645986c086d7 0x16de2fb85e71005 0x17943ff45bb841a) (w 0x8342dd87fb0b7b 0xe602c80388b77 0x83439781271005 0x8c4106828a824f))))) (q (q (q (q (w 0xe4093828b9006 0xe40658127841a 0xe409380af04fa 0xe42f686be8197) (w 0x49c1368768824f 0x32c272836b1236 0x8342db80cb8072 0xef21b5c36b024f)) (q (w 0x24942a188530b6a 0x16de2b280a3081e 0x1684136895b0ed1 0x49c272836b0b6e) (w 0x16401c820d0196 0x1d3c5a188028073 0x83443a40cb841a 0x1d3c01c80cb1006))) (q (q (w 0x2dcc40140cb841a 0xa2c1068565078a 0x1fec01c80cb041a 0x32e1068555041a) (w 0x2802031c03900c6 0x9f435586c50d4e 0xe40658a5d04d2 0x5bc0bb8684824f)) (q (w 0x32c2bd86ec8517 0x942093c1270072 0x8ec4d0854d0c86 0x1e621b5c0a3081e) (w 0x20bc1dd854d12f2 0x28c1b582bd0b6a 0x16f215ec40f0aca 0x18e065812700c6)))) (q (q (q (w 0x18c52e81250f01 0x49601c80cb0b76 0x15ec09285570f01 0x49603180390196) (w 0x2bc271859914b9 0x18c092857b0bee 0xee401cc0390196 0xe602c803880c7)) (q (w 0x1d2c26381d503b9 0x2a942a385a90b56 0xb542f98505146a 0x282429f8892815f) (w 0x49629f8a088197 0xf7a093c55f0b85 0x158c32341d58a7a 0xdbc29a83c886d7))) (q (q (w 0xa8c503436f86e2 0xee6553833486e3 0x153a1e4c4cf0f69 0x1a1a0d6c1ab035a) (w 0x97a263c17102ba 0xadc1e8403f807e 0x14dc55842b789ee 0xf261e487b6899f)) (q (w 0x7522aac58b0f59 0x10e411e41d58a6e 0xcde1ec8336847b 0xeec1df841f08a1) (w 0x2a453443d98ad2 0x22443e045578ad2 0xaa22ccc3c50b1a 0x26843cb81e912ae)))))) (q (q (q (q (q (w 0x1b54428818b0482 0x192424381470d26 0xfb422d805305d6 0x894118857f0e26) (w 0xdaa0a3c7b50ac6 0x51a0c5c4110c06 0x62c27241478bc2 0x1efc0a387b311ae)) (q (w 0x51e2bf87b70b32 0x72a0c5c18b0f75 0x25142e382f90282 0x158c2e18313144a) (w 0x89406a825b120a 0x60c58741418afe 0x354482814109f6 0x15fc38987b1147a))) (q (q (w 0x5062b1822501d6 0xbae3e088a706d5 0x96c0c180f509f5 0x230a07ac22504ae) (w 0x12fc18984fb0306 0x70e11281c30382 0x51c02982d50ee9 0x2af40e187b70f6a)) (q (w 0x1bc422d80f5114e 0x8942bf87131646 0x5040c587b30ac6 0x3d63e082eb07d6) (w 0x152c12584bf0ba1 0x237c14389368283 0xc2418281e303ba 0x1eea0a3c2d5118e)))) (q (q (q (w 0x23420c5c7c10666 0xbc448b41c38c0a 0x70a0f1c0f50e7e 0x8ac50341c3831a) (w 0x101455083090497 0x14a143c2d51332 0x191c22d83ed0a7e 0x1ed414380f9110e)) (q (w 0x15fc2d787c105aa 0x1ec40c587b701ea 0x181406686f101aa 0x1c4c0f187750386) (w 0x254407c851685d7 0x78c3ba82eb0f7e 0xe3c45b42eb8e26 0x5544f38693008e))) (q (q (w 0x23ec28b82450582 0xcac04a89170e26 0x1ecc1f58a3d099a 0x21344a88843024e) (w 0x15fc2c687bf11fe 0x1edc07a873f01d6 0x85c18441278316 0x93c0c082d307aa)) (q (w 0x1c4c0f187750c0a 0x11c1c78a6e83c7 0x65c0dc8693125a 0x1f0416a828704aa) (w 0x15fc38986050386 0x49c2d782eb01ea 0x1edc26c83ed0656 0x78c378845b0316))))) (q (q (q (q (w 0x49e07a873f122e 0x71c4ff80b11289 0x14fc12c825b03fe 0x15fc20886030c8e) (w 0x2c409387b28163 0x2c607a818b05d6 0x62c31388ad0b85 0x3ac0588a3d0f62)) (q (w 0x20407140b18f76 0x15fc267859481eb 0xdac13b873e824f 0x1acc02c8415114e) (w 0x191a0c5c3c50162 0x62c3e041c38c0a 0x78e10687b28317 0x916238846d15ad))) (q (q (w 0x93e3a0820d0e7d 0x17ac2bc86ed0e25 0xb06395872f0e6a 0x15940d642eb8d4e) (w 0x1e6438041ad8756 0x1c3c0d381ab04ea 0x4400680070c8a 0x6b62d181ac84eb)) (q (w 0xbae17582750d4d 0x354490895f07c9 0xf5620183ab0b16 0x6b2192ca9f0649) (w 0xddc19a41ad8b06 0x98c56e87348823 0x159c1db441585d6 0x1c4a28bc7010566)))) (q (q (q (w 0x6ac20a87010f32 0xeea20ac6a7034e 0x2a41624567887e 0x6ac0e883b70482) (w 0x74638081db034e 0x6ae0d381ab0f31 0x8e20edc43f0aad 0x1004517423981ba)) (q (w 0x89447189a0876f 0xacc15185ac8aaf 0x16862f7897a8b33 0x3864ce89b701c1) (w 0x159a2dac05b025d 0x117c5534567881a 0x73c16c82c48b6f 0xec4d14285850a))) (q (q (w 0x29322ddc22510be 0x9b43b745bd8146 0x267c51745c38afe 0x17de2b1823b153e) (w 0x17da15ec2bd0bd9 0x17de20785bd0a9a 0x1dbc0de83ed1615 0x15d40eb87f11542)) (q (w 0xb142a183a50f9e 0x2cc3ee860b124e 0x127409583bf123a 0x254c014810705fe) (w 0x15843f38a470f2e 0x79c2f682bd081e 0xeea15ec5f70466 0x17dc0f382bd12f2)))))))) (q (q (q (q (q (q (q (w 0xc9428a42bd881e 0xaf2192c40f0ac2 0xaf63a987c110ce 0x246a24ec90f1005) (w 0x9f424e45f7931a 0x1dbc2fb849d8d8a 0x17de40186c504da 0x15842ca85431505)) (q (w 0x1e1c21085988bf7 0xe9413e8a750a9e 0x6e43f384ad1616 0x2cc57a84b904ae) (w 0x1fc4136876f161e 0x258452345998e6a 0x25e458785990bfb 0xfac2e1826d0ede))) (q (q (w 0x12744bd85fb0f9e 0x79c11a82330bee 0x1b1440185610e6a 0x3bc16186fc846b) (w 0x3ba161c0b30972 0x279c05c892d0c36 0x241a05cc7cf0dfa 0x96c0dc80b905a6)) (q (w 0x1b8407e81690586 0x21a404580a90cfa 0x1dbc11286d3047e 0x136419585c304da) (w 0x102c3ee83eb0ac2 0x2e602484010f9e 0x138c47e8605120d 0x2e43f885610ffe)))) (q (q (q (w 0x70c3ff40b98d8a 0x9b413e876f0f0e 0x8d405c86c50ac2 0x1f044018753057a) (w 0x3be32183be8173 0xa9211ac0291689 0x8c40db420f841e 0x150c48686ec857b)) (q (w 0xaf40508029077e 0x1b4410840f0ac2 0xeac1db42c39006 0xa401283b6893b) (w 0xb0c05c43b78756 0x284453340b98f82 0x10e400442c38ad6 0x100c4fd44b9888a))) (q (q (w 0x15a414184f30d8a 0x2e41d581b70462 0x247436241b78f82 0x6dc01482050506) (w 0x2c820dbc7c10172 0x279c33742058876 0x166614180b88ad7 0x170e0408085025d)) (q (w 0x277a2fbc4230241 0x2e22fdc5530862 0x24b4335460384fe 0x1212305c1b90b1e) (w 0x15aa30ac43102b6 0x2b5414b843102b6 0x1dbc2b48879127a 0x201413c826f0ea6))))) (q (q (q (q (w 0x1bf43e783ef041a 0x2e43e086030f0e 0x5b42fd461b836e 0x115430545fb8bba) (w 0x17e449e87b904aa 0x9bc3a9876f132a 0x15bc30d813904f2 0x1e1c2cc86c50aa6)) (q (w 0x83440285dd0c06 0x2e43ee83ef0f82 0x13ca2fcc1b70f9e 0x182e2cc80b904f2) (w 0x24f421885311071 0x21e456a86fd052e 0x1d4c3b78569019a 0x17e4059827904de))) (q (q (w 0x1e1c2cc86c50ade 0x83440285dd0c06 0x1f3c05c83ef0f82 0x1643ee860b036e) (w 0x6de20489248173 0x215c11282730ea5 0x18143c382690ede 0x1b1445583ab12f6)) (q (w 0xfac1f683f90f9e 0xfdc40145998f82 0x10e41de45998b32 0x159e04e85668bf3) (w 0x15a41d780970779 0x182e28284e68c07 0x1142274c3f509d1 0x2b5a30dc345069a)))) (q (q (q (w 0x187e20e837906b6 0x1742310c43315ad 0x32439e462792ce 0x17944bd464381a6) (w 0x18c3a045e58ea2 0x18e39f87510bca 0x2b22f2c39515ad 0x18c3a946558006)) (q (w 0xe441cb8ad680c7 0x128c254845f0723 0x12a6219873e88bf 0x117c23282050c41) (w 0xb4038420587fe 0x149c03d807f0a12 0xb3c16c81ef03da 0x65c436830b0612))) (q (q (w 0xc403c41ef8436 0xe0c12a81c71202 0x7740f6838107ff 0x8b42e985d11126) (w 0x2a842a5853f0456 0xa1c1818405030a 0x169c39b82d50322 0xe3c345821b03de)) (q (w 0x18c2d787010712 0x17bc2bc80590e86 0x7b41ff41ef8666 0x164c0ee83810a32) (w 0x8b42e985d11126 0x2a842a5853f0456 0xc241818405030a 0x17bc2bc821b0322)))))) (q (q (q (q (q (w 0x1d020c8c2d50666 0x152c545805307ae 0x228c2e884551126 0xa9415a850b15ca) (w 0x17bc2bc82f10e02 0xb5419987470e8a 0x9545248648850f 0x11cc09e84830e82)) (q (w 0x2a842a585d308aa 0x1b2c202819f0862 0x15e41848303050e 0xccc3a3818f0bde) (w 0x1a2c0b982d507f2 0x1c0403185af0322 0x2a820c7c6a90e86 0x63c50382110456))) (q (q (w 0x1c042d3873705aa 0x7bc199857900b2 0x120c3388340831f 0x63c376873e8323) (w 0x1d4c3a685ef0af2 0x92c181418f8e9e 0x6344a68b28833f 0xa1e302899283df)) (q (w 0xa9215ac15b0d95 0x23740bd89870422 0x25bc10782148703 0x856305852a841f) (w 0xf921ffc3f70bf5 0x1cf405683310c86 0x91441140ad8b0e 0x1e742c88334880b)))) (q (q (q (w 0x11961ff868a88bf 0x164606e858b07d1 0x602280430001 0x187c45c85e70e99) (w 0x5dc39c404386f6 0xeac20183de808b 0x93c2c1804286f7 0x2d5439f40438ea6)) (q (w 0xe443a640438086 0x1cfc310c4330c17 0x19c62f98a848cb7 0x187c1bb837b115d) (w 0x161e39f85870b1a 0x19c4342c27f0e71 0x1d4c2c38ad70842 0x161e3a6835b0c3e))) (q (q (w 0x1b2c338816f0e71 0x1a2a348c4390842 0x11441ca8307008a 0x1d4c2c0869115ae) (w 0x292c39f84530dce 0x1c042c387410ade 0xd6c30f84290712 0x17743a684e10aa6)) (q (w 0x10c3a8865b0e86 0x11632d874307ee 0x1cfc1fb86210e85 0xf4032814c8b03) (w 0x10e439f414d8822 0x1a2c1ca8ad70b0f 0xd6c0b481730d96 0x1143a3856d08a6))))) (q (q (q (q (w 0x10c3a8855309c2 0x5ce2c084290712 0x1b9c067814d07c1 0x1b2c227815b0806) (w 0x11ec02280430c3e 0x2b5c211858702aa 0x15b4229835b072a 0x154c27080450e8e)) (q (w 0x10a41c480430ea2 0x5360b986a90b02 0x112c067840307c1 0x58c1a683770dce) (w 0x1aa40a6868b0742 0xe2423d845302e6 0x154c1ad861f0852 0x15b427080430ea2))) (q (q (w 0x5362c080450e8e 0x126424d82050e7d 0x10420a6c14d0e86 0x160c3ce841f0b6e) (w 0x1d0c3a984950722 0x10c3a8814d0bba 0x17920a6c74d008a 0x1b9c34586cb047a)) (q (w 0x114c525817702de 0x154c1ad84290712 0x160402287470ada 0x13840a687410e7e) (w 0x10c3a885df0e9a 0x816219839082e7 0x17cc2ea851d0611 0x554373873905b6)))) (q (q (q (w 0x17742298a4b02e6 0xe243a682050e86 0x1d442a9861f0852 0x1143a3856d0086) (w 0x5343a0873f0b02 0x1d0a021c75309c2 0x1163a1860b0952 0x15e42e78519073d)) (q (w 0x53425e8592829b 0x11ec1ad861f0af2 0xd34021874f008a 0x1d4a0a6c7530842) (w 0x11ec0a6844b0e3a 0x18c2d7835b008a 0x11635480430e9e 0x15f420083ab07bd))) (q (q (w 0x63c13e8738829b 0x116021804502e7 0x11402189150e9d 0x1161228a848087) (w 0x26fa102c2b50909 0xad628484710b06 0x1d4c2f38a230e7d 0x114122845e86ef)) (q (w 0x93c2c1837715ae 0x168c2d780630e9e 0x1cfa022c7530bce 0x1d3c12780450806) (w 0xf7a022c5af00c6 0x8e2031c3e901f2 0x17ec3a8423982f2 0xfdc3a0824f0ade))))))) (q (q (q (q (q (q (w 0x129c02184a2848b 0xdde2c189f28087 0x96a1c8c3311519 0xe562c5822d01b2) (w 0x1ce21cfc0a10c79 0x10c39b85f504d6 0x18e423380f701aa 0x10e20183ab0ea6)) (q (w 0x3cc00f849d0441 0x812079c64301aa 0x208c2028455088a 0x163c33a86510ea6) (w 0x252c1d585530bba 0x1d4a102c4290ae2 0x8143a88443080a 0x20f2102c4030756))) (q (q (w 0x8121efc0f30806 0x1cdc07983df07ee 0x59449f866e840b 0x1d4450484450e72) (w 0x10745aa847915ae 0x8b44ba832d08aa 0x10a410283d51242 0x11ec09c894b0806)) (q (w 0x65c342420587ee 0x193c243868b020a 0x11542ee833d0c66 0xf941f18751064e) (w 0xeec29b8565063e 0x1cf40488205077a 0x252c02084030756 0x160c3a9420587ee)))) (q (q (q (w 0x100c1d5803307ca 0x11542ee88b6865b 0xf941f18751064e 0x14dc2b2838f02c6) (w 0x814026839f0d16 0x100c1d583f7065a 0x1d0a020c94b0082 0xf1441f80410086)) (q (w 0x24433140418806 0xe7c1f280330e7a 0x1043a785610afa 0x10607984030756) (w 0x1d34021c5eb12f5 0x42a048c74f0ea6 0x24bc39c80a1031a 0x10432180d50122))) (q (q (w 0x119444240f38806 0x42c102c739032e 0x15c405080f30d96 0x2444a5892f0e6e) (w 0x100c020864301aa 0x1d4c15a874c8123 0x1d442b28a7716aa 0x190c20183ab0122)) (q (w 0xa6443786ca8123 0x16c40ef81a30536 0x18942cf842b0b66 0x1d2439d85030cca) (w 0x3cc1fb837281e7 0x19ec1ab810302aa 0x1944335888d0cda 0x1212079c56d0cea))))) (q (q (q (q (w 0x21440ad843107ee 0x1d34022875101e6 0x12ac415879f03ea 0x10144a580410ada) (w 0x1d0c54b83c5107e 0xc9c41184550c72 0x244201858307ca 0x1944335888d0756)) (q (w 0x1143a640f38cea 0x56c24284310ea2 0x121c345808d0d96 0x3cc3a3833107ee) (w 0xf1441f80410e02 0x1d0c2c18a9707ca 0x100c41184550c72 0x19d432880910756))) (q (q (w 0x27405640458e8a 0x134c08387470142 0x100c1d5858f0ada 0xfdc4a580910082) (w 0x24431c8743008a 0x1d4c4a184030756 0x1d0c31c87528083 0x1161d584030122)) (q (w 0x1d443a98a230809 0x176c3a680450bba 0x24420183ab0082 0x1d3c02187528083) (w 0xc62020c74d0082 0x53455487330102 0x2360058654808b 0x2d22048c5a91431)))) (q (q (q (w 0x2b60c780a18082 0x3ce4158a370f3d 0x288a081c5f31399 0x81c45c414d8bce) (w 0x68e2d185d30f22 0x68a050c0a10e9d 0xb5a0efc5650bce 0xdb41b74207819e)) (q (w 0x344063870e8533 0x20e04187ce8537 0xa7a060c4b30181 0xec42d2429f82de) (w 0xc9e1cc8b3685af 0x1afa196c58909f9 0x1ab2198c7fb0506 0x1b1a19ec6c104fe))) (q (q (w 0x3440d7435782ba 0x13ec4748828835f 0x294385436d844a 0x58437a436f8126) (w 0x25c28643738d2e 0x15a430e83c287ab 0x6ac13387008787 0x4442a82710d62)) (q (w 0xb3c382800d000e 0x15b407943df85aa 0x64e0c9863081e7 0xf8e17582810e11) (w 0x76e37881db0dcd 0xb021f4c33507c9 0x1634041427584ea 0xb062f48b5c8107)))))) (q (q (q (q (q (w 0xc02179c5f305e5 0xfcc2904301887a 0xcde01e8336880b 0x21a20dbc57d036d) (w 0x28c1ea44118ad2 0x107e2f389e487ab 0xb8202ac5e900a9 0x179c11742e18bfe)) (q (w 0x2be2c280ae845f 0x13a20a0c4c10281 0xb0c041442b89b2 0xb0e5788b0e8107) (w 0xa621d9c55f0765 0x28c19242998ae6 0xa7e2f0829e864b 0x21021b6caf106d9))) (q (q (w 0x116c0af443d8ae6 0x111e054844682bf 0x9962f885a904c9 0x113e21a84630949) (w 0xf8e1ef83e30305 0x444232c0090e15 0x73c2624479822a 0xc6c2aa8758892b)) (q (w 0x181445443198632 0xda627c83688937 0x284a24ec09f0475 0x37c46744a3873a) (w 0x74c0eb821e894b 0x12a620687be894f 0xce412d84c3038d 0xee40ea433987ba)))) (q (q (q (w 0x18040e389a28773 0x1b0a1eec0d1028e 0x73c19c44bd84da 0x109a19cc3e51516) (w 0xf721f2c115086a 0x89442f83dd81f2 0x109e2bf891b06d6 0x13062d4846f0ba5)) (q (w 0x2a62261c0c71599 0x89434044a98952 0x1a02262c9cf148e 0x13a639881b30c22) (w 0x15142a585d11009 0x90417f82f50a0e 0x1ff4274823b12fe 0xa9c53f44e9939e))) (q (q (w 0x1f9419f862d111a 0x1312153c3ef0656 0x11c15387ef09d2 0x8c40cb869d14c2) (w 0xa9e27084a90fb6 0x1cc43fe87031009 0x3ba153c2a70953 0xbfc2de823b0a9a)) (q (w 0x200420785ed020a 0xa9e4e787bf054e 0xbc440088310bd9 0xd044c88482898b) (w 0x190440886330c92 0xc7c21481908683 0xf341d28251105e 0xfbc2708a610682))))) (q (q (q (q (w 0x1bec22d84c50ade 0x65c0c087db0d3a 0x1efc0aa819b01f2 0x254a0c8c2a70166) (w 0x12a2128c39f0a9a 0x130c3b641918322 0xe9613f87848683 0xf3606980c90ced)) (q (w 0xc96192854d1381 0x1f6a254c4eb0a4d 0xc943fb44c380b2 0x41408582510682) (w 0x289a192c5690146 0x7c4f1804f083a 0x1f343ab891d0756 0x15a40cb818d054e))) (q (q (w 0x41c19284c308f6 0x9a43c242a78146 0x234a153c2a7098b 0x28c153876d044a) (w 0x9fc40042a78ad2 0xd6c03c84a70aea 0xf643c28aa100e2 0x6844938495058a)) (q (w 0x4ac30d85430322 0x274c0f48235077e 0x25743e6879909f6 0x35411280c701a2) (w 0x15a4051876d0682 0xa9c07b84c308f6 0x2012038c4c5064a 0x107417a85450ba6)))) (q (q (q (w 0x278c53d82410842 0x34c1e689630052 0x1f343ab891d0756 0x28c03888990322) (w 0x3dc261847b0ad2 0x692038c325054e 0x15a4051839f003a 0x1c40c084c480f3)) (q (w 0xe94400412b864a 0x4ac3b683c30afe 0xc9403881810e62 0x1f340c883a480e3) (w 0x1c420784031002 0x14e450740718146 0x64629e81a48257 0x1efa0d0c2251135))) (q (q (w 0xf742c9407180e2 0x28242f785851126 0x1cfc0208740854f 0x1061fd83ef0d52) (w 0x2142192c4e70a55 0x194424088ed0862 0xe3439043418cea 0xae40fa83410532)) (q (w 0x201c4968535074e 0xcac39f873b0e92 0x28cc335888d1022 0x154c2b983f30bba) (w 0x15cc29a83c683eb 0x1cdc2ce81988683 0x5c1ac80bd0b62 0x10bc1c6833f0676))))))))) (q (q (q (q (q (q (q (q (w 0x1d2433286670c4a 0x116422a83ed0e76 0x1d4c22d86e708ae 0x5c0798744802f) (w 0x19ec22c832b0a02 0x18d4335888d0cda 0xfb42ee8a330cea 0x2f62a987470ae6)) (q (w 0x1572079c4ab0e89 0x17ac39c85d505ce 0x1b9c22a874f031e 0xcee3a9874d08b6) (w 0x2f451986730571 0x93c3a885530bba 0xfb41e280f30676 0xf3c26c85730966))) (q (q (w 0x6ec25d40bd87da 0xcac2b680bd0a02 0xfc43a240bd89aa 0x28cc335888d0a02) (w 0x154c2b683fd0bba 0x1aa41e2824f0ea2 0x140c1a98ae881e7 0x2f407980170332)) (q (w 0xf3c39b80b305ce 0x19b433d84d511aa 0x1b9c33a8635111a 0x28cc335881107ce) (w 0x154c2b683fd0bba 0xcac1e2824f0ea2 0x1d4c22c84550d52 0x41c6833e802f)))) (q (q (q (w 0xd0433286670c4a 0x1d2422c8457002e 0x223419584d50e76 0x204405a86750c6a) (w 0xff42ee8a330cd6 0x93c3a885530ada 0x12ba000c6a9078a 0x3b425a8299071a)) (q (w 0x22844968535074e 0x18d43288001100e 0x19ac33a8811111a 0x1cec3a485dd1466) (w 0x1aa41fe84d50ada 0x93c3a885530656 0x1643a14001878a 0x2d6194838a802f))) (q (q (w 0x2a8205ec3230775 0x86410940ed843a 0x6ee29e83b881e7 0x84e1a2834d0895) (w 0x1ce20b9c58d02e5 0x63e2c6818f04d2 0x63c39b89130c2d 0x1d3439f81730d52)) (q (w 0x30633080c082e7 0x63e0b9827f0e9d 0x51c0f782050d95 0x1d042b787530e02) (w 0x5cc3a7824f0ea2 0x2bc4fa88af0e72 0x14140c787390be6 0x162438084dd0e9a))))) (q (q (q (q (w 0x1d140b9874f0ea6 0x1cfc0b980a0840b 0x13b2102c2050143 0xea40614219871e) (w 0x24b440386130056 0x20441c6847f0686 0x2cc09287528057 0x10a459d879303ea)) (q (w 0x63c39c82050e8e 0xf1412787510aa6 0x1d4a061c1730e9e 0x83c0c787390e0e) (w 0x58c0ad868b0d96 0x1c04061848502aa 0x1d3c020818f0e72 0x5cc457845b02e6))) (q (q (w 0x19344458a32824b 0x93c3a88553024a 0x8143a3856d078a 0x4960b9874f0082) (w 0x1d040b1c0ad0e7d 0x4960c78739024a 0x1b2c59d81630489 0x8140c2817b0d16)) (q (w 0x5cc3a7818f0e72 0x1d320fac1250dce 0x11543a98585060e 0x83e0c787390e02) (w 0x83c061c0c30001 0x1d3c10287470e82 0x28409286e702e6 0x2b4127420f8d96)))) (q (q (q (w 0x10c4122c73f0ea2 0x1ce40b9874f041e 0x17cc571420f831e 0x5cc3a780010ea6) (w 0x63c39c82050e8e 0x106215cc74d08aa 0xcd41f0859114d6 0x3740a9806900ca)) (q (w 0x1a2c15c8741015a 0x12142448455071e 0x10423d8205041e 0x1b9c16981730e9e) (w 0x19440c78739024a 0x2b12056c1f50cea 0xb4c0a982550b7e 0x63c39c820501ba))) (q (q (w 0x83c2398752841f 0x7d60fa81250dce 0xe9c01580eb0001 0x120440987930532) (w 0x104123873b0e92 0x19ac4468811024a 0x1d1c26a86750ca2 0x154c3a080ad040a)) (q (w 0x1d3c0fa824f0ea2 0x7d43a082b902e6 0x1d02000c1250dce 0x423e80a10186) (w 0x1d1c0b9874f015a 0x17403d4001840a 0x1d3c0b1824e8057 0x2860c7873902e6)))))) (q (q (q (q (q (w 0x2843a885531465 0x1d1c2b680410002 0x5c0b9874f040a 0x1d0c2ee82448003) (w 0x63c39c800100b2 0x882000c1730e9e 0x242000c00102e6 0xdc41844017869a)) (q (w 0x2020c605060a 0x9bc3ae40918e06 0xc2412589468143 0x30e4718000815b) (w 0x142c3c682670eb9 0x1c5c2b287af05c2 0x1f3c41b80010bb6 0x110c3d841258f62))) (q (q (w 0xb044db841d13de 0x1f3c092826f0eba 0x1643e141258f92 0x4943e685dd02c7) (w 0x49413f8776824b 0x5ce1598000824b 0x63e04a85dd0f7d 0x20120fac5bb1009)) (q (w 0xa0c36142059346 0x25c4ee420f80e2 0x8942b485fc8443 0x9161108071078a) (w 0x20c44c2813d0611 0x91439882f1100a 0xb4431181bf03ee 0x20042bf8225039e)))) (q (q (q (w 0x155c0fa8220848b 0x8144008731048a 0x7d63b68225041e 0x1b4c02289c50671) (w 0x15a457082f709f6 0x162c1d582250e62 0x10043b688ab12f6 0x902022c1f50f9a)) (q (w 0x11407e822101de 0x1db411285690802 0x1160fa87cd0756 0x1b0c02282831001) (w 0x1c425e404580e2 0x14143b34045808a 0x14f42a1836c81df 0x816238899683eb))) (q (q (w 0x83e2b783f30b1d 0x942110c0d30721 0x3ee2b480fb01ee 0x225a122c2250f31) (w 0x14e429f88a30406 0x224c093859b01a2 0x32e16a85ef0196 0x109c07c80ff0585)) (q (w 0x15fc30286690ac6 0x2684078880c824f 0xdac11282f905fe 0x23c385424b8afe) (w 0x11b400b424f948e 0x258443d80e284a3 0xa66112885f0b76 0x21c215cc46307c9))))) (q (q (q (q (w 0x24aa170c58308da 0xa5217bc56914f6 0xa560ee83df11be 0x26f441b89710475) (w 0x36438542b38566 0x67c307430581be 0x15bc2b687c4833f 0xc8e3348000860f)) (q (w 0xce6018802f04a9 0x2ba19dc9c30001 0x139c1ae4341828e 0xd4e4fb80008687) (w 0x84450382a50225 0x8d418d411382f6 0x8462b483bd0c06 0x1b0a022c0450f7d))) (q (q (w 0x6cc24e435980e2 0xe2e21886d486e3 0x1aca0f1c1e30f85 0x11bc177438d8162) (w 0x102c2b0886a85df 0xea633f82c2874b 0x10c414f852f147d 0x124c0b282a90dba)) (q (w 0x60c2ac8781142e 0x1ffc5008071054e 0x1f2437b83ed08b6 0xea405980d5019a) (w 0x93c369809f0f52 0x1cac2bd86bf035e 0x8942b187d70fc2 0x175409e80f4849f)))) (q (q (q (w 0x268c0a384bf0aae 0x1c942dd82d5118e 0x51e112885f0bde 0x1e021d4c2e50925) (w 0x1cac1e2814704fa 0x94466414781d6 0x217c2ab88e3060a 0x51c3e4827d0f02)) (q (w 0x8942b1872b0752 0xb442494025849e 0x9601287fe828f 0x1afc52280cb0ffd) (w 0x94000886504ee 0x2b62012c76900b2 0x14bc46040cb85a6 0xb4e2fb812e849f))) (q (q (w 0x1ec2182c2730ef1 0x10d4004418b8316 0xaa409b43b98882 0xefe59280248777) (w 0x9429d86a50ca5 0x2c21e1c025149e 0xefe01283bf0aea 0xefc1e3c27d0d89)) (q (w 0xf0c30285eb0f0e 0x138c24d4025804a 0x9a43c343bf8af6 0x1b400043c3804a) (w 0x1ffc271849b1162 0x1b61e187c10af6 0x921e1c9630001 0x12e405e43cd84da))))))) (q (q (q (q (q (q (w 0x31408240bd8012 0xf3e069870a818b 0x181c149868f0d65 0x1adc45887b28527) (w 0x158c2ca42938526 0xf762f587d687b3 0x21e7c3cf0919 0x32424642f785ee)) (q (w 0x15d43ba43cf879e 0xccc03643e18f02 0xf96394893a8667 0x2522199c3331489) (w 0x1bb43dd43e587ca 0xccc143857b0bde 0x92036c06d07c2 0x1afa143c06d0b4e))) (q (q (w 0x1b43568287077e 0xa1e1d685f880db 0x1b2199c9a10001 0x312012c02504d2) (w 0x1b60bf8a050a46 0x31603382e902a1 0x27f418782a90b69 0xc3a08ac5a9022a)) (q (w 0x5fe062812f00b6 0xd5205bc0bb016d 0x153452340bb8012 0xf3401242e993f6) (w 0x2ac11a81a4804b 0x3c23241a5916a 0x8d62208b1b086a 0x11e409880570745)))) (q (q (q (w 0x10c436e43558006 0xca440a80b48747 0x3c05d40b588b2 0x7541bf81ba8177) (w 0x59c57741bb8a72 0xc5411a813683ab 0x8c03f806700d2 0x15c0bc8027003e)) (q (w 0x9e07980188047 0x2034c2b10001 0x16a44f1407f8bda 0x33c54740f38a92) (w 0x149c2ce8628819f 0x257400041798b9e 0xc5623a83848563 0x1bfa194c4751699))) (q (q (w 0x64028437f8a72 0x2a4000438580fa 0x142c0fc85d0877f 0xf36482800083f3) (w 0xf861a6846d08bd 0xef42a681a5148d 0x2a41dd41a58ac2 0xade2ff82b68153)) (q (w 0x1ada1ddca1d0619 0x1f0c3d9875f1242 0x21dec05904de 0x6cc00042bb8576) (w 0x90612080008367 0x212ec25d0001 0x8fc00043fb901a 0xa8e1518000847f))))) (q (q (q (q (w 0x2157c2af0001 0x90c00040a38146 0x8ee11d80008487 0x2205c8270001) (w 0x24c00040a5814a 0x23e04780008127 0x204bc0970001 0x2ac000409f813e)) (q (w 0x10862b480008157 0x2112c2250001 0x89c00042338466 0x8de11b8000844f) (w 0x2213c8990001 0x2394000442f89fe 0xaa6154800088af 0x222cc8c50001))) (q (q (w 0x217c000445f924a 0x6e00d800088c7 0x2232c61d0001 0x13ec0004479923a) (w 0x11fe493800088fb 0x2240c8bd0001 0x19fc00044859106 0x123631180008913)) (q (w 0x2249c9530001 0x175c000449d9276 0x12ae3cb8000894f 0x2257c9db0001) (w 0x27b400044b5938e 0x12f629280008977 0x225fc8cd0001 0xf4c00044918922)))) (q (q (q (w 0x130e41b800087a7 0x2262c9090001 0x25dc00044d592e6 0x3f607e800089bb) (w 0x20e5c1cb0001 0x25a400044e392d6 0x13ae53d800089d3 0x2114c2290001)) (q (w 0xc4c00044ed8c56 0x13e63cc80008627 0x227dc7570001 0xc4400044fd8da2) (w 0x13fe4d880008623 0x2281c5230001 0x1af400045078e4a 0x14763fc80008a1b))) (q (q (w 0x2290c7c70001 0x2a740004523955a 0xb0e16180008a4b 0x2295cad10001) (w 0x2b4c00044b7896e 0x14d656f80008a5f 0x229dc8350001 0x2c04000453d95fe)) (q (w 0xc3e18780008a87 0x22a6c6090001 0x2b6c00045558fea 0x157642980008aaf) (w 0x204dc09b0001 0x111c000455f8b7a 0x158e5008000888f 0x21b5c36b0001)))))) (q (q (q (q (q (w 0x6dc00041ab8356 0x145628a8000836f 0x2208c4110001 0xdb400045698b76) (w 0xf561ea800086db 0x2321b7c36f0001 0x684000408d8462 0x1c603880008343)) (q (w 0x2095c12b0001 0x1e400041918322 0x8c6122800080f3 0x2122c24b0001) (w 0x126c000424b86b2 0x106020800086b3 0x2022c0450001 0xdc400041f583ea))) (q (q (w 0x3ee07d800086e3 0x2108c2110001 0xa640004127824e 0xace15980008533) (w 0x21ecc3d90001 0x1b400043e587ca 0x45608a800080db 0x20bfc17f0001)) (q (w 0x269400042e985d2 0x6960d280008937 0x1eda000c0a90001 0x1ad2054c7bd004a) (w 0x2459f45758506 0x2594187457b801e 0x108c08e45818552 0xa1417d820a8b0f)))) (q (q (q (w 0xaa2142c1d7058a 0xa7a0bfc17f018a 0x287214fc52d0a66 0x9bc054417d82fa) (w 0x113c23583ba8153 0xbe42ec42c58be2 0x65c04842f98b9e 0x16a423685ce85f7)) (q (w 0x116c41d43bb8b06 0x98c020444f817e 0x1acc38982db0302 0x14b60c5875b04da) (w 0x20ec1f5826307b1 0x221c28c8b2c8b13 0x116c2e787b30526 0x1bc405f858908aa))) (q (q (w 0x6f413686b30a5a 0xbc43d8818b0eb6 0x1edc2bc87b50be6 0x15141204293804a) (w 0xb4c09b452d8a6e 0xe161ce838485a7 0x63444483ff0dad 0x1fc3d845458eee)) (q (w 0x49e09382448b13 0x1622122c5eb07b1 0x9cc3e487cf0bd6 0x224c3e743d98f96) (w 0x3ac3d88a3d0ac2 0xf663e583d90eee 0x63418182971429 0x93422a84cd02aa))))) (q (q (q (q (w 0x40c0578341146a 0x58c1ec85f30e2e 0x15143e6410385aa 0xc1c2c287170132) (w 0x1a541ec87c90206 0xf6426b8777032e 0x1614081819f0f8a 0x1ddc3e485f305aa)) (q (w 0x161408180ad0e2e 0x1ddc2f9871705aa 0x2841ec40ad8f92 0x2b62ba80a1815a) (w 0x1c5c28582770185 0x9dc14c41038d6a 0x17542a58259027a 0xc0c18481031536))) (q (q (w 0x15842c9851b05aa 0x1c5c2f986b50f62 0x2b43e588f10af2 0x1f243bb80a10d6a) (w 0x23e405b875c8143 0xebc1d680ba815b 0xfe01e803e816f 0x288205dc2830679)) (q (w 0x60c2e841038be6 0x168c2e38b0c82c7 0xc1e2a588468533 0x27a219ec5f1150d) (w 0x287a188c31100ae 0xbc405043ad888a 0x135e52c87ca875f 0x1f3a050c0a10f9d)))) (q (q (q (w 0x163405d43af875e 0x15161f98a7c8177 0x1efa2bac9a90175 0xd3422645898716) (w 0x18341e04345868a 0x1f721a6c3110b02 0xbd4228841d0ba6 0x109c095852d02e6)) (q (w 0xf0c275810b13b2 0x27ec001839f0052 0xeac20180a30842 0xebc27d847906be) (w 0xa8c2c38228873f 0x6ac275831700d2 0x33c23c84fb0842 0x1142067c0a30806))) (q (q (w 0x294c20e855d02e6 0xd3c0cd8033144e 0x28c0698a3b020e 0x13ec23c835f0806) (w 0x218c26e82b28067 0xd7e2f784ec8567 0x174a1e0c39f0f65 0x1f0423385f509aa)) (q (w 0x42c00e812b0a5a 0x27c1e0819b080e 0x11361cf83af000e 0x1c2c07584150121) (w 0x19f4203819b09fe 0x11460cd840709fe 0x13564318173047d 0xebc1cf84510f65)))))))) (q (q (q (q (q (q (q (w 0xd944de444d889a 0xd9643181730986 0x42451384670f81 0xf040cd840701a6) (w 0xe7e1d7839f089a 0x8ea1e0c079019d 0x1d6a203c87700d2 0x5b4127444d819e)) (q (w 0xe2c366838f07fe 0x101c14b84790d1a 0x7400d801f009a 0x11341fb85530bba) (w 0x157c3e0401f89c2 0x12bc57082d5055e 0x7c086822501aa 0xc40d0875a803f))) (q (q (w 0x9bc00f80d30066 0xdc200fc39f075e 0xb54257416d855e 0x24427941a181aa) (w 0xffc34981970f76 0x214438980eb0ae2 0x13ca127c0a309c2 0x93c3ad84af05aa)) (q (w 0x3ac051831301a6 0xb0a127c39f075e 0x12bc16a8b171522 0xcc3ad82250b16) (w 0x2c006800301a6 0x3540e284ae86e3 0x174c3b741c58eb6 0xf0c17a852d0256)))) (q (q (q (w 0xbdc06789210052 0x1074201847906e2 0xeac213810b13c6 0x71421084fb0806) (w 0x114a014c5af08f6 0x5540cb81c5941a 0xa217ac5530bba 0x7ac10a402984de)) (q (w 0xabc10b823b02f2 0x93c01441798be6 0x7e1cf83af003e 0xa61d780330f81) (w 0xc4c10ac0b90475 0x7c03881730052 0x100c01982f68053 0x3fc1e7424f8146))) (q (q (w 0xf7c159871102da 0x1e5458e8251131e 0x168c1b281e5068a 0x160c26e85e90986) (w 0x5cc28b824f0052 0xebc00f807110c6 0x71200fc39f08f6 0xcc067402989b6)) (q (w 0x33e2e582488067 0x5b606480d310f9 0x6da0e2c01f1005 0x13b4302802509ca) (w 0x1fea0dbc3af038a 0xd7c39782af06ee 0x2514016820a838b 0xbf417f85c50212))))) (q (q (q (q (w 0xd7c01987bc805b 0x740c883e88067 0x41e04f8003020e 0x189c17e85c50415) (w 0x724095806f0122 0x30c00e804d01ee 0x27c00182af059e 0x174428587fa81ef)) (q (w 0x1724142412b8256 0x8cc0e484ad0a9e 0xbfc037812b046e 0xf6c07b810b032e) (w 0xcc001809f020e 0x160c0e2847308e2 0x1a40b980c30342 0xd7c39782af059e))) (q (q (w 0x14e407987bc8067 0x11ec08582ff154a 0x5cc03482af059e 0x1cbc06180330a22) (w 0x1ef2037c09f06be 0xc1af806f0782 0xb42a48aa480df 0x1bc0b683470722)) (q (w 0x11b4102811d0452 0xb3c151806908e6 0x30c0198511055e 0x124a016c35f0e5e) (w 0x175429c854b05fe 0xb41bb83cf0bb2 0x30c2c180330a22 0xd7c39782af059e)))) (q (q (q (w 0xb420187bc805b 0xebc0db835f073e 0x65c3f9402d803e 0xb412787bc8067) (w 0xebc00f81b706be 0x69c04887fa803f 0xb610a81810476 0x1be29c854b047d)) (q (w 0x634079c0910f75 0x3de2af823b034e 0x24417d81550051 0x7c2b781a70f76) (w 0x1c42c487b50bba 0x7c1e288090f66 0x8ec0d3852301ee 0x8fc2a884d50abe))) (q (q (w 0x7744d983028053 0x139428340f7859e 0x157c3de4107804a 0x33c247412b8666) (w 0x140428287ed037a 0x2d4c1bc83a0819f 0x33c0b6c2f90a4e 0xc0c0f582c90fc6)) (q (w 0x17cc50380bf01ee 0x27e43b5809105f6 0xf1401686f90ff6 0x148c037855d003e) (w 0x89c111823b034e 0xa4a016c12b044a 0xb44498107081e 0x7c1e2812b0a7e)))))) (q (q (q (q (q (w 0x9bc3af402d80de 0x41e1378760819f 0x554229838902f1 0xc0c2e6858d0aa6) (w 0x19ec28287df140e 0x41c1f78a7d0cda 0x1bc11385f301ee 0x15bc01482250122)) (q (w 0x1c401685dd003e 0x8ec0d3855d09ba 0x10c413786cc820f 0x1c4048818d020e) (w 0xa4112855d09ba 0x33c11d81a7005a 0x148c0168029044a 0x7ac0b6823b034e))) (q (q (w 0x17cc503818101ee 0x7c1e2809105f6 0x69c291806f0aba 0xb401482270476) (w 0xa41128928819f 0xa610a80cf005a 0x28ec085801d0e15 0x2e427c8854805b)) (q (w 0x441f2849d055e 0x7c1e280e9094e 0x66c0828a3b0052 0x86c0a48308819f) (w 0x414067806d033a 0xf943e0406d8336 0x66c036840d0e26 0x33e07987c080db)))) (q (q (q (w 0x13a074c19b0e26 0x276420680791476 0x1b4074804f8336 0x17d402787c080db) (w 0x134174404f80da 0x1f0421089d9081a 0x13e03685f5009e 0x12a45a98ab30741)) (q (w 0xbec2858a8116a6 0x7c1e280c3059e 0x13c0148173055e 0x6ac389404f90da) (w 0xa8c503804e80db 0x24a4027c06d0052 0x13c3dd807f0ff6 0x1dbc1378802809f))) (q (q (w 0x13e02787c100fe 0x1fec02785f31251 0x1e602785f30bde 0x13c3ff86051005) (w 0x9bc3b7404f80f2 0x692027c079009e 0x1e6214838b081e 0x1ef2020c1270081)) (q (w 0x3a602780eb071a 0x1eec17a80910f81 0x1b406181470792 0xfbc2b7804f044a) (w 0x5cc038838b003e 0x1ecc074802900d2 0x2cc10e86e281d3 0x2e42ce84630b0a))))) (q (q (q (q (w 0x19ec11285310b66 0x154c1f7858f0cda 0xe8c07bc56f0bba 0xabc5708069052e) (w 0x5cc038801f0462 0x6ac06181470fbe 0x13c112802901d2 0x268c3ee41078fae)) (q (w 0x83a093c04f044a 0xd7444685db0cd6 0x49c0dc82030f3e 0x163415787d109ce) (w 0x1f7c0b980710aa6 0x1f4c19582a3140e 0x3a40d580c3028e 0x13c08382250052))) (q (q (w 0x3e41084127803e 0x2e43bf80910ad2 0x49c07b84290862 0x7c17887df020e) (w 0x5cc0388069052e 0xabc5708231048e 0x3a40d580c3028e 0x3de02782250052)) (q (w 0x2cc37c845b0795 0x7c153846308ca 0x1e436f4107844a 0x2c2c3f140798862) (w 0x118c4d180b30372 0x89400f85331006 0x41c05c4127809e 0x49c2d986791022)))) (q (q (q (w 0x8c421081ab052e 0x3a407b8079009e 0xa4034817300e2 0x1e600f832b07da) (w 0x103c17f80c70059 0x8c403f83cd0082 0xabc07481ab15c2 0x1f8a020c04f0052)) (q (w 0x1040b980710ab2 0xd0a038c0f70052 0x1fec4018a070a16 0x5cc03880790bb6) (w 0x1043f682a3055e 0x3a40d580c3028e 0x3dc02782250052 0xa607b80410fb2))) (q (q (w 0x34438580fb13b1 0x66c036854d018e 0x10340828029009e 0x15343dd80290336) (w 0x13c014819b00da 0xa405180ce8053 0x1060cd80eb082a 0x63c2b983610a89)) (q (w 0x216c00f80410f66 0x28c18985690eb6 0x28c3da401f8052 0x28c3e0801f0052) (w 0x3fc079401f8052 0x7c49a87c11126 0x3ac20a80290146 0x10611281ae803f))))))) (q (w 0x1edc02080a90eb5 0xa40518313003e 0x2c4131875a803f 0x1d6c131801e8053) (w 0x98c3ac40418162 0x1ffc0e18118809f 0x15842078893003e 0x418082)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544757999005658408721193205812),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,77380661402831324217852123),(12,7674638256168252850309),(13,103363288014900),(15,12953264180),(17,4868335440765490824775353729425541),(18,2040039),(19,596749969941091719748711989381),(20,136903425990709),(21,62871706577752443885592718),(22,72543518913499502723891346),(25,7969862718693315846279),(28,16980287575),(31,9076694405056833142919),(32,16711688345),(33,1148554810352132309),(34,138551418126388),(39,819735405523927093),(41,4989943235028163120981304092065879),(42,77078356151944722653913250),(44,225),(49,74357129229057803179794585),(52,106115556941876),(55,138001326964788),(65,76774759484807189300715639),(70,702645114753835061),(71,84122639949876),(72,9408924951215812640820),(73,86321663205428),(74,16979599447),(75,117107988783156),(76,77078356160951919358484642),(77,6420205617060791918644),(79,84122639835188),(80,14362001472),(81,117108257234996),(82,86321663090740),(85,117107988668468),(86,963870386418819095),(87,77077913376038257987870882),(88,136903426236569),(90,31435650374695259461566472),(91,117112150016204),(92,2080933),(93,12886147193),(94,65894427121817113412665477),(96,1052280166959075985055287967810),(97,869298643609600052),(98,77077212143019243320066193),(101,869295344537821319),(112,5172640913694370318367563439030406),(114,963870386419859607),(115,1491011),(118,9076874571032630321330),(119,77077913371531361771774111),(122,7895918115861831000198),(125,7859002109165579575348),(126,1121500773101920308),(129,77078245480487477101183151),(134,118209782243481),(137,596753596976872535763031662740),(138,347126400220972720893749396340695752646708),(139,42207248647614553676782130088520089747),(146,117656402206806),(154,7564052382712339865754),(157,62871189992352237745176712),(160,77380661344279578105241767),(162,67405731727066671241920652),(163,1040437629077045423),(165,15680200885398246309913),(166,1148557009375371469),(171,16644571318),(175,7139794463721548976613726559592479),(177,633902378359595186575514108066),(190,77380144799411770892738717),(191,42373645461717139747662525823989194804),(193,1148522920622260386),(195,9408924968811890991249),(196,136351656640537),(197,136903560691895),(201,77077913344508114605678737),(202,12886147125),(204,9408965508355497320607),(207,5192905997880423038980255173238946),(209,633902378470275654318923940002),(213,117108928356404),(214,1148557007630540963),(215,1040432131183157383),(217,95118829854772),(218,11544076420),(221,633902378212016725990781419735),(227,126455515504774),(229,76775976888869404324053044),(230,8265145769249180598430),(232,9298258008569567010868),(234,702640711069343769),(236,108203214782563847118708774),(237,8302003193961137995806),(238,102266259734690),(239,631425893670518139329705582754),(240,11879620740),(241,1139533865389334624),(244,1351821),(247,77380661164105355031191705),(249,16107372599),(250,7785390790849267400756),(252,633902378359595188228338614447),(253,594274090083926924079702048904),(259,7969961819875954598024),(260,131957436235919),(262,139102516093015),(265,1135030266232471759),(268,12101532540046932492305),(272,8523368657784918974599),(274,12282388532),(279,77078356138415229255475362),(280,959367336950964276),(282,1080987620459790493),(284,549710363957796167558068674705),(285,103365100077108),(286,1148538315798208669),(287,1098981675118002228),(288,1098976176620339252),(289,9002857882567748780084),(290,9408961009155191799860),(293,138546787024920),(294,1148557009375518910),(297,6494006103054195196039),(298,104465886920854),(302,95118292983860),(306,1148550411634614491),(314,12886237337),(322,42374254122180900571708623038769758350),(323,9002997515050206601364),(325,702640713217089569),(326,77380661380295180246335647),(327,9445881518899099820187),(328,1157563659545428159),(330,5172492350612421461391375986802809),(332,631425893596650097140116676770),(333,954863736585379972),(334,9408663734191356371094),(335,37782510954694210417598493),(338,869298643609600157),(340,851275997957562420),(341,136354475016257),(342,16107372597),(344,1098981675117879348),(346,1148557009375387855),(347,1139543211641413805),(348,9224385467181551575197),(349,103915459944500),(350,11074043957),(351,67103020796430335752749201),(352,1148557007093506231),(353,76775866442592142153121844),(354,5172611204040011221071177312362653),(355,12654934857309879844872),(357,9224241334949502181530),(358,7221142000137944994869303342424100),(359,1148524020670759074),(361,465521675725584822268471689356),(363,76473634987712128990503090),(368,1148538315999994006),(373,12886237208),(374,631425893670531660572136030370),(375,77077101530108795473338518),(377,1148550410023739551),(384,1139532216055480416),(386,123158187999285),(387,1148555905970987158),(390,119860996194508),(391,77075441242078467832651828),(392,42374030938914817164897109873012023348),(394,631424986976000288374280937622),(395,887298196832829572),(396,534855082711522775972787028022),(397,950348591616016516),(398,124804368744580),(401,77380144655275139454468148),(402,77380403125894095123906736),(403,68009641311112967805321352),(404,77076658808251026444042385),(406,8523251546600273862791),(407,9076761960700511019160),(408,16644964504),(409,1121499673254854708),(410,126457663250566),(411,126458401448087),(412,104465886683271),(413,77077913330981370321977396),(414,1148550411231813822),(416,633902378027486214515319914656),(419,923326993851793540),(421,932334193106534532),(422,12806832481290116974527797137291553184994131507318494331969588),(423,7969952812676565639318),(424,986377388634980484),(425,959372835784204340),(426,39881302521181483182598833949612605573),(427,5829873724570430832665),(428,9187586566722411831348),(433,1603338098971279413),(434,1148557006959288372),(436,72845898136035275568423052),(437,1153058408301518900),(438,74357940782199408342237236),(439,1080950232232017972),(441,8264852992934283845665),(442,123155503644737),(443,77077913330993465621053602),(445,9076798001594171441305),(446,9445602264932789985425),(447,1130524467044843668),(448,9445818439363231735965),(449,37056632180424777868648959363538632844),(450,596755107506881188851212206214),(454,136903426236440),(458,118209782268051),(466,1121520016569147575),(468,1148544910854865071),(470,64382863906313925882445969),(473,77078356174465470240923810),(474,63475357754257671850197139),(475,1121514519010779269),(476,1013431426018943109),(477,1153061708313092311),(478,999865644172886040),(479,117108525670452),(483,17046896705),(486,1121500773102043188),(488,1153060608667254972),(489,77078208564471437416914996),(490,959348643239198744),(492,117658012811350),(494,1157565308678701152),(495,1148524020670759033),(496,9408947489558740271319),(497,1148522920622260345),(499,12618009843414641926169),(504,1612349146651205719),(509,1107989974219931700),(511,37783396506504936565219345),(514,136354474958935),(517,56825417196149820548546612),(520,117110606028852),(521,614085967227608350223638904980),(522,1335320),(525,126035128804232467466305562),(527,9408979022454189424813),(528,16443416628),(533,1477237308465381401),(535,1121499673590530100),(542,272378244514577836915504635986),(547,73752592523254897321418804),(548,633902378470253114877692625053),(551,255046177048798320915189645343),(555,7084401000295847854108),(556,1121496923536261172),(559,1121531562716495924),(561,1148524020133707828),(562,1148518520964980788),(571,9408920425618704072734),(572,968391031027605556),(574,1098976177224319028),(575,623995531359238160629116338228),(576,1139514621251829812),(578,77380661434328480908329012),(579,106390194929471083826634769),(580,9408663730892552978484),(582,1107986125392363572),(584,118761551192116),(586,1135012671898640540),(589,73752592536779443454320692),(593,72846082454832482526281868),(594,7932955736241568268423),(597,1098976175546507316),(598,1884387),(600,10201726985),(602,1139516820879081524),(603,1040435979809374260),(604,995412629462950021),(605,1148557009375043636),(606,77078356138419625489850420),(607,1098981675453677620),(608,9445881518898898518175),(609,1148557007965921332),(610,7859114711802325475380),(611,711647910324084761),(612,981886983952621719),(615,134702926586022),(617,968391028141875336),(619,846825948167763167173963087894),(622,77078356160951919358263348),(625,8117414157133615890484),(628,77078356138407532808126516),(631,631418941572030871144412455062),(632,53803323994527478711566364),(637,990910129816936500),(638,9187437916044307701812),(641,7969714099905276977204),(643,1148554809747972148),(646,9408978994410669113368),(647,9445881518349948297423),(650,9187437930889862127668),(651,139101174259764),(653,77078097884012491241300130),(654,1139511321576022068),(655,1157564208629350464),(656,9408663730891747278900),(658,1148518521434718260),(660,4503148070659668846165739286274198),(661,7083837984370923388952),(662,135800693096500),(663,633902378470167539337678536756),(666,631422266007399368627960840216),(669,631425893485965129096285642804),(670,5608481308422950846488),(673,1040432130981806132),(674,13872528070710259392599),(682,8117346603139205333044),(683,5756073231430671646748),(687,959370086669557812),(689,9408979025199075967028),(691,1013427027301343385),(692,1148524020133584948),(693,345762444845490964339017453051540903788576),(698,860288144343244824),(699,126456051982423),(701,981897982155931678),(704,42373604926609097886983108837594243124),(715,1121530463204868279),(716,139654150758489),(717,140754200363224),(720,1148554808607285441),(726,1144052860663316666),(736,9408879927867479834831),(737,6936696433976968110220),(746,1153061708313116862),(763,995397782834733202),(778,871548477895258300936769232925),(779,1153058408100192409),(780,105015844151461),(793,3481929),(795,80273342496868),(797,954852191243387012),(802,864771401797632064),(803,1153058410180837559),(805,21270183528423902203044975291021099040),(808,3514721),(811,8301958157414907936913),(812,3416421),(814,633902378211985180450276958374),(824,9408965510005369061569),(827,1134987379439861884),(830,139647775719556),(836,657604719426961424),(856,684627416702812184),(886,1153058410315030681),(887,711649014467035166),(901,131951194325124),(902,711647912471830561),(903,116558031536260),(906,1153061705090981983),(908,9408961009155393331432),(915,963850593599782998),(918,1139543210634780829),(940,819735405523927094),(952,711652310518341665),(953,1035908187637710950),(959,5756059726129482072092),(964,981897982155882520),(965,1008886589873487968),(973,9335169515514951745656),(977,7268841412844082880644),(981,1148541615004549255),(983,9445881522747256512685),(1002,8264573720276410548248),(1031,6383316631413488566420),(1032,3383639),(1035,31133308239327159172382728),(1038,544759509646406076895413289100),(1039,103668635803040358059900936),(1042,1080969475564880037),(1048,141295566651456),(1058,1148524020133838998),(1059,1148518522240098454),(1060,21270041497080665636292930020198367264),(1061,77075773310452154306338839),(1064,84122639171612),(1068,7969961830873688367239),(1070,1153060608666992819),(1072,16980549752),(1073,16980549684),(1083,86321931657268),(1086,1116972980930379896),(1087,77078245444448234050519202),(1094,3383655),(1095,7969961814377993674887),(1097,1148554810553467073),(1098,14228570233),(1102,136351656640565),(1103,16644489269),(1112,1121531562716471449),(1124,136349643374645),(1125,75566940623001156505264311),(1128,77380144655275139454468253),(1133,16644243509),(1141,633902378470284644474674446456),(1143,633902378211913112409670434975),(1147,9445881522749001547966),(1152,113260906135695),(1153,17047142465),(1157,62870636653085369849487502),(1160,869278299288141848),(1164,9408947493956987871391),(1168,999917329071923353),(1169,53199193175658590463164552),(1172,16107618425),(1174,124825428261901888117202982),(1178,16712114228),(1180,995397782700515474),(1184,963859941059395735),(1186,972869339471618183),(1187,74357424264358147099336857),(1191,17046896761),(1196,1148538315932745878),(1200,963857191877664901),(1213,140754200223957),(1214,77380661366797577248817318),(1216,9445881522749001294014),(1218,77380661294713593589498018),(1219,77380144655277888233537695),(1221,7121262956098378498064),(1223,9445881522747390746814),(1230,1148557007630377119),(1236,869299743725125656),(1237,77380661434362020106969276),(1238,134700375375896),(1239,5172638446277990141194655717916862),(1242,981897982156210240),(1244,77077913200374231879385247),(1256,12101532535098593296409),(1258,74357461157846294518423702),(1264,1135012667871666273),(1265,5111771402567281864138860839272596),(1278,9408965504507206557855),(1281,1135039056150732897),(1283,1085473625552068770),(1284,1148524020133937302),(1302,1013429776952729733),(1304,1139547611097399511),(1306,9408924972108614082722),(1308,977398225181523992),(1310,136903760986136),(1312,1427417853497886287820331148575534319357132822),(1313,9408924951216752156825),(1320,52896666541324006669254792),(1322,1035927977974374454),(1325,9371954918371362455710),(1329,1008926177124515936),(1334,126455716831366),(1335,15200585539481797967880),(1344,9445881516150320775343),(1348,9408852908469007302810),(1354,77380587633871627314798765),(1355,9076770979996205965462),(1357,9408965514403885097150),(1359,9002984002601856114836),(1360,9076834016645281628334),(1365,9076770979996205637767),(1367,77379554490085665703985309),(1369,1153061706366836926),(1370,9408695262138332397718),(1372,968378385771577497),(1375,77075773310498890396647488),(1376,77682892853218186737672342),(1378,126455515504783),(1380,9445881521099398504638),(1381,9445881521098123124919),(1392,869299743725289634),(1393,9445881505702342811801),(1395,9445881516150320652447),(1398,702645111263600673),(1402,860288145685758111),(1403,684615317376630808),(1406,981897982155915292),(1409,8264965591174996852832),(1411,824248351939559476),(1412,9150409306713055330424),(1416,9150598490336890331256),(1419,74356280534697629862477956),(1420,139653412757609),(1421,1013431426018943123),(1423,8523220018653901873302),(1427,1121528810581049398),(1432,9335174030108284944436),(1433,8264843959344669401113),(1443,135252212474006),(1445,557121078272726585324201902213),(1451,100065759109144),(1452,62870046294216368882516103),(1462,116011228913830),(1463,124825428261901888117202999),(1466,1139542661952872654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2b843ff82b71009 0x2c6412a8a5b07fe 0x162c4908aab152e 0x1b8434f87dd0106) (w 0x105402088030ede 0x34c019834f01d6 0x1da40a6876c80db 0x1b34346856d07fe)) (q (w 0x1dac52a87630ebe 0x2aac54b800f108a 0x34c020858305c2 0x1b407584150632) (w 0xd3c08480330336 0x3ac20a831901a6 0xc62019c20709a6 0xca036c759021a))) (q (q (w 0x98c269806d0442 0x10dc0074033803e 0xd6c29340718886 0x1fe06a848880f3) (w 0x2a52041c21703e1 0x13403a40a989ee 0x31c10086ef00ae 0x33e4a3825701a2)) (q (w 0xaec15483e30912 0x34e2328585044a 0x894069855f0de1 0x33a069c4650d0e) (w 0x11f41b682a90306 0x34c37c89350666 0x11942ab868710ee 0xbac2c28225048e)))) (q (q (q (w 0x15c00e8a50819f 0x116423e86b1061e 0xf3412b853d01ae 0x1614112893501fa) (w 0x1940e340d385ce 0x11cc11c8153039e 0xe6c306406585ce 0x80c0fb807b0ba2)) (q (w 0x1114183800100ce 0x1ad4359820d00f7 0xca43c4805d00ca 0x1614112825f05de) (w 0x3a636082e705d6 0x51205ec4170179 0x1da079c4750972 0x4a45598243003a))) (q (q (w 0x2f4188834d0c1a 0x8f4079817f0286 0x1ac402b86b3041a 0x36c06b86b50a7a) (w 0x1b044d680e901ba 0x1a0c57682e701a6 0x5940bb80cf0ee2 0x554112847b02de)) (q (w 0x1ada067c2f105d6 0xaa069c0cf00b2 0x127c00b402b8732 0xe4c1ce800f050e) (w 0x5e193807d0f56 0x73c0fe842510fd 0x4098881d0f56 0x10fc00580730732))))) (q (q (q (q (w 0x16a40074073877e 0x87c0fe838710fe 0x16c02e87ab0326 0xefc00b807300ee) (w 0x5e2c2843f0842 0xaec02d85c305a5 0x1034378407383a6 0x14940e3894500fb)) (q (w 0x3a62328585091a 0x1bbc03ec07d0a05 0x1a1c07480d1018e 0x5540b581590dea) (w 0x3a60698465019e 0x3de23280590de9 0x543d185670535 0x1a4a07fc0c701a2))) (q (q (w 0x42c07f850301f6 0x248c55040fb90a2 0x1340c1894704ae 0x1e2c43b805700e6) (w 0x31c02c86d90d2e 0xbac2c2822501a2 0x3dc0b0846505e2 0x55406780d301d2)) (q (w 0xc44288100819f 0x33c2468525038e 0x16140aa80d301d2 0x54c0338ac4819f) (w 0x1b1c278846b05ce 0x554112824703aa 0x346067816702ba 0x34e2ea85f10ded)))) (q (q (q (w 0x1184234802b0af5 0xb94100820301a6 0x89427781c714da 0x34e00086f08057) (w 0x1184234857b0882 0x60c02d82e502aa 0x3a6263815d0dca 0x3de09b819306dd)) (q (w 0x3dc07fc43f0de1 0x60c15d805b01d2 0x131c0aa802b156a 0x89406884ef0dca) (w 0x34a015c0cf02ba 0x60c172805b01fe 0x34e11284ef0dca 0xdc00bc0170de1))) (q (q (w 0x34c12f803f0062 0x13bc26386e50056 0x16140aa82f1044a 0xae06880cf02ba) (w 0x78c02e807b0f65 0xca403287d914c6 0xb9c14e82ef079a 0x1b6438d86970dea)) (q (w 0x55417882250056 0x5740ba81710b0a 0x14a015c0cf02ce 0x101443f803f88aa) (w 0x1d42558539126a 0x97407680670fa2 0x16141128a6d038e 0x36c17387d30e36)))))) (q (q (q (q (q (w 0x1f0c5818057014a 0x1614112825701ba 0x1b6434b86f505ce 0xe7421f82c480bb) (w 0x1a24385833d030e 0x1304004406585ce 0x11ac2f8833d02fa 0x34619b838680f7)) (q (w 0x5442558b4b0d31 0x2a840cc82010a72 0x29403d825701da 0xb9c06d80d700ca) (w 0x1742c2822508d6 0x5d40ae81670056 0x1960aa80cf02e2 0x1ac28980d10941))) (q (q (w 0x15ec15484690726 0x21c32b81331512 0x1b9437780f5010a 0xbc00b406b92c2) (w 0x1b940358035007a 0x131c0ed82f101fe 0x59c015805d00ca 0x3ac0b8817502ba)) (q (w 0x6200bc155019e 0x17c424c8209043e 0x16140ee88ef1232 0xafa017c46b0d92) (w 0x10ec2198afd023e 0x31201ac1d30daa 0xba032c1d71272 0xb9c2358065006a)))) (q (q (q (w 0x61c36e402f802a 0x1b1c06d80d7005e 0xac02e801703aa 0x5c40ba815d02ce) (w 0x5e0aa82f1019e 0x11ac07781670db9 0x11ac07786bf002e 0x27f2017c0170057)) (q (w 0x1eec21f800106fe 0x45402b8a2d0046 0xdbc395846b0d32 0x3bc1738225065a) (w 0x1afc0b882f108d6 0x35c077870b005e 0x33423582e7065a 0x600b8155044a))) (q (q (w 0x1afc000815d0ded 0x122c24b828e8047 0x84271812f03ba 0x26c154825d005a) (w 0x6bc43b83a90e16 0x554112872b0046 0x58a011c0170b0a 0x4bc03784c903a6)) (q (w 0xea404d82a903d2 0x1614112827510ee 0x1841cb8368805b 0x13243d581350882) (w 0x60c16f85cf0576 0xf4265897d0a8e 0xb44a080e30076 0x8c28282650be2))))) (q (q (q (q (w 0x5c2c2815505e2 0x7a411d40238002 0x8941d482a90b86 0x55401180110102) (w 0x5643514023802e 0xd5c350402d82ce 0x103407d402f805a 0x5540ac81610daa)) (q (w 0xd60008023005e 0x1bbc0b5807d0d0d 0xee01781550aae 0x31c01d82750069) (w 0x91c011802f035e 0x400b82f1044a 0x6c24c81fa8047 0x261415485f109c6))) (q (q (w 0x1cc02b82250752 0x1ac429e8683006b 0xbc40ae816105d6 0x364233801702aa) (w 0x354017802d01be 0xd2016c0010046 0x1b9437784c7014a 0x37c017802d0d46)) (q (w 0x8c06a846701b2 0x5c0aa82f10002 0x1bd40ae86b68003 0x35406e80238ee2) (w 0x9c1cd8a62805b 0x1f5c2d581430622 0x8f407989af02fe 0x15c0f180a50f66)))) (q (q (q (w 0x1a5c38d87d91606 0x554178817102ea 0x8c173802d004a 0x2f2013c0170002) (w 0x1acc11e86bf0622 0x14f43ea81770d06 0x35c01382eb0d62 0x8c09c82e7065a)) (q (w 0x5541788225048e 0x40168017004a 0xb7c2fb40278246 0x7a40e6812f135e) (w 0x26c03784e30426 0x21dc1d482a9098a 0x119413a80c70a3a 0x5541788225004e))) (q (q (w 0x40168017004a 0x5bc0b286c6804f 0x1f540ac86d8805b 0x3ac2328035805a) (w 0xf60138001048e 0x1765768b330d6d 0x60008027007a 0x5c017802b00b9)) (q (w 0xee429c8314804f 0x17c0d981370486 0xaa41b781110e16 0x6a4077814f0a52) (w 0xcb458f829d08d6 0xae2c2822505ce 0x5740aa80010dee 0x2754154402f802e))))))) (q (q (q (q (q (q (w 0x1084557844701d2 0x17c41ce86f1087e 0x57426386e5005e 0x40158585044a) (w 0x111a015c155002e 0xaa4359843f0842 0x1b042ba825f0382 0xbc4112802b05d6)) (q (w 0x4012858502aa 0x1aca015c027002e 0xca42c08789088a 0x1adc29e81770d06) (w 0x8c0aa82ef0246 0x2941d687b2805f 0x16c531840b0f16 0x5c40ba86970652))) (q (q (w 0x6a418782a9005e 0xcb458f829d05de 0x9c015802305ce 0x5c0008155044a) (w 0x1a5c0b087d4804f 0x112c1ad890b0e1a 0x203c10984231202 0x131404d85550c32)) (q (w 0x91c01a851d10ee 0x11940758155044a 0x149417882750a86 0x9c29081d3096e) (w 0xae00b84b30002 0x125c090850f1635 0xdb4082880f086a 0x161443b809b0aaa)))) (q (q (q (w 0x74c13a854308ca 0xea017c4b30a42 0x22421086d502b2 0x161412381f506da) (w 0xbc11281af08ca 0x5c00080270056 0x1bba01ac2f102aa 0x27c047801502b2)) (q (w 0x9940ac8476802b 0xd4210811d0daa 0xac017801506da 0x11940d7852103a6) (w 0x5c2598001004e 0xbc411282470b0a 0x14dc23e400182aa 0xce40188af504b6))) (q (q (w 0x5943ee4015844a 0xdca00bc0590002 0x5c37e40278e1a 0x1b6200bc001019a) (w 0x26c145869702d6 0x13400e852d091a 0xbac0aa809f0202 0x5c02c82f101d6)) (q (w 0x24d42bf82c28057 0x16400087dc805f 0xee0b78850806b 0x401a816f0dc1) (w 0x405c8230807b 0xfec08b867c809b 0x12c209858b091a 0xbc0fa8101044a))))) (q (q (q (q (w 0x541da86888097 0xf4026804b004e 0x5dc01d810103ea 0xbac0008155006a) (w 0x5c02c82f101d6 0x436240158056 0x2d2c0974017802a 0x2d6200dc0570036)) (q (w 0xa0436240278062 0x1a5a015c0150002 0x1ada01ac68302ea 0x94a01dc17102ee) (w 0x16c3c5842f0c32 0xb7405280930552 0xbc12d848d15ea 0x1c6c3ec857f079a))) (q (q (w 0x784217403d844a 0x14f4154805b04a6 0x96c2468af5014a 0x1b042bf83cd005e) (w 0x89401e817505d6 0x48c000815505e2 0xec01a80230056 0x294412b403d802a)) (q (w 0x15c57a82a9003a 0x7623e823f0482 0x14f435889350afe 0x48c11282eb0d82) (w 0x15fc052801c8097 0x1c6c3ec8b03126a 0x36c06b804b02ea 0x8c01d8035007a)))) (q (q (q (w 0x540aa82f1044a 0x8d41aa401d8056 0x6425183930732 0x6603380a500ae) (w 0x7dc00c83850e15 0x6603380d701b6 0x29402b84ab00ed 0x15fc15c8b091622)) (q (w 0x95c2678b6d0a82 0x89417180670032 0x18ec052801a8033 0x36c11284c50552) (w 0x14409d401b81ae 0x15fc217812d1542 0x1cbc583839d004a 0x6c00381a70e56))) (q (q (w 0x6611280db0032 0x7400c815d0df9 0x5401581550002 0x6600a80010d8a) (w 0x5c00dc1710d3d 0x6a00bc0010032 0xefc1c640198002 0x400c86c1005e)) (q (w 0x6600b802b002a 0xdc41281e900e9 0x554178870b0062 0xaa42178093014a) (w 0x72c0f480268037 0x10bc00d839d038e 0x2d1c12d848d0552 0x894012857f005e)))))) (q (q (q (q (q (w 0x74000815505e2 0xac4018019002e 0x59c37040178002 0x436280170002) (w 0x168c4d54001802a 0x5e0d6867c802b 0x1654302819503a1 0x10042be85611462)) (q (w 0x1c2c07582830e5e 0x66393870f062e 0x1b4020826710f9 0x1a9c17581ab0806) (w 0x1c3c18b87270032 0x21f413c81aa8033 0xbac353870f0082 0xcbc0e8401b862e))) (q (q (w 0x1c1432c857f06c6 0x1dcc215826d0c5e 0xc5c18f80250ac2 0x641e2870f0c6e) (w 0x21f200ec01b01d6 0x1c3c01c801d0506 0x1c9a00cc01b0032 0x1c3c00b801b8072)) (q (w 0x15e417640178cee 0x17fc2d180a9059e 0x7633b80170e16 0x834393858305d9) (w 0x2a4167801d10fa 0x17fc2b280170b46 0x7633e86770e16 0x5c20182610631)))) (q (q (q (w 0x19dc00d801d0c8a 0x1c9c106887c8037 0x6400d84790a2a 0x6e00b831b0cee) (w 0x6c011c27d0d61 0xd44186801d0c8a 0x6e00b834b068e 0x143200bc011002d)) (q (w 0x7c488401d803e 0xae21081d0804f 0xf82017c4210935 0x15bc2a240318b06) (w 0xde16c8102806b 0x14d201cc51709b9 0x15e41d9403b803e 0x12e1f680b4807b))) (q (q (w 0x2dba026c4d10879 0x14dc0dd405189b2 0x16e1f6844e80af 0xa1202ec0a701e5) (w 0xb540cf405f839e 0x17cc16a865c80c3 0x8942af40658b0a 0x7c13f864480cf)) (q (w 0x15e4122406b84f2 0x6428a870e80db 0x21f407584150636 0x185c387401980d6) (w 0x19f42f58019009e 0x66035887d0e16 0x13e00c82770d61 0x1ac2035c5790e31))))) (q (q (q (q (w 0x8a037c01904da 0x4f407140238032 0x19f4231833b00e7 0x8c322832f0646) (w 0x1d642bf804f078a 0x8e00c870b00de 0x16b412b81d7038d 0xc6c1a8854f0522)) (q (w 0x8c30285eb0056 0x1bc3ac82250afe 0x16bc18e870b0e1e 0x21f449a80250036) (w 0x25ec387401b809e 0x1c2c13e86450c0a 0x1c9c43e80190d62 0xa0c358401b8036))) (q (q (w 0x1e1200cc01b0032 0x8e13d8281008a 0x9435d80410ef9 0x1162f384488057) (w 0x13e3e184710779 0x298c21c8279005d 0x1ecc3e183ab009e 0x2a7c13c8420805f)) (q (w 0x1f0c017809d0756 0xff41f987b30d6e 0x17ac2ca402f87d6 0x1f642b085790fae) (w 0xbe01783eb0f66 0x278a027c2790fb1 0x152c2d48a0901e2 0x1f0a037c5390a92)))) (q (q (q (w 0xf7430b407587e6 0x9e413187d90ebe 0xeac01889e280ef 0x1f603687d680f7) (w 0xb8406a826b0ebd 0x2061d585c114c6 0x1ec18082b50fad 0xeac27d8a9f0102)) (q (w 0x7c3bc84210146 0x1f6403a807d0fb2 0xbc1f5807700fa 0x16843ec402f8f66) (w 0xbc35b877907fa 0x1d4017837480eb 0x1d41fa87c280eb 0xbe3d9802f0d6e))) (q (q (w 0xeac001888f0065 0xbe01787dc8067 0x6e58b88590035 0x1d605583b708b1) (w 0xe5412c81ff038d 0xc1203bc22d01b2 0x1b4272407b8082 0x1ec3d9840f1162)) (q (w 0x1ee3ee8579004a 0x13a03ec7790556 0x13e03e801f00f6 0x1be03780f91411) (w 0x7a03dc5830131 0xa0c35b407d84f2 0xd6c0fc4081809e 0x13d400a85b90902)))))))) (q (q (q (q (q (q (q (w 0x5a00ac8630b46 0x256200bc007001a 0xc419a84190192 0x21e21b87748063) (w 0x21e04381df0ee9 0x1dd2044c58308da 0x2244da808f829a 0x1062044c017056a)) (q (w 0xc2c2e6805700c6 0x225202bc5830606 0x93404281c7157e 0xaf404183df052a) (w 0xd941e8885d06ce 0x1ec00c814d09ea 0x160c2d18037002e 0x10dc01840638112))) (q (q (w 0x11b43388377056e 0x6404480630026 0x5c15a85a30b1a 0x18e0a6875a8063) (w 0x2564070837b00ad 0x11b41d88583066a 0xddc10b841f0776 0x1ec031800908da)) (q (w 0xad42c682670eaa 0x4940188005002e 0x2042f185dd012a 0x2b2c04340578bb6) (w 0x18e2c185a308da 0xad4031808f0011 0x281c1924085802e 0x46c1e882cb06b6)))) (q (q (q (w 0x114042899d00f6 0x15c031800909ea 0x5c15a85a30b1a 0x2540928031000a) (w 0x176c04085e30bba 0xb5c1bb852e800b 0x12ec00a800908da 0x12b400284bd10c6)) (q (w 0xc400b82b50b06 0x178c2ee8095024a 0xf42002c5db0102 0x23c03d8a3500f2) (w 0x14141dd800909ea 0x49415a8031000a 0x178c2ee8017012a 0x20a002c5db0102))) (q (q (w 0x46c1b38295057a 0x5439683d110ba 0xdc4ce834909ea 0x5603d85830b46) (w 0x11b44c7827909d1 0x2c15a8015001e 0x25409280050006 0x176c04085dd002e)) (q (w 0x68c236800e8007 0x160c2b2814d00e2 0x140018775056a 0x178c2ed8095024a) (w 0xe04085dd002e 0x27840118279004d 0xe04085dd0006 0x1623683d713c5))))) (q (q (q (q (w 0xdc2e88505038d 0x2ae406a8a090a96 0x1e1a00ac58305aa 0x20400185e300fa) (w 0x72001c003129e 0x130a00bc27104ce 0x1da41608b7504f2 0x1e0450187bb002e)) (q (w 0x2042f180030ffe 0x3c00980188007 0x16400140098012 0x3e136876c8007) (w 0xdf2009c04f0d6d 0x634468401785aa 0x1df435d86db0be6 0x1d5400f86aa803b))) (q (q (w 0x1dec00f86b88047 0xa0c00f86b2804f 0xc613f877504f2 0x62022c4370011) (w 0x1e0088007001a 0xea006c58d02ad 0x24a413c800d04de 0x248405d400d8506)) (q (w 0x1afa008c031001a 0x248412380110076 0xa0c0188279001a 0x100c0518a9e801b) (w 0x2a7a008c4210756 0x118c2b483d707aa 0x11c423680090756 0x9bc355403b8842)))) (q (q (q (w 0x9e400880bb0076 0x34238846d0012 0x1baa006c2830062 0x4601686cf02b6) (w 0x15f4012800b00ed 0x17bc3238b568017 0x1acc36284010ac2 0x232413982770d5a)) (q (w 0x111421c8008805b 0x13e00381dc8077 0x30a02bc0070551 0x1c1524063800e) (w 0x1de003898680e3 0x60a03cc0070645 0x1c242407b800e 0x206003833a80fb))) (q (q (w 0x281a041c0070989 0x1c0484085800e 0x2260038a34810f 0x152047c0070a75) (w 0x1c04c4055800e 0x24e003822e8123 0x158a01ec0070079 0x1c0574099800e)) (q (w 0x27600381ee8137 0x77a04fc0070a35 0x1c1c040a5800e 0x2a60038112814f) (w 0xa62057c0070681 0x1c14640b5800e 0x1fe003807e8177 0x6a030c00700c1)))))) (q (q (q (q (q (w 0x1c468401b800e 0x1e003801c817b 0xcc40185f30029 0x1fec07583c51472) (w 0x1e0c44e87bd11b6 0x2c43ad401584e6 0x165c560859a803b 0x102401280d509ca)) (q (w 0x10413087808067 0xab43ff80330ed2 0x1043c34033802a 0x1dd2021c04304e6) (w 0x10c01440b18082 0x5600a8033005a 0x182014c0590fb1 0x15444f85850122))) (q (q (w 0x21843fd851f1006 0x2902016c7831002 0x2b8c44e40338c96 0x236c22a88030be6) (w 0x136416384d68087 0x1fb4023838f0656 0x290c10d80890d36 0x101446d80431006)) (q (w 0x10e23d80150f96 0x1a6c00bc21b002d 0x20443b58649090e 0x101446d84d704c6) (w 0x543e5845b08f6 0x56c01940918be6 0x22404e86df0862 0x200c2f980910fda)))) (q (q (q (w 0x11ec202855b11b6 0x1f2c02186f908b6 0x86434d40c3802a 0x19043b58633002e) (w 0xcac26c84d704c6 0x543e5840511b6 0x50403740c588f6 0x26c03287bd1592)) (q (w 0x98c3b582d5015e 0x1fb42828089013a 0x30c2ed8803018a 0x236c02186f908b6) (w 0x11ec00a87cb0b5e 0x13644968a6e8087 0x10c3fd40658656 0x29ba016c783005a))) (q (q (w 0x11c19584d900a2 0x1fb40a78455071e 0x214044869b0512 0x290c16d80770436) (w 0x1be40c088030be6 0x101405988db017e 0x10e23d80150f96 0x24b2028c38f00c9)) (q (w 0x11c028406589b2 0x2b2434d84550fda 0x5c2a581b90ba6 0x2824422858505aa) (w 0x10c3b588030be6 0x543e584050ff6 0x2cc3c1847b11b6 0x2fc0484017805a))))) (q (q (q (q (w 0xbcc02a86f90fda 0x23ac160876b0ff6 0x20c404a87bd10c2 0x1e0c00a87cb1002) (w 0xb64018017052e 0x1fec2f980bd113d 0xb415086df031a 0x5c3c188db1006)) (q (w 0xbcc01d80a8802f 0x9cc00b402d9372 0x10c414f8848802f 0x14243cd403b82de) (w 0x179c2d180a50b9e 0x12b4465804e8087 0x1e6c05b850b0f5e 0x1614126898111ee))) (q (q (w 0x11e0a685e70b46 0x2d420f80930f35 0x2184021804700f6 0x43c20d40438b0a) (w 0x5c014404788ba 0xa602187bc802f 0x10e3c380410d89 0x14636180410f09)) (q (w 0x15635c80410ef5 0x1ad2037c0b10d65 0x10435f407787b2 0x18b44e840858f02) (w 0x24644986ac8113 0x9dc00b82730109 0x1df41d28762810b 0x1043514093804a)))) (q (q (q (w 0x7435940418dd6 0x9404987d2803b 0x9dc02180168127 0x1c54241404384e6) (w 0x18cc446864f07e2 0x10c41c7833f0c5a 0x61435084b10d06 0x55419584d9014e)) (q (w 0x71c04682cc812b 0xe0c32f82550cb2 0x7b41f8804d039a 0x1c428085090a32) (w 0x2b2c01b8a9b009e 0x14c2a5822b045a 0xc2404a804108b6 0x15404f80510362))) (q (q (w 0x26a40358061007a 0x1ab413180910d56 0x11ec00a8077004a 0x15842bc80850bd6) (w 0x9dc00b802b09b2 0x17ac13b806f0dda 0x5c0218579010a 0x164009401784e6)) (q (w 0x1d5430b86ac806f 0x9dc00b8036807b 0x1dc1f68036802f 0x5613b8017002a) (w 0x1ffa00bc3f7005d 0x112017c7c9001a 0x1c5403240378886 0x1a8a020c88d03b2))))))) (q (q (q (q (q (q (w 0x9e400a404388b6 0x2e005801a802b 0x6e1d3842d008d 0x15fc2c684010015) (w 0x902005c015044a 0x541df4045802a 0x13600a8096808f 0x1082027c0150155)) (q (w 0x541124051802a 0x18600a845680ab 0x18a02bc01500ad 0x5422f4063802a) (w 0x1be00a846280cb 0x1e2038c01508c9 0x5423e4079802a 0x23600a847e810b))) (q (q (w 0x12d203ec01500f9 0x5425d4091802a 0x26e00a84be812f 0xf4a04ec0150921) (w 0x5404040a5802a 0x20e00a80828103 0x3f201cc0150071 0x5404340a7802a)) (q (w 0x2a600a82b0810f 0x2cc2055c01509f9 0x5428340af802a 0x2d600a877e8163) (w 0x14aa05bc01508ed 0x5404740bd802a 0x2fe00a8af6811f 0xdaa04cc0150131)))) (q (q (q (w 0x5420840c3802a 0x31e00a8568818b 0x8c2064c01506d9 0x5412540cd802a) (w 0x34600a8358819f 0x28a069c01506a5 0x5403440a3802a 0x7e00a801e80d3)) (q (w 0x1fa000c0150001 0x54036407f802a 0x19e00a806680db 0x9a03ac01500e9) (w 0x540114027802a 0x8e01887bc802b 0x1aca018c495038d 0x6206ac775003e))) (q (q (w 0x2a602880c50152 0x66026804f0031 0x207a026c0850369 0x7c375404f8116) (w 0x7c367408b8d46 0x13402240c58d42 0x1e0c00f86c0809b 0x95c01880a881af)) (q (w 0x15fc02a8025014e 0x19c06986ac8063 0x23a06cc0d5018a 0x2ec01b800908de) (w 0x260a685e7012e 0x57c34181850115 0x314043843107fe 0x2841fb80030d7e))))) (q (q (q (q (w 0xb201bc01f001a 0xb6034804702f6 0x1d743b585a10ea9 0x2582034c26d04fa) (w 0xb94540802100ba 0x11c041804d0192 0x17ac2bc80510156 0x9b4362402180aa)) (q (w 0x1dbc4818787003e 0x17606683c6808f 0x1294065856b1005 0x10c416881bf014e) (w 0xa5c031801902d2 0x26c02286e1100a 0x1743c380d30122 0x11c02a80cd0d8a))) (q (q (w 0x2e43ee859909be 0x1b2022c0510fce 0xbc40ab8047881e 0x17413486aa80bb) (w 0x179c03e405d808a 0xea402b86de80db 0x14c01987ed0862 0x156403b83ed08b6)) (q (w 0x1fc05980cf0bc2 0x1b400987e300f6 0x79c06486f9052e 0x3340388067008e) (w 0x15417880510146 0x10a000c0010b0a 0x1a84018803b05ce 0x842f085730656)))) (q (q (q (w 0x25ec06783eb147a 0x17ac04c86bb0186 0x435b86c1004a 0xbc4022805d04fe) (w 0xce136875e8003 0xa2000c27d0001 0x9bc00a40298132 0x22c16d80948077)) (q (w 0x224c1f58a3d00b6 0x2fc35681bd010e 0x17ac023802b0d6e 0x54013803b01ae) (w 0x56000804500a2 0x262c320838f0295 0x1334195808707ce 0x1ac59387550dd2))) (q (q (w 0xee1fc812304da 0x1904190801b0181 0x12c1f388170c7e 0x2d4266832b08b6) (w 0x1ac59387610dd2 0x39405680e704da 0x62401d80eb078a 0x2ba00dc04907f2)) (q (w 0x15e400d800f0072 0x9b43aa400f8312 0x1041c780888037 0x9b43b1868d0656) (w 0x2b9c09f805f0372 0x27c18180630a16 0xb6c0168185099a 0x15dc00d808701a2)))))) (q (q (q (q (w 0x62401285790bd6 0xfe4034800f0012 0x54019828300a2 0x1a004c001008a) (w 0x18417283a900a6 0x15409180d301b2 0x312003c0270b0a 0x1e22d80070c2a)) (q (w 0x22c05e802d006d 0x33c33a8651000e 0x284106856f006a 0xc00680170026) (w 0x137c0048247008a 0x202001c001004e 0x28f4003c2d5007e 0xac061803d07d6))) (q (q (w 0x9c00180d70bd6 0x161402a82470002 0x12001c0450012 0x1bc06380810032) (w 0x161d5805101a6 0x143c180750015 0x27403940058052 0x31c04085f300f2)) (q (w 0x143c1841700de 0x3606980208017 0xcac046804f07cd 0x1bac3be80310022) (w 0xfd4024805500a2 0x64026400f804a 0x3c03780c712c2 0x15442580eb00a2)))) (q (q (q (w 0x20409e8086801f 0x15417388470062 0x1de400380928023 0x34008800f0fa2) (w 0x1405083f50016 0xc07582830052 0x2412380550b0a 0x352000c0450002)) (q (w 0x1dd2001c26d04d2 0x62c052827d0102 0x1f04001875b003a 0x1392000c0010046) (w 0x160c3fd8065004a 0x1ffc3e4802f1472 0x1e0400f81f28007 0x1fea002c00104d2))) (q (q (w 0x14c3f5802504fe 0x1e04042845b00f6 0x7c05180b707da 0x1443f086bf0006) (w 0x1ffc3b4858500aa 0x1eec002827d0007 0xcc2003c0010fae 0x18c0a384e50162)) (q (w 0x1c3c080c70152 0x1da402a800301d6 0x1ffc3eb87bb000a 0x590002) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h42 h56 h63 h114
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733713 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4165,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1167 85),Z2252,Z3306⟩,⟨(R u65 Z434 65),(R u28 Z1413 28),Z2456,Z3881⟩,⟨(R Z612 u92 92),(R Z1653 u92 92),Z2806,Z3984⟩,⟨Z809,(R u101 Z1998 101),(R u121 Z3036 121),(R Z4075 u56 56)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1231 u84 84),(R u101 Z2310 101),Z3458⟩,⟨Z500,Z1519,Z2483,Z3918⟩,⟨(R Z670 u69 69),(R u36 Z1724 36),Z2898,Z4003⟩,⟨Z827,(R Z2059 u100 100),(R u57 Z3112 57),(R Z4095 u56 56)⟩⟩,⟨⟨Z141,(R Z1338 u92 92),Z2370,Z3721⟩,⟨Z532,Z1546,Z2629,Z3937⟩,⟨Z760,(R u36 Z1844 36),(R u121 Z2935 121),Z4040⟩,⟨Z980,Z2168,Z3210,(R (R Z4123 u42 42) u63 63)⟩⟩,⟨⟨Z293,(R u28 Z1395 28),Z2411,Z3789⟩,⟨Z559,Z1595,(R u36 (R u20 Z2667 20) 36),(R Z3960 u63 63)⟩,⟨Z785,(R u101 Z1937 101),(R u121 Z2975 121),(R Z4057 u114 114)⟩,⟨(R u85 Z1103 85),Z2218,Z3280,(R (R Z4144 u56 56) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1171 85),Z2259,Z3310⟩,⟨Z455,(R u85 Z1481 85),Z2461,Z3899⟩,⟨(R Z616 u92 92),(R Z1657 u92 92),Z2840,Z3988⟩,⟨Z813,Z2011,(R u121 Z3040 121),(R Z4081 u42 42)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),Z2329,Z3579⟩,⟨Z504,Z1532,Z2487,Z3923⟩,⟨Z707,(R u36 Z1770 36),Z2910,(R Z4009 u56 56)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2080 57),(R u121 Z3143 121),Z4099⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1367,Z2375,Z3758⟩,⟨Z542,Z1553,Z2642,Z3942⟩,⟨Z769,(R u101 Z1891 101),(R u121 Z2940 121),Z4044⟩,⟨(R Z986 u84 84),Z2191,Z3251,(R Z4129 u56 56)⟩⟩,⟨⟨Z335,(R u28 (R u20 Z1399 20) 28),Z2416,Z3830⟩,⟨Z564,Z1599,(R u37 (R u21 Z2716 21) 37),Z3965⟩,⟨Z790,Z1957,(R u121 Z2982 121),(R Z4061 u56 56)⟩,⟨(R u85 Z1108 85),Z2222,Z3294,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1217,Z2268,Z3322⟩,⟨Z489,(R u85 Z1488 85),Z2468,Z3905⟩,⟨Z645,(R u37 (R u1 Z1672 1) 37),Z2850,(R Z3995 u42 42)⟩,⟨Z817,Z2045,Z3099,Z4085⟩⟩,⟨⟨(R u65 Z117 65),Z1288,Z2345,Z3654⟩,⟨Z510,Z1538,Z2565,Z3927⟩,⟨Z719,Z1811,(R u57 Z2921 57),Z4014⟩,⟨(R u20 Z898 20),(R u121 Z2102 121),Z3179,(R Z4114 u42 42)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1386,Z2379,Z3762⟩,⟨Z546,Z1584,(R u36 Z2650 36),Z3947⟩,⟨Z774,(R u101 Z1898 101),Z2946,Z4048⟩,⟨(R u85 Z1061 85),Z2195,Z3259,(R Z4133 u114 114)⟩⟩,⟨⟨(R Z352 u69 69),(R u28 Z1404 28),Z2425,Z3861⟩,⟨Z592,Z1606,(R u101 (R u85 Z2746 85) 101),(R Z3970 u42 42)⟩,⟨Z794,(R u37 Z1961 37),(R u57 Z3003 57),Z4065⟩,⟨Z1128,Z2230,Z3298,(R Z4153 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1224,(R Z2275 u100 100),Z3430⟩,⟨Z496,Z1504,Z2475,(R Z3914 u56 56)⟩,⟨Z660,(R u101 (R u65 Z1698 65) 101),Z2891,Z3999⟩,⟨Z821,Z2052,(R Z3103 u92 92),Z4089⟩⟩,⟨⟨(R u65 Z127 65),Z1333,Z2362,Z3668⟩,⟨Z519,Z1542,Z2618,(R Z3932 u114 114)⟩,⟨Z724,Z1817,(R u121 Z2931 121),Z4035⟩,⟨Z936,Z2164,Z3205,(R Z4119 u42 42)⟩⟩,⟨⟨Z286,(R Z1390 u92 92),Z2387,Z3776⟩,⟨Z554,Z1588,(R u36 (R u20 Z2657 20) 36),Z3952⟩,⟨Z780,(R u37 Z1911 37),(R u57 Z2951 57),Z4052⟩,⟨(R u85 Z1068 85),Z2205,Z3263,Z4138⟩⟩,⟨⟨Z402,(R u28 (R u20 Z1409 20) 28),Z2432,Z3873⟩,⟨Z598,Z1642,Z2795,Z3978⟩,⟨Z805,(R u101 Z1986 101),(R u121 Z3026 121),Z4070⟩,⟨(R u85 Z1157 85),(R u36 Z2241 36),Z3302,(R Z4161 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4166 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),Z2253,Z3307⟩,⟨(R u65 Z441 65),(R u28 (R u20 Z1414 20) 28),Z2457,Z3895⟩,⟨Z613,(R Z1654 u92 92),(R (R Z2830 u56 56) u63 63),Z3985⟩,⟨Z810,(R u101 Z1999 101),(R u121 Z3037 121),Z4076⟩⟩,⟨⟨(R u65 Z68 65),Z1235,(R u101 Z2311 101),Z3512⟩,⟨Z501,Z1527,Z2484,Z3919⟩,⟨Z671,Z1756,Z2902,Z4004⟩,⟨Z830,(R Z2060 u100 100),(R u121 Z3132 121),(R Z4096 u56 56)⟩⟩,⟨⟨(R u36 Z150 36),Z1339,Z2372,Z3724⟩,⟨Z533,Z1547,Z2630,Z3938⟩,⟨Z761,(R u37 (R Z1888 u5 5) 37),(R u121 Z2937 121),Z4041⟩,⟨Z982,Z2169,Z3241,Z4124⟩⟩,⟨⟨(R Z298 u69 69),(R u28 (R u20 Z1396 20) 28),Z2412,Z3792⟩,⟨Z560,Z1596,Z2678,Z3961⟩,⟨Z786,(R u101 Z1938 101),(R u121 Z2976 121),Z4058⟩,⟨(R u85 Z1104 85),Z2219,Z3283,(R Z4145 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1180,Z2261,Z3314⟩,⟨Z459,(R u85 Z1482 85),Z2462,Z3901⟩,⟨(R Z617 u92 92),(R Z1658 u92 92),Z2841,Z3990⟩,⟨Z814,(R u36 Z2016 36),(R u121 Z3041 121),(R Z4082 u42 42)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1274 121),Z2332,Z3620⟩,⟨Z505,Z1533,(R u57 Z2490 57),Z3924⟩,⟨Z713,(R u36 Z1773 36),Z2911,(R Z4010 u56 56)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2093 121),(R u121 Z3144 121),Z4100⟩⟩,⟨⟨Z172,Z1378,Z2376,Z3759⟩,⟨Z543,Z1580,Z2646,Z3944⟩,⟨Z771,(R u101 Z1894 101),(R u121 Z2941 121),Z4045⟩,⟨(R u20 Z1012 20),Z2192,Z3253,Z4130⟩⟩,⟨⟨Z336,(R u28 Z1401 28),Z2418,Z3858⟩,⟨Z565,Z1600,(R u101 (R u85 Z2736 85) 101),Z3966⟩,⟨Z791,Z1958,Z2999,Z4062⟩,⟨(R u85 Z1109 85),Z2223,Z3295,(R Z4150 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1218,(R Z2270 u100 100),Z3328⟩,⟨Z491,(R u85 Z1493 85),Z2470,(R Z3907 u42 42)⟩,⟨Z647,(R u37 (R u1 Z1677 1) 37),Z2852,(R Z3996 u42 42)⟩,⟨Z818,Z2046,(R Z3100 u92 92),Z4086⟩⟩,⟨⟨(R u65 Z118 65),Z1319,Z2356,Z3656⟩,⟨Z512,Z1539,Z2594,(R Z3929 u42 42)⟩,⟨Z720,(R Z1813 u100 100),(R u57 Z2924 57),(R Z4015 u63 63)⟩,⟨Z926,(R u121 Z2106 121),Z3181,(R Z4115 u42 42)⟩⟩,⟨⟨Z261,Z1387,Z2381,Z3763⟩,⟨Z547,Z1585,(R u20 Z2651 20),Z3948⟩,⟨Z775,(R u101 Z1901 101),(R u57 Z2947 57),(R Z4049 u63 63)⟩,⟨(R u85 Z1062 85),Z2197,Z3260,Z4134⟩⟩,⟨⟨Z395,(R u28 (R u20 Z1405 20) 28),Z2427,Z3862⟩,⟨Z593,Z1634,Z2753,Z3971⟩,⟨Z795,(R u37 Z1969 37),(R u57 Z3013 57),Z4066⟩,⟨Z1129,(R u36 Z2231 36),Z3299,(R Z4155 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1228,Z2299,Z3432⟩,⟨Z497,Z1510,Z2476,Z3915⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1703 65) 101),Z2892,Z4000⟩,⟨Z822,Z2053,(R Z3104 u92 92),Z4090⟩⟩,⟨⟨(R u65 Z128 65),(R Z1335 u92 92),Z2366,Z3670⟩,⟨Z522,Z1543,Z2619,Z3933⟩,⟨Z756,(R u36 Z1839 36),(R u121 Z2932 121),Z4036⟩,⟨(R u20 Z943 20),Z2165,Z3206,(R (R Z4120 u42 42) u56 56)⟩⟩,⟨⟨Z287,(R Z1391 u92 92),Z2389,Z3782⟩,⟨Z555,Z1589,(R u36 Z2661 36),Z3954⟩,⟨Z781,(R u101 Z1933 101),(R u57 Z2953 57),(R Z4054 u42 42)⟩,⟨(R u85 Z1069 85),Z2209,Z3264,Z4139⟩⟩,⟨⟨Z403,(R u28 Z1410 28),Z2435,Z3874⟩,⟨Z600,Z1646,(R Z2801 u114 114),Z3979⟩,⟨Z806,(R u101 Z1987 101),(R u121 Z3027 121),(R Z4071 u114 114)⟩,⟨(R u85 Z1158 85),Z2242,Z3303,(R Z4162 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4167 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1169 85),Z2255,Z3308⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),Z2458,Z3896⟩,⟨(R Z614 u92 92),(R Z1655 u92 92),Z2837,Z3986⟩,⟨Z811,(R u101 Z2000 101),(R u121 Z3038 121),Z4077⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),(R u101 Z2322 101),Z3519⟩,⟨Z502,Z1529,Z2485,Z3920⟩,⟨Z694,(R (R Z1761 u100 100) u114 114),Z2907,Z4006⟩,⟨(R u21 (R u1 Z842 1) 21),Z2064,(R u121 Z3137 121),Z4097⟩⟩,⟨⟨(R u36 Z156 36),(R Z1340 u92 92),Z2373,Z3735⟩,⟨Z539,Z1550,Z2639,(R Z3939 u63 63)⟩,⟨Z763,(R u101 Z1889 101),(R u121 Z2938 121),(R Z4042 u114 114)⟩,⟨(R Z983 u84 84),Z2170,Z3245,Z4126⟩⟩,⟨⟨Z331,(R u28 Z1397 28),Z2413,Z3820⟩,⟨Z561,Z1597,(R (R (R Z2696 u84 84) u100 100) u114 114),Z3962⟩,⟨Z787,(R u101 Z1939 101),(R u121 Z2978 121),Z4059⟩,⟨(R u85 Z1106 85),Z2220,Z3291,(R Z4146 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,Z2262,Z3316⟩,⟨Z486,(R u85 Z1484 85),Z2464,Z3902⟩,⟨Z621,Z1659,Z2842,Z3991⟩,⟨Z815,(R u36 Z2022 36),Z3052,Z4083⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1277 121),Z2339,Z3652⟩,⟨Z506,Z1536,(R Z2537 u114 114),Z3925⟩,⟨Z714,Z1808,(R u57 Z2917 57),Z4011⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2096 121),Z3155,(R Z4101 u63 63)⟩⟩,⟨⟨Z178,Z1384,Z2377,Z3760⟩,⟨Z544,Z1582,Z2647,Z3945⟩,⟨Z772,(R u101 Z1895 101),(R u121 Z2944 121),(R Z4046 u56 56)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2193,Z3257,Z4131⟩⟩,⟨⟨Z343,(R u28 (R u20 Z1402 20) 28),Z2420,Z3859⟩,⟨Z570,Z1603,(R u101 (R u85 Z2742 85) 101),Z3967⟩,⟨Z792,(R u37 Z1959 37),(R u57 Z3001 57),Z4063⟩,⟨(R u85 Z1110 85),(R u36 Z2228 36),Z3296,Z4151⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1222,(R Z2271 u100 100),Z3333⟩,⟨Z492,Z1496,Z2472,Z3908⟩,⟨Z648,(R u37 (R u1 Z1678 1) 37),Z2855,Z3997⟩,⟨Z819,Z2047,(R Z3101 u92 92),(R Z4087 u114 114)⟩⟩,⟨⟨(R u65 Z125 65),Z1331,Z2359,Z3658⟩,⟨Z516,Z1540,Z2615,Z3930⟩,⟨Z721,(R Z1814 u100 100),(R u57 Z2926 57),(R Z4016 u63 63)⟩,⟨(R (R Z932 u84 84) u114 114),Z2112,Z3200,(R (R Z4116 u42 42) u114 114)⟩⟩,⟨⟨Z262,(R Z1388 u92 92),Z2382,Z3764⟩,⟨Z548,Z1586,(R u36 Z2655 36),(R Z3950 u42 42)⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R u57 Z2948 57),Z4050⟩,⟨(R u85 Z1064 85),Z2201,Z3261,Z4136⟩⟩,⟨⟨Z400,(R u28 Z1407 28),Z2428,Z3863⟩,⟨Z595,Z1635,Z2793,Z3972⟩,⟨Z796,(R u37 Z1972 37),(R u57 Z3014 57),(R Z4068 u42 42)⟩,⟨(R u21 Z1142 21),(R u36 Z2232 36),Z3300,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1229 u84 84),(R u101 Z2304 101),Z3436⟩,⟨Z498,Z1513,Z2477,Z3916⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1704 65) 101),Z2895,(R Z4001 u114 114)⟩,⟨Z823,Z2057,Z3105,Z4092⟩⟩,⟨⟨(R u65 Z129 65),(R Z1336 u92 92),Z2367,Z3716⟩,⟨Z528,Z1544,Z2624,Z3935⟩,⟨Z757,(R u36 Z1842 36),(R u121 Z2933 121),Z4037⟩,⟨(R u20 Z945 20),Z2166,Z3207,(R Z4121 u42 42)⟩⟩,⟨⟨Z288,(R Z1392 u92 92),Z2395,Z3784⟩,⟨Z557,Z1591,(R u20 Z2662 20),(R Z3957 u56 56)⟩,⟨Z783,(R u101 Z1934 101),(R u57 Z2955 57),Z4055⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2214,Z3276,(R Z4140 u63 63)⟩⟩,⟨⟨Z404,(R u28 (R u20 Z1411 20) 28),Z2439,Z3875⟩,⟨Z602,Z1647,(R Z2802 u114 114),(R Z3980 u63 63)⟩,⟨Z807,(R u101 Z1995 101),(R u121 Z3028 121),Z4072⟩,⟨(R u85 Z1159 85),(R u36 Z2243 36),Z3304,(R Z4163 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1170 85),Z2256,Z3309⟩,⟨(R u65 Z447 65),(R u85 Z1478 85),Z2460,Z3897⟩,⟨(R Z615 u92 92),Z1656,Z2839,Z3987⟩,⟨Z812,Z2009,(R u121 Z3039 121),(R Z4078 u63 63)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1268 121),Z2325,Z3524⟩,⟨Z503,Z1530,Z2486,Z3921⟩,⟨Z697,Z1765,Z2909,Z4008⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2076 57),(R u121 Z3138 121),Z4098⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1341,Z2374,Z3756⟩,⟨Z541,Z1551,Z2641,Z3940⟩,⟨Z767,(R u101 Z1890 101),(R u121 Z2939 121),Z4043⟩,⟨(R Z985 u84 84),Z2181,Z3247,Z4128⟩⟩,⟨⟨Z334,(R u28 Z1398 28),Z2414,Z3821⟩,⟨Z563,Z1598,(R (R (R Z2697 u84 84) u100 100) u114 114),Z3964⟩,⟨Z789,(R u101 Z1940 101),(R u121 Z2979 121),Z4060⟩,⟨(R u85 Z1107 85),Z2221,Z3292,(R (R Z4147 u63 63) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1216,Z2265,Z3321⟩,⟨Z488,(R u85 Z1487 85),Z2465,Z3904⟩,⟨Z622,(R u37 (R u1 Z1666 1) 37),Z2849,Z3992⟩,⟨Z816,(R u36 Z2029 36),Z3073,Z4084⟩⟩,⟨⟨(R u65 Z116 65),Z1282,Z2343,Z3653⟩,⟨Z507,Z1537,Z2563,Z3926⟩,⟨Z718,Z1809,(R u57 Z2919 57),Z4012⟩,⟨Z883,(R u121 Z2100 121),Z3158,(R Z4102 u63 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1385,Z2378,Z3761⟩,⟨Z545,Z1583,Z2649,Z3946⟩,⟨Z773,(R u101 Z1896 101),(R u121 Z2945 121),Z4047⟩,⟨(R u85 Z1060 85),Z2194,Z3258,(R Z4132 u63 63)⟩⟩,⟨⟨(R Z348 u69 69),(R u28 (R u20 Z1403 20) 28),Z2424,Z3860⟩,⟨Z587,Z1605,(R u101 (R u85 Z2745 85) 101),Z3968⟩,⟨Z793,(R u37 Z1960 37),(R u57 Z3002 57),(R Z4064 u63 63)⟩,⟨(R u85 Z1111 85),Z2229,Z3297,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1223,(R Z2274 u100 100),Z3339⟩,⟨Z495,Z1500,Z2473,Z3909⟩,⟨Z650,(R u101 (R u65 Z1692 65) 101),Z2889,Z3998⟩,⟨Z820,Z2051,(R Z3102 u92 92),(R Z4088 u114 114)⟩⟩,⟨⟨(R u65 Z126 65),Z1332,Z2361,Z3663⟩,⟨Z518,Z1541,Z2616,Z3931⟩,⟨Z723,(R Z1815 u100 100),(R u121 Z2930 121),Z4034⟩,⟨(R (R Z933 u84 84) u114 114),Z2156,Z3204,(R Z4117 u42 42)⟩⟩,⟨⟨Z284,(R Z1389 u92 92),Z2383,Z3775⟩,⟨Z550,Z1587,(R u20 Z2656 20),Z3951⟩,⟨Z779,Z1905,(R u57 Z2950 57),Z4051⟩,⟨(R u85 Z1066 85),Z2203,Z3262,(R Z4137 u56 56)⟩⟩,⟨⟨Z401,(R u28 (R u20 Z1408 20) 28),Z2430,Z3868⟩,⟨Z596,Z1636,Z2794,(R Z3977 u56 56)⟩,⟨Z797,(R u101 Z1985 101),(R u57 Z3015 57),Z4069⟩,⟨(R u85 Z1156 85),(R u36 Z2240 36),Z3301,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1230 u84 84),(R u101 Z2307 101),Z3439⟩,⟨Z499,Z1516,Z2478,(R Z3917 u63 63)⟩,⟨(R Z669 u69 69),Z1712,Z2897,(R Z4002 u114 114)⟩,⟨Z825,(R Z2058 u100 100),(R u57 Z3111 57),Z4094⟩⟩,⟨⟨(R u65 Z130 65),(R Z1337 u92 92),Z2368,Z3718⟩,⟨Z531,Z1545,Z2627,(R Z3936 u56 56)⟩,⟨Z759,(R u36 Z1843 36),(R u121 Z2934 121),(R Z4039 u42 42)⟩,⟨Z979,Z2167,Z3208,(R Z4122 u42 42)⟩⟩,⟨⟨Z290,Z1393,Z2409,Z3786⟩,⟨Z558,Z1592,(R u36 (R u20 Z2663 20) 36),Z3958⟩,⟨Z784,(R u101 Z1936 101),(R u121 Z2973 121),Z4056⟩,⟨(R u21 Z1085 21),Z2217,Z3277,(R Z4141 u114 114)⟩⟩,⟨⟨Z405,(R u28 (R u20 Z1412 20) 28),Z2444,Z3876⟩,⟨Z604,Z1648,(R Z2804 u114 114),Z3983⟩,⟨Z808,(R u101 Z1996 101),(R u121 Z3029 121),Z4074⟩,⟨(R u85 Z1166 85),Z2250,Z3305,(R (R Z4164 u56 56) u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
