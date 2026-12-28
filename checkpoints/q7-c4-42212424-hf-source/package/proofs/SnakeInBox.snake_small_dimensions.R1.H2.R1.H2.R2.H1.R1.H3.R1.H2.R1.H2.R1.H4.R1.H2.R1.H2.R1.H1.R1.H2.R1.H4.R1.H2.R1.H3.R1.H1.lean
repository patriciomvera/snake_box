import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s2076024 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 9076653868811560468630) (lf 9445746396616225063072) (lf 3375457)) (node (lf 3557007381) (lf 12819226783) (lf 132507057823917) (lf 105565196386356)) (node (lf 125905692598437) (lf 1794253) (lf 9224480056518695862450) (lf 125905692598437)) (node (lf 11745419407) (lf 6510288983) (lf 8658067553) (lf 11745419407))) (node (node (lf 1105927) (lf 105565532897448) (lf 9003056068993060733092) (lf 3482023)) (node (lf 32437673631771) (lf 9445602264933595545776) (lf 16175194319) (lf 125357211287616)) (node (lf 100616656707719) (lf 14966972615) (lf 16577650871) (lf 100616656707719)) (node (lf 106114751766697) (lf 9224371956933029675162) (lf 141304224555201) (lf 106114751766697))) (node (node (lf 900799099506311300) (lf 103916399665309) (lf 9076870067985174806694) (lf 1376296)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 132507057660081) (lf 131956428636256)) (node (lf 92919941079177) (lf 132506252353741) (lf 70926889607277) (lf 92919941079177)) (node (lf 12282388627) (lf 53332690001951) (lf 3522857) (lf 12282388627))) (node (node (lf 97317584773257) (lf 9298010295745849426076) (lf 132506789404901) (lf 126454307012636)) (node (lf 53330676293661) (lf 99135754527527676485877768) (lf 13651140118577370775602) (lf 53330676293661)) (node (lf 7315234853) (lf 1531274456344330260) (lf 9445872513899808129212) (lf 7315234853)) (node (lf 1499191) (lf 8265145767599913156766) (lf 3408201) (lf 1499191)))) (node (node (node (lf 9798992004) (lf 4362543159) (lf 15436906723) (lf 3375461)) (node (lf 98966046916740) (lf 96718788228421268288241696) (lf 139104127590605) (lf 126455917625396)) (node (lf 125906229502117) (lf 14832771277) (lf 2023543) (lf 125906229502117)) (node (lf 16040452239) (lf 5973401673) (lf 70926889394241) (lf 16040452239))) (node (node (lf 10134610055) (lf 12819325107) (lf 108203214782563847118798918) (lf 3391869)) (node (lf 120409073885339) (lf 9445602263833815416992) (lf 16040911023) (lf 117661166649416)) (node (lf 127005875298439) (lf 14966972559) (lf 70376663875640) (lf 127005875298439)) (node (lf 132504104607917) (lf 8389369885) (lf 3252619) (lf 132504104607917))) (node (node (lf 112710479126669) (lf 106115557138589) (lf 57731273498665) (lf 1638472)) (node (lf 88521357615255) (lf 113812943986823) (lf 9445818464107209818288) (lf 138553766936676)) (node (lf 6789194545579406164104) (lf 8855378520966094717072) (lf 14020102025499227553884) (lf 6789194545579406164104)) (node (lf 11363446580124630417428) (lf 15101321435) (lf 3424565) (lf 11363446580124630417428))) (node (node (lf 7674638256168252833928) (lf 106115691405495) (lf 132506789404841) (lf 105563719991326)) (node (lf 123708011454623) (lf 119311039013063) (lf 2007251) (lf 123708011454623)) (node (lf 12684992677) (lf 103367511432038939215151126) (lf 16846282943) (lf 12684992677)) (node (lf 93696104730989123407855638) (lf 106390194929471084095537184) (lf 3293515) (lf 93696104730989123407855638)))) (node (node (node (lf 11074084997) (lf 3825639465) (lf 13134568226422340206660) (lf 3506533)) (node (lf 118209782145171) (lf 106115691421857) (lf 1135039063399170220) (lf 123157516910646)) (node (lf 1026915284316102788) (lf 13758931085) (lf 7986798679) (lf 1026915284316102788)) (node (lf 62126769446953) (lf 123709622509769) (lf 17249050865) (lf 62126769446953))) (node (node (lf 13356032135) (lf 35738221977629) (lf 131407277777095) (lf 3539325)) (node (lf 981871590655615122) (lf 6778560517) (lf 1974385) (lf 131954818023496)) (node (lf 1384489) (lf 62128917192777) (lf 2056315) (lf 1384489)) (node (lf 8855234388183685070992) (lf 139103322218701) (lf 3514795) (lf 8855234388183685070992))) (node (node (lf 918828891648401540) (lf 139101174472861) (lf 7584161893) (lf 1884262)) (node (lf 122606352326807) (lf 127008023109831) (lf 974931) (lf 122606352326807)) (node (lf 8560118009301034123400) (lf 14430134419) (lf 14020102025498287898684) (lf 8560118009301034123400)) (node (lf 103916265447573) (lf 15101321423) (lf 3359031) (lf 103916265447573))) (node (node (lf 10403111059) (lf 12953575599) (lf 128108474212521) (lf 138549069316126)) (node (lf 864779649745649808) (lf 8560262142083443769540) (lf 2023635) (lf 864779649745649808)) (node (lf 15906218125) (lf 122609976533143) (lf 1153058960071049438) (lf 15906218125)) (node (lf 105015777091735) (lf 123710025179297) (lf 3473749) (lf 105015777091735)))) (node (node (node (lf 11074183301) (lf 101717107974313) (lf 130307766132933) (lf 3457383)) (node (lf 118209782145159) (lf 106115557105825) (lf 62129856897071) (lf 138550679928886)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 2023639) (lf 56628540153895)) (node (lf 132503030849705) (lf 14967087323) (lf 17248952513) (lf 132503030849705))) (node (node (lf 92918464454789) (lf 68723570810909) (lf 9076870068535266394310) (lf 109960827043856)) (node (lf 85837127663781805736280084) (lf 125907840311429) (lf 132507192107217) (lf 126458199326806)) (node (lf 89464347826474012186542088) (lf 132506252353743) (lf 2056411) (lf 89464347826474012186542088)) (node (lf 12282405043) (lf 1135030266232520908) (lf 3440925) (lf 12282405043))) (node (node (lf 927837190414786694) (lf 139100905906333) (lf 7047258153) (lf 100066027552796)) (node (lf 53328528793629) (lf 1035945575462789254) (lf 1007667) (lf 53328528793629)) (node (lf 1532077) (lf 6241689621) (lf 139104127525053) (lf 1532077)) (node (lf 9002857885867424759956) (lf 14967070879) (lf 3375425) (lf 9002857885867424759956))) (node (node (lf 1220629) (lf 12819325087) (lf 1941613) (lf 123156577386536)) (node (lf 55528894308389) (lf 8560262142083443769480) (lf 2056371) (lf 55528894308389)) (node (lf 12819243183) (lf 9076770979996205891734) (lf 1153056760510791870) (lf 12819243183)) (node (lf 9076653869361651925158) (lf 8302034753247350751392) (lf 3408215) (lf 9076653869361651925158))))) (node (node (node (node (lf 1106053) (lf 1515577) (lf 1859683) (lf 3408225)) (node (lf 99516339626131) (lf 7084410014100092207262) (lf 139104396091597) (lf 109963242962996)) (node (lf 99517145063557) (lf 1794255) (lf 16980549861) (lf 99517145063557)) (node (lf 16040452263) (lf 5973401673) (lf 8658067521) (lf 16040452263))) (node (node (lf 10134560903) (lf 12819341499) (lf 9003074083391570215076) (lf 3359091)) (node (lf 50029859676187) (lf 9445602264933595545760) (lf 16175194287) (lf 126456722931776)) (node (lf 127005875314855) (lf 16040714439) (lf 7986683961) (lf 127005875314855)) (node (lf 97318390276241) (lf 1810525) (lf 141303419248833) (lf 97318390276241))) (node (node (lf 15944059559941) (lf 139100906021045) (lf 1908841) (lf 1474612)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 9445818464107210014928) (lf 138553498501216)) (node (lf 101716705222823) (lf 132506252353737) (lf 70926889607229) (lf 101716705222823)) (node (lf 1482805) (lf 52232909938719) (lf 3309867) (lf 1482805))) (node (node (lf 7674566190327676371080) (lf 9298023808193998979228) (lf 128108608659657) (lf 131951865233436)) (node (lf 53330676293649) (lf 99135754527527676485861384) (lf 2023669) (lf 53330676293649)) (node (lf 11879686309) (lf 1531274456746983444) (lf 9445872510601273245884) (lf 11879686309)) (node (lf 31339772796967) (lf 1843297) (lf 3424585) (lf 31339772796967)))) (node (node (node (lf 2483200005) (lf 3825655849) (lf 1876069) (lf 3391845)) (node (lf 1237015) (lf 96718788228421268019740704) (lf 139104127590573) (lf 105565330604086)) (node (lf 125905692565637) (lf 15906513101) (lf 974951) (lf 125905692565637)) (node (lf 8781505959783715618958) (lf 6510288969) (lf 8657969249) (lf 8781505959783715618958))) (node (node (lf 11208351879) (lf 12819325083) (lf 108203214782563847118798886) (lf 3416479)) (node (lf 120407194820755) (lf 1613893) (lf 131407143362735) (lf 123158724870216)) (node (lf 819750800968704134) (lf 16040714383) (lf 70376663744568) (lf 819750800968704134)) (node (lf 132503030833297) (lf 139103322218715) (lf 3293443) (lf 132503030833297))) (node (node (lf 112711552835717) (lf 139101174472885) (lf 7584161895) (lf 1753174)) (node (lf 88521357615247) (lf 127008023060679) (lf 9445818464106941382832) (lf 131956831289446)) (node (lf 8560118009301034123428) (lf 1728595) (lf 14020102025499227553852) (lf 8560118009301034123428)) (node (lf 11363464594523139899412) (lf 123710025162959) (lf 3473717) (lf 11363464594523139899412))) (node (node (lf 82814444134824463330082835) (lf 12953575611) (lf 128108608430249) (lf 123155906297886)) (node (lf 123705863938193) (lf 128107132035271) (lf 2007219) (lf 123705863938193)) (node (lf 15906218149) (lf 103367511405016791359471638) (lf 16846151871) (lf 15906218149)) (node (lf 93696104703966975552176150) (lf 106390194929469984315408416) (lf 3375445) (lf 93696104703966975552176150)))) (node (node (node (lf 13221568645) (lf 4362543145) (lf 13134568226422340206628) (lf 3359079)) (node (lf 100615985488007) (lf 106115691389089) (lf 1135037413527748780) (lf 125356540198966)) (node (lf 1026919682362613892) (lf 15906611405) (lf 7986798647) (lf 1026919682362613892)) (node (lf 62125695639569) (lf 15034163414) (lf 17249050849) (lf 62125695639569))) (node (node (lf 1122313) (lf 68723839311925) (lf 131407277777063) (lf 3383707)) (node (lf 981886983952629915) (lf 125907840344261) (lf 111225898279995991999184944) (lf 138551887888456)) (node (lf 57727649128485) (lf 62127843385361) (lf 2072827) (lf 57727649128485)) (node (lf 8855301943827497320592) (lf 123709890863261) (lf 3547567) (lf 8855301943827497320592))) (node (node (lf 87420906365063) (lf 103915996946589) (lf 62129454227529) (lf 1966192)) (node (lf 8191210140627843072142) (lf 127008023044231) (lf 974899) (lf 8191210140627843072142)) (node (lf 8560118009301034107016) (lf 14698569875) (lf 139105067180221) (lf 8560118009301034107016)) (node (lf 103915996881045) (lf 15101321375) (lf 3408183) (lf 103915996881045))) (node (node (lf 14161207443) (lf 12953575583) (lf 132506789159081) (lf 100066832859176)) (node (lf 1008894837821505680) (lf 7969930299079227113608) (lf 2023603) (lf 1008894837821505680)) (node (lf 8707709976289488437388) (lf 9076798002144061571270) (lf 1153058960071049406) (lf 8707709976289488437388)) (node (lf 135802102669479) (lf 123710025113761) (lf 3490133) (lf 135802102669479)))) (node (node (node (lf 13221666949) (lf 106115288719529) (lf 9003074085041039229124) (lf 3539303)) (node (lf 819742003734659206) (lf 141300197728433) (lf 16175194343) (lf 109964048269376)) (node (lf 56628540137479) (lf 14027448519) (lf 2023607) (lf 56628540137479)) (node (lf 106114751783057) (lf 14832853147) (lf 17248821441) (lf 106114751783057))) (node (node (lf 110510650499205) (lf 106115557187765) (lf 9076870068535266394278) (lf 123154966773776)) (node (lf 85837127663781805736230924) (lf 112163609419908) (lf 132507192107185) (lf 131955757547606)) (node (lf 89464347826477860678582280) (lf 123709085556937) (lf 2056379) (lf 89464347826477860678582280)) (node (lf 12550840499) (lf 1008927827197264028) (lf 3490077) (lf 12550840499))) (node (node (lf 927837191354310790) (lf 7084401006900703232156) (lf 7584161865) (lf 105563585773596)) (node (lf 35736342749201) (lf 1035945575865442438) (lf 811091) (lf 35736342749201)) (node (lf 1532079) (lf 1531274456747098180) (lf 9445872513900345131228) (lf 1532079)) (node (lf 9002839869819446395028) (lf 14967038159) (lf 3408193) (lf 9002839869819446395028))) (node (node (lf 1946329107) (lf 105015642808479) (lf 68727060930661) (lf 125355600674856)) (node (lf 10773348923201055662084) (lf 8560262142083443753096) (lf 1859795) (lf 10773348923201055662084)) (node (lf 11879702671) (lf 9076798002144061472918) (lf 1126035162746568894) (lf 11879702671)) (node (lf 9076653869361651925142) (lf 9445746397716005191840) (lf 3473751) (lf 9076653869361651925142))))) (node (node (node (node (lf 1204357) (lf 35737953558581) (lf 6913040483) (lf 3490145)) (node (lf 99516339626117) (lf 1581121) (lf 139104396091565) (lf 123157382692916)) (node (lf 125906229469349) (lf 14631420108) (lf 16980549813) (lf 125906229469349)) (node (lf 12819226767) (lf 729175) (lf 70926889525345) (lf 12819226767))) (node (node (lf 11208302727) (lf 12685107355) (lf 9003074085041038983332) (lf 3449251)) (node (lf 120407194837147) (lf 9445602264933595480224) (lf 132507191861423) (lf 131954281152576)) (node (lf 100617059360903) (lf 13893165199) (lf 8657903673) (lf 100617059360903)) (node (lf 132503030833321) (lf 8389402717) (lf 1157563658807279808) (lf 132503030833321))) (node (node (lf 86321394720901) (lf 139100906021021) (lf 62129454243941) (lf 1490998)) (node (lf 1302559) (lf 118211393167559) (lf 9445818464107210014896) (lf 126459138850916)) (node (lf 128105521160357) (lf 132505178546321) (lf 70926889492573) (lf 128105521160357)) (node (lf 11363464596172608782372) (lf 52232641437727) (lf 3375413) (lf 11363464596172608782372))) (node (node (lf 7674638247921714299016) (lf 1564735) (lf 128108608659625) (lf 138548935098396)) (node (lf 123705863954589) (lf 114912455614661) (lf 2056437) (lf 123705863954589)) (node (lf 12685025453) (lf 1761367) (lf 17248936127) (lf 12685025453)) (node (lf 93694038668630720082395158) (lf 70925010329693) (lf 3539273) (lf 93694038668630720082395158)))) (node (node (node (lf 4630683653) (lf 35737953542185) (lf 59930430971973) (lf 3424613)) (node (lf 47832447049751) (lf 96718788228420168508112928) (lf 130307497500845) (lf 109963377180726)) (node (lf 125906229436549) (lf 14832738501) (lf 974935) (lf 125906229436549)) (node (lf 1450033) (lf 794713) (lf 8657969217) (lf 1450033))) (node (node (lf 11208417415) (lf 9224227824150620029082) (lf 108203214755541699262988326) (lf 3441021)) (node (lf 120409073901723) (lf 6778593349) (lf 16040714415) (lf 125357748158536)) (node (lf 1035923583082487942) (lf 8781650092566125265038) (lf 64878166081592) (lf 1035923583082487942)) (node (lf 132504104607913) (lf 123709890977949) (lf 3416479) (lf 132504104607913))) (node (node (lf 774704907479523460) (lf 106115557073053) (lf 7047274569) (lf 1835104)) (node (lf 105014166282395) (lf 118210990497927) (lf 9445818463007429755056) (lf 138553901154406)) (node (lf 8560081976655523119240) (lf 712787) (lf 14020102025499227422780) (lf 8560081976655523119240)) (node (lf 11363464596172608667668) (lf 15101321431) (lf 3506485) (lf 11363464596172608667668))) (node (node (lf 10134659219) (lf 106115691372719) (lf 132506789388489) (lf 125354929586206)) (node (lf 123708011454621) (lf 128106595147913) (lf 2056439) (lf 123708011454621)) (node (lf 12684992653) (lf 122610110881991) (lf 16577847487) (lf 12684992653)) (node (lf 93696104730989123407757334) (lf 123710025212065) (lf 3391829) (lf 93696104730989123407757334)))) (node (node (node (lf 10000375941) (lf 11511056563710617616424) (lf 13134550210374361710628) (lf 3408231)) (node (lf 118208171532423) (lf 106115691323553) (lf 1957999) (lf 126456051843126)) (node (lf 1026919682631049348) (lf 14832738445) (lf 7986667575) (lf 1026919682631049348)) (node (lf 62126769446929) (lf 14564376776) (lf 17249050817) (lf 62126769446929))) (node (node (lf 40134926016521) (lf 68723839311901) (lf 128108608413863) (lf 1179664)) (node (lf 981886983952621714) (lf 112713432342661) (lf 111225898279994892218925104) (lf 123159664394326)) (node (lf 57728186064937) (lf 123709085573321) (lf 16980599003) (lf 57728186064937)) (node (lf 1466419) (lf 139103322218653) (lf 3383707) (lf 1466419))) (node (node (lf 96217938927759) (lf 139100905971885) (lf 62129454227497) (lf 2064508)) (node (lf 1318945) (lf 963883583378350214) (lf 1007715) (lf 1318945)) (node (lf 163831125229612) (lf 119861130453138) (lf 141304224653501) (lf 163831125229612)) (node (lf 6936804533563976614036) (lf 14967070935) (lf 3522871) (lf 6936804533563976614036))) (node (node (lf 14161240211) (lf 105015911309471) (lf 1080992019110461608) (lf 105564391079976)) (node (lf 1008911880453079196) (lf 8560226109437932765320) (lf 2056419) (lf 1008911880453079196)) (node (lf 7449468967) (lf 8191327264458147414166) (lf 1153058960070918334) (lf 7449468967)) (node (lf 105015642742935) (lf 123709890961569) (lf 3539285) (lf 105015642742935)))) (node (node (node (lf 13221798021) (lf 106115288703145) (lf 9003074085041039229092) (lf 3408241)) (node (lf 963857191810515078) (lf 106115288670369) (lf 132507192058063) (lf 117660629778496)) (node (lf 100617059377319) (lf 14966989007) (lf 16577781975) (lf 100617059377319)) (node (lf 132504104607919) (lf 14967070931) (lf 141304224686305) (lf 132504104607919))) (node (node (lf 110512261111941) (lf 106115557187741) (lf 9076843046387410583718) (lf 1277980)) (node (lf 103914654638235) (lf 125358017388676) (lf 132507057856721) (lf 125359358771296)) (node (lf 89464347826477860678565896) (lf 132505178579145) (lf 16846119099) (lf 89464347826477860678565896)) (node (lf 12148170899) (lf 1135028616763637916) (lf 3522845) (lf 12148170899))) (node (node (lf 26939175837705) (lf 9298023808194401697948) (lf 7584161833) (lf 109961632350236)) (node (lf 53328528793617) (lf 1646665) (lf 811059) (lf 53328528793617)) (node (lf 12483674284) (lf 1531274456747098132) (lf 9445872513900345131196) (lf 12483674284)) (node (lf 9002857884217955877012) (lf 14967038111) (lf 3506497) (lf 9002857884217955877012))) (node (node (lf 3556941843) (lf 12819292335) (lf 139104396091621) (lf 126455112319016)) (node (lf 99517413531813) (lf 181425459019852) (lf 1859763) (lf 99517413531813)) (node (lf 16040468655) (lf 9076798001593970114710) (lf 2105473) (lf 16040468655)) (node (lf 9076626847213796245654) (lf 9445746397716005126304) (lf 3539287) (lf 9076626847213796245654))))) (node (node (node (node (lf 1204359) (lf 3825655861) (lf 15504023779) (lf 3514795)) (node (lf 85771907383428) (lf 96718788228421268288241712) (lf 132507057627309) (lf 125356405981236)) (node (lf 125905424130181) (lf 14027432133) (lf 16443547829) (lf 125905424130181)) (node (lf 16040583343) (lf 6510288983) (lf 70926889525313) (lf 16040583343))) (node (node (lf 13355786375) (lf 16845873339) (lf 1892455) (lf 3375485)) (node (lf 120407060603027) (lf 9445602264933327044768) (lf 16040911055) (lf 138551351017536)) (node (lf 127005875364007) (lf 16040845519) (lf 70376663875672) (lf 127005875364007)) (node (lf 106114751766673) (lf 6510321693) (lf 3227907) (lf 106114751766673))) (node (node (lf 95117487743109) (lf 106115557138605) (lf 7047274597) (lf 1572928)) (node (lf 34636696870935) (lf 127007486189767) (lf 8892402629997261095088) (lf 131956697071716)) (node (lf 128105521160329) (lf 132506252353681) (lf 70926889492541) (lf 128105521160329)) (node (lf 11363464596172608782356) (lf 123710025195735) (lf 3391797) (lf 11363464596172608782356))) (node (node (lf 7674638256168252850316) (lf 35738356211743) (lf 132506789404873) (lf 100066161770526)) (node (lf 123705863954577) (lf 110514274869385) (lf 2007267) (lf 123705863954577)) (node (lf 15906250925) (lf 103367511432038939215151174) (lf 17248805055) (lf 15906250925)) (node (lf 93696104730989123407855654) (lf 106390194929471084095537232) (lf 3244363) (lf 93696104730989123407855654)))) (node (node (node (lf 10000343173) (lf 4362543157) (lf 59930430971941) (lf 3457381)) (node (lf 100615985488019) (lf 106115691421873) (lf 1080994217999302828) (lf 117659958689846)) (node (lf 810742502202318980) (lf 15906480325) (lf 974903) (lf 810742502202318980)) (node (lf 35737416572945) (lf 729161) (lf 8657838145) (lf 35737416572945))) (node (node (lf 13355901063) (lf 1548349) (lf 108203214782563847118569510) (lf 3506557)) (node (lf 837756402579759250) (lf 6778626117) (lf 1080995317645164718) (lf 126457259802696)) (node (lf 1035927981531652230) (lf 1712209) (lf 70375724220472) (lf 1035927981531652230)) (node (lf 132503030800529) (lf 139103053766813) (lf 3449251) (lf 132503030800529))) (node (node (lf 918820095555379332) (lf 139101174472877) (lf 7047274537) (lf 1867876)) (node (lf 105014166282391) (lf 127007083520135) (lf 1007735) (lf 138554572243056)) (node (lf 8560118005452542083208) (lf 14698602707) (lf 14020088513050138345532) (lf 8560118005452542083208)) (node (lf 103916265447589) (lf 123710025162911) (lf 3522869) (lf 103916265447589))) (node (node (lf 14161191059) (lf 12953575607) (lf 132506789388457) (lf 126454441230366)) (node (lf 123708011454609) (lf 119310502109321) (lf 2023651) (lf 123708011454609)) (node (lf 15906349229) (lf 122610110881943) (lf 16040845503) (lf 15906349229)) (node (lf 105015777091751) (lf 123710025179345) (lf 3424597) (lf 105015777091751)))) (node (node (node (lf 13221601413) (lf 106115288719541) (lf 13134568226422339960868) (lf 3424615)) (node (lf 118209782210711) (lf 106115557171361) (lf 62129856897103) (lf 131953610063926)) (node (lf 1368103) (lf 15906480269) (lf 2023655) (lf 1368103)) (node (lf 106114751783081) (lf 15034163400) (lf 17248952545) (lf 106114751783081))) (node (node (lf 110512261111943) (lf 68723570810925) (lf 131407143297191) (lf 86871082516496)) (node (lf 1286173) (lf 125907571875973) (lf 132507192107241) (lf 125358687682646)) (node (lf 89464347826477860678582308) (lf 132505178595529) (lf 16980598971) (lf 89464347826477860678582308)) (node (lf 3691421747) (lf 139103053652125) (lf 3522835) (lf 3691421747))) (node (node (lf 783713206245908614) (lf 139100905971869) (lf 7047258185) (lf 86871887822876)) (node (lf 35736342749213) (lf 1035941177416278150) (lf 1007699) (lf 35736342749213)) (node (lf 1433773) (lf 5973254165) (lf 139104664527069) (lf 1433773)) (node (lf 9002857885867424759972) (lf 122610245099679) (lf 3309881) (lf 9002857885867424759972))) (node (node (lf 7748434236364146507923) (lf 12819325111) (lf 1049465172316979368) (lf 109962437656616)) (node (lf 1351717) (lf 8560262138234951729288) (lf 2056403) (lf 1351717)) (node (lf 11879702695) (lf 9076798002144061571222) (lf 1153058959534047422) (lf 11879702695)) (node (lf 7010591510958326464662) (lf 9445746397716005191888) (lf 3359063) (lf 7010591510958326464662)))) (node (node (node (lf 7231862348606289805445) (lf 101717040857256) (lf 8707908163813707907236) (lf 3441009)) (node (lf 17044376608787) (lf 7121298999747529801888) (lf 132507192058031) (lf 123158187999296)) (node (lf 127005338443943) (lf 16040730831) (lf 16577781943) (lf 127005338443943)) (node (lf 132503030849681) (lf 14698569883) (lf 141304224686273) (lf 132503030849681))) (node (node (lf 756683911430455428) (lf 139101174472891) (lf 9076870068535266164902) (lf 1294366)) (node (lf 8117288054694580748428) (lf 1630279) (lf 141303419347121) (lf 126458870415456)) (node (lf 97318121824421) (lf 114912724066449) (lf 2072701) (lf 97318121824421)) (node (lf 12550856883) (lf 1826911) (lf 3309861) (lf 12550856883))) (node (node (lf 88520417992841) (lf 9298023808194401632412) (lf 7047028777) (lf 125354795368476)) (node (lf 53330676293663) (lf 99135754527527676485877828) (lf 679987) (lf 53330676293663)) (node (lf 3020201997) (lf 1531272257321074708) (lf 9445872513900345000124) (lf 3020201997)) (node (lf 9002857885867424645268) (lf 14966972575) (lf 3547567) (lf 9002857885867424645268))) (node (node (lf 1946329093) (lf 12819292319) (lf 132507057823949) (lf 100067638165556)) (node (lf 95119098552453) (lf 1695949) (lf 1728691) (lf 95119098552453)) (node (lf 12819226791) (lf 1777753) (lf 8658067569) (lf 12819226791)) (node (lf 9076653869361651826838) (lf 9445746397715736690848) (lf 3318163) (lf 9076653869361651826838))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b461c683850d69 0x7de0fb84f303fd 0x7560ea84eb03bd 0x7520efc1b903f5) (w 0xda20ffc0850206 0x9c40ae46d3869a 0x18ac30546d584d6 0x158c27285608daf)) (q (w 0x14641ed83728ac3 0x1b6631985f68ac7 0x18a22e8c6330ba1 0x1b7630186db8c56) (w 0x107e20f84e70849 0x109627984fd0875 0x1b7e27884f70ae1 0x2fc06182250169))) (q (q (w 0x2fe1e48304816b 0x6dc0f446e187a2 0xe0c1ae46e3811a 0x14641bb46e5869a) (w 0xdd4278837a8dcf 0x5fc0f7812e86eb 0x10a6202842886f7 0x1ba629985950abd)) (q (w 0x1bae2fb86330bd5 0x157a376c62b0bb5 0x141437446ef8a66 0x18cc30046f18496) (w 0x16d431184e08c03 0x14cc12a855e89c3 0xa040ae45b58b26 0x1bce31285c88c47)))) (q (q (q (w 0x17ee30c86210bf5 0x79c30cc5d10b89 0x146c13f81fa8deb 0x1be631585ec8def) (w 0x86c32346fb8c06 0x1bfe32286410dfb 0x1c0632286f70c7d 0x722300c6010bed)) (q (w 0x18041b34703840e 0x1474091843c8e0b 0xb2c21e47078596 0x192438386408e13) (w 0x1c2e32286510c96 0x17762ee86070c09 0x1912302c6ed0b8d 0x11ac385470d8dee))) (q (q (w 0x1c2e32886490c82 0x16e4387c6250bdd 0x191a2dcc0bb06c2 0x1572388c641043a) (w 0xb341ba47138a66 0x1bba38bc3cd0e2b 0x17442ec47198b26 0x1c6e0d0815c8bb3)) (q (w 0x1c0a38ec1ad0551 0x13e42ae4703836e 0x16c42dd471f89d6 0x170c2ff85e88b77) (w 0x7f20aac15505fa 0x6b415045c38242 0x1c8616680088bd3 0x1312391c0fd03a9))))) (q (q (q (q (w 0x157a392c47d0946 0x1c0a393c5050496 0x6dc28782070dea 0x1ca628d81fa8deb) (w 0x1cae28782070a55 0x1cb612b85050abd 0xbe2397c2650515 0x572398c2f7060e)) (q (w 0x18ac2e3473382c6 0x1cd624185608c57 0x181c2e64737876e 0x1cee0e487398be6) (w 0x1cf630786210be1 0x1cfe32984510c9d 0x10fa3a0c1c10011 0x14aa3a1c1230a3e))) (q (q (w 0x95c0ec4745841e 0x1d2613b815c8e8f 0x14aa303c6070be5 0x18cc309474b870a) (w 0x1d3629a83a08c27 0xfda3a5c50d0e95 0xed4396474f8762 0xb3c3a081fc8ea3)) (q (w 0x156a3a0c1230a3e 0x29c1d0475389d6 0x163432940a786a6 0x68407e81528eab) (w 0x1d660d284cc8eaf 0x171c0f485ad0ba5 0x143c3818207036e 0x174e29081fc8b8f)))) (q (q (q (w 0x1d1e0dc85050e8d 0x18b22ecc5d90511 0x189431646f38de6 0x1bce379854c8eb7) (w 0x18a23aec4cf0a99 0x14f428046ed8dda 0x1bce37981c48ebf 0x18fa3b0c4df038d)) (q (w 0x14cc2b8476381be 0x1d9e01a86348ecb 0x106c210816b0921 0x90c12a815c8ed3) (w 0x16b4314854c8ed7 0x1dbe36e854c8edb 0xebc1d0477187d6 0x122420e40a5814a))) (q (q (w 0x1dd60db81e68ee7 0x9640ae4777840a 0x6f403b4245848a 0xd6c26d841080ef) (w 0x182e2d685ed0c16 0x1d1a3bcc1bf0a01 0x6fc0ae477b8106 0x1dfe04287468efb)) (q (w 0xd723c0c5350a01 0xfaa3c1c3a70102 0x1c141f446dd8dba 0x1a84156869a8e0b) (w 0x1e1e37d83e88f0b 0x18160e386050511 0x131418d84870609 0xd341ae47898996)))))) (q (q (q (q (q (w 0x1dbe3b783e88f17 0x1e3626581670985 0x124a371c5150dc5 0x5723c7c4c30f1a) (w 0x1bb42a547918a76 0x1e56156835a8f27 0xd8c387c70f0c59 0x108423c82ab0a92)) (q (w 0x135c1ae4797883a 0x16c431685f30a9a 0x16c62e485cd0b5e 0x169e2d485a70001) (w 0x137c2d785ef06b9 0x16c42a681c70c5a 0x5fc0bb82a08b53 0x132c18584928b5f))) (q (q (w 0xd3c3af45c9898a 0x49c3be81fa8bdf 0x1d7e0dc81d68be7 0x17522e0c5b30b81) (w 0x47c0ae45d58b66 0x16ce2d985ce8f33 0xd722e7c5b1038d 0x1354208479b8e1e)) (q (w 0xbf62f382fc8f3b 0x5722f3c23b02b9 0x196c120c2530482 0xd6c26b854c8f3f) (w 0x18a62d685ed0c52 0x1e86156845305bd 0x54a3d1c16903b1 0x17b41b147a5801e)))) (q (q (q (w 0x122c20e45ad8b5a 0x1e9e13785728bdb 0x1ea629c83d90af5 0x15ca3d5c1bf0459) (w 0x134c0f247ad8a66 0xe9c32c41e583da 0x17662ec877683db 0x71c3bbc4d90a99)) (q (w 0x1ec613c857a8f5f 0x19d634581230ce9 0x1ebe31785cd0f5d 0x1623d8c53b0f61) (w 0x8e432d40598302 0x179e12385e68f67 0x98a3dac16904bd 0x71a12ec25d02b2))) (q (q (w 0x1c3c1ad42638c32 0x1ede1a885008c33 0x72426ec4dd0825 0x132c18584c48393) (w 0xa8c0cd85e68f73 0xea41ae47bb854e 0x28405181548f7b 0xbdc1a184748143)) (q (w 0x5ca051c39105e6 0x2720aac1a9096e 0x183223ac0050006 0x88c12f475b8eb6) (w 0x1efe00c80850ebe 0x1f061a783c706e5 0x1484048835106f1 0x9bc1e685748f87))))) (q (q (q (q (w 0x1bac1ae47c58a42 0x9340ae47c78da6 0xf4c2ba47c9847a 0x1f363c2835e8f97) (w 0xdaa3cdc79b0a99 0x75a217c42f0bf6 0x17ee0ac81bb0222 0x7f23e7c0ed0551)) (q (w 0x7523e8c02f0062 0xef41fb47d381ee 0x1f5e203843a8fab 0x12cc30fc6250c3d) (w 0xdaa259c42b0c2e 0xb041c186e50dd6 0xa9a1c1c34d0a22 0x1c3c2a74617833a))) (q (q (w 0x1832375c3610dcb 0x1cf4208460d8c4a 0x1cf61e783fe8c4b 0x1f6619c83cb07fd) (w 0x1f6e1e383ad07f5 0x9bc2b9843303f1 0xd6c2a284168fbb 0x183a20bc5eb0c12)) (q (w 0x88c3da45458c42 0x178a304c1db03b2 0xccc17184b50c3e 0x69c1544035806a) (w 0x1eec13886d50bce 0xaa22f1c0ef05c7 0xc4c1fa848f02ce 0x572307c55d0abe)))) (q (q (q (w 0xaa4134826d0352 0x49c0fc461f8546 0x11e415583188c43 0x189c2f5854f06b6) (w 0xd341b485f70c66 0x192c02683a9070a 0xf4c1e683ed08ea 0x14c41df83f30dc2)) (q (w 0x15cc2bc82a70a16 0x49c0c181770ca2 0x178c0ef81f90116 0x18f4136851b0b36) (w 0x92412385e70caa 0x6e4101822f0496 0x844321820b0c8a 0x80c2cd85ae809b))) (q (q (w 0x17de1c285268b5f 0x9b42d7851b03f1 0x82c32281b90406 0x21a2d7c2110c86) (w 0x1c2d0855f076a 0x9bc0fc46338006 0x6e410187b58a36 0x844321820b0c8a)) (q (w 0x1f7e13786448f77 0x440ea47e18416 0x166c3e247e3801e 0x82c32284e50f8b) (w 0x15fc23d80348fcb 0x15cc31a849b0ca6 0x1924156859b0bc6 0xbe201ac64f08b2))))))) (q (q (q (q (q (q (w 0xfcc23a83f1007e 0x1f7415187cb0aea 0x77c0dc859b0bc6 0x166c2b98437006a) (w 0x4b43f2864b070a 0x141c0ef8655005a 0x4c427184e50a0a 0x191410886430406)) (q (w 0x1343dd85af0416 0x1b40ef40358fc2 0xfe09680090a3e 0xb421bc51b03bd) (w 0x1d7c0ec8019007e 0x16bc3dd87e1006a 0x190c32281b9009a 0x4c432382110416))) (q (q (w 0x113c35740358406 0xb4095403f88be 0x1572026c17f03ea 0x5e439945af88fa) (w 0x17de28685f68e67 0x1eee27384fd03ad 0x1f7627384fd03b5 0x132a3f0c17d0ae5)) (q (w 0xdd23f2c46d0686 0x6742f347e7879a 0x139427187a68fd3 0xa9c13685e68f4f) (w 0x9f43a447eb8552 0x141c08681da8e93 0x1fbe0c181f88fdb 0x146c299827d0ae6)))) (q (q (q (w 0x77c0bf81fc8fe3 0x14dc0ae87f38372 0x101421547f589da 0x188628f86208857) (w 0x4420efc51f03bd 0x76a3fbc4c908fe 0xf3437347a38f46 0x89e11385008ff3)) (q (w 0x1fda25ac3330969 0xf341f986e108ea 0x194c3d3857903b6 0x91c2f381930306) (w 0x1fac150863501d2 0x9bc28d87b50bc6 0x6e40c681310b36 0x60c1e685788bc7))) (q (q (w 0xb407485e7013a 0x146c3da87eb0542 0x178c036859b04de 0x194a2f1c1b9031a) (w 0x10da3d3c6350326 0x19142f1843784de 0xd4101820b0c8e 0x6e43f8876a806b)) (q (w 0x1fde3c885728bc7 0x1fee0038003010d 0x1e4201ac2130069 0x8fc0ae47fd82fa) (w 0x2043de47ff849e 0x55c0ad82609003 0x1ffc0be87ac84c3 0x201627c85729007))))) (q (q (q (q (w 0x190a3e3c34d0f8d 0x1e4201ac0350422 0x201e2bc85750946 0x20262c1858d0d9d) (w 0x202e338808d0d31 0x187e3f587e90c3d 0x1fa612381a90551 0x15d23f5c4f50845)) (q (w 0x20363c8815d04f2 0x15de2bb84ed0af1 0x10da02cc02b00b1 0x14142da4437842e) (w 0x16d61c887168af3 0x1dca38bc21d0ead 0x140c2f647578a06 0x17ce28f85f28bdb))) (q (q (w 0x200a217c511085d 0x1684307429b8536 0x62d580008c1f 0x16f2035c5b700d5) (w 0x177c03545ab8bbe 0x62ff800080d7 0xa6a2dbc5f303ed 0x3e40e4429b851e)) (q (w 0x200430387ae8393 0x16f604083a90b06 0x177e11882330cc9 0x17ce22f84590d59) (w 0x11b41a182b705f5 0x183426e81c48bff 0x152c318862d0b66 0x137607c845508f6)))) (q (q (q (w 0x48c3b9c51f0879 0x200e2ea81e88f5f 0x133429b81a504b5 0x140c23e85610ab6) (w 0xd04261480f88de 0xf44182481188fe 0x123c0b7855e9027 0x205e3a48728902b)) (q (w 0x6560ca847b0969 0x12d6104820f0cfd 0x11a440cc49b0989 0x15d40c382829037) (w 0x76a40ec5330eca 0x207e28281b90206 0x208634984510d2d 0x208e228845b0d59))) (q (q (w 0x209634984570d19 0x209e28683850da5 0x20a622384510d95 0x1aca40ac8150ab5) (w 0x16e2415c6c908ae 0x1cca021c2b10086 0x5440a781f904ee 0x146c24d8469084a)) (q (w 0x98c37142b18246 0x98e1338205036e 0x10ea2dcc5830a55 0x11bc203849b0246) (w 0x5943fe482d8a36 0xa9c15185750aee 0x1ff628c83dd04e6 0x13542e585450825)))))) (q (q (q (q (q (w 0x3e422a84dd038a 0x9c4153445588f6 0xa6e15187ff0536 0x115626e84d908a9) (w 0x6ec26ec01903ad 0x5ac24745cb8bf6 0x15742af81d70626 0x173a2fdc4ed09e6)) (q (w 0x15d22d4c5a909b2 0x172c0ec45cf8a66 0x66c0ae45cb8376 0x464215419b834e) (w 0x6460c8828c834f 0x14d41eb834f0149 0x14641ee85ce814b 0x20be28c85ce87af))) (q (q (w 0x20c613782730ccd 0x157a419c2170ebd 0x10cc17a48358a6e 0xf74139882e906f) (w 0x46421648398b2a 0x20f6189855e9077 0x173a41fc2c50ac5 0x85c0fd48418b2a)) (q (w 0x25604a87149087 0x15ea38ac47b0821 0x165438948458a32 0x212636a882e908f) (w 0x212e0dc821703b1 0x173a426c5910ec9 0x1644417484f84fe 0xa84123880690a3)))) (q (q (q (w 0x214e2cc821704de 0x212a42ac50b0a59 0x15d242bc5050496 0x14cc13f851907ba) (w 0x1a9c334868b10b3 0x21761ee867090b7 0x104242fc49b0995 0x92c3af4861880a)) (q (w 0xc12431c2170a0a 0x9bc150486587b6 0x16442ca86a490cf 0x1b3c2cc86a690d3) (w 0x126c2bb46cf90d2 0x119c165843890d3 0xf74333486b8936 0x152e3ce854a8ccf))) (q (q (w 0x223cec1b91085 0x12140884843803a 0x15ec24d85a48223 0x142c215486d8aea) (w 0x1e76290879c90df 0x21c628c849b087d 0x802439c58f0a5d 0x12843b24875812e)) (q (w 0x954242871290ef 0x164437748798a0a 0x1341be46ef8a0a 0x126c21d487b8af6) (w 0x49c21d487d88ce 0x164443c487f893e 0x214c0d488069103 0x214e2cc851b04de))))) (q (q (q (q (w 0x10e2441c05b00c9 0xb2c24d837d09f6 0x13d42bd488588ce 0x221421c804d110f) (w 0xb2c28e849b10e2 0x22263a4857490e3 0x222e299859110f2 0x201a0d3c513034d)) (q (w 0x1fda446c5990daa 0x16640d4819d0daa 0x21c623388708fef 0x1fdc233849b0f71) (w 0x1572447c5990936 0x10342a448918a6e 0x103637c86db06b6 0x20bc3b281871019))) (q (q (w 0x12142ae489390f2 0x26a44ac15d0ed6 0x201a44bc373005e 0x1e4c14448998502) (w 0x17762ee83e88f27 0xa8237bc0970ded 0x6740ae489b8492 0x21e436a489d8352)) (q (w 0xe9423d860a90f3 0x227e16283048c17 0xbea41dc5131075 0x4c17848a1856a) (w 0x1bec1ae48a385f2 0x13740ec46fb87d2 0x22960c384ae89bb 0x1b9a453c82f0eca)))) (q (q (q (w 0xcfc17946e7912e 0xdd219fc03b056a 0x2244bc2cd0132 0x6e437b48a986a2) (w 0x1e3e250878e9157 0x75a456c4a30ae5 0x13cc2ae84dd0222 0x4bc0a6411189da)) (q (w 0x22c608e81f8915f 0x21aa459c3d506e5 0x1344206486b8a32 0x180c297852b099e) (w 0x22d62858526881b 0x149a45bc4d10a4d 0x1dbe3b788b9899e 0xbc190837105a9))) (q (q (w 0xca4014805a9177 0xca628d87ac8053 0x156a45ec44d0a4d 0x146c14d48bf88fa) (w 0x161c0ca429b84de 0x149c317875c832b 0x136c375475d8c0e 0x181c1b044db89aa)) (q (w 0x153c20884d70c22 0xe3c293436189b6 0x145c24d87f689b7 0x184623f84cc8a9f) (w 0xda61f4860106d1 0x1ffc15084bb108d 0xa6a300c7ad0946 0x16543d6429b8b2a)))))))) (q (q (q (q (q (q (q (w 0x1fde36a82a28dd7 0x22e42a448c18fd2 0x209a45cc6030db6 0x113433e48c3811a) (w 0x4442fd48c58cee 0x231e3ad85508223 0x1542464c7dd0841 0x42420e46dd8dba)) (q (w 0x101c20e48cb8902 0x1fbe0c387ee919b 0x192467c0830011 0x3cc014809d0046) (w 0x1802014c0d106de 0xb4096436f90f2 0x11ec22888b88c03 0x23460b382a09173))) (q (q (w 0x1e4238ac4050e29 0x1d242bb85750fde 0x2356134873291a7 0x1d7a46bc1770259) (w 0xd0c26648d591aa 0x1fb604287ec91b3 0x236e20284450825 0xffa467c085119d)) (q (w 0x1c7246ec3910686 0x8cc22a471d843a 0x237e39c81c688ab 0xfda470c4a30aed) (w 0xff2471c3430722 0xb1c21c48e5868e 0x239e28b84a7058f 0x23a628b849b0ae1)))) (q (q (q (w 0x23ae25083d10aed 0x752476c081038d 0x1572477c105043a 0x122c2818533049e) (w 0x1d46299875091e3 0xff22fec8030bf9 0xbc1bb480381da 0xaec21048f386e6)) (q (w 0x15c4452857491eb 0x22fe28188be914b 0x23de27684f711e5 0x71a04ac3cf0129) (w 0xcec1fc43cf836e 0x23ee1e683f691f3 0x23f610584590a59 0x23f2448c47d1121))) (q (q (w 0x5e426448fd8a1e 0x24061c2852c91ff 0x1d32481c4070841 0x140c2d7474d878e) (w 0xf2429c83a08b5f 0x1474165843e920b 0x24262c38190920f 0x23ca485c16f0921)) (q (w 0x95c2d7490d869e 0xcdc265490f8a66 0x224e2c888929223 0x11da489c0f7083d) (w 0xf041f444778262 0x245e16b8372922b 0x1f1248cc34f06ed 0xd0c17d491b8a66))))) (q (q (q (q (w 0x247e091814e923b 0x156a490c5210401 0x140c299847d0b22 0x249609181fc9247) (w 0x1c4a22ac58708a9 0x141c0ed48d191a2 0xf4443b49278372 0x146c13f820090ef)) (q (w 0x24ae10c81d89253 0x249e10c8105124d 0x24b6235803d029d 0x165c17f83390f1d) (w 0xddc16988a88f1f 0x75a454c51d06ea 0x1c6a497c1050376 0x147c0fc471b832e))) (q (q (w 0x24ce00d82bc9263 0xe9c3c180d90f0d 0x24d628b84388f0f 0x10fa3bcc51f0ef1) (w 0x24de24d843f8a2e 0x1eba087c01d021d 0x15fc2934939880e 0x38c06f86369277)) (q (w 0x166c07487fc8c6f 0x18a61d286288ffb 0x24f622d820f0a5d 0x1d361d5834f0e99) (w 0x13dc27885930f95 0xcd419d83048f97 0x113422d86ca927f 0xca63a483288d97)))) (q (q (q (w 0x156c0b7822302b9 0x3c0a449418abe 0xd3c45940198032 0x119449c48b38a32) (w 0x5860b085509273 0x6260c4832b095d 0x18ac11b81610389 0x9b445841618db6)) (q (w 0x28e15580a2846f 0x53a2e1c0990b85 0x52a4a1c103001e 0x1c404e494582f2) (w 0x35c14449478242 0x1f5e09387d69293 0x17b24a5c40710d5 0x145c3d6494d8212))) (q (q (w 0x3f40a5494f8936 0x254e18782ba92a3 0x25562bd84f706f9 0x136a3c5c3a50f15) (w 0x8ec49744db88ae 0x185a4abc21d0a0e 0x23043f485e70daa 0x1fa625089108c2f)) (q (w 0x14a2460c0ff02a5 0x14aa488c57f08ba 0x14b24acc581070e 0x25761c2895b840e) (w 0x186a4afc1bf03f1 0x163c29545b38b66 0x128c3ff4387870e 0x1f5e28f87d692c3)))))) (q (q (q (q (q (w 0x1c1a4b1c73906b9 0x7415d4707880e 0x25961288736803b 0x252499c30d1265) (w 0x165447840958722 0x253e2c8894e91e3 0x207a4b2c59f12c9 0x111c437481f8432)) (q (w 0x2406286890090df 0x170a448c5031121 0x164448745c38a42 0x24be283892e921f) (w 0x652383c4650e0d 0x1464442419588a6 0x259e2238854910b 0xe1a49ec58d1279))) (q (q (w 0x85c30f43878a1a 0x17ee27185fa8c3f 0x223a445c51b1115 0x1464453488f8a2e) (w 0x4462718110914f 0x185a3e3c50d0f8d 0x166443c46178b32 0x25a6228893a90f3)) (q (w 0x16f2021c07f0085 0x141444a45bd8472 0x21ee28c887a912b 0x21b2469c51b11a5) (w 0x16641b7486d8a2e 0xa61f8802886df 0x69a1f8c2130c81 0xe143e341a78892)))) (q (q (q (w 0x16f610785bc8893 0x224a3e3c50f0b71 0x16043b748938a32 0xdbe282836e8edf) (w 0x25ae22784590d89 0x1922462c03f1189 0x164c3b247678ece 0x23962cb88e492db)) (q (w 0x8bc1ae87390399 0x1ce62ad855d0746 0x724b7c30f0ac1 0xd0c1ca401d861a) (w 0x213a1fec3fb07fa 0x146c280484f8a36 0x9542b049718a66 0xec41824973890a))) (q (q (w 0xdaa4bbc3ab12eb 0xdf2288c5110582 0x1ac24bcc519069e 0x208e41186c708ae) (w 0x25ee286850f0d1d 0xdf2463c8c711b5 0x1ed24bec519079a 0x7224bfc21b0246)) (q (w 0x6e449541c98dae 0xb401883749257 0x8c01383749303 0x147416587c0804f) (w 0x213e2c9884e9307 0x1a524c2c45b0a5d 0x7f24c3c693088e 0x42df4989884a))))) (q (q (q (q (w 0xcf426140fb81f6 0xebc18245bf8906 0x6f4004498b876e 0x1f3a4c6c1d70fc6) (w 0x92c32147cf8f92 0x80c10382a1131f 0x190438885e89323 0xc9c18245e9850a)) (q (w 0x223437589938732 0x141442386f10626 0x265644088790496 0x80c325838512cd) (w 0x4c44ca81110a32 0x21e44a785e90ca2 0x446327824b0b2a 0x173c25383990609))) (q (q (w 0xc4c2ca85170dd6 0x92c28288470de2 0x1bac4c985ce8bd3 0x211c37883130b2a) (w 0x149a4c9c24b0a0a 0x194c22589958b16 0x16bc08849978ca2 0x44612585330b2a)) (q (w 0xc141d589970c99 0x194a4cbc3850626 0x26444804999932a 0x5744ab81b09323) (w 0x264414e81670bf6 0x194c225824b01de 0xa7610189008363 0x266432681b10546)))) (q (q (q (w 0x112c1c285090496 0x16544cb84ad0ca6 0x14241258505108e 0x1464325851b0c8a) (w 0x19444c981110de2 0x162c2fb41b18bd2 0xc141e8864d095b 0x112c0d885770732)) (q (w 0x264c32885190c96 0x1bc418985950bd2 0x194c1258505108e 0x114425641b18222) (w 0x23c432781110ca6 0x17ea256c1b10daa 0x204c3b24509853a 0x12b432685090756))) (q (q (w 0x211c37883130b2a 0x194c228824b0a0a 0x1b54478864f0222 0xe6443245098362) (w 0x192a2f4c5190eca 0xc4c2ca85e90a12 0x92c28288470de2 0x263417986488a13)) (q (w 0x1e449986330706 0x92c28281d50c1e 0x12b4326829d0746 0xc8c18f8651088a) (w 0xc4c2998305094e 0x5ac08886530de2 0x193c1258505108e 0x23428486d511e2))))))) (q (q (q (q (q (q (w 0x9cc31f826f0c8a 0x12b4326429d8362 0xa76378829d0756 0xdfc30789950c99) (w 0x75c27f81bd0dce 0x1144322850f0a66 0x15b42b7829d0c96 0x1414423816b0a12)) (q (w 0x194c13782730496 0x1b54478864f0222 0xe3429343838362 0x194c1d5864d0b16) (w 0xcc0518766895b 0x162c09d84110c9a 0x185425985c10dae 0x4640d387a70c36))) (q (q (w 0xcac3288067080a 0xc142538323063e 0x1c4410e8293095a 0x143c22883830406) (w 0x142424a829d0c96 0x23c40b381710c9e 0x6c413786d50c8a 0xc4c23c81110ca6)) (q (w 0x141412586f1108e 0x13442954033850a 0xdda033c38d0f0e 0x28e1a885210122) (w 0x256a088c30d12dd 0x2584375413b8a1e 0x6c627c8752834f 0x7140e3800b01f5)))) (q (q (q (w 0x3ee085841e8017 0x71e0ab815b04b5 0x1df214ec2190ebd 0xe0e0fb8817023a) (w 0x23b2256c7490af5 0x15fc35345098462 0xe3c354456d8b1a 0x147c49245e9870a)) (q (w 0x183e230843a8bf7 0x7ea319c5810bed 0x15ca300c1f90c02 0x43c20d46e78a2e) (w 0x145c375410f883a 0x1d4e01a86408dd7 0x7e23c3c1b903f1 0x23cc48b47a789d6))) (q (q (w 0x21962cb84c29027 0xa32476c03105ad 0x1c3c3ca45dd8bba 0x3e40e2470f8a92) (w 0xbb4173841e924b 0x213e1e9884e85db 0xe4a4adc5930b9d 0xe4e17b82f50686)) (q (w 0xeb44b0c3b30609 0x26462cd82a292df 0x26424c9c6f10d31 0x85c076899184de) (w 0x197c34986bd0492 0x19542c98750932f 0x1d46321864d0c7a 0x19524ccc7490ae5))))) (q (q (q (q (w 0x1332019c6430066 0x191a4cdc47d08da 0x4a421e499d8066 0x9a4136815c933f) (w 0x24d24d1c1fb1343 0x2696230849b080e 0x1ba24d3c2111201 0x10dc32146e98a06)) (q (w 0x26a604586470c8a 0x26ae48080350c99 0x1ba632a87ff0dd1 0xe1a4d6c3df0609) (w 0x16044ce49af87e2 0x269c4d789b18bee 0x9bc42049a79356 0x1a4c35088418a36))) (q (q (w 0x26ce24d86e69357 0x145c203849b0c1d 0x146c13785748c1f 0x15dc24d8650936b) (w 0x19341fe8652936f 0x145c254896c87fb 0x26ee230841a9373 0x26ea4dec4a70609)) (q (w 0x4c44d349bb880e 0x19542c08526934f 0x19124dfc3850a1a 0x3a431f49c1842e) (w 0x75432149c38c9a 0xe561ca83f6938b 0xff6329859707f9 0x14cc2bc851b1111)))) (q (q (q (w 0x193432a86450b26 0x269c32045798c86 0x271e25185e69113 0xa9c151823b0e35) (w 0x19344e182730b36 0x272638886470c7e 0x272e44489a7137e 0x3f412384e51065)) (q (w 0x27360dc88d3136a 0x1254161811b085d 0x11cc17e84cb0b4e 0x1ec32482af0686) (w 0xd341ae879506b6 0x1aa217c889070a 0xbf42d3807b013e 0xdac20882c3055e))) (q (q (w 0x17ac2f886d90a8a 0x1504021842f0bea 0x10141a684d90a86 0x14341c2808d0a4e) (w 0xd7403f842e8087 0x132a035c385069a 0x10ac1a18473092a 0x138428881e30c92)) (q (w 0x1ac2f586d90c26 0xd3420289010086 0x23444483850a1a 0x1ae29c83048087) (w 0x126c3c785710f72 0x10c328851708d2 0x3b4077863d0c6a 0x102c0d6861701aa)))))) (q (q (q (q (q (w 0x166c4e686450caa 0x24ec32940439112 0x191c32a864d0086 0x269c1c2850d0e22) (w 0x924076871c8087 0x27e10e89cc80ff 0x10a0f1c469126d 0xf0c1e283c1077e)) (q (w 0x14ec38d40439396 0x166c4da82a70587 0x193437f86451386 0xbf644489a71062) (w 0xbf41c2813b0c85 0xbf64df8043077e 0x18f430a86f91001 0x194408b87cf0856))) (q (q (w 0x25fc3da87ef0e36 0x15dc27c853b092a 0x191428d826f136a 0x190c09d859b0dfe) (w 0x22244d386550c9a 0xd3428683850c8e 0x10c32382fd0782 0x271c1504043877e)) (q (w 0xaa412386d485fb 0x179c3fb436b854e 0xdae1b581970342 0x41423785071191) (w 0x91c279888c8787 0x41428388ef03b6 0xf16329821d0c9e 0xf14205c57f0ca9)))) (q (q (q (w 0x179c25187e4878b 0x3c012898d0082 0x6b4077814b02a6 0xdac082850708de) (w 0x87432786530c9a 0xf161e2857d0816 0x17da205c11d0bcd 0x10c1df89bf078a)) (q (w 0x68436a43c59112 0x1072208c2a30552 0x13d40b4842b8902 0x26d4150888d09ca) (w 0x6b4237851b04de 0x15fc4ae86530c8a 0x143432a864f0c86 0x2404101857d1112))) (q (q (w 0x11bc080842a885f 0xf1421785f68857 0x2a021c043077e 0x120420f400b82c2) (w 0x191a0b0c46f0202 0x1d2440340438086 0x14fc01943c58a36 0x138609d8644885f)) (q (w 0x14cc4da8385085e 0x10e1df80430b2a 0x144636a871b054d 0x1654208824f047e) (w 0xa8c134871a8a83 0x10c32345438552 0x14142f1892a8087 0x13cc0dd881c8a8b))))) (q (q (q (q (w 0x7e406489468b4f 0xe0c0ae81bf045a 0x8cc2a845f18a36 0x1e3e26c81c48e3b) (w 0x240a464c2191111 0x160c32a490388ca 0x257602185f7128f 0x15324c6c5830a4d)) (q (w 0x25d44a0478f8f1e 0x25b42e784a9094e 0x26fe2c985330a2e 0x19144e1c2091201) (w 0x107a4e5c043138f 0xc124e6c46f08fa 0x16342fb49cf8912 0xefc4e5888b0ca6))) (q (q (w 0x10524aec95d0086 0x2043214415880a 0x163c2fb49cb8c7a 0x274e107890093a3) (w 0x10e4ae80430c86 0x149a4aec2090c89 0x10c286838507ca 0x275609081f887cb)) (q (w 0xa7407e87490012 0x6e412b877b0efe 0xdaa3bdc5050a36 0x1dfe10e859b01da) (w 0x3b4323895d0b71 0x275c49d83fc93af 0xe1428683650c9a 0x18f402183a3077e)))) (q (q (q (w 0xea432a43fd8caa 0x191a1fec04307fa 0xe8c1fe86f1138e 0x240a1fec3e50086) (w 0xdaa481c507020a 0xf94326493b8b36 0x26461248990938f 0x94c3cf87491161)) (q (w 0x27a3cfc51b0372 0xff444486470b36 0x1c8a04fc3bf138e 0x1c8e13e87490482) (w 0xe14286898d013d 0x27c0f08578813f 0xe8c1df83e507fa 0x144204fc6430086))) (q (q (w 0x166c208823d049a 0x572126c21b047b 0x9321f2c199034a 0x1914323824d81da) (w 0x27c4e983fd8c7a 0x191a208c889138e 0x144632286551082 0xefc20883a913a6)) (q (w 0x1a2a021c09f0086 0x10463398659047a 0x10a2bcc1a10f21 0x10e1c2809f0276) (w 0x27e28381050539 0x9d613d827502b9 0x1a2a13dc08b0891 0x19fa14ec8c9043a))))))))) (q (q (q (q (q (q (q (q (w 0x149a14ec29d0dfa 0xe1428689b10b1e 0x1a2c3bd865a8ce7 0x6842f846fd8de2) (w 0x65e13782a1032e 0x93c4e5827b0705 0x14cc2ca819704a2 0xd94322865504de)) (q (w 0x18cc37f86550a82 0x70c44489a70c8e 0x1654128819684f7 0x195431e85330536) (w 0x22241b286450c8e 0x19cc13d83a7074a 0x27444d386ff0086 0xe1409d89b084a3))) (q (q (w 0x1a02128c2511386 0x9ee353868b0a8a 0xc8414dc3230ae1 0x1d241c145f185b6) (w 0x13340be876a8707 0x120c19e85bf0aba 0xf644d6417d8a0a 0xf9425184c88c67)) (q (w 0x157418482430ed6 0x141429984830ab6 0x1a2c07684108abb 0x1932208c0b70d22) (w 0x94444480b707fa 0x1dee07689908ce7 0x1a1e34389970d41 0x1ed2340c24d0d01)))) (q (q (q (w 0x9bc0d682a10816 0x6e432d86630817 0x85400085d68cc7 0x272c322866300f6) (w 0x222414e89a70ce6 0x342fb857d1202 0x1b4c2fc86f906b6 0x11241c2834d0a1a)) (q (w 0x6b444d40018086 0x36342869f0e46 0x48c0a085f10725 0x24ac0ea81f909ca) (w 0x6e403f879f0e46 0x1ee239851b016e 0x1a04493807f0f0a 0x1e42088653001a))) (q (q (w 0x102c329407f8556 0x272c32281b90c8e 0xd94000802100fe 0x222414e8251134e) (w 0xd6c2fb857d0892 0x143436985f90df2 0x61c2834d0086 0x93434287470d85)) (q (w 0x15fc4ce40218822 0x1a12000c5f70002 0x26a4000407f8d02 0x1e7c3e984168003) (w 0x50605b857d04f6 0x1dec2bf800d0d81 0x249c34381410042 0x2dc2be807906b2))))) (q (q (q (q (w 0xb0c150400d8822 0x9bc1248543032e 0x1c8c4ea807a8043 0xe4a03dc1b90a36) (w 0x20c00487d1006e 0x1a943e6847300f6 0x1e7c2b6809f03fe 0xd7c15580210d3e)) (q (w 0xd940dc86fd001a 0x15f41d18385069a 0xa74208851b016e 0x104403f89a71112) (w 0x36444829d134e 0x196433f83a91325 0xa82010c3a30d16 0xdac2f381970af2))) (q (q (w 0x6e413787b5023a 0x14142f1855e80f7 0x196c1d486a70a66 0x8432183a300f6) (w 0x17e436c86f9001a 0xd942fb86d30afa 0x222414e83850a1a 0x94402180011352)) (q (w 0x75407b84128003 0x128c32885e7080a 0x133426584790936 0x1e5432484730686) (w 0x1e415583c30c9e 0xea43de81ad06b6 0x1b5c2bf863d0ca6 0x17e42fb80ed0df2)))) (q (q (q (w 0x1c442cd88c31276 0x190c4ce86471392 0xd3444480010c9a 0x94402189a7070a) (w 0x1e42a286548003 0x2224480844912ba 0x194c4408382801b 0x22c480895d0caa)) (q (w 0x15f42c1858d001a 0x10c00088890bee 0x86467863c801b 0x195432985e30ddd) (w 0x160c2c6890112ba 0x341d185f70afa 0x1912006c6430002 0x270c00686431192))) (q (q (w 0x63439740018002 0x1ee128864c801b 0x52203fc24f0541 0x27424481150046) (w 0xe0c0e081b108ea 0x93c14c811d0fe2 0x150418281970ffe 0xf4c1e883c90a66)) (q (w 0x112428886550746 0x191437c80811002 0x15f42fc864707fa 0x24042fb86d30406) (w 0xe14286834d06ca 0xc6208ac8890386 0xb041828649056a 0xfcc1e883c907da)))))) (q (q (q (q (q (w 0x24328816f02da 0x48c15082a7136a 0x68427c81c10242 0x9bc1c1872903ee) (w 0x80c32386450b36 0x10c08a808b1202 0x506000807b1112 0xe0c32a81a100fd)) (q (w 0xff4322826f1002 0x149c101857d0c8e 0xd9c2fc86f91202 0xd3408a808b0282) (w 0x402183850a1a 0xe1409d888900f6 0x11ac49b40438002 0x274c021407b8246))) (q (q (w 0x69426240018002 0x17ea021c4690936 0x13f43d7407f8372 0x50623585fb022b) (w 0x65e3b581790291 0x45c091886f0ca1 0x5063a081408363 0x1b9210ac89d0549)) (q (w 0x93640083a90472 0x7e40a481650e91 0xbca13dc51b04a3 0x179a14cc33b056a) (w 0x74c0cb4237846e 0x74e0dc8236832f 0x54a11bc49f0875 0xda214ec4730332)))) (q (q (q (w 0x234160c3c101be 0x6b417e85768587 0x129426442fd8b32 0xd7e3b585590332) (w 0x10721b4c59d117d 0x5721b5c47d08de 0x17b40ae43938916 0x5dc3b5892f0f76)) (q (w 0xf0e082814f02a6 0x108420e801b12a5 0xfb6312835a87a7 0x9121f9c25303b9) (w 0x41c15d43fd830e 0x104644c880c8817 0x25b21afc33906bd 0x1f9220bc4a70a2e))) (q (q (w 0x107a23ac4a30332 0xeea245c47f0566 0x144618984a58732 0xb521f6c2ad07d9) (w 0x6242bd4541894e 0x18ac005418981a6 0x138c27784208017 0x15162f087a08a87)) (q (w 0x247a2bcc7d10011 0xcf426645d788ca 0x8f6076823c8bc7 0x247a2f6c5fd0da5) (w 0xa043d645f188d6 0x1c622fbc5170952 0xdaa2fcc3b5048a 0x17f6281836909ea))))) (q (q (q (q (w 0xce4312c3410609 0xda440785350cc7 0x12144d082a08ce7 0x250233fc21b035a) (w 0x173c4df89b90756 0x1cec1ae46818a66 0x23c436a40f981f2 0x15cc19385ce8d0f)) (q (w 0xaf417a46d38a66 0x1bf624286d48dcb 0x1c664a784850e91 0x126c4a786fd0989) (w 0x43421046fd8a9e 0x273c389472f856e 0x12a437487ff0732 0x1b542e786eb0da6))) (q (q (w 0x1144327850311e2 0x194428b86fd0ca6 0x173e00084430a7e 0xacc18283370999) (w 0x1ba620d8535113a 0x1bf633c84590d79 0x16bc44884f50dd1 0x1baa374c47d0a06)) (q (w 0x12a421d46eb8952 0x1d0622c864e8e77 0x1d1e320845d0ca5 0x173a288c5110e25) (w 0x180c1f345cf8b2a 0x194c374864e87cf 0x1b3c00084430c92 0x14fc000844b088e)))) (q (q (q (w 0x1c6c39246e98b9e 0x1904329864f0ffe 0x113c22186e9047e 0x173c00084470896) (w 0x14fc000844b0d9e 0x1134000423f8b9e 0x1baa11fc5cf047e 0x173e3ff824f0daa)) (q (w 0x1b12374c3431335 0x2272363c6c70896 0x81c1e746eb9122 0x8fe11f8646879f) (w 0x1cea021c4850085 0x1c9628b815d0f32 0xe8239dc51f1311 0x1dee27484e50152))) (q (q (w 0xca2163c49d058d 0x96612282590946 0x43e08781630839 0x23320b1c2790c45) (w 0x12bc3d6462388c2 0x1e7e2ed82868f0b 0x20521c9c5370725 0xe4c2b045378616)) (q (w 0x1e121c9c2450abe 0x88c12d47858da6 0x14de29b855a8f43 0x1f5a1c9c3b50725) (w 0xe7c1aa47af8952 0x6fc3bc822d00ea 0xe7e1c8898280eb 0x1fa3ddc3d512f1))))))) (q (q (q (q (q (q (w 0x11b4245407f8432 0x1f362c988768917 0x1cba1b5c50306d5 0x1674374472f8a0e) (w 0x1f4e28f887e8dd3 0x1f1a163c467058d 0xf7444947c78412 0x20362bf88b88fe3)) (q (w 0x12b2147c28f11a9 0x8740e944ad8a36 0x203e10e893a83a7 0x11d22aec5910ab9) (w 0x164412c44758b2e 0xe4e281839284b3 0xbf240ac50b12d1 0x6e42d342fd843a))) (q (q (w 0x21de4e486408b4f 0x19fa391c2190e45 0x7440cb467f8b3e 0x74628a85ec832f) (w 0xb0a1afc59d06bd 0x85c14742c38a2a 0x14562868958851f 0x2052106c20d08a9)) (q (w 0x1cb431e4455871e 0x22522f6c3a3074e 0x16b430a427984f2 0x1f344bb89228b5b) (w 0x13b427c82008e5b 0x23410281d089db 0x1daa0e8c1b704ce 0xd0408884c3093e)))) (q (q (q (w 0x188c20d810d0576 0x16742828461080e 0x9e44a7411188fa 0x9e62c885330bee) (w 0xbca24fc83d0e25 0xe0432645f79266 0x110445d84ac902b 0x49c25484630402)) (q (w 0x101c03a815d0f5e 0x183a41ec7490a36 0xe642bb487f82fe 0x5f426283bb02f2) (w 0x243c45f847d08da 0x14cc2d7876b0946 0x20432c417d8b22 0x1e1411182828777))) (q (q (w 0x17cc33b41c7838e 0x19ec223867c8cef 0x113c35f467d92d6 0x113c32847858cf2) (w 0x1902448c6411113 0x1dac41e47418e82 0x6e428285330f5e 0x19ea41ec407129a)) (q (w 0x224e2f9867708ae 0x19ee22b845f0cf5 0xd0c3b584a30985 0x14cc2c8817d0b5e) (w 0x26bc11f489588fa 0x1bf43e680be9133 0x23a428b85bf1132 0x110c29985910936))))) (q (q (q (q (w 0x433d86770cfa 0x110c08788188cef 0x101c23e85030002 0x1aaa087c5910cee) (w 0xe1c33c817d08be 0x411f83f1021e 0xe1c3c2417d8cee 0x8fc1f8800102fa)) (q (w 0x13bc27e81fa82fb 0xec425083048cf3 0x248c261867b8756 0x11f422188c50686) (w 0x2254088467d8b3a 0x4221867d021e 0x2087c17d0cee 0x1d22087c10f0e8e))) (q (q (w 0x10e2c8894f0086 0x4461f287890e49 0x12d20bec50d0a55 0x18cc33544b58086) (w 0xefc34885bf03a2 0x126c47480430d56 0x1a1435e84570a66 0x163c2be80010886)) (q (w 0x8fc08784b50e96 0x120c26141d1870a 0x145c3e680bf0682 0x744299849b11d2) (w 0x8fc25a874b0afa 0x74608780010886 0x425ac4470ca1 0x7460e885bf8c9e)))) (q (q (q (w 0x206a319c387047d 0x188c2c8860f027e 0x43c0e8847d0a06 0x8fc10783868cef) (w 0x1cb233ec6430c9a 0x1ce407b836b09de 0x167423e85030a66 0xd3449183b51396)) (q (w 0x83c33e81d1021e 0x19ca342c385047e 0x130c0cc83930cf6 0x113434183430dd2) (w 0x19f42ce86850d12 0x110c0e8847d0cee 0x43c11f82850002 0xc9c1ce830483a3))) (q (q (w 0x1644445855d0652 0x10c20489711102 0x18fa021c5050372 0x19142c782c304f2) (w 0x8fc1a6864d0bda 0x164429981d1070a 0x10e08781d10086 0x10c13cc4b50c9d)) (q (w 0x1b43f940438002 0x95c3b5801b010e 0x95e10c809f124e 0x95c4ae86330c99) (w 0xdac4e6823f09de 0x43c02181d1020a 0x1dac41a815c8087 0x111c35742578a0a)))))) (q (q (q (q (q (w 0x113436242c388ae 0x1b82161c2c30d5a 0x43c29988e90aba 0x9e4021859d03a2) (w 0xd7c18243298002 0xeac1d884f50b5e 0xca408285fd06d6 0x43c0e880430b3a)) (q (w 0x74641486c68087 0xca627a84e70abd 0xd7e00080430e7d 0x24c427e81bf0e49) (w 0x190a1b5c1230e92 0x112c3294393841e 0xe4c3a5439d8ca2 0x163c360455d847e))) (q (q (w 0x112c32845ed8b1a 0x18ce02186528bfb 0x163431945fd8bfa 0x25722aec23f0aba) (w 0x4c15d82e71272 0x1d5c3a582030786 0x110c11f84071206 0xd7c2ae81050002)) (q (w 0x25140fc410f821e 0x15542ac8257023a 0x6e4082841f0a86 0xd7e04f82550432) (w 0x43e000810f0bf9 0xf0e358844b0d5d 0x10c11f8755021d 0x43e31581c88087)))) (q (q (q (w 0x43a0e4c12702b9 0x5e40ae410f88b2 0x9d407f891e82f3 0x24c047800903e2) (w 0x15560538304847f 0xf822acc2590e6d 0xc121f0c2ff0602 0x16da2aec307063e)) (q (w 0x140c31145b79342 0x188e19082d48bfb 0x18ce27884ff03f1 0x19ce0d6821d0541) (w 0x19de10e80fd03ad 0x69e12786d5034d 0x19ee34582310cb1 0xa0e0ab81590505))) (q (q (w 0xa0629982811281 0xf0a33ec3c911d1 0x1d5432343c38d96 0x1ab619a83f68d0b) (w 0x95a20bc3d1082d 0x1e343a4425792e6 0x1b0606f89148d63 0x24c20cfc19f02b9)) (q (w 0x116c34646c78252 0xc1c20d46978d2e 0x111c35043078616 0x115c34d46cb8d46) (w 0x113434146e98d42 0xa043e546838d12 0x8c44a442818b26 0xcdc19e83048463))))) (q (q (q (q (w 0x1a2613487aa866f 0x48c10c851f0f0d 0x114c156860a8dfb 0xf341c883728c17) (w 0x10e43c4815c8e4b 0x13d429c853b0fa6 0x166424d854f0dce 0x4544bf46e784de)) (q (w 0x1f1427b8724822b 0x11cc46047398a42 0x113c2944747807a 0x1e162d188028eaf) (w 0xd723c3c4e906e5 0xc409547618ec2 0x20023c4c43b0872 0x229a3d5c08111be))) (q (q (w 0x2f405747cb8b26 0x20060648071044a 0x150c401c10d0011 0xdd417282eb1232) (w 0xd0c29b864b012a 0x32405583f70086 0x3a407280ad04b6 0x157c2ad816f07f6)) (q (w 0x57204ac5350756 0xdd428e88ed0316 0x12e432583031232 0x32c04a83490982) (w 0xc0c05680c9019a 0xfec07380430602 0x156c2af816f07ee 0xe8204ac5350756)))) (q (q (q (w 0xeac29a80950502 0x3241bb864a812b 0x25427184e90742 0xeac1fd85350086) (w 0x2ae021864a812b 0x229a056c2070c89 0xd0c18180ab073e 0xb5a064c3ab07ee)) (q (w 0x20040578375000e 0x23cc16b40cb844a 0x157c2718812819b 0x1f4c0ae40cb8196) (w 0xdcc479809b05ae 0x138c24284bd1232 0x2f4194855f0ac2 0xc0c1a7874d0152))) (q (q (w 0x29c04a83f707f6 0x3c405583ab0a6a 0xd1c064809507f6 0x1922053c3ab07ee) (w 0x43c2f040bd871e 0xb7c23c87530c82 0x26c15f85610cfe 0xdcc47980711002)) (q (w 0xab4065851d1232 0x190c1a7874d08ae 0xc0c324864b0c9e 0x10c04a83f7065e) (w 0x272c1b480c9017a 0x29c07685350e4e 0x123a053c3ab07f6 0x157c2b081590a06)))))))) (q (q (q (q (q (q (q (w 0x24640388801015e 0xd3c3a680cb0a3a 0x29c1a480eb0156 0x14d418083030192) (w 0x2541d583fb07ee 0x256018820080e3 0x29e242824f0ac1 0x26d2057c4e30f4d)) (q (w 0xf2c35640c98792 0x10c48d864a8197 0x28c451800881cb 0xe4419a82c5112e) (w 0x72422040e78796 0x13ec220410f880e 0xdca0e4c51d06e6 0x14644b6422589f6))) (q (q (w 0xa061e3807084b7 0x1c9216fc4e30f0d 0xb4449a42e58a32 0x24400442eb894e) (w 0x15da1a3c0990653 0xd262cb89a50c46 0x25c490814303f5 0x256a0a1c52104ea)) (q (w 0x5321b4c519079a 0xdde08384210026 0xe864d280310c1d 0xeae27984ff06e5) (w 0x1a721fdc0430d1d 0x1b404e448f8002 0xf3436f82e4813b 0x130623e85fc897b)))) (q (q (q (w 0x108a12dc3cd04b5 0x16442d744898912 0xecc47c45358a66 0xc9419589548a6f) (w 0x14b2192c0d30a32 0xb5c1be432b889e 0x157e45b835c86fb 0xcc41d2860b07cd)) (q (w 0x16be074873c87cf 0xf9a2f0c0971251 0x1ccc15443e78716 0x74c04f42a38546) (w 0x20e4420809a8bfb 0x19fe22e80008c47 0xcc6198860b0a89 0x23ca1e5c3cb11e5))) (q (q (w 0x44449a4545878e 0x11a427a85390a76 0x4462cb88e90936 0x88c0ab827104bd) (w 0x182e2c9807084bf 0xc7618e8341017d 0xfb626b84d507d9 0x1ed226ac50f0a55)) (q (w 0x6e410b8437005a 0x154437689088d5b 0x136426f879a8ddb 0x24920e5c5b10396) (w 0x16c631586db0eee 0x1c9631586db0f1d 0x268a393c2390f55 0xc9c1ba47338efa))))) (q (q (q (q (w 0x168c339473d8646 0x130420589ba8eef 0xf1c48c440b8a06 0x136426f824c878f) (w 0x1366125890a849b 0x178a26fc59710bd 0x11bc26645e3890e 0x161c376477d88fe)) (q (w 0x1bb60c3815c8b0f 0x1bb2067c0cf07fd 0x88c26684cb02de 0xe941a686fa8ddb) (w 0x1e1e3e482a48df7 0x18421f6c3ed0e1d 0x1ffc3754611867a 0x133c3b646eb833a))) (q (q (w 0x11fc4dd470f8bb6 0x22cc48682d68f1f 0x26941d082d48f37 0x1eae2cc88e88f4f) (w 0xee22b1c6df0ac5 0xc6c2b147d38606 0x1d742af431b863e 0x158e2cf86ea8abf)) (q (w 0x1a1e28c86870da5 0x2132369c3cd0f95 0x1bae25083db0a32 0x22323e5c5990999) (w 0x2440fe47ff8a32 0x2292400c5210382 0x166443448138a72 0x25040c387649033)))) (q (q (q (w 0x5e23b2c5330aea 0x1b6c2a5481b8456 0xc4415d454b8dae 0x12ec20f4017802e) (w 0x11bc007801b02a6 0xc460818219124e 0x132c2b8853b07c9 0x20a62c084d48a77)) (q (w 0x5e6111816502f1 0xdcc3f383510135 0x21f241ac519079a 0x802426c4e709c6) (w 0x48c212843f1176 0x267a434c51f08d2 0x1d243ec51f059e 0x61c10048998e92))) (q (q (w 0x226e28f81270fae 0x147c10082231131 0x56428381b9080e 0x2266039835109ee) (w 0x6e411181ef03b1 0x12441638304914f 0x108420e830f0576 0x1d40ef8243039e)) (q (w 0x1428384070a3e 0x1cc1a884f702b2 0x229c44c407386a6 0x1ce283806f00e6) (w 0x6e403987910a01 0x56c283851f080e 0x239c035407382b2 0x77403783d30a02)))))) (q (q (q (q (q (w 0x108420e830f02de 0x147c093815d0212 0x1cc28381b9080e 0x8042b4850080eb) (w 0x141c0dc806d00de 0x147c20380750876 0x10740b781dc80eb 0x5720adc5070212)) (q (w 0x1cc03a815b0f5e 0x89a039c1b9080e 0xc0c0ee815d06aa 0x107416a83d30902) (w 0x141c001810d0e5e 0x1244121815c80eb 0xf4c15c815b03ba 0x1cbc03a8421083a))) (q (q (w 0x1f5c0948009021a 0x101c28f843b0872 0x1d603985070372 0x434421887d0575) (w 0xc042488769083a 0x147c3c8850106aa 0x1cc28381b9080e 0x73e03a849b107a)) (q (w 0x6c1e9887d0011 0x101c084815b0842 0x56e03985070372 0x1cbc16a41cf839e) (w 0x226c3b9802f0012 0x101c0e781270956 0x1d603a80730372 0x267a0e7c5071195)))) (q (q (q (w 0x1242113c51f05a6 0x10741828243093a 0x6c42182b903ba 0x90e28384070012) (w 0x17bc12188030841 0x10e4093815b02ba 0x141c0dc851f087a 0x101c03a822700e6)) (q (w 0x8dc2a984908487 0xd3c0ae8501024e 0xae40ee83050bde 0x434210841d07a6) (w 0x6e428f815b0012 0x101c11380730a0e 0x1d412182d10596 0x1d6246874880e7))) (q (q (w 0x49e03984610ca5 0x12220adc34f0f01 0x141c08683050572 0x241a88970844f) (w 0x101c28f815b044e 0xb4416985070372 0x15b41248832844f 0x170409e852f01ee)) (q (w 0x1d9c0c982e10bca 0x2f432486410666 0x20043f68578827b 0x21400f41938372) (w 0x141c09e8634803f 0xafc23284630886 0x1cc21a81930406 0x4241f9413d8a3e))))) (q (q (q (q (w 0x24404189210e92 0x62a041c5070372 0x21d405a805f00c2 0x94c12083130e92) (w 0x21400f81dd0846 0x20c004810d0572 0x101c28f813d0092 0x10d421885070372)) (q (w 0x7e18082d300e6 0x2f4024c56d0a5d 0x147c0fc8203042e 0x10d423184430372) (w 0x17e093822700e6 0xae4211406180ea 0x12203ac507021a 0x20040f888a906fe))) (q (q (w 0x241a885010ad6 0x101c28f806100ea 0x10d422185070372 0x49c11382d300e6) (w 0x12c0b9404980be 0x15e42f38109091a 0x9b44d0828f1002 0x12e28381b9042e)) (q (w 0x137403a816f0f7d 0x80c40085790c12 0x7c02f804b0092 0x141c0dc84070a3e) (w 0x89c0938073086a 0xd3c29c8500803f 0x6e4203851f060a 0x7e00f82d10a0e)))) (q (q (q (w 0x110c024c0010c95 0x7e00f80730097 0x179c02fc7ef021d 0x85c42587a30476) (w 0x7c28381b90a3e 0x179c084883280c3 0x191a03ac5071342 0x2024352408387e2)) (q (w 0x1fbc03a40b58ada 0x11040dc82170d8e 0x7c203851f0252 0x1aec2c6869c821f) (w 0xda425489408253 0x1a7c20b825b12ee 0x14cc2be858d0b16 0xf344bb8764827b))) (q (q (w 0x4f435285ed082e 0x16da094c1290afa 0x434084800900da 0x85c42b8863021e) (w 0x141c28f80430252 0x1d2086c07308c2 0x85c28f81df0fe6 0x179c123805e80eb)) (q (w 0x1b400484dd0476 0x85c030810f00ea 0x7c28381b90a3e 0x118408680b4803f) (w 0x261202fc01f00e6 0x11941f8805f071e 0x192202fc12700e6 0x17e02f807308c6))))))) (q (q (q (q (q (q (w 0x1860dc87a3102d 0x191a039c0bd0a5d 0x1a9a00fc01f00be 0x17e0e285df0f66) (w 0x1d631d80db0cd5 0x130205ac38f0a5d 0x7623e89bb003a 0x182a06dc0eb11c9)) (q (w 0x91c33b40eb8792 0x32629c80c8821b 0x1512065c3910195 0x11b4308410f869e) (w 0x4f61ed831a8253 0xf9a0c5c50b0655 0x11444ca41938b0a 0x7c628d86e683bf))) (q (q (w 0xcc2113c3df0649 0x5e437642438716 0xa3e236889484a7 0x102a169c5830e89) (w 0xe0437d42d588fa 0xc6e289852c85c3 0x1d5a192c3a10691 0x71c12e432b8a16)) (q (w 0x18c0bd805a838f 0xac439f406380d2 0xbec3e882b305b6 0x1a628d84430e62) (w 0xacc39f807b04f1 0x213439f407b85ce 0xdac481806d0f46 0xbc416d81410246)))) (q (q (q (w 0xdc01e800900f6 0xf24182833b00d2 0x6e43a982030886 0x41b2895d0726) (w 0x122c1ce406987a2 0xdaa03dc01f020a 0x1cfc13c84df034a 0xfbc1e4830500f6)) (q (w 0x80c000844300d2 0x25741c983d10ea6 0x1944093864e80d3 0x1924226845b08ae) (w 0xe4c4ae806900f7 0x1ec4ae40698002 0x12043ac407b8726 0x1d4c101859711a6))) (q (q (w 0x110c00f839d0686 0x49e4ae83930372 0x49c39f811104f1 0x1d4c000806900f6) (w 0x168c3f2864880d3 0x60c328839d089a 0x1c6c12385e70f32 0x1c6c4a8407b92ae)) (q (w 0x48c37e82691342 0x44418e84de824f 0x504283873e8283 0x21c09781bd021a) (w 0x1f8c0ea814b004a 0xa4414a80fd0e2e 0x1dfc40786d504e2 0x110c034864704de))))) (q (q (q (q (w 0x963a982030002 0x4142ba85310f2d 0x1cfc20385170a0e 0x11241df82fd073a) (w 0x4360008443070a 0x23bc38d807b0295 0x80c221810512ae 0x153c0a0407b8ea6)) (q (w 0x1e403d82790e7e 0x18f404683a9021a 0xf8c4ce88770c8a 0x940e18525006a) (w 0x166c3a984430efe 0x1ee00080690c8e 0x74a046c34309bd 0x4360e887770a36))) (q (q (w 0x49c086851b0bf9 0x110c323802500f6 0x1a43a982030002 0xf0c275842a804b) (w 0xe0c3948679022a 0xc1404582bf0566 0xefc193882706ce 0x193c2b98575083e)) (q (w 0x153423c840f0a62 0x1b6431780f70aa2 0x8e42f586070396 0x9bc28d87bd0752) (w 0x2b406489cb0c7a 0x1954321859b047a 0xe141a680430a1a 0x422180250a4a)))) (q (q (q (w 0x1a432387530406 0x1a342268694804b 0x194c2bf852a80d3 0xe14021850d0caa) (w 0x10c32a407b804a 0x4563958644821b 0x49e1c2802502f9 0x244a0a0c57f0ca5)) (q (w 0xd6438e872508f2 0x5ee11986db0556 0x122c08888e7017d 0x4221807b080e) (w 0x137c09f860e817f 0x1ec1a18443017e 0x2a434440bf8002 0x1e3a054c53d0f92))) (q (q (w 0x239c182417d8566 0x72e20380010886 0x131c21d81770f11 0x11fc0be84e30936) (w 0xd0c00084430396 0x2fe05f840700f6 0xc1423f849b10c9 0x110c05f851f058e)) (q (w 0x101c03d83430002 0x165c29c867c817f 0x72e126872682fb 0x2fe03d817d017d) (w 0x190a0e9c3ad0f09 0x12040e5815d12ae 0x11d40d684cd08f2 0x194431e844f0c82)))))) (q (q (q (q (q (w 0x165c1a1844303a6 0x14342dc41cb8792 0x72c3238385004a 0xe14012807b017e) (w 0x10c32a8001069a 0x74e3a4895e8397 0x1ea0eac2d30c8d 0x1fa4182423d8b2e)) (q (w 0x1ec00084430252 0x191a0e5c23d0396 0x1ec08681ad0b06 0xe1428681cb0a56) (w 0x44448641004a 0x137a05fc5bf017e 0x160c32381cb8a9e 0x110c02181270caa))) (q (q (w 0x2fc03d83430002 0x1e440bb843a80f7 0x1e3205fc51709ea 0x110c24d817d0cc6) (w 0x7cc2ba41278b2e 0x5340a9812f06f6 0xc1400985390792 0xce41a082bb0006)) (q (w 0x12040b08101099a 0x49c46282c3034a 0x49e2cb844302ae 0x1df40d685b90d45) (w 0x5de36683050682 0x224a0f9c8c50586 0x8f624d8869064a 0x1df40d685b90d35)))) (q (q (q (w 0x113435983050682 0x231416181f3049b 0x1d241e883c9047a 0x10c2868365078a) (w 0x49c2cb8025070a 0x9320f9c00100f6 0xe1402180010a1a 0xb0c0bb807b004a)) (q (w 0x10c000850d118a 0x5de03d8025070a 0x153c29585830dd1 0x126c3d3882b0b92) (w 0xd941e883c902ee 0x110c1c280430a1a 0x1ec0938597004a 0x21fc3c841778002))) (q (q (w 0x44447485771126 0xcb2088c5970936 0x4fc47a423d8672 0x4fe26184cb08fe) (w 0x41432189cb0de9 0x241421083ad01ee 0x4fc1a083050576 0x15c427184ef047a)) (q (w 0xc018802b0456 0x5fc097815d0f22 0x15dc13286df022e 0x20432b402b8b2e) (w 0x174430386e306ba 0xeb402f85c50b9a 0xe141a680430746 0x1952018c1b7004a))))) (q (q (q (q (w 0x4fe082868303aa 0xaec29c85710a86 0x143419c8341060a 0x231422183850086) (w 0x15dc36a81110586 0x1ec09381770b2e 0x1c0a0eac0030002 0x16f432b423d92c6)) (q (w 0x7a4371880b0cd2 0x17c2e285d103d3 0xaec09f842080bf 0x14ec23f84e309de) (w 0x143400181d50986 0x231422183850086 0x15dc36a81110586 0x1ec09381770b2e))) (q (q (w 0x6bc02b413f8002 0xce419684cb030a 0x10c286805e80af 0x17e0db8385069a) (w 0x2402f80310aa9 0x3dc08281070d06 0x1a416188c5004a 0x17e000807b060a)) (q (w 0xd6c2fa85d503d1 0x1a0c1d183ad036e 0x5e440d81dd120a 0xf4c15582bb06ee) (w 0x13bc02f84f30842 0xc1429c857109c6 0x4fc16c881100ae 0x99436a81630056)))) (q (q (w 0x14341b285770dbe 0x110c1c2834d0086 0xb0c4628597004a 0x49c0bb811100d2) (w 0xae000807b03e6 0x15e32e844d0cc1 0x177c2de82630ce1 0x2041c2834d0086)) (q (w 0x4fc39386a6827f 0xd34021800100ae 0x30209fc1b7070a 0x13ec1e98421002e) (w 0x8ac1d6877b120a 0x178446 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,852055),(5,4649879619236714348402269370888813026585231366),(6,96721113022613998176501792),(11,38552257106701917688721953518645444765),(12,6789194545579406041221),(14,76473561187227784720392392),(15,127008962437301),(16,99515802632220),(18,15100207161),(19,999917878961578119),(20,37056632180424777868648959363538632844),(21,132507124899927),(24,37389020336248937420484303067472633892),(25,12953026612),(26,15099961385),(31,126457259827241),(33,2072663),(36,1753192),(37,1908950),(38,105014636109975),(43,1035937875927834652),(44,113260906021007),(47,22838527975284209603003016574730746089343501918270),(48,9002839870919159234708),(49,515045321926098099812703469702),(51,38689205319387588099039261),(52,1035937877672665142),(53,16846012620),(56,9445872500154973249752),(57,109959753564216),(58,8264852992934283845665),(59,7748447747163028619411),(61,15101141079),(63,1040432131384615062),(65,12886278201),(70,8892375605650247983280),(74,74356280566225577106915463),(78,963857191810539654),(79,1031427681043259561),(80,23576857594774246954082331),(81,999917878961954963),(82,1139531116677685405),(83,9445872508950931841197),(84,8080543201829485658269),(85,2072790),(86,12214280245),(87,1103486374659940518),(90,70375724097592),(94,1638489),(95,9261337509272361509036),(100,1153045214363394231),(101,9445746396616157946057),(102,4990042282019735149658621567631559),(103,633893310382795284248010154135),(109,8892344075504718160017),(114,139103321989303),(115,8560302678328783478967),(117,139103322202328),(124,2048751177535440772569903575408660),(125,8707908163811694452869),(134,1015895),(135,9076811514592278274183),(136,72846304040975436961120361),(138,100064148783157),(147,1085491218677604457),(148,9445818459157327061168),(157,57180510674997),(158,1153040266292764879),(159,4665449442889867564856694433833013),(160,16107184253),(161,64986515114355347831464095),(170,596759340850327303037004316812),(173,76473634987712128990503090),(176,1085493417432424617),(177,12819202207),(187,132506252468311),(188,12819341489),(189,69290715366332015293577935356363710485),(190,132506655138011),(196,5071211539956281692137301686345878),(197,56630754869289),(200,792320314938127971692275114016),(201,4612194980717128302665),(202,111225787599526599590420497),(203,626455393059973521956687487112),(205,106115355779217),(207,1085469776657350801),(211,1139545961829769405),(216,13208693008427788386405),(227,42540285932160545419857494783592480924),(228,71939609662750368669941926),(229,8892375605650248040641),(231,8892375604550803300525),(232,131956832239721),(233,9076640358562769764518),(239,531486885215477848),(241,1085494517078237350),(242,11437260579666835849238),(246,819740900598718518),(248,1085495069048840375),(249,132506252140631),(251,855785096552431766),(255,6936804533563372576901),(262,4612194980714980483113),(266,77380144655278989490208928),(274,9076820523440800456902),(275,7933032301282316247190),(280,792320313167227027618051383325),(283,74357830281905344559308966),(286,27808540847418853470535700),(287,574474000741979680196294533256),(288,103915996954781),(289,4612194980717128130630),(290,139100905914525),(296,4989940759450500810372508963602568),(297,9445818460806795747517),(299,9445872508950931742894),(300,1139543209560957085),(301,139104194666711),(303,1135012122142826652),(304,1135011022027219100),(314,105015642783903),(316,15436906601),(317,467996952189886081485147242632),(320,9445872500154771898583),(321,864796144030818462),(327,1139543212245459125),(332,68010047270111171421732997),(333,9445859000900963131591),(334,72845197051657589062140040),(337,77378373745327715944538272),(352,21270041497080061025804663766386991126),(353,126459139653737),(361,563014830513463349),(362,76473450461726244999856297),(367,1103503968993730758),(368,38690238350587407718678548),(369,9445602261634590703761),(370,1013428127752855750),(373,1044962122311327951),(374,8707894637619850805385),(387,9003056068993060839629),(392,72846599206873573071593605),(397,468430992001400887),(404,968374535333134468),(405,70375656849449),(411,132505782591689),(415,7969916788280344584325),(419,118209782145156),(431,76473118411307575621886121),(432,7707625167042290613445144036737044),(436,139103322169534),(437,8560329682882506621097),(439,9335160519309470924981),(442,999917878962077846),(446,4990042282019698233650276585357446),(451,53332152950840),(458,77379554490089514397728968),(462,16108011625),(463,1040455223679312073),(464,132506655170695),(469,999917878962077875),(477,819740897712709653),(482,1153054010657661100),(483,9076811514592278274198),(485,74357239914028594649227399),(487,1387141674270367764),(489,73753035317191153793925269),(491,1153060607257723039),(496,1008928926440464542),(498,132503634845865),(502,2596457946922069666610438055018569),(509,139102583701558),(510,1139542110183596189),(518,106692426510479379246284856),(520,9445840983753674293407),(522,13134550211474074664996),(523,139103724904655),(527,1062977070777794724),(530,1071984270166614182),(532,108203214782563847118823494),(533,9003096601389706879145),(535,16980123700),(539,106115154485398),(543,1071984270166769830),(554,563012082741321801),(571,1049465172316979241),(581,1085493418036633764),(583,117660629925952),(591,9445872513900344877244),(594,1008928926910218396),(598,1126030763625996460),(601,21270041536699583187071434083579330598),(602,15435898981),(606,9445804946160092782790),(608,1139543212379906212),(618,70374650216503),(620,8855504620655411175605),(621,70376663851081),(622,9002857885867424759941),(623,8892375605650248040624),(624,100062538170421),(630,1130507972356915350),(644,11363487114170745634845),(648,633901773675225362940823044252),(650,68725987008568),(666,139104396026044),(667,68010268680581851062206621),(672,8818584116408255832198),(673,1112516666678870180),(677,1032480683002407281767987314748),(679,132506654875825),(684,9445872508949925126301),(686,131406270963909),(687,38690238382111505665982484),(688,1153060608667254972),(689,1139543212245393585),(699,140753462083774),(707,2535581007549728922207048773738528),(723,77380587507742246755000478),(724,316950432383517566854758834196),(725,3547421),(726,1616842849667022868),(727,77379554463065167451660447),(728,8458081755155462143760583826513961),(729,2941237),(730,1013428127148458119),(733,3514653),(735,15436906583),(736,3547433),(737,7932928714643804070023),(739,2287643992258964013076),(740,633901471333153050184327233708),(741,73752887558569537844977832),(743,139103724642493),(744,3383607),(745,7932928714643804045462),(746,3547447),(747,69823915520293541906776200),(748,21270041417842830534735921893637144608),(750,21269615559050744104914387937681342496),(752,968374537145335967),(753,77380144830927622167199917),(755,106115557138606),(756,14362935385),(759,74357940935341591244529842),(760,69822882502625414171885704),(761,125357748199465),(763,564567459035597412695129890952),(764,1139544861244244125),(765,8523224525002509721750),(767,72846230253995843654844549),(768,609136019573626447386241253544),(770,2596309380213084979247301951488020),(774,3449189),(775,132506655170726),(777,3383655),(779,1085473625417883808),(780,1715922041469288516),(783,9445818439364641202336),(784,8523251547150365376687),(785,76472749413374055232454790),(786,1085491219885859022),(788,126035239624311246749728828),(789,3416373),(793,950363987329343654),(795,711647912471830561),(819,1004420926617862174),(825,77380144655278989490167977),(826,8523260544995784310824),(829,7084369465202650300469),(831,7584014377),(832,77380587615857228470034654),(833,1035937877538447412),(834,16107700353),(835,9445872502353526644929),(836,9224241334949502181530),(843,1080973873946370102),(854,106115154485383),(856,77380144857964063808282807),(864,871548476862218111512295776287),(869,1035953271506542656),(871,141295566585920),(872,15034138713),(873,9335133491666540486862),(874,12953575596),(875,3416421),(877,3416445),(878,2596457946921811371658809914654752),(879,140753462083795),(880,15101321420),(882,574473094674898860917516206212),(885,139104395911375),(887,1139543211641372853),(888,139102986444981),(889,2596457951152867128736492856688676),(891,968375087236792479),(892,3416405),(894,1040435979809628329),(895,101709120978984),(896,828760198037815326),(898,21270041497080665636292930020198367264),(899,8523427204579471057065),(900,74357498236005668642955430),(901,8338387735762541396008),(902,828760198642581558),(903,11843386224801299005500),(904,101716972797992),(905,1153060609204256956),(906,107599010140684363347304516),(908,1139543212782575799),(911,1153060608666992819),(912,968384434159108228),(913,7047480494406002516116),(917,70374650208309),(918,1139545961830064353),(921,74356059178275094559817878),(922,9445872508950931939516),(923,9445872508949925167261),(924,8302003217603390611639),(925,71939646596753318401589398),(926,1076479072627450006),(927,16107995241),(928,15302197353),(929,8781695141206178586793),(930,576525629395574837),(931,72845197051658139086430341),(932,12819292332),(933,8590647352),(934,1139534415481462938),(935,77380587521269540660576461),(936,68176163799068),(937,15100870713),(938,16107184193),(941,3121509),(942,103065649051637140989607996),(943,9002857885867559002276),(944,841892317396766172696730312724),(945,86867928686625),(946,9445872511701321760988),(949,139100905971886),(950,15385161086953734242364),(951,309516445471746788331390205984),(952,2596457951153051740310012026126368),(954,93696104730989123407880230),(956,75566866777478066511241399),(957,9039904516195933970589),(958,77380144817418472820965545),(961,12544222867670365020189),(963,77378373754329416970010781),(965,12544348973408136650772),(966,9445818464106941382829),(968,16845750444),(969,2596457951153457447068148703887392),(970,12544240884268300648521),(973,609136020754375712235035672776),(974,7932969250889076744342),(975,125733007899172368481189936),(976,7084410015749225414812),(977,9002839869819446468756),(978,70124486732194071404781701),(980,1108016364915245215),(981,1126032413497737409),(982,1153060609338491070),(984,1108016365116547231),(986,869295895434641574),(987,75566940623001156840734867),(988,9445818464106941358256),(989,120410953269398),(992,9076811514592278274246),(993,972895730301067411),(994,1126023616330735799),(995,68725382848567),(996,106115557081245),(997,8892393620597372362928),(998,1139545961830031567),(999,77379554359465331444269213),(1001,1135030266232430796),(1002,5192920848324896149784143588851868),(1004,77380144799408473029337248),(1005,77379554476576516559077533),(1006,1022418282630906004),(1007,12953575478),(1008,9445859000898815402159),(1009,846777897163235461),(1010,77380144857962415681773744),(1011,1013428677844189334),(1012,9445818460806728720560),(1013,9261364533069014925476),(1015,9076874545743393079471),(1016,1139543211305771167),(1017,9076626847213997645974),(1018,76473819184913246393303190),(1019,9445602263833815384224),(1020,1013428677844287638),(1021,10470203527),(1022,1013428126611865759),(1023,1085489570416959660),(1024,968375087236694163),(1026,1153056760510529715),(1027,9445840983753674440876),(1030,13023964328121550471256),(1033,77380329334410901586665678),(1034,15033114711),(1035,828762948696899734),(1036,1085494518689046718),(1038,633901773749003314991627419806),(1039,9334876759545986842757),(1040,1080989267109158966),(1041,131956697792617),(1042,1026930678417924150),(1044,563003285641297975),(1046,1085494519158726825),(1047,1153060607727689918),(1048,106115690315806),(1050,68010047315145517354434694),(1051,591805161919245383289701458056),(1052,139102650900639),(1053,108202698242201285109932073),(1055,972895731106570441),(1056,139103120662711),(1058,1126030763626258622),(1059,1139544861982597308),(1060,9445872498505235833004),(1062,1103514415360712870),(1063,139103321907359),(1064,1139543211775811774),(1065,1085489568940482741),(1066,57181517578296),(1068,1153060607257665695),(1069,77379185420047264759857182),(1070,1135029716073283614),(1071,9445818460808339390640),(1072,13134568226422474448964),(1075,9445602263833815474352),(1077,1085494518957662409),(1078,76171551048213166906933438),(1079,1612349146651205670),(1080,8892371097102147199144),(1081,468427693466591288),(1084,1139543209829458101),(1085,619041958920279965994392551591),(1088,139104395632813),(1089,4219251282054889266484086431613062),(1090,8892371097102147199126),(1091,1108016365452378302),(1092,15435898921),(1093,1139543211775549621),(1094,1108018014384038060),(1095,1085494517548261569),(1096,15436415081),(1099,8191327264457543311495),(1102,132504104681649),(1103,981902929958609095),(1104,70125667467949770584162437),(1105,8560262142083443769477),(1106,77380476935390587122335950),(1109,968375087236817055),(1110,9445859000902238060719),(1111,4706088535477877643381044008779910),(1113,120411020517574),(1114,70375724343384),(1115,70375724220499),(1118,576525630402396233),(1120,70124486732196270763475077),(1122,126457260343401),(1123,2596457948433374524093461525135396),(1127,99516339626118),(1128,633901773675085733208218075309),(1129,9445732866023918813356),(1131,1035925232349929606),(1132,77380144848956865694474416),(1133,13134590746619634556964),(1134,77380144799411771564171424),(1136,1153054010657718447),(1137,77380144799411771899830473),(1139,1044962122311262409),(1140,1153058959735447774),(1141,1153054010859184318),(1145,9076798002144061571207),(1147,1130525566757953671),(1149,9445746396616225120464),(1150,55531243233321),(1151,77380144857966262831538351),(1154,1013430877135978650),(1155,8781695141207319584934),(1157,1135039063399170237),(1158,9076798003793396162695),(1160,563014832191111209),(1163,4990042282019735149658621567631494),(1164,9076798003793396162710),(1166,72846340934460285912645768),(1167,70126220762173494038659208),(1169,139104396026076),(1171,1031424932129874068),(1174,69822882502617717389164677),(1175,8449455565305607004329),(1176,8523251547150365376678),(1179,1085495069048881318),(1180,1040457421293019305),(1182,508955141303967797),(1183,123709689569481),(1185,70124486754712069675851909),(1187,16912490561),(1189,1085494519158989001),(1191,139104396042430),(1198,12214345785),(1200,1013431426824650909),(1202,1139543210634780829),(1203,56631627546680),(1204,563014832191479896),(1205,126459138875433),(1207,123709890871453),(1210,1139534415615705294),(1211,139103322218702),(1213,14362787959),(1214,1013428127752831126),(1216,999917878961823879),(1219,1035953270835454006),(1221,139103053660317),(1223,139101174472756),(1228,9445859000902036676780),(1230,8322023476),(1232,106115691372716),(1234,132506655170758),(1237,9335079444064575684662),(1241,1153058959735447742),(1242,1153058958460068023),(1243,1153054010657718374),(1246,131407143452876),(1248,106115288703030),(1250,846777896022474804),(1253,12080873493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076024,get4 s2076024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24bc38887c70ca9 0x10c00b813f0d06 0x23140128443070a 0x7cc03482c3007e) (w 0x5dc08884a1060a 0x57411181630daa 0x1ec093802b0946 0x22406040178002)) (q (w 0x4fc01880db00a2 0x41c02f8683000e 0x88c00b80f7020a 0x99436a81630456) (w 0x1a416188c5004a 0x128c3c8815d03e6 0x44401584a1060a 0x403d812702ee))) (q (q (w 0xd941cd8394802f 0x20402b402580f6 0x24141d183ad047a 0xaec20d84b9004a) (w 0x3dc08281070d06 0x23142218385069a 0xc140f980690586 0x138c088802b0942)) (q (w 0x5c40384f109de 0x403d8177024e 0xc45740258b2e 0x107415d80130976) (w 0x138c27780250a86 0x165c2218017100e 0x44416188c503e6 0x1ec000812702ee)))) (q (q (q (w 0xe5200bc02b0946 0x5c2cb834106ca 0x8f2012c07b02ee 0x3dc08286830102) (w 0xecc1868057083e 0x5c23f80250746 0x44446282c300d2 0xd3409381f302ee)) (q (w 0x1ec0008443070a 0x116c32440178ca6 0x5e000807b002e 0xc12012c38d0a55) (w 0x2441be402b8672 0x7e2018c521000e 0x1c22028c2171342 0x15e28e840708c6))) (q (q (w 0x23ca02fc38f0a59 0x1ae2034c519079a 0x10ac0ae40898086 0xb7a060c4fd037e) (w 0x81430240cd819a 0xf446040db836e 0x41e08381528223 0x228a09fc59910bd)) (q (w 0x6e42e94163927e 0x616287852882ef 0x231a0eac2c905f1 0x7640ed822f01ee) (w 0x93c46841d988f6 0x5c418b849283d3 0x7ce3f7860082e3 0x3320cfc1ab033d))))) (q (q (q (q (w 0xf445040cd89d2 0x8f618283370357 0x1db2126c2ff0fa5 0x1b04382860309ae) (w 0x302127c5890782 0x4c07d40c189d6 0x68c0b382ed0082 0xdac080814b0bae)) (q (w 0x48c49c8465005e 0x3ee2cd80c88027 0x68e0ae87910ef1 0x976285838f1179) (w 0x41a10ac59f0429 0x11fc2634107807a 0x9a61a0877c84c7 0x2272148c3031025))) (q (q (w 0x92c28285630b96 0x8e41e74295835a 0x179c32142b18102 0xb1e4a786b88577) (w 0x72e1a184670395 0xb2608783cb0609 0x73e2038461039d 0x17ea16cc59d0e9d)) (q (w 0x7c35040138026 0x135c3b842db8c86 0x180c37c82390f06 0xa42173c3a507d6) (w 0xe941ae42f187aa 0xc5e0bf812e85fb 0x96103850f0049 0xc7628c83d51231)))) (q (q (q (w 0x57436a87910459 0xc9610b8642845b 0x41c0d581110925 0x41e0d6847311b2) (w 0xd0c2d182030ea6 0x39410d81068223 0xf12083c3430b46 0xb2c45141ab879a)) (q (w 0xef4065432788ce 0x15dc27c81f28197 0x148413783cd0f8a 0xe4419381070b46) (w 0x258420041078686 0x168c07687db0fb2 0xbfc18180ca83e7 0x7342d984288197))) (q (q (w 0x193c11c850b1396 0x1954321863d0ca2 0xc54221815501ee 0x6a414b85e30252) (w 0xfdc18282bf092a 0x1ce42bb81ab11ba 0x32c13783cd0192 0xc9c083821703e6)) (q (w 0x168c07283910222 0x142c35c40c98686 0x6a42f140e58a1a 0x1ee03d864a820f) (w 0xe6420040c98192 0x324329411187fe 0x73623688d88193 0x227a0f9c61f0c85)))))) (q (q (q (q (q (w 0xe4404887c3078e 0x2642da42978a42 0x2441a887f8864f 0xc9e1c883270012) (w 0x190a196c0170d71 0xc9c03d433190a6 0x157a064c6490192 0x153c46b43278472)) (q (w 0xca2199c2a10ce6 0x124c03283e10076 0x132c264846d02e2 0x10dc06880f3068a) (w 0x85c2cc861710a6 0x8ec44e82470492 0x179c0c18181024a 0x3460dc82170f6a))) (q (q (w 0x166435683330f69 0x32432980d104de 0x190c0dc82170c92 0x92c14a886681a3) (w 0x190c10b80d10b3e 0x5a40a540d18ca6 0x114c1f6412582ca 0xd2c1b9416588f6)) (q (w 0x5920b4c2bf077e 0x90c0b48585074a 0x9b431041698326 0x60613781e882e3) (w 0x19541a6838105f9 0x157417c41838086 0x18d20c9c2f7087e 0xab42a54195832a)))) (q (q (q (w 0xe2c0b441e988f6 0x8c016819282d3 0x85e45983048327 0x96c09e80cf0e79) (w 0x332067c3cd0da6 0x33627282df0536 0x15c417f831f0fa9 0x75209ec291114a)) (q (w 0xa420eac305127e 0x92432142438a32 0x20fc1e688a48493 0x75a125c4e909ca) (w 0x1c52136c109048e 0x13743214291888a 0xa6e2338906852b 0xfda046c4670119))) (q (q (w 0xb34013893f0bee 0xd0416c42ad821e 0x23fc2b942cd860a 0xf7420842f78946) (w 0x7660ec864285f3 0x1e6a17ec2330b51 0x190a181c30307aa 0x13943f541bd837a)) (q (w 0x29e2cf80a6863f 0x1be037806d0ff1 0x190a07ec0fd0c85 0x76c32141d783ae) (w 0x8ee11d864283b7 0x190a123c2470c85 0x7fc32141dd83ba 0x216042864283ff))))) (q (q (q (q (w 0x190a19cc5050c85 0x874321433b8a0e 0x40e0818642843b 0x190a10cc2190c85) (w 0x6ec32141b98372 0x41608286428377 0x87a084c1090c85 0x70c089421f8386)) (q (w 0x95612a86428227 0x190a1a4c75f0c85 0x1f8c32142418482 0xd4e3d186428697) (w 0x190a1aac76b0c85 0x1f7432143598fe6 0x9860e1826086b7 0x190a1aec81f0c85))) (q (q (w 0x222c32143658f3a 0xdae440864286cf 0x190a1bbc7f10c85 0x1bc4321437b8dde) (w 0xdbe1b7864286fb 0x190a1c0c6170c85 0x22ac321438390f2 0xe4e46786428717)) (q (w 0x190a1cac9430c85 0x249c321407780ee 0xe6e3fa86428733 0x190a1e0c9c10c85) (w 0x70c4e543c38b4e 0x8601086428793 0x190a03fc07f0c85 0x27c3214197832e)))) (q (q (q (w 0xf2e3918642813f 0x190a0e3c1c3038d 0xa3c321435f86be 0x70e0e187a0851f) (w 0x190a1e7c6fd0c85 0x1364321425784ae 0xf7e356864287a3 0x190a188c3110c85)) (q (w 0x7c321406180c2 0x1460288642803f 0x190a0bbc1770c85 0x73c32143338666) (w 0xb8e1718642839f 0xa92136c26d0c85 0xea419342a58daa 0xf861d4855e864f))) (q (q (w 0x13d427d887b087d 0xf6c17584a70e86 0x1ee418243e785a2 0xfbe11a858687db) (w 0x1a1c38981c706a9 0x75417982bd0832 0xf3441a8003004e 0xcd417f80cf0502)) (q (w 0x92c2fc86d30646 0x61c2c985190722 0xfba013c36904b6 0x1fbc25740cf88f6) (w 0x24fc1cf8242830f 0x71e1e683ff11ba 0x11ac0e4804d0af5 0x13dc1ba88e7094e))))))) (q (q (q (q (q (q (w 0xb2c28e837309f6 0x15ec21988a283ab 0xdd44c0804d0012 0x14741b9835109ee) (w 0x1d6c1b042438596 0x1b404d42bd90c2 0xf1c44f83788647 0xb261c882c90136)) (q (w 0xe441a185a30b5d 0x24092834a866b 0x23c0498275047e 0x48c10c807f079e) (w 0x14e41ea8570811f 0xbbc1b940938a32 0x6f4164412585da 0x1d0a11fc4f309fe))) (q (q (w 0x60213ac2cb08d6 0x1be43b041818b2a 0x31c3ba42c98c56 0x9a2063c1b703d6) (w 0x11b420d41eb835a 0xa82134c2b308fe 0x17620cec599033a 0x5e426243618466)) (q (w 0x5ec31443738f5a 0x16241d282fd0466 0x14e4134830482f7 0xbc04a426989ea) (w 0x1204084841e812b 0xdd6277888685fb 0xd921bcc5991159 0x165c4754365868e)))) (q (q (q (w 0xfc649f83f687df 0x21602280850185 0xf341c8893f0485 0xbdc12240c3873e) (w 0x90e19e84830e6e 0x1582122c07903b9 0x164c12d836907fa 0x17bc4ba43b5876a)) (q (w 0x126c40e87650812 0xd9c1bb83390786 0xf3428c87cd04b6 0x164c07583f087e7) (w 0x1cd2075c391079a 0xec44de43f18762 0xec6075825b004e 0xd0c37582d90609))) (q (q (w 0xe441e682810762 0xa060f080ab0b42 0x7ac16a42d98c92 0x1684328864f0ca6) (w 0x116c22b844d0502 0x7ae16c845f0c82 0xb562d083cd1091 0x81c14080bd0a59)) (q (w 0x7ae21781eb0a1e 0x1eda103c5210f81 0x102407e80090736 0xd5404f8349052a) (w 0x6e42e185fb0672 0x28a140c52106b2 0x14042af837f0ad6 0x1954290840904f2))))) (q (q (q (q (w 0x1f0a16cc07906a2 0x157a176c2ed05de 0xbb432480bd089a 0x54c0ae81610902) (w 0x414237822302f2 0x8d41d482d9013e 0x194403080790042 0x6e40fd85c30bf6)) (q (w 0x19542c1852106b2 0x2574041820f0502 0x1932030c6470406 0xdfc1c680a3079a) (w 0x8411a83a90abe 0x160c4ae820f00f2 0xdfc18e80b285b3 0x271412085270e1a))) (q (q (w 0x1dc115815d01fa 0x18419d827905b2 0x1944285820906a2 0x6e40fd85c30bf6) (w 0x19542c1852106b2 0x2574041820f0502 0x1922030c6470406 0x5e40ae84db0e8e)) (q (w 0x247432642238446 0xdfc1cdc38d08e6 0xea426d855f0c92 0x1e400d8021046a) (w 0x9e411189c50696 0x160c328850b0c9e 0x5e43d242238206 0x88c04f839908de)))) (q (q (q (w 0x195403080090206 0x170c0fd83590502 0x6e404185fb0a42 0x191c4ae8203041e) (w 0x180c360870080c3 0x19341d2878b0df2 0x43400b83850b06 0x83c0dc82090406)) (q (w 0x25741cc807912ba 0x18432585bf041e 0x6e404182030bf6 0x186323895d041e) (w 0xe9404782c10c7d 0x160c326844304f2 0x5c1c28001069a 0x22c047c50d021a))) (q (q (w 0x20c4ae809f00c2 0x9e2111c647041e 0x2f2160c443123e 0xb042af837f0736) (w 0x19542c182350752 0x18f419c80790036 0x7fc14a834b138a 0x170c04880090206)) (q (w 0x80c04f82230c96 0x257410781b90106 0x4420ffc0610c8e 0x90411e80f10b2e) (w 0xa740738343035e 0x11cc01e864d02a6 0x7fc1bf80bd071a 0x170c0048103012e)))))) (q (q (q (q (q (w 0x257404881b90406 0x191c107808300c2 0xd6c45a870a81cf 0x22dc3ae80790f2a) (w 0x82410982030abe 0x160c1078103045e 0x47413e80ae8223 0x18f4010824103b6)) (q (w 0x192c2e181110752 0x40c4ae81b90406 0x48c4964111841e 0x193c22b82790c92) (w 0x7fc07381108447 0x80c04185c30012 0x192c048820f0372 0x39e030864712ba))) (q (q (w 0xd7408e81990031 0x88c073865506aa 0x170c04880090206 0x20c101808f0c96) (w 0x191c4ae820f0372 0x193c0ff80610116 0x2462e18328811f 0x39e0908023029d)) (q (w 0x54c27a84bf1331 0x5842108543083e 0x24188801b001e 0x414237806d01ce) (w 0x184047833b0732 0x83c041895d0406 0xf34256406d8c8e 0xc2c24a806301ea)))) (q (q (q (w 0x6cc0a184b305fe 0x11e4485816f031a 0x45c08e84f50806 0x108420f835f02a6) (w 0x6c00a800f072a 0x27c19d83930ca6 0x6e40098651020a 0xa0416c8654802b)) (q (w 0x1a1400a80870122 0x192c328850b0726 0x80c009839d0002 0x1b410781b90106) (w 0x7e200ac64712ba 0x4741a3801902f2 0xf8432a83550502 0x148400a8471017a))) (q (q (w 0x8bc1ce80010c96 0x20c101809f0026 0x1b4342895d0372 0x191c107802100f2) (w 0x4740cb81f88027 0xd1c14a800f06aa 0x14840dc83390502 0x2e40af80a0802b)) (q (w 0x125c24c80198176 0x9ec31f81b101ae 0xaf446d82af0dee 0x18c42d585f10ca2) (w 0x18b430686270c26 0x11ec11a83a90aa2 0x21e03780868037 0x35c0ba84970031))))) (q (q (q (q (w 0xafc31f842d0852 0x13a415782e50dee 0xa5420282bd11b6 0x3c2f8801b0ca2) (w 0x184c30680870206 0x189c316864d0b56 0x2f41c685230c62 0xea41f0855106fe)) (q (w 0x5432a847b046a 0x193c39f80010c96 0x80c01083930026 0x257410781b90106) (w 0x1b434286530c8e 0x7c39f401380f2 0xe40ca4015873a 0x5e40f481490c3a))) (q (q (w 0x271432a8649045e 0xd1c081835d125a 0x194c1e7807f0246 0xa4200cc3990c9e) (w 0x25a41ab862d0c1a 0x18f41d4801b0aa2 0xf4128811d0482 0x8bc23d84550c92)) (q (w 0x40c1ae89c50caa 0xe6432785210372 0xa5c2d2401b8a16 0xf2c059830105e2) (w 0x8ac22a86490e1a 0x7ec1a880770caa 0x6c04880090502 0xe6432780190ca2)))) (q (q (q (w 0x192c29085c30026 0x82404182030002 0x5434286530372 0x191c4ae820f00da) (w 0x6600f864e8027 0x35c29484cf0f25 0xfda00dc583046a 0x7540e4896f0aca)) (q (w 0x1f9c1e6893f03ea 0xe34165864d040e 0x192c297837f017a 0x11ec00d863d0002) (w 0x160c00982650c9e 0x9fc31f826f0c8e 0x15c061864c8037 0x14bc05e838d0e0e))) (q (q (w 0x6c2c180010c96 0x6e13786470026 0x4c010c50b0a51 0x190203bc6470b06) (w 0x1dc328407f813e 0x6e137801b00ef 0x1d12041c0210ca1 0x101c385850d070a)) (q (w 0x1cfc00a839d08b6 0x12c400d845d0896 0x9bc323858303c2 0xe9406f824e802b) (w 0x1ec325864d102a 0x190422f864910d6 0x101c4d2882d057e 0xe9420686c08037)))))))) (q (q (q (q (q (q (q (w 0xb2c32686d10c96 0xf940f18649011a 0x193c3a084570246 0x192a00dc5830036) (w 0xb2c3268087870e 0xf940f18649011a 0x193c3a084570246 0x6e119801a811f)) (q (w 0x1922048c01f011d 0x192c320886b08be 0x23c2868407105a 0x2200dc0910036) (w 0x170c0a9808f85da 0xdc0474091856e 0xadc04881ef029a 0x23c3a5864a811f))) (q (q (w 0x4040b084810c92 0x9e422680c107ca 0x110c00d86511122 0x9bc32385830026) (w 0x18fc3a4827704fa 0x6e00a865304fe 0x1de00d826f00ed 0x160c047c0130a51)) (q (w 0x24600d826f0c8e 0x159c182833d0f19 0x21c41f3804d0f76 0x119c13a829b0596) (w 0x1ca026c49b0e92 0x1434325804d0b06 0x9bc32380130122 0x1dc00d80150ca6)))) (q (q (q (w 0x6e1c682d2802b 0x13621d85410879 0x133c26886190a91 0x1a4400b868e80ef) (w 0x27e16582e48123 0x1902050c2c90bb5 0xc4c42340b382a6 0x30619c898f06fa)) (q (w 0xa82061c1050c81 0x39e36a815d0fc2 0x17442dd80c70171 0x190205cc5c50b9a) (w 0xc2426440c7829e 0xbac27a87aa81eb 0x130a081c30507b6 0xb2c11241058612))) (q (q (w 0x1ee2088c51710d6 0x15c2006c573001a 0x50e299851907ba 0x53e11982050511) (w 0xa920a9c1a902e5 0x5c325415f8b32 0x18f406b863e82c3 0x25c3b1864c81af)) (q (w 0x1d631b807482e7 0x127a0bac59d07e1 0x165c47d41958a66 0xd8c1178244832f) (w 0x6c61d286f90c52 0xbc20d9c4730c81 0x146418141c98a32 0x7a619d826c83c7))))) (q (q (q (q (w 0x71a0eac3db03a9 0x9c40ce41c78722 0x7be1388378833b 0x720fac2e10219) (w 0x6e4028401d8a06 0xc61a8803080a3 0xbe20d5c5970355 0x115c05a41fb8a32)) (q (w 0x33627180cc816b 0x612026c5170099 0x160401241ff8412 0x81e1c882ac804b) (w 0xdca102c20506c1 0x164c1f942238b22 0x6860d08640844b 0x19020d2c1a50c81))) (q (q (w 0x3f432040ff81fe 0x6b60d6864081fb 0x190211ac46f0c81 0x11c4320423d88ca) (w 0x93e2348640848b 0x1902128c46b0c81 0x874320421b8436 0x6be0d78640843b)) (q (w 0x19020ccc1990c81 0xdc32040398072 0x86610c8640806f 0x19020a3c1470c81) (w 0x4743204145828a 0x47e08f8640823b 0x1902091c1230c81 0xf432041018202)))) (q (q (q (w 0x4860908640807b 0x19020a5c14b0c81 0x54432041498292 0x5360a6864082a3) (w 0x4b2095c1310255 0x4c4089412d8262 0x88609882208227 0x1082098c131043d)) (q (w 0x10f210fc33b0186 0x20140fc426d8246 0x5fc09542758a36 0x9b628f826c82ff) (w 0x10e4220812b049d 0x4ae474849b09ea 0x57213dc21d0541 0x15620ccc1a50332))) (q (q (w 0x86c3da427d8b22 0x8d426642818246 0xd0423f81ad0b46 0x14e029812c8523) (w 0xa5e090809903ed 0x2ca06dc26701b5 0x9bc1b24267835e 0x1d60d78074853b)) (q (w 0x93c24d81230e75 0x74e28d81d2835f 0x5e60fc81790295 0xbd201cc03904cd) (w 0x69a133c2fb06da 0xccc0fc42a58a32 0x9bc19281b907be 0x1ccc016812c855b)))))) (q (q (q (q (q (w 0x6b444e81a903a6 0x74e13782a1033a 0x91c15d811d00a1 0xd5418482f680a3) (w 0x14cc24181950ab6 0x1dec3b242af8672 0xf541d780a5103a 0x128c04940a58a32)) (q (w 0x14641578355060a 0x8440c542b78dd6 0x14d41528646857b 0x78e1cb81e28583) (w 0xc1424182230ac1 0x146424d824f0126 0x134407c42c98dd6 0x2041d3852d09a6))) (q (q (w 0x3e61c6821108b2 0x1b544a789670cc1 0x197c089821102a6 0x80c0e9865885b3) (w 0x1984285852d0276 0x1324266849b0886 0x3044b282d9035a 0x120c2b083150612)) (q (w 0x74c05642d9871a 0xb8624d85190406 0x3320e9c21b03a5 0x336150856f072e) (w 0x54c03280f302bd 0x6cc0668145028e 0x6b426484cd0936 0x3e415e86c480cb)))) (q (q (q (w 0x1b544a7838d05b2 0xc54060811302a6 0xc5403284830ac2 0x25940ca85610612) (w 0x16c15282c10906 0x20e428c853303de 0x1942060c6eb0c8e 0x1a4a0a3c2110636)) (q (w 0xe340a3865901f2 0xba43dd414792d6 0x171c37f415f863a 0x22c07982a30792) (w 0x13c0a980f702be 0x51c0d984cd068a 0x6a424283af03c6 0x9941c1826b014e))) (q (q (w 0x20bc3d587ff136a 0xa94060830507aa 0x1bac29986471072 0xf4133404f8582) (w 0xc5403240c18366 0x259442385610612 0x14b2032c483054a 0xe3409d41478a1e)) (q (w 0xcdc15a80c082bf 0xc140af896b0586 0x30616086eb07aa 0x1ffc0a6c0ff0299) (w 0xb0c36581ad007a 0x5320f1c44312d6 0xf40d987ff035a 0xc5c0f1815e829b))))) (q (q (q (q (w 0x30616080c1105e 0x14cc0f7805b00c9 0x13a02dc6eb0a32 0x163c021864b0182) (w 0x1962032c57d0c9a 0x20e44b2805b01f2 0xb5c31187ba8183 0x3e40a6415f87aa)) (q (w 0x29c1d7815f0cb2 0x30418283d50ffe 0x1a2c34981ef025e 0x1bac28c853300ca) (w 0x192c02780050582 0x15f4326858f0086 0xf544da864680cb 0xcfc23b40c18a66))) (q (q (w 0x1334079802906e2 0xc5444e82150402 0x1c7c344812d0612 0x9bc02d80b10ac2) (w 0x20e40f782a51082 0xc14241827d0c8e 0x146429980650182 0x13c00282c10dd6)) (q (w 0x19342c780430c96 0x1ffc1e140058afa 0xabc18283d502b6 0x141bb833906d6) (w 0xb0437585190812 0x19342c780430c96 0x6641f640058afa 0x9f432d80f9049e)))) (q (q (q (w 0xabc4a7849b04ee 0x158412781048053 0x120c32d81c301f2 0xedc47e82c8809f) (w 0xa4141868b009e 0x253c37586a1071a 0xabc24d80930286 0x3d42b040298a32)) (q (w 0x120c01482a50a9e 0xa624d8093060a 0x192c16086eb000a 0x15f4326858f0086) (w 0xa63758028800b 0x13340d981450199 0x54c0d481130992 0x2c41848315045a))) (q (q (w 0x25940ca85610e3e 0xb041808483055e 0x146429981ef1072 0x12d409d404f854a) (w 0xb8442a405b86fe 0xa402d89870d2a 0x24c29989b5054a 0x24341bf882f0706)) (q (w 0x16e32783d50a32 0x1964b5813b1355 0x1bac027805b0609 0x140148003000e) (w 0x163c021864b0582 0x2072027c57d0c9a 0x56c41783c50452 0x155c0fd8305094a))))))) (q (q (q (q (q (q (w 0x1bac28c84850906 0x264030885480b7 0x1b2c1c6813b0d16 0x18616080290d46) (w 0xdec389898b00b5 0x13c0308339056e 0xb0400280290812 0x15f4021864b0dd6)) (q (w 0x1b52002c64d0b1e 0x1432a402981fa 0x1b92002c64d0b02 0x1eec3ff80230902) (w 0xc390830507aa 0xe25c84b7000e 0x1e137821b052d 0x19c442e82731031))) (q (q (w 0x128c08e8274809f 0x9ec01489c480b7 0x9840ce4061843a 0x93c08f82368163) (w 0x19342c586528183 0x142c02f4005800a 0x248c1618651041e 0x23a412d84a304ae)) (q (w 0x15f44bb88e30a66 0x192c00286eb079a 0x25dc47186490086 0x142be83cd0dd6) (w 0x17e3aa80430c96 0x1a1413781eb0c89 0x10c3258369000a 0x29c16a40cd800a)))) (q (q (q (w 0x33437589770c8e 0x1402f80430c96 0x12040d284cc80bf 0x17c4a340cd846a) (w 0x1a448b40f58c8e 0x2ea082c519079a 0x4e409b854700ba 0x128425e405d8826)) (q (w 0xecc1d68305113e 0x1e3405f40bb91c6 0x44e24d84df017f 0x47e0a0805f0ca9) (w 0x7a209bc1610009 0x3bc1714139843a 0x42c15c831e8277 0xdfc270410b891a))) (q (q (w 0x14642ba84f7020a 0x47c1f7857d079a 0x5060028161000a 0xa4419686e10ffd) (w 0x504161844d024e 0x192408f80f5000a 0x1b5409384e08283 0x3d405e811f0282)) (q (w 0x2f42704127800a 0xfbc03585748283 0x18f20a2c519079a 0x195444e82b10f9e) (w 0x3d402f80050afa 0x49c01f8140829b 0x238415d827a824f 0x5241a580408283))))) (q (q (q (q (w 0x1f3c4e287fb025e 0x9c407e82470276 0x6b4002857d0daa 0x49c07a821d023e) (w 0x47c2be81ad0282 0x141e680f5024e 0xfc0a386448083 0x2f40028041006a)) (q (w 0x1e1a020c00502c2 0x1ee4015412781da 0x5f412781ad027e 0xf340b0402b8936) (w 0x3d408f80411032 0xb44be413b800a 0x1b7c28b812b0882 0xf3447484f50936))) (q (q (w 0xd0424384c8805b 0xb601682d1060a 0x1b5413881a9026e 0x5f407a857d0276) (w 0x47c020849b000a 0x21bc1d485ac8083 0x1944327863d0792 0xfd408b83190556)) (q (w 0x125408281f90caa 0x13dc27c848702da 0xf343e281ab0aee 0x86c05e83410afa) (w 0xfbc18282910a36 0x10407d811f04de 0x58402f80f5000a 0x16c15082a7024e)))) (q (q (q (w 0x47c137857d0436 0x41607a80050082 0x25f208bc2bd0ca1 0x42c0048099012a) (w 0x6ac24387cb08ee 0x1f1401884f709f2 0xc141a0851b079a 0x58407d826f07de)) (q (w 0x1407a8041020a 0x6ac0b04031823e 0x3d402080310352 0x11da018c005023e) (w 0x128c3dc84c908fe 0x8ec02882bb113a 0x15f4018851b055a 0x9bc1f783050682))) (q (q (w 0x1407a804101f6 0xe242964031823e 0x117c1e6864b0a1a 0xc40158819006a) (w 0x15f402080c904de 0x47c25880f5000a 0xc602a80528057 0xac2be81c702c1)) (q (w 0x13e40c34041800a 0x86c3e285770596 0x14641e6826f0e72 0x4bc149814a80a7) (w 0x41c0b58003028a 0x23640e583cd0ffe 0x6b426584a30fd2 0x1ec02ac1b30686)))))) (q (q (q (q (q (w 0x15f408f84b10192 0x3d4020802b05ba 0x3243224095800a 0xb74002811f0962) (w 0x2e207dc0f50056 0x5341e482390232 0x3b431f863d0ca2 0x12c40648131006a)) (q (w 0x1954287802b05ba 0x35400280f501d2 0xe8c07d805f0082 0xe443ff819702b2) (w 0x2c40e58343079a 0xb7425880c90262 0x10407680950056 0x47c02f80f5000a))) (q (q (w 0x106002802b00f6 0x2c600280350315 0x13fc2ba829306a5 0x81c03488f709d2) (w 0x71c1c88519079a 0x14e418a830480d3 0x2e62bb857502aa 0x22c0eb84e90ff1)) (q (w 0xa4c0f381e5036a 0x14641e680b904ca 0xd5c02e408b848e 0x1b5c04580f7082a) (w 0x18542ea85c10b56 0x20d415f883b0c36 0x11b4327840500d2 0xe8c06a8335006a)))) (q (q (q (w 0x18f40198343032e 0x71c077863501da 0x194408c87ff0afa 0x1761c883cd0222) (w 0x26c149806f1389 0x5ac29c83c70aea 0x41c46c83bd0006 0x91c058805d0996)) (q (w 0x19443ff844f0352 0x32c1a18197066a 0x1914287805f0a32 0x4442be81c701da) (w 0x12c40648391079a 0x1401582dd023e 0x1ec07a8041012a 0x2ca001c02b000a))) (q (q (w 0x1932002c16702d6 0x3f41a4402b871a 0xf7413f81888083 0x142c328405d8a36) (w 0x48404c817680bf 0x95402040698432 0x149a020c3390432 0x4347408b8006)) (q (w 0x266009852e812b 0x14ba058c0030a5d 0xe2a05cc0030056 0xc29540e98432) (w 0x2ae055865481df 0x18fc1da82310c79 0xda4427848504ca 0x158207ac1ab0caa))))) (q (q (q (q (w 0x165c375848512ee 0x574115874c81f7 0x5d407d84a3060a 0x3ee1b4825b0dd6) (w 0x146434c872d0449 0x4141b38654820b 0x41e0d087f6820b 0x2060018081064d)) (q (w 0x1944324800304b9 0x1b0c41c866a8217 0x47e00188b48233 0xc090c50f0a4d) (w 0x191415281d2824f 0x4ae2cc85190caa 0x9bc0e9805b0f91 0xa1437f86450c7a))) (q (q (w 0x20604081318b32 0xaa209bc0030e55 0x166c0768249020e 0x2040954107843a) (w 0x90c18240818a32 0x14cc2c886eb014a 0x4ae285852a814b 0x1a2c34a813b841e)) (q (w 0x146405241418006 0xf5424283c4814b 0x1bac4c583050ac2 0x51613e82590b22) (w 0x19420a3c6450caa 0x198209dc0030276 0x52628486cd028a 0x4ee015813b0c8d)))) (q (q (q (w 0x820a6c6eb12ed 0x83c0018651073a 0x556001852882a7 0x46c0054159841e) (w 0x53c102807d0bb6 0x18fc13281b701b6 0x6ac0fd88070c8a 0x56413c8447019a)) (q (w 0x194432a850b0466 0xffc1d1814d01aa 0x54c1a1859711c6 0xf3428c8003041e) (w 0x191c085813b0722 0x195429a86b68017 0x1f61178233021a 0x39400186d10e89))) (q (q (w 0x191c00581610016 0xa5408e83548017 0x205c3a4834703f2 0x14640dc82190082) (w 0xf0c0ad40418672 0xabc204830507aa 0xce43758591051e 0x6c206dc51906ee)) (q (w 0x104013411b8556 0xc047411d8216 0x9040ee405f80be 0x42c06d811c811f) (w 0x165c05d413b8016 0xe400440bb879a 0x86405180f101fa 0xf3403480e90356))))))))) (q (q (q (q (q (q (q (q (w 0xbbc00284908073 0x91410f841d0566 0x17a034c33b0186 0x4ac32840e9873a) (w 0xac074800300da 0xc7419181dc80db 0x8fc1de8253021e 0x33424581fb100e)) (q (w 0xe4428c80c30676 0x165c47180bb0686 0x71c01c8279079a 0x2c1ce85970176) (w 0x42c1c8805f0886 0x1ada005c06d0276 0x4c0774039888e 0x82426a405f8056))) (q (q (w 0x2c072805e80db 0x224147803880bf 0x1ec02f40398086 0x47a005c10b0016) (w 0x194401586530896 0x17e122841a8087 0x17c0e881850c89 0xef418984f5061a)) (q (w 0x24fc07683f7027a 0xe440e481c70496 0x192c28c8027079a 0x2b4021859b002e) (w 0x9e005810b0006 0x1ee00188b50ca1 0x1944327850b03bd 0xb1402940898c9a)))) (q (q (q (w 0x42c021859b0e72 0xe7402480270016 0x142c2878694804f 0xac00185270087) (w 0x1fc04440ad873a 0x194c01580ad00a2 0x14628c800b004e 0x195432881d90c9d)) (q (w 0xc3404d805f00de 0xfdc3fc83a30626 0x13e447b8053060a 0x32c49f84f509ee) (w 0x1ff40e4813d0496 0x41c1e68391023a 0xc28c80510b36 0x9c10e810b0ca6))) (q (q (w 0xe7402440278016 0x49420f4027804e 0x1ffc08084810166 0x4a418283d5069e) (w 0x16640d981ad0fd2 0xc08a40518a32 0xdc09740538056 0x6cc0ce80b30296)) (q (w 0x9e4040405f835a 0x14610d81e100a2 0xefc19780cd1119 0x19342cc81f505ce) (w 0x41e4813104f2 0xc028864b0caa 0x69c08581e10056 0x146c0e9805b0f92))))) (q (q (q (q (w 0x166413782a701aa 0x14c10d8027035a 0x1540e340518016 0xb7402881610192) (w 0x9c2cc84b10216 0xa402f40518016 0x8742cc81ad04f6 0xa616e84b101a2)) (q (w 0xc141a283d901e5 0x17243dc84cb0fca 0xaec12f84a311c2 0x263c2cc87e90702) (w 0x87401482470492 0x9c02881b3035a 0x252005c10b0016 0x116c24740278d2e))) (q (q (w 0x194a014c69b0d4a 0x122028c649127a 0x2f402840499046 0x1cfc05840518c8e) (w 0x14c0918057041e 0x2c02886470056 0xac001874480a7 0x191c029864b0a1a)) (q (w 0xd440c9800880a7 0xb2c04f87e702c6 0x192c02ac391073e 0x5c005805104a2) (w 0x74491405180a6 0x48c26a8644803b 0x14400580030c1e 0x32029c20f0056)))) (q (q (q (w 0x50c18287b900ea 0x14cc37585910126 0x193c22b852e801b 0x83c01580030c92) (w 0x88c389405380a6 0x126c28b85910e32 0x183c395867480af 0x16e00580510006)) (q (w 0x16c35084570131 0xac00180530d36 0xeec0f680a080b7 0x1a44052800d0cf6) (w 0x145c001872b0d32 0xa6c091802b049e 0x2c028849b00b6 0x94326400d841e))) (q (q (w 0xa6c091800d0c8a 0x2c028805b0936 0x213402b400d8c8e 0x1d12012c24f0246) (w 0xc32a802512f6 0x192a012c02b0016 0x94326820f0a2a 0x191c006805100a6)) (q (w 0x44c1758624801b 0x165c1e688e909ea 0x340b0802582fa 0x360058051049e) (w 0x16542e7818101cd 0x13e40df86550a2e 0x86c0918281015e 0x34005864504de)))))) (q (q (q (q (q (w 0x194c0b4864e80a3 0x16e11e80538c92 0x68c0d080ff0295 0xe5c02d84250952) (w 0x2bc31984fd0012 0x48c14080071002 0x145c322826f0436 0x1934028800d0016)) (q (w 0x1c0158136800f 0xa0427e826c800f 0x944165864500a3 0x4dc005800d000e) (w 0xbc02640078056 0x48c13781f700a2 0x12c14084fd0436 0x12e006800b004e))) (q (q (w 0x68c01e81a102a1 0x109416784a90012 0x2bc31984fd0382 0x86c091828100a2) (w 0x12c128864504de 0x4dc003800d0016 0x24c08140078056 0x1912025c49b0b32)) (q (w 0x2c003824f03e2 0xc015872b001a 0xa0427c87c4800f 0x3400381610c8a) (w 0x94402a400d8016 0xc395800c809b 0x1c0b0804d017a 0x10432a40078016)))) (q (q (q (w 0x24c2006c0070c8a 0x6e410c8123002a 0x34003800b0c8a 0xaac03b852a801b) (w 0xcec20e842108f2 0x10600184070186 0xf4c0ae81bb03b5 0x73c061833b0182)) (q (w 0x22028c24f080e 0x3ba01ec037007a 0xac00680130a1e 0x10611e80408027) (w 0x14aa029c39700a5 0x143c02dc0030412 0x80c020405f8056 0x4c055405180a2))) (q (q (w 0x1adc268816480df 0x404586bb0d52 0xe94001801f1046 0x1d4036802680eb) (w 0x102013c0030052 0x252014c01f12ba 0xdc04e40419042 0x3f40bc80c7138a)) (q (w 0x7f4498874904fe 0x145c0dc82190246 0xa4020403784a2 0x16c32340298d16) (w 0x9c01b897b0052 0x1c005806f074a 0x9e32680130056 0xd4a014c8250129))))) (q (q (q (q (w 0x9fc01784e7013a 0x24c449b843b0e92 0x6e410c8123035e 0x1c28b80510052) (w 0xe94005824f0936 0xa401b86448053 0x4c01580070016 0x191c02f806f004e)) (q (w 0x6e414040138c9a 0x1c0198012804f 0xc3c1e889c48053 0xcec20e842107a6) (w 0x874203823d0186 0x145c0148053005f 0xde00580070026 0x1a4473830f042d))) (q (q (w 0x30c19d841d0842 0x1061658251080e 0x191428789690c9d 0x194c014853f0082) (w 0x9c10e802b006e 0xa600580070026 0x126c12787b90095 0x193201bc1ad0b32)) (q (w 0x2c00980370052 0x4c01780488053 0xbe014800b000e 0x4e400281bd0079) (w 0x1074210830f0922 0x87420380c30676 0x14fc4b4864f04a2 0xac01786530066)))) (q (q (q (w 0x1c009802712f6 0x60a002c0290016 0x8bc37c806100f2 0xe941f586dd0c06) (w 0x35432a832f08f2 0xdbc325813f098a 0x126c127864d0702 0xa400281ad0b32)) (q (w 0xc0158013043a 0x16003800b0a2e 0x145c2c983390d01 0x2f426a4013879a) (w 0x12440b789c50406 0x107421083d3061e 0x101c11e80c30676 0x49a013c00b0006))) (q (q (w 0x9c05e804d1046 0x2c0268013001a 0x5c3258005000e 0x943254007800a) (w 0x5c0058007049e 0x11742974005800a 0x844005c003000f 0x9e072852a801b)) (q (w 0x19a014c00d0009 0xc402c402f877e 0x17411380d309da 0x19fc3254031812e) (w 0x2c201bc0050067 0x9fc018403d8422 0x84400180208063 0x194c328800508ba))))))) (q (q (q (q (q (q (w 0xc01580068043 0x1e32980050422 0x1ca020c46300a9 0xc20b897701d6) (w 0x117400380210422 0x193a024c655000a 0x83400680bd0082 0x12400280070042)) (q (w 0x191c1658738801b 0x8401480bd0c8a 0x2442003c00d000e 0x84402480070a1e) (w 0x194c01b8653000a 0x36109852e800f 0xac010c00308ba 0xa6003899d000a))) (q (q (w 0x1ea006c0030019 0x82c26a403788ba 0x20a2024c0030083 0xac01b404b8416) (w 0x843234037800a 0x20dc42240218056 0xfac27282ab065e 0x203414a834b00ee)) (q (w 0xaec165847b12d2 0x24c40b880530c9e 0x6e400f829d04de 0x146400186450782) (w 0xdc01083a50056 0x12c00280070052 0x8600280290056 0x9341dc830900c5)))) (q (q (q (w 0x66c04280450152 0xa7c1a5863d0c6a 0x18fc15d80d901ba 0xf7c14e826f02e2) (w 0x191432381b90716 0x1410182130416 0x84297804581aa 0x1c014853f006e)) (q (w 0xac001800508ba 0x143c00c86448043 0x1174001880d0a4e 0xfa4022800a8097) (w 0xdc01083bf0096 0x140038003074a 0x1934014853f0056 0xd405e800a8043))) (q (q (w 0x20a005c021000a 0xa601a845d0006 0xc1201bc021000a 0xe4429b839f03aa) (w 0x841e680370016 0x7c05a864e808b 0xd400186450c92 0x8401b804b800a)) (q (w 0x153432a404d800e 0x64426785db0db6 0x3c0ee822f0a52 0xbcc01180090022) (w 0xfe406b83a3061a 0xd4449f83050c8e 0x166c1d587e705be 0xb2c04f839f03aa))))) (q (q (q (q (w 0x4c0268391038e 0xc0628045006e 0x1401a845d000e 0x18fa022c021079a) (w 0x841e680050062 0x12c018c0450c8a 0x18fa025c0070042 0x440ed8221012e)) (q (w 0xbcc0118009001e 0x24fc18283f9061a 0xeac3f382df06a2 0x27c1cf81d50b36) (w 0x12c1c881c70596 0x1c00280450062 0x11740c28021079a 0x1401080350006))) (q (q (w 0x12a4008808e801f 0x13dc18288450532 0x27c1cf81d505be 0xe4c00480290596) (w 0x6e444b80150146 0x2dc3a881ff0c8a 0x1422e80070006 0x2c1c883cd07c6)) (q (w 0xea4067400b8042 0x4c00f86550c9e 0xd40038645006e 0x3c06a80050042) (w 0x614323800b0c7a 0x8401a845d0006 0x91c14a400b800a 0x1f1414e88d309ca)))) (q (q (q (w 0xf3432283c10372 0x1c00181850b36 0x2c002803508ba 0x1401986530042) (w 0xb1c32a40078ca6 0xfc4a786b28017 0x3e002845f000e 0x1c4b5894f0d91)) (q (w 0xfea008c00508b2 0x4e003836710a2 0x8600282130171 0x8400780db0071) (w 0xa140038655129e 0x2144017863c8047 0x192c0a3864d0caa 0x99400380030046))) (q (q (w 0x8e0028213021a 0x12014c8730c99 0x51432b402f801a 0x164442883d70cce) (w 0xce32586550063 0x504337859110b1 0x44005894b0d9a 0x1c002844f001e)) (q (w 0x994014810d0056 0x1410982850056 0x14441bd400b8046 0x4c1df85dd045e) (w 0x38405b85910672 0x19340198655074e 0x43401580070006 0x8c00580050426)))))) (q (q (q (q (q (w 0x259431e400b84ca 0xf5403383050c8e 0xc42886eb077e 0x84408680070c96) (w 0x2c3268655000a 0x3e4336401384ca 0x1416088390062 0x13c08b4023800e)) (q (w 0x4c42d81190046 0x2c32586cf133a 0x1c2588005021a 0xa32005c02b04ca) (w 0xe94009c2d30e1e 0x8e119800301be 0xa6355894b0d79 0x2c01580230c99))) (q (q (w 0x1a4a011c0050426 0x50434680319296 0xc00940338056 0xc1c13140138466) (w 0x17cc31c84e5033e 0x21b43d88375060a 0x14641ee87a9110a 0x126c002845f0886)) (q (w 0xf9c0b9863f000e 0x117c22c80331112 0x994003800d0886 0x38c01182850a7e) (w 0x1410983a50026 0x84c043802b0016 0x1a52006c64d000a 0x2222009c68d0062)))) (q (q (q (w 0x8e00284590032 0x113c22f84590026 0x3400280070042 0x1ae400f86b68063) (w 0x1a3c058844f08b2 0xac0188213070e 0x36326800d000a 0x7c4350894b0d35)) (q (w 0x1164019c6510063 0xf4221844f08be 0xde00380050c8a 0xefc06a822f0edd) (w 0xf7c3da833303e6 0x1c2cc8331064a 0xe9432286470372 0x34401886a28073))) (q (q (w 0x113c22f84590026 0x1401b80390886 0xc613280070962 0x1401bc2110a5d) (w 0x34018403d8006 0x1a8a018c02b0016 0x84432280d105b6 0x116422f844f0a2a)) (q (w 0x84429540458002 0x114325404b8006 0x1c25880050062 0x2e326800d0016) (w 0xc002820b0a55 0x2c006c50f0056 0x1401a80b08017 0x126c19586508063))))) (q (q (q (q (w 0x165c00183cd0aee 0x2c022c005006a 0x2a026c265000e 0x2fa005c04d02c2) (w 0x126c4d9808d08ce 0x9a2026c3430b2e 0x15d44b5803f09ca 0x1428c83cd004a)) (q (w 0x110c00383ef0b2e 0xcb402686a8809f 0x14227845f009e 0x134072404f800e) (w 0xc29785290bd2 0x1360028035000e 0x1400180371339 0xf401c40378056))) (q (q (w 0xac01080370c9a 0x146001802b0242 0x1ffc32c898b014d 0x19432380f904de) (w 0x14cc37582c111d2 0x12c4367802b000a 0x1a9a029c99d000e 0x196202ac69904de)) (q (w 0x9bc418896500ce 0xefc1ea83050c8e 0x2674108800300a6 0x1c02a86eb000a) (w 0x14e02880210c9a 0x1f7c02ac0150d15 0x16e00a864480b3 0xac029802f00b1)))) (q (q (q (w 0xe840bf405180a2 0x48402840538c1e 0x432580030056 0x3ec07a869880a3) (w 0x16601a8287045e 0x165c3e680710599 0x199202ec3cd0a32 0x142402e86b30176)) (q (w 0x14a41bf838f09a6 0x1642ed862b0a5e 0xd400580070006 0xf34082800500a2) (w 0x192c1428051000e 0x165c4db40598002 0x444346405f879a 0x17c00a80618086))) (q (q (w 0x14a41bf838f0a16 0x1c00183cd0a5e 0x14028803500b2 0x126c233878c802b) (w 0x17a407287490686 0x2442978529009a 0x165c1f18003002a 0x140288035000e)) (q (w 0x140288035030a 0x11432540158006 0x1160288001000e 0x1a8a018c03100a1) (w 0x10e285804304de 0x10c13781110d35 0xdfc1c7852900c2 0xd400180450062)))))))) (q (q (q (q (q (q (w 0x5432583cd000a 0x6140288001000e 0x140018051006a 0x5ec119879e8003) (w 0x144448000802b 0x3c4a58010808b 0x54327400f800e 0x84c22c84430006)) (q (w 0x3c01480230023 0x4c015800b008a 0x422f844f08b2 0x522007c007000a) (w 0x46c3664015802a 0x6e419d810905fa 0x134c315801501b6 0x37c145852b0bb6))) (q (q (w 0x25ac01f86bf0cde 0x110c00580070006 0xa140158001089e 0x1aca00ac0050426) (w 0x15a00ec94b003a 0x17cc364886b09ce 0x117c2218007003a 0x6200ec00508b2)) (q (w 0x54014801d0022 0x4c007827f0e92 0x117c227800b000e 0xac002800108b2) (w 0xac0018026801f 0x130432a40118426 0x1ad435b80f702f6 0x14ac269850d038a)))) (q (q (q (w 0x1f414385db0c56 0x110c00580070006 0x84c015800108b2 0xe1c347400b800a) (w 0x5600282130d22 0x7c295850d0d6d 0x4400580150006 0x422c8213001e)) (q (w 0x4a005c02b000a 0x113c22180070066 0x3e002845908be 0x1aa008c8890009) (w 0x223c4d289b30642 0x1a3434985991032 0x14c34940238d16 0xac0258004804f))) (q (q (w 0xa6007864b0a1a 0x8a019c1f105b5 0xa4019869300a6 0x1c00580110047) (w 0x422c845f0886 0xc0158041000a 0xec2ff400b800a 0x225c051800901e2)) (q (w 0xe440e380c904fe 0xfc34a83cd0176 0x113c258832d12d6 0x1c2cb800508be) (w 0x2c0008017009e 0x1aa449f86b08053 0x126c012817d004e 0x116422f84430052))))) (q (q (q (q (w 0x13c0038597000a 0x9e0058001002e 0x11401280530d6d 0x5c027802703c2) (w 0x422184590016 0x152000c007000a 0xf4322803904de 0xac01080370c9a)) (q (w 0x124002400b8022 0x2e006800a8023 0x4a006c50300ad 0x117c2138007003a) (w 0x1ada00ec00508b2 0x743478655001a 0x1422c8443000e 0xc08684d5001b))) (q (q (w 0x14409a800b0056 0x1bca00ec0050002 0x133c00c80218466 0x3c009852b09a6) (w 0x109c01580070006 0x4d422c845f0016 0x1400080510266 0x82007c01d074a)) (q (w 0xc00d84d3099e 0x7c00a4013874a 0x4cc09a800b0026 0x74002800100a2) (w 0xe1c35b4013801e 0x14409a84590026 0x8c00780050002 0x117c221800b000e)))) (q (q (q (w 0x1354002805108b2 0x14409a802b0006 0x2e32680050002 0x3e1bf805d0ca9) (w 0xdfc285805d0d99 0x1c001852f0a52 0x4e002800b006a 0x4c24d825b0ca9)) (q (w 0x4e05580070016 0xcb4362814d1245 0x113c22c800d0d9a 0x5c00380050026) (w 0x1c00780110016 0xb2006c0ab0016 0x55c2cb849b02fa 0x4624081cc801f))) (q (q (w 0x19140d580bd0c9e 0x2c2cb818d0062 0x220a009c001000e 0x17a00ac0470076) (w 0xa2429482650a16 0xc11985b10bb6 0x354009800d006a 0x2f447183a3038e)) (q (w 0x165c1e68005005e 0x52009c0070016 0x4c0dc86350bc2 0x55c065812d0012) (w 0x28c05d8343112e 0xdfc32280bd0356 0x1c2cb818d005e 0x140c7800d0a7e)))))) (q (q (q (w 0x2600583cd0002 0x126c2bb805b0019 0x1c0058597079a 0x440d540098012) (w 0x9434a86af0d8a 0x110c227845f08b2 0x40c680050012 0x26003800b0b2e)) (q (w 0x2c002803502a9 0x1942004c0090a1e 0x24221844f004a 0x584002800b000e) (w 0x10c02f40098016 0xd400185290a16 0x1c004864b000a 0x1ffa001c00b002e))) (q (q (w 0x126c2bb826f001e 0x6343238597079a 0x1c004864b0002 0x1ffa006c00b002e) (w 0x25ac01f86a30022 0xf340068003089e 0x5c2cb80090c96 0x14000818d0016)) (w 0xe 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h63 h76 h106 h124 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u42 := (R (R (R Z3929 u12 12) u76 76) u106 106)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u60 := (R (R (R Z3937 u12 12) u76 76) u124 124)
  have u127 := (R (R (R Z3939 u12 12) u63 63) u76 76)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have good : Claims4 f s2076024 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1393,Z2487,Z3758⟩,⟨(R u42 Z478 42),(R u127 Z1599 127),Z2792,Z4035⟩,⟨Z922,(R u101 Z1891 101),(R u121 Z2945 121),Z922⟩,⟨(R u85 Z1167 85),(R u42 Z2224 42),(R u60 Z3276 60),(R u85 Z1167 85)⟩⟩,⟨⟨Z88,(R (R Z1445 u76 76) u124 124),Z2591,Z3830⟩,⟨Z621,Z1654,(R u127 Z2840 127),Z4071⟩,⟨Z970,(R u101 Z1995 101),(R u121 Z3041 121),Z970⟩,⟨Z1219,Z2325,Z3306,Z1219⟩⟩,⟨⟨(R Z189 u76 76),Z1532,Z2646,(R (R Z3922 u12 12) u76 76)⟩,⟨Z722,Z1773,Z2901,Z4137⟩,⟨Z1018,Z2051,Z3160,Z1018⟩,⟨(R u121 Z1277 121),Z2389,Z3515,(R u121 Z1277 121)⟩⟩,⟨⟨Z396,Z1551,Z2674,Z3954⟩,⟨Z793,Z1843,(R (R u57 Z2929 57) u58 58),Z793⟩,⟨(R u21 Z1083 21),(R (R u42 Z2142 42) u58 58),Z3208,(R u21 Z1083 21)⟩,⟨Z1341,Z2430,Z3653,Z1341⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u60 Z1401 60),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3775⟩,⟨(R (R Z509 u76 76) u106 106),Z1629,Z2796,Z4043⟩,⟨Z927,(R u101 Z1933 101),Z2999,Z927⟩,⟨(R u85 Z1171 85),(R u60 Z2231 60),Z3280,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1484 85),Z2615,Z3874⟩,⟨Z654,Z1658,(R u127 Z2850 127),Z4104⟩,⟨Z982,(R u101 Z1999 101),(R (R u60 (R Z3074 u58 58) 60) u188 188),Z982⟩,⟨Z1223,(R u42 Z2348 42),Z3322,Z1223⟩⟩,⟨⟨Z288,Z1538,Z2651,(R (R Z3928 u12 12) u76 76)⟩,⟨Z751,Z1798,Z2909,Z4146⟩,⟨Z1036,Z2060,(R Z3179 u58 58),Z1036⟩,⟨(R Z1312 u58 58),(R u127 Z2411 127),Z3566,(R Z1312 u58 58)⟩⟩,⟨⟨Z405,Z1580,Z2680,Z3966⟩,⟨Z813,Z1849,(R u121 Z2933 121),Z813⟩,⟨(R u85 Z1107 85),Z2193,(R u127 Z3252 127),(R u85 Z1107 85)⟩,⟨Z1364,Z2458,Z3668,Z1364⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z1409 60),(R Z2562 u58 58),Z3782⟩,⟨Z554,Z1635,(R Z2803 u117 117),Z4056⟩,⟨(R Z932 u81 81),(R u101 Z1938 101),(R u57 Z3013 57),(R Z932 u81 81)⟩,⟨Z1200,Z2254,(R u127 Z3292 127),Z1200⟩⟩,⟨⟨(R u65 Z130 65),Z1512,Z2626,Z3879⟩,⟨(R Z666 u69 69),(R u42 Z1732 42),Z2859,Z4110⟩,⟨Z989,Z2028,Z3105,Z989⟩,⟨Z1231,Z2369,Z3337,Z1231⟩⟩,⟨⟨(R Z296 u69 69),Z1542,(R u60 Z2658 60),(R (R Z3933 u12 12) u76 76)⟩,⟨Z757,Z1808,(R u57 Z2921 57),Z757⟩,⟨Z1040,(R u121 Z2106 121),(R Z3184 u58 58),Z1040⟩,⟨Z1326,(R u127 Z2416 127),Z3572,Z1326⟩⟩,⟨⟨(R u65 Z443 65),(R u127 Z1588 127),Z2689,Z3979⟩,⟨(R Z824 u76 76),Z1865,(R u121 Z2937 121),(R Z824 u76 76)⟩,⟨(R u85 Z1112 85),Z2214,(R u127 Z3258 127),(R u85 Z1112 85)⟩,⟨Z1373,Z2468,Z3712,Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1422,Z2579,Z3789⟩,⟨Z558,Z1646,Z2813,Z4063⟩,⟨Z945,Z1957,(R u127 (R u121 Z3037 121) 127),Z945⟩,⟨Z1215,(R u101 Z2304 101),(R u127 Z3299 127),Z1215⟩⟩,⟨⟨Z179,Z1519,Z2641,Z3906⟩,⟨Z694,Z1757,Z2888,Z4126⟩,⟨Z1013,Z2045,(R u127 (R u121 Z3143 121) 127),Z1013⟩,⟨(R u121 Z1265 121),(R Z2376 u106 106),Z3454,(R u121 Z1265 121)⟩⟩,⟨⟨(R Z349 u69 69),Z1546,(R u60 Z2662 60),Z3945⟩,⟨Z781,(R Z1815 u97 97),(R u57 Z2925 57),Z781⟩,⟨(R u85 Z1062 85),(R u42 Z2135 42),Z3204,(R u85 Z1062 85)⟩,⟨Z1337,(R u127 Z2424 127),Z3614,Z1337⟩⟩,⟨⟨Z459,(R u127 Z1595 127),Z2753,Z4025⟩,⟨Z898,Z1869,(R u121 Z2941 121),Z898⟩,⟨(R u85 Z1157 85),Z2220,(R u127 Z3262 127),(R u85 Z1157 85)⟩,⟨Z1389,Z2483,Z3718,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1394,Z2488,Z3759⟩,⟨Z491,Z1600,Z2793,Z4038⟩,⟨Z923,(R u101 Z1895 101),(R u121 Z2977 121),Z923⟩,⟨(R u85 Z1168 85),(R u42 Z2225 42),(R u60 Z3277 60),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1475 85),Z2592,Z3833⟩,⟨Z622,Z1655,(R u127 Z2841 127),Z4072⟩,⟨Z971,(R u101 Z1996 101),(R u60 Z3062 60),Z971⟩,⟨Z1220,Z2329,Z3310,Z1220⟩⟩,⟨⟨Z258,Z1533,Z2647,(R (R Z3923 u12 12) u76 76)⟩,⟨Z723,Z1785,Z2906,Z4139⟩,⟨Z1020,Z2054,Z3162,Z1020⟩,⟨Z1288,Z2395,Z3524,Z1288⟩⟩,⟨⟨Z401,Z1552,Z2676,Z3957⟩,⟨Z797,Z1844,(R u121 Z2930 121),Z797⟩,⟨(R u85 Z1103 85),(R (R u42 Z2143 42) u58 58),Z3210,(R u85 Z1103 85)⟩,⟨Z1343,Z2435,Z3654,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u60 Z1403 60),Z2541,Z3776⟩,⟨Z512,Z1631,Z2797,Z4050⟩,⟨Z928,(R u101 Z1934 101),(R u60 (R u57 Z3001 57) 60),Z928⟩,⟨Z1180,(R u42 Z2234 42),(R u60 Z3281 60),Z1180⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1487 85),Z2616,Z3875⟩,⟨Z657,Z1712,Z2851,Z4105⟩,⟨(R Z983 u81 81),(R u101 Z2000 101),(R (R u60 (R Z3075 u58 58) 60) u188 188),(R Z983 u81 81)⟩,⟨Z1224,Z2358,Z3325,Z1224⟩⟩,⟨⟨Z292,Z1539,(R u60 Z2652 60),(R (R Z3930 u12 12) u76 76)⟩,⟨Z752,Z1799,Z2910,Z4150⟩,⟨Z1037,Z2064,(R Z3180 u58 58),Z1037⟩,⟨(R Z1313 u58 58),Z2413,Z3568,(R Z1313 u58 58)⟩⟩,⟨⟨Z429,(R u127 Z1583 127),Z2683,Z3972⟩,⟨Z818,Z1850,(R u121 Z2934 121),Z818⟩,⟨(R u85 Z1109 85),Z2194,(R u127 Z3253 127),(R u85 Z1109 85)⟩,⟨Z1365,Z2461,Z3707,Z1365⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z1412 60),(R Z2563 u58 58),Z3784⟩,⟨Z555,Z1638,(R Z2804 u117 117),Z4057⟩,⟨(R Z933 u81 81),(R u101 Z1939 101),(R u57 Z3014 57),(R Z933 u81 81)⟩,⟨Z1201,(R (R (R Z2272 u76 76) u106 106) u124 124),(R u127 Z3293 127),Z1201⟩⟩,⟨⟨Z141,Z1513,Z2627,Z3881⟩,⟨(R Z668 u69 69),Z1750,Z2881,Z4112⟩,⟨Z1002,Z2030,(R u127 (R u121 Z3132 121) 127),Z1002⟩,⟨Z1232,Z2370,Z3339,Z1232⟩⟩,⟨⟨Z331,Z1543,Z2659,(R (R Z3936 u12 12) u76 76)⟩,⟨Z775,Z1811,(R u57 Z2922 57),Z775⟩,⟨Z1041,(R u121 Z2109 121),Z3193,Z1041⟩,⟨Z1331,(R u127 Z2418 127),Z3574,Z1331⟩⟩,⟨⟨(R u65 Z447 65),(R u127 Z1589 127),Z2692,Z4018⟩,⟨(R Z825 u76 76),Z1866,(R u121 Z2938 121),(R Z825 u76 76)⟩,⟨Z1128,Z2217,(R u127 Z3259 127),Z1128⟩,⟨Z1376,Z2470,Z3713,Z1376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1425,Z2588,Z3792⟩,⟨(R Z559 u76 76),Z1647,(R u127 Z2837 127),Z4067⟩,⟨Z956,(R u101 Z1985 101),(R u127 (R u121 Z3038 121) 127),Z956⟩,⟨Z1216,(R u101 Z2311 101),(R u127 Z3300 127),Z1216⟩⟩,⟨⟨Z180,Z1527,Z2642,Z3909⟩,⟨Z697,(R (R Z1760 u97 97) u106 106),Z2889,Z4129⟩,⟨Z1014,Z2048,(R u127 (R u121 Z3144 121) 127),Z1014⟩,⟨(R u121 Z1268 121),(R Z2377 u106 106),Z3456,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z352 u69 69),Z1547,(R u60 Z2664 60),Z3946⟩,⟨Z785,(R Z1817 u97 97),(R u57 Z2926 57),Z785⟩,⟨(R u85 Z1066 85),(R (R u42 Z2138 42) u58 58),Z3205,(R u85 Z1066 85)⟩,⟨Z1338,(R u127 Z2425 127),Z3615,Z1338⟩⟩,⟨⟨(R u42 Z466 42),Z1596,Z2764,Z4026⟩,⟨(R Z906 u17 17),Z1870,(R u121 Z2942 121),(R Z906 u17 17)⟩,⟨(R u85 Z1158 85),Z2221,(R u127 Z3263 127),(R u85 Z1158 85)⟩,⟨Z1390,Z2484,Z3721,Z1390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1395,(R u57 Z2490 57),Z3762⟩,⟨Z502,Z1606,Z2794,Z4041⟩,⟨Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2979 121),Z924⟩,⟨(R u85 Z1169 85),(R u60 (R u42 Z2226 42) 60),Z3278,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1481 85),Z2593,Z3861⟩,⟨Z648,Z1656,Z2842,Z4075⟩,⟨Z979,(R u101 Z1997 101),(R u60 Z3070 60),Z979⟩,⟨Z1221,(R u42 Z2341 42),(R Z3316 u124 124),Z1221⟩⟩,⟨⟨Z284,Z1536,Z2648,(R (R Z3924 u12 12) u76 76)⟩,⟨Z724,Z1796,Z2907,Z4141⟩,⟨Z1030,Z2056,Z3172,Z1030⟩,⟨(R Z1310 u58 58),Z2400,Z3563,(R Z1310 u58 58)⟩⟩,⟨⟨Z402,Z1553,Z2677,Z3959⟩,⟨Z807,Z1845,(R u121 Z2931 121),Z807⟩,⟨(R u85 Z1104 85),Z2170,(R u127 Z3246 127),(R u85 Z1104 85)⟩,⟨Z1362,Z2438,Z3660,Z1362⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1405,Z2553,Z3778⟩,⟨Z531,Z1632,Z2798,Z4053⟩,⟨Z929,(R u101 Z1936 101),(R u60 (R u57 Z3002 57) 60),Z929⟩,⟨Z1182,(R u60 (R u42 Z2235 42) 60),(R u60 Z3282 60),Z1182⟩⟩,⟨⟨(R u65 Z128 65),Z1496,Z2618,Z3876⟩,⟨Z660,(R u42 Z1726 42),(R u127 Z2852 127),Z4106⟩,⟨(R Z985 u81 81),Z2009,(R (R u60 (R Z3076 u58 58) 60) u188 188),(R Z985 u81 81)⟩,⟨Z1226,Z2359,Z3331,Z1226⟩⟩,⟨⟨(R Z294 u69 69),Z1540,(R u60 Z2655 60),(R (R Z3931 u12 12) u76 76)⟩,⟨Z753,Z1800,Z2911,Z4152⟩,⟨Z1038,(R u57 (R u42 Z2067 42) 57),(R Z3181 u58 58),Z1038⟩,⟨(R Z1314 u58 58),(R u127 Z2414 127),Z3569,(R Z1314 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z1584,Z2685,Z3973⟩,⟨Z819,Z1854,(R u121 Z2935 121),Z819⟩,⟨(R u85 Z1110 85),Z2201,(R u127 Z3255 127),(R u85 Z1110 85)⟩,⟨Z1366,Z2465,Z3708,Z1366⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1415 u12 12),(R Z2565 u58 58),Z3786⟩,⟨Z556,Z1640,Z2806,Z4058⟩,⟨(R Z934 u81 81),(R u101 Z1940 101),(R u57 Z3015 57),(R Z934 u81 81)⟩,⟨Z1202,(R (R (R Z2273 u76 76) u106 106) u124 124),(R u127 Z3294 127),Z1202⟩⟩,⟨⟨Z160,Z1516,Z2630,(R (R Z3895 u12 12) u76 76)⟩,⟨(R Z670 u69 69),Z1751,Z2885,Z4124⟩,⟨Z1007,Z2042,(R u121 Z3137 121),Z1007⟩,⟨Z1235,Z2371,Z3341,Z1235⟩⟩,⟨⟨Z334,Z1544,Z2660,(R (R Z3938 u12 12) u76 76)⟩,⟨Z777,(R Z1813 u97 97),(R u57 Z2923 57),Z777⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2112 u97 97) u106 106),Z3199,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1335,(R u127 Z2420 127),Z3579,Z1335⟩⟩,⟨⟨(R u65 Z450 65),Z1591,(R Z2695 u124 124),Z4019⟩,⟨(R Z826 u76 76),Z1867,(R u121 Z2939 121),(R Z826 u76 76)⟩,⟨(R u21 Z1142 21),Z2218,(R u127 Z3260 127),(R u21 Z1142 21)⟩,⟨Z1384,Z2474,Z3715,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1431,Z2589,Z3827⟩,⟨(R Z560 u76 76),Z1649,Z2838,Z4069⟩,⟨Z967,(R u101 Z1986 101),(R u121 Z3039 121),Z967⟩,⟨Z1217,(R u101 Z2313 101),Z3304,Z1217⟩⟩,⟨⟨Z183,Z1529,Z2644,(R (R Z3918 u12 12) u76 76)⟩,⟨Z700,(R (R Z1763 u97 97) u106 106),Z2897,Z4133⟩,⟨Z1015,Z2049,(R u121 Z3150 121),Z1015⟩,⟨(R u121 Z1271 121),(R Z2380 u106 106),Z3458,(R u121 Z1271 121)⟩⟩,⟨⟨Z365,Z1549,(R u60 Z2665 60),Z3949⟩,⟨Z786,Z1818,(R u57 Z2927 57),Z786⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u42 Z2140 42) u58 58),Z3206,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1339,(R u127 Z2427 127),Z3618,Z1339⟩⟩,⟨⟨(R u42 Z469 42),(R u127 Z1597 127),Z2790,Z4027⟩,⟨Z920,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2943 121),Z920⟩,⟨(R u85 Z1159 85),Z2222,Z3264,(R u85 Z1159 85)⟩,⟨Z1391,Z2485,Z3724,Z1391⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z1398 60),(R u121 Z2516 121),Z3763⟩,⟨(R (R Z507 u76 76) u106 106),Z1628,Z2795,Z4042⟩,⟨Z925,(R u101 Z1932 101),(R u121 Z2981 121),Z925⟩,⟨(R u85 Z1170 85),(R u60 Z2229 60),Z3279,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1482 85),Z2594,Z3873⟩,⟨Z651,Z1657,(R u127 Z2849 127),Z4077⟩,⟨Z980,(R u101 Z1998 101),(R (R u60 (R Z3073 u58 58) 60) u188 188),Z980⟩,⟨Z1222,(R u42 Z2342 42),Z3321,Z1222⟩⟩,⟨⟨Z285,Z1537,(R u60 Z2649 60),(R (R Z3925 u12 12) u76 76)⟩,⟨Z736,Z1797,Z2908,Z4144⟩,⟨Z1035,Z2057,Z3173,Z1035⟩,⟨(R Z1311 u58 58),Z2409,Z3564,(R Z1311 u58 58)⟩⟩,⟨⟨Z403,Z1559,Z2679,Z3965⟩,⟨Z812,Z1848,(R u121 Z2932 121),Z812⟩,⟨(R u85 Z1106 85),Z2191,(R u127 Z3247 127),(R u85 Z1106 85)⟩,⟨Z1363,Z2456,Z3665,Z1363⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z1407 60),Z2554,Z3780⟩,⟨Z550,Z1634,(R Z2802 u117 117),Z4055⟩,⟨(R Z930 u81 81),(R u101 Z1937 101),(R u60 (R u57 Z3003 57) 60),(R Z930 u81 81)⟩,⟨Z1199,(R u60 (R u42 Z2237 42) 60),(R u60 Z3283 60),Z1199⟩⟩,⟨⟨(R u65 Z129 65),Z1500,Z2619,Z3878⟩,⟨(R Z665 u69 69),(R u42 Z1729 42),(R Z2855 u117 117),Z4107⟩,⟨(R Z988 u81 81),Z2011,(R (R u60 (R Z3078 u58 58) 60) u188 188),(R Z988 u81 81)⟩,⟨Z1227,Z2365,Z3333,Z1227⟩⟩,⟨⟨(R Z295 u69 69),Z1541,(R u60 Z2656 60),(R (R Z3932 u12 12) u76 76)⟩,⟨Z756,Z1801,(R u57 Z2919 57),Z4163⟩,⟨Z1039,(R u121 Z2102 121),(R Z3183 u58 58),Z1039⟩,⟨Z1325,Z2415,Z3570,Z1325⟩⟩,⟨⟨(R u65 Z441 65),(R u127 Z1586 127),Z2686,Z3974⟩,⟨Z823,Z1859,(R u121 Z2936 121),Z823⟩,⟨(R u85 Z1111 85),Z2203,(R u127 Z3257 127),(R u85 Z1111 85)⟩,⟨Z1372,Z2466,Z3710,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1421,(R Z2567 u58 58),Z3787⟩,⟨Z557,Z1644,Z2812,Z4061⟩,⟨Z936,(R u101 Z1941 101),(R u127 (R u121 Z3036 121) 127),Z936⟩,⟨Z1213,(R (R (R Z2275 u76 76) u106 106) u124 124),(R u127 Z3298 127),Z1213⟩⟩,⟨⟨Z177,Z1518,Z2639,Z3897⟩,⟨Z671,Z1754,Z2886,Z4125⟩,⟨Z1011,Z2043,(R u121 Z3138 121),Z1011⟩,⟨(R u57 Z1239 57),Z2375,Z3410,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z347 u69 69),Z1545,(R u60 Z2661 60),Z3940⟩,⟨Z780,(R Z1814 u97 97),(R u57 Z2924 57),Z780⟩,⟨(R u85 Z1060 85),(R u42 Z2132 42),Z3201,(R u85 Z1060 85)⟩,⟨Z1336,Z2421,Z3586,Z1336⟩⟩,⟨⟨Z455,(R u127 Z1592 127),(R Z2697 u124 124),Z4022⟩,⟨Z883,Z1868,(R u121 Z2940 121),Z883⟩,⟨(R u85 Z1156 85),Z2219,(R u127 Z3261 127),(R u85 Z1156 85)⟩,⟨Z1388,Z2482,Z3716,Z1388⟩⟩⟩,⟨⟨⟨Z87,(R (R Z1444 u76 76) u124 124),Z2590,Z3828⟩,⟨Z619,Z1653,Z2839,Z4070⟩,⟨Z969,(R u101 Z1987 101),(R u121 Z3040 121),Z969⟩,⟨Z1218,(R u101 Z2320 101),Z3305,Z1218⟩⟩,⟨⟨(R Z188 u76 76),Z1530,Z2645,(R (R Z3919 u12 12) u76 76)⟩,⟨Z719,Z1765,Z2900,Z4134⟩,⟨Z1016,Z2050,Z3158,Z1016⟩,⟨(R u121 Z1274 121),Z2382,Z3495,(R u121 Z1274 121)⟩⟩,⟨⟨Z384,Z1550,(R u60 Z2667 60),Z3953⟩,⟨Z787,Z1839,(R u57 Z2928 57),Z787⟩,⟨(R u21 Z1082 21),(R (R u42 Z2141 42) u58 58),Z3207,(R u21 Z1082 21)⟩,⟨Z1340,(R u127 Z2428 127),Z3620,Z1340⟩⟩,⟨⟨(R u42 Z477 42),(R u127 Z1598 127),Z2791,Z4034⟩,⟨Z921,(R u101 Z1889 101),(R u121 Z2944 121),Z921⟩,⟨(R u85 Z1166 85),Z2223,(R u60 Z3275 60),(R u85 Z1166 85)⟩,⟨Z1392,Z2486,Z3756,Z1392⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
